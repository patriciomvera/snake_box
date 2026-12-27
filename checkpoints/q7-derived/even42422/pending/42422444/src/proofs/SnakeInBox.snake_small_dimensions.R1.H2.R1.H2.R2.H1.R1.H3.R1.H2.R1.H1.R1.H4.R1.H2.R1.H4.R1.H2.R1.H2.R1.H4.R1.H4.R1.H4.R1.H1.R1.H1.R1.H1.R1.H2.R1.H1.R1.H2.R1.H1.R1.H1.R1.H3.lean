import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s25574 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126455380754476) (lf 155653) (lf 155653)) (node (lf 11879702699) (lf 134701986283568) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332377) (lf 8560081975002093977638) (lf 53332287332377) (lf 53332287332377)) (lf 3244301)) (node (node (lf 1695919) (lf 8265123241897275113548) (lf 1695919) (lf 1695919)) (node (lf 35738356244527) (lf 630578720528236552) (lf 35738356244527) (lf 35738356244527)) (node (lf 12986944728738600517712) (lf 1071971067906097220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227975)) (node (node (lf 101165338624136) (lf 1103490769484300296) (lf 101165338624136) (lf 101165338624136)) (node (lf 57729259987013) (lf 666609712141336588) (lf 57729259987013) (lf 57729259987013)) (lf 136904835899593) (lf 116558433779736)) (node (node (lf 1368103) (lf 1130493676758532122) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 1071938082557329428) (lf 7449862223) (lf 7449862223)) (lf 2039929) (lf 119860189937736))) (node (node (node (lf 2483101701) (lf 116560715481146) (lf 2483101701) (lf 2483101701)) (node (lf 106114751766673) (lf 134705745166440) (lf 106114751766673) (lf 106114751766673)) (node (lf 50033349713947) (lf 101166478983210) (lf 50033349713947) (lf 50033349713947)) (lf 3277079)) (node (node (lf 11879456905) (lf 8486511196778003169364) (lf 11879456905) (lf 11879456905)) (node (lf 17114325167) (lf 693629115311538184) (lf 17114325167) (lf 17114325167)) (lf 15504007363) (lf 3178841)) (node (node (lf 253979) (lf 1130493675819008012) (lf 253979) (lf 253979)) (node (lf 57729796874249) (lf 693631310174011404) (lf 57729796874249) (lf 57729796874249)) (lf 1630363545496207402) (lf 9371846792941266337816)) (node (node (lf 1333122666856742920) (lf 138001058660388) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 12396644407632502292496) (lf 114361557975062) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2056381) (lf 1736788))) (node (node (node (lf 9740205143287027277828) (lf 8265123235300205346880) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 20669825044) (lf 138003608223812) (lf 20669825044) (lf 20669825044)) (node (lf 6510321741) (lf 8781541988576371720240) (lf 6510321741) (lf 6510321741)) (lf 3309863)) (node (node (lf 1220629) (lf 125359358771296) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 765686708007419912) (lf 1597507) (lf 1597507)) (lf 1892455) (lf 3391851)) (node (node (lf 6510092305) (lf 1130494775867523092) (lf 6510092305) (lf 6510092305)) (node (lf 120410282221763) (lf 101164465553420) (lf 120410282221763) (lf 120410282221763)) (lf 13503584176538181550126) (lf 136349643374616)) (node (node (lf 24741897609229) (lf 1130507971215212582) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 828759098794573850) (lf 1728595) (lf 1728595)) (lf 1720444884563640414) (lf 1884262))) (node (node (node (lf 112159850864772) (lf 116561655005256) (lf 112159850864772) (lf 112159850864772)) (node (lf 34638576115739) (lf 1103503968455868496) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321423) (lf 999910180299456586) (lf 15101321423) (lf 15101321423)) (lf 3391803)) (node (node (lf 152834129715218) (lf 1130480481410842632) (lf 152834129715218) (lf 152834129715218)) (node (lf 1630279) (lf 891787497708224520) (lf 1630279) (lf 1630279)) (lf 1071984270166999238) (lf 3187075)) (node (node (lf 12013887651) (lf 137999849668630) (lf 12013887651) (lf 12013887651)) (node (lf 1062970472298815690) (lf 6493992585651732906004) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 2007267) (lf 125356808634426)) (node (node (lf 8707709976289488486564) (lf 1130517867088445482) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544200349672429731908) (lf 828759099465662500) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3187075) (lf 8265060173910305767468)))) (node (node (node (node (lf 548883) (lf 9372062976718496792620) (lf 548883) (lf 548883)) (node (lf 11745452199) (lf 1130531061630828592) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769417) (lf 909828290939273254) (lf 66526963769417) (lf 66526963769417)) (lf 3211535)) (node (node (lf 139277) (lf 9150593979034708475980) (lf 139277) (lf 139277)) (node (lf 11732417495893935505438) (lf 6124985639985762959368) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709958095056) (lf 1044943972181147718) (lf 123709958095056) (lf 123709958095056)) (lf 3408201)) (node (node (lf 50031738740763) (lf 1130517864806744072) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535120453641) (lf 6272559594774731063308) (lf 44535120453641) (lf 44535120453641)) (lf 136355080093896) (lf 1245208)) (node (node (lf 15503515811) (lf 138001058578458) (lf 15503515811) (lf 15503515811)) (node (lf 16040730831) (lf 90165859352598) (lf 16040730831) (lf 16040730831)) (lf 206716307046488) (lf 1638472))) (node (node (node (lf 4630618117) (lf 9371927876426256826426) (lf 4630618117) (lf 4630618117)) (node (lf 105564995960976) (lf 1130512370872401982) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610245066907) (lf 1071950177185234986) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (node (lf 4362592305) (lf 828752500516749320) (lf 4362592305) (lf 4362592305)) (lf 57731139018789) (lf 3359067)) (node (node (lf 2080595991) (lf 1130500272888872972) (lf 2080595991) (lf 2080595991)) (node (lf 114912455614601) (lf 1071933684510277644) (lf 114912455614601) (lf 114912455614601)) (lf 893005) (lf 8412670144302153367576)) (node (node (lf 3959791659) (lf 1103496268921569316) (lf 3959791659) (lf 3959791659)) (node (lf 123709085573325) (lf 936853181466918934) (lf 123709085573325) (lf 123709085573325)) (lf 2105533) (lf 125358956118106))) (node (node (node (lf 900803498022609028) (lf 9150593972437638709312) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819259559) (lf 1130517868967493702) (lf 12819259559) (lf 12819259559)) (node (lf 14832853197) (lf 1071953475720118320) (lf 14832853197) (lf 14832853197)) (lf 3162411)) (node (node (lf 10182981044251920580612) (lf 136354475212896) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13624729795) (lf 7305703361494888349704) (lf 13624729795) (lf 13624729795)) (lf 61029808136231) (lf 3309935)) (node (node (lf 10625756967207314849808) (lf 1130507970007253012) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 119860459299010) (lf 855760900920426508) (lf 119860459299010) (lf 119860459299010)) (lf 131407076245678) (lf 119858310889516)) (node (node (lf 103915728511147) (lf 1130517866820010022) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916739) (lf 101165405241370) (lf 14295916739) (lf 14295916739)) (lf 140203773386943) (lf 139654620758136))) (node (node (node (lf 253969) (lf 9150593976835685220424) (lf 253969) (lf 253969)) (node (lf 1414164371814629402) (lf 1130534362313244752) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 17114587355) (lf 130854232637528) (lf 17114587355) (lf 17114587355)) (lf 3350935)) (node (node (lf 48929945346069) (lf 1103472077786349576) (lf 48929945346069) (lf 48929945346069)) (node (lf 1468229558850879559) (lf 1071931485487398920) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 1071983720075411622) (lf 3416479)) (node (node (lf 303139) (lf 16845832214) (lf 303139) (lf 303139)) (node (lf 1062970472097464460) (lf 8560036929110215540756) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2056403) (lf 109964048269376)) (node (node (lf 8707709976289488437388) (lf 1130534359763107882) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269653364884) (lf 101166076166180) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260675) (lf 8265096202707324796972)))) (node (node (node (node (lf 1597573) (lf 7822320309438543102010) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 134703463465030) (lf 16040452263) (lf 16040452263)) (node (lf 12691792317210304249880) (lf 1044936279760633894) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3326223)) (node (node (lf 3288473609) (lf 9371981929517390020684) (lf 3288473609) (lf 3288473609)) (node (lf 140200686117051) (lf 8559955857719852957704) (lf 140200686117051) (lf 140200686117051)) (node (lf 140752589652176) (lf 1071967769371279434) (lf 140752589652176) (lf 140752589652176)) (lf 3178833)) (node (node (lf 1270064576834289691) (lf 1103509461182251016) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 48933703852101) (lf 666609715228344332) (lf 48933703852101) (lf 48933703852101)) (lf 7449976875) (lf 8412490000317058220056)) (node (node (lf 7046750245) (lf 1130514567479771162) (lf 7046750245) (lf 7046750245)) (node (lf 14966972615) (lf 855780690384781334) (lf 14966972615) (lf 14966972615)) (lf 136905574121656) (lf 123158993305676))) (node (node (node (lf 9463472261) (lf 9371981919621785370682) (lf 9463472261) (lf 9463472261)) (node (lf 1532083) (lf 138001460691006) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675162) (lf 936849889374634032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178785)) (node (node (lf 3422773267) (lf 136353669906516) (lf 3422773267) (lf 3422773267)) (node (lf 106115557171377) (lf 8781388844198808289288) (lf 106115557171377) (lf 106115557171377)) (lf 13134550210374361710628) (lf 3342687)) (node (node (lf 6375596055) (lf 1130517865075179532) (lf 6375596055) (lf 6375596055)) (node (lf 114362699792520) (lf 6494001588452941152268) (lf 114362699792520) (lf 114362699792520)) (lf 7315497005) (lf 9371900836136794882072)) (node (node (lf 837765199746654370) (lf 1130525563267301412) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 123709085556881) (lf 127550328700950) (lf 123709085556881) (lf 123709085556881)) (lf 1941725) (lf 125359358771296))) (node (node (node (lf 1155085) (lf 139650862661696) (lf 1155085) (lf 1155085)) (node (lf 12752191654) (lf 1130534361642156102) (lf 12752191654) (lf 12752191654)) (node (lf 1008927827197329612) (lf 111063023042628) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3309873)) (node (node (lf 116558434312338) (lf 9371981942711529554020) (lf 116558434312338) (lf 116558434312338)) (node (lf 15235375299) (lf 101164197117960) (lf 15235375299) (lf 15235375299)) (lf 128108608643239) (lf 3252619)) (node (node (lf 2886000675) (lf 1130517865612050452) (lf 2886000675) (lf 2886000675)) (node (lf 51132727140427) (lf 8781695091172493295628) (lf 51132727140427) (lf 51132727140427)) (lf 974947) (lf 1409068)) (node (node (lf 103915460059277) (lf 1103509463195516966) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728659) (lf 6494001601647080685604) (lf 1728659) (lf 1728659)) (lf 1148555359906676926) (lf 105564659515436))) (node (node (node (lf 647199) (lf 139651399532616) (lf 647199) (lf 647199)) (node (lf 9224227824150620029098) (lf 138004682096728) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9371954918371161129118) (lf 1044939574134636606) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3547567)) (node (node (lf 1677893641) (lf 1130496974085505032) (lf 1677893641) (lf 1677893641)) (node (lf 127007486189767) (lf 8191246156226359771144) (lf 127007486189767) (lf 127007486189767)) (lf 8121032807) (lf 3539325)) (node (node (lf 6778363941) (lf 138002265882646) (lf 6778363941) (lf 6778363941)) (node (lf 5436465223) (lf 8560081965106489327636) (lf 5436465223) (lf 5436465223)) (lf 1728691) (lf 123158187999296)) (node (node (lf 4228259887) (lf 1130507971886301232) (lf 4228259887) (lf 4228259887)) (node (lf 14967005383) (lf 1044936279626416164) (lf 14967005383) (lf 14967005383)) (lf 3383707) (lf 8486484153190006341676)))) (node (node (node (node (lf 106663500726404) (lf 8486421110491804434490) (lf 106663500726404) (lf 106663500726404)) (node (lf 4362477615) (lf 138002669437008) (lf 4362477615) (lf 4362477615)) (node (lf 52233044189211) (lf 828759099868315690) (lf 52233044189211) (lf 52233044189211)) (lf 3326229)) (node (node (lf 5436219409) (lf 8486484175180238897236) (lf 5436219409) (lf 5436219409)) (node (lf 140200686117023) (lf 74772696449032) (lf 140200686117023) (lf 140200686117023)) (node (lf 843875) (lf 1071978764487606360) (lf 843875) (lf 843875)) (lf 3342673)) (node (node (lf 119859250970779) (lf 1103463281961631756) (lf 119859250970779) (lf 119859250970779)) (node (lf 48933166948361) (lf 666609716570521612) (lf 48933166948361) (lf 48933166948361)) (lf 7449894955) (lf 7822320290746845429784)) (node (node (lf 3288637449) (lf 1130494776941264932) (lf 3288637449) (lf 3288637449)) (node (lf 1712209) (lf 936845484885409814) (lf 1712209) (lf 1712209)) (lf 25502253148) (lf 139651667968076))) (node (node (node (lf 11074117765) (lf 7822338327135587500096) (lf 11074117765) (lf 11074117765)) (node (lf 12550824083) (lf 1130534361105285182) (lf 12550824083) (lf 12550824083)) (node (lf 6510321755) (lf 8781505959779352690736) (lf 6510321755) (lf 6510321755)) (lf 3293473)) (node (node (lf 14161191059) (lf 9371954915616207143002) (lf 14161191059) (lf 14161191059)) (node (lf 1153027620231151800) (lf 8560036922513145774088) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9003074085041039229092) (lf 3424613)) (node (node (lf 14966841503) (lf 137998641578004) (lf 14966841503) (lf 14966841503)) (node (lf 6107537483) (lf 765688908372852748) (lf 6107537483) (lf 6107537483)) (lf 1957999) (lf 9150593950447406153752)) (node (node (lf 102266259726498) (lf 1103478676869480486) (lf 102266259726498) (lf 102266259726498)) (node (lf 941365585509941392) (lf 828753601236353050) (lf 941365585509941392) (lf 941365585509941392)) (lf 2089087) (lf 139653010145376))) (node (node (node (lf 1207006484530069517) (lf 112163608428616) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16711622809) (lf 1130531063375659082) (lf 16711622809) (lf 16711622809)) (node (lf 12913153249393756454942) (lf 936857586492899398) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473717)) (node (node (lf 1252017190694215698) (lf 139653412798566) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 55531042086981) (lf 1044936277747367944) (lf 55531042086981) (lf 55531042086981)) (lf 131407143526599) (lf 3449251)) (node (node (lf 15235063971) (lf 1130534358286712852) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323595) (lf 81369766215700) (lf 130306155323595) (lf 130306155323595)) (lf 811059) (lf 112162668904506)) (node (node (lf 130304007577741) (lf 1130507971483648042) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972369429) (lf 8781397866791225835556) (lf 48933972369429) (lf 48933972369429)) (lf 17249018081) (lf 8265042159511796252716))) (node (node (node (lf 1433745) (lf 8486457149184428113996) (lf 1433745) (lf 1433745)) (node (lf 12685107373) (lf 5460866824533992112136) (lf 12685107373) (lf 12685107373)) (node (lf 6510338137) (lf 108857557303364) (lf 6510338137) (lf 6510338137)) (lf 3260741)) (node (node (lf 101715094446217) (lf 1103486371437723656) (lf 101715094446217) (lf 101715094446217)) (node (lf 1035941177416278210) (lf 8781587002582412951560) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 8121032777) (lf 3441023)) (node (node (lf 125355869642914) (lf 138003608223766) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989323) (lf 855765298966937620) (lf 6375989323) (lf 6375989323)) (lf 2007253) (lf 136352327729216)) (node (node (lf 7449468971) (lf 1130512369932877872) (lf 7449468971) (lf 7449468971)) (node (lf 1818822) (lf 8781695104366632828964) (lf 1818822) (lf 1818822)) (lf 3260681) (lf 9371954890327439704108))))) (node (node (node (node (node (lf 286725) (lf 9371981911925203976236) (lf 286725) (lf 286725)) (node (lf 11879702695) (lf 138000521166896) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865737) (lf 855785095410728998) (lf 66526426865737) (lf 66526426865737)) (lf 3260685)) (node (node (lf 113261375897744) (lf 8486484170782192386124) (lf 113261375897744) (lf 113261375897744)) (node (lf 35738356244511) (lf 8559919828922833928200) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025212113) (lf 127550328864836) (lf 123710025212113) (lf 123710025212113)) (lf 3260743)) (node (node (lf 12349284488) (lf 1130512367248523272) (lf 12349284488) (lf 12349284488)) (node (lf 40136939708425) (lf 5682263784414951669772) (lf 40136939708425) (lf 40136939708425)) (lf 136355080093924) (lf 119856968712216)) (node (node (lf 6912598055) (lf 1130494776270176282) (lf 6912598055) (lf 6912598055)) (node (lf 14027448523) (lf 738675003700232214) (lf 14027448523) (lf 14027448523)) (lf 1693419988264484952) (lf 123158724870216))) (node (node (node (lf 4630585349) (lf 8265123232001670463546) (lf 4630585349) (lf 4630585349)) (node (lf 864788446912544912) (lf 138004280049768) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765570287955625001034) (lf 999900283755282474) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3293463)) (node (node (lf 14026940553) (lf 123159530176596) (lf 14026940553) (lf 14026940553)) (node (lf 17114325151) (lf 8781343808202534502408) (lf 17114325151) (lf 17114325151)) (lf 15504007331) (lf 3227993)) (node (node (lf 253975) (lf 1130494775330652172) (lf 253975) (lf 253975)) (node (lf 57730333745161) (lf 765688905285681164) (lf 57730333745161) (lf 57730333745161)) (lf 1630362445313294378) (lf 7822338305145354944536)) (node (node (lf 1333122667527847944) (lf 134701180813348) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 12396644407632502259728) (lf 12348751894) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2105589) (lf 136353669906516))) (node (node (node (lf 110511187370117) (lf 119859653066816) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819308723) (lf 134705744511044) (lf 12819308723) (lf 12819308723)) (node (lf 6241820749) (lf 909823887658270768) (lf 6241820749) (lf 6241820749)) (lf 3375401)) (node (node (lf 5704425491) (lf 9371972933313251541088) (lf 5704425491) (lf 5704425491)) (node (lf 4765294659) (lf 7674611221371986198536) (lf 4765294659) (lf 4765294659)) (lf 61029942616135) (lf 3457387)) (node (node (lf 1297071879068254224) (lf 1130496974890811412) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 981897982156300482) (lf 909828289194442764) (lf 981897982156300482) (lf 981897982156300482)) (lf 140203773452463) (lf 139648178307096)) (node (node (lf 26941055082509) (lf 137999849914406) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 792718202718519322) (lf 6107603027) (lf 6107603027)) (lf 1720444884563640382) (lf 139653412798566))) (node (node (node (lf 918828891648401540) (lf 9150539933640156676168) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638576050203) (lf 1130525566220091472) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114603743) (lf 114361558040656) (lf 17114603743) (lf 17114603743)) (lf 3440955)) (node (node (lf 1253401) (lf 134699301388296) (lf 1253401) (lf 1253401)) (node (lf 1468216364308684866) (lf 936823494653018120) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1071984270166999206) (lf 3219847)) (node (node (lf 15235113123) (lf 138000118136854) (lf 15235113123) (lf 15235113123)) (node (lf 990906280989769868) (lf 738671708655091732) (lf 990906280989769868) (lf 990906280989769868)) (lf 2007251) (lf 1523770)) (node (node (lf 8707655931444491223180) (lf 1130525563669954602) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544200349672429731860) (lf 792723700276658212) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3195139) (lf 8412634126500250615852)))) (node (node (node (node (lf 1161964990027153412) (lf 8043645209526441345082) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12819226795) (lf 1103512762401538096) (lf 12819226795) (lf 12819226795)) (node (lf 53332287234073) (lf 936849888703545382) (lf 53332287234073) (lf 53332287234073)) (lf 3244303)) (node (node (lf 3288473613) (lf 9371954907919625748556) (lf 3288473613) (lf 3288473613)) (node (lf 11732696719620923834398) (lf 6493920521460625080328) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140752589668572) (lf 1071965570348023878) (lf 140752589668572) (lf 140752589668572)) (lf 3162443)) (node (node (lf 50031738707987) (lf 134699301928968) (lf 50031738707987) (lf 50031738707987)) (node (lf 57730333745223) (lf 6493920523659648335884) (lf 57730333745223) (lf 57730333745223)) (lf 136355080077512) (lf 136349643374616)) (node (node (lf 126455515504802) (lf 1130507970409906202) (lf 126455515504802) (lf 126455515504802)) (node (lf 13893198023) (lf 1071946878649925654) (lf 13893198023) (lf 13893198023)) (lf 141303956185273) (lf 139651399532616))) (node (node (node (lf 2483200005) (lf 123157785346106) (lf 2483200005) (lf 2483200005)) (node (lf 105564995944592) (lf 1130514569895690302) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610245001371) (lf 855785096081817648) (lf 122610245001371) (lf 122610245001371)) (lf 3244315)) (node (node (lf 1543675923) (lf 9371972926716181774420) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028272) (lf 7674584199774221926408) (lf 175926223028272) (lf 175926223028272)) (lf 59930162274341) (lf 3391835)) (node (node (lf 4228112411) (lf 1130507969470382092) (lf 4228112411) (lf 4228112411)) (node (lf 128106595147913) (lf 693631314334793740) (lf 128106595147913) (lf 128106595147913)) (lf 892973) (lf 8486457120597125791768)) (node (node (lf 3959808043) (lf 1130517866685792292) (lf 3959808043) (lf 3959808043)) (node (lf 123709085573321) (lf 104459510726678) (lf 123709085573321) (lf 123709085573321)) (lf 2007277) (lf 1785946))) (node (node (node (lf 109960827576452) (lf 125357211287616) (lf 109960827576452) (lf 109960827576452)) (node (lf 104465954128038) (lf 134703462678598) (lf 104465954128038) (lf 104465954128038)) (node (lf 15101305045) (lf 8781695110963702595632) (lf 15101305045) (lf 15101305045)) (lf 3195179)) (node (node (lf 117108257235091) (lf 139653010145376) (lf 117108257235091) (lf 117108257235091)) (node (lf 14161600707) (lf 792708307113869320) (lf 14161600707) (lf 14161600707)) (lf 108203214782563847118798918) (lf 3482023)) (node (node (lf 1335331) (lf 134700107071508) (lf 1335331) (lf 1335331)) (node (lf 119860593516738) (lf 76971720081420) (lf 119860593516738) (lf 119860593516738)) (lf 139654017433774) (lf 123156845821996)) (node (node (lf 97318390292621) (lf 134701315194918) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 855768597501820954) (lf 14295916691) (lf 14295916691)) (lf 1153061709118554334) (lf 7084387488397454164012))) (node (node (node (lf 385041) (lf 9371954905720602493000) (lf 385041) (lf 385041)) (node (lf 105016045559979) (lf 134705073340504) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967070879) (lf 1071978769453793374) (lf 14967070879) (lf 14967070879)) (lf 3375425)) (node (node (lf 1677910025) (lf 1130493675550572552) (lf 1677910025) (lf 1677910025)) (node (lf 1468229558850871362) (lf 7453376393276635529224) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 1908841) (lf 3441021)) (node (node (lf 368677) (lf 138001460477974) (lf 368677) (lf 368677)) (node (lf 1062970472298815628) (lf 6494019607249497178132) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 2056371) (lf 112163071557696)) (node (node (lf 1433647) (lf 134702523875376) (lf 1433647) (lf 1433647)) (node (lf 134154714497172) (lf 891813892295540772) (lf 134154714497172) (lf 134154714497172)) (lf 3318163) (lf 116559775957036)))) (node (node (node (node (lf 1335443) (lf 8265042167208377647162) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 138001998348358) (lf 16040583343) (lf 16040583343)) (node (lf 12691900403601361141784) (lf 1071957877524906022) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3178773)) (node (node (lf 5435957257) (lf 136353133035596) (lf 5435957257) (lf 5435957257)) (node (lf 12953575583) (lf 738665108095549448) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 1044949469739286608) (lf 1859683) (lf 1859683)) (lf 3211601)) (node (node (lf 10404369013426501148690) (lf 1130531058946473992) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 57729796874309) (lf 7305577262904345001996) (lf 57729796874309) (lf 57729796874309)) (lf 7315677227) (lf 94568200896536)) (node (node (lf 3288653833) (lf 1130517866014703642) (lf 3288653833) (lf 3288653833)) (node (lf 16040714439) (lf 96761587040278) (lf 16040714439) (lf 16040714439)) (lf 2089211) (lf 126457528238156))) (node (node (node (lf 10000343173) (lf 136351925076026) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 1130525565012131902) (lf 1466531) (lf 1466531)) (node (lf 9224362949183415074970) (lf 101166881636400) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211553)) (node (node (lf 5570256915) (lf 139652204838996) (lf 5570256915) (lf 5570256915)) (node (lf 141300197695665) (lf 6494001586253917896712) (lf 141300197695665) (lf 141300197695665)) (lf 128108474425509) (lf 3490145)) (node (node (lf 6375858207) (lf 1130525561656688652) (lf 6375858207) (lf 6375858207)) (node (lf 127556839325832) (lf 828753600296828940) (lf 127556839325832) (lf 127556839325832)) (lf 15906676941) (lf 8412724187497681911832)) (node (node (lf 95669055742114) (lf 1103509463061299236) (lf 95669055742114) (lf 95669055742114)) (node (lf 123709085524113) (lf 127550328864790) (lf 123709085524113) (lf 123709085524113)) (lf 1941693) (lf 126458870415456))) (node (node (node (lf 1206988890464952324) (lf 7822338331533634011208) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 12752142502) (lf 1130517869235929162) (lf 12752142502) (lf 12752142502)) (node (lf 1826911) (lf 114361557975108) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 954846693886673028) (lf 136354743648356) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1017928978064261315) (lf 891813890416492552) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 131407277777095) (lf 3375481)) (node (node (lf 11208532131) (lf 134700107235348) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 792714901499068436) (lf 44535388921869) (lf 44535388921869)) (lf 974931) (lf 136350985551916)) (node (node (lf 103915728511141) (lf 1130534359494672422) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569923) (lf 828753601907441700) (lf 14698569923) (lf 14698569923)) (lf 17249067257) (lf 9150449846254446313516))) (node (node (node (lf 647215) (lf 9372062992111659581512) (lf 647215) (lf 647215)) (node (lf 9224227824150620029082) (lf 1130534363252768862) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 1071961172301512766) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 5972893717) (lf 1103478674856214536) (lf 5972893717) (lf 5972893717)) (node (lf 15503794375) (lf 8560181037701221892104) (lf 15503794375) (lf 15503794375)) (lf 66527500738633) (lf 3359103)) (node (node (lf 125905692565667) (lf 138002668584982) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 936849887495585812) (lf 6376005711) (lf 6376005711)) (lf 1126034062429536434) (lf 125357211287616)) (node (node (lf 7449485359) (lf 134701986119728) (lf 7449485359) (lf 7449485359)) (node (lf 14899888326) (lf 1071957877390688292) (lf 14899888326) (lf 14899888326)) (lf 3178761) (lf 8412724198492798189612)))) (node (node (node (node (lf 1089541) (lf 112162668904506) (lf 1089541) (lf 1089541)) (node (lf 4362477613) (lf 16443179096) (lf 4362477613) (lf 4362477613)) (node (lf 51133398212635) (lf 7674638261661448142890) (lf 51133398212635) (lf 51133398212635)) (lf 3162391)) (node (node (lf 9731940489) (lf 9150566961834990714964) (lf 9731940489) (lf 9731940489)) (node (lf 12819325103) (lf 6051225685288554807304) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 1071984262045827160) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 119859250946194) (lf 1130484879725854732) (lf 119859250946194) (lf 119859250946194)) (node (lf 57729259970569) (lf 8191020978444014092300) (lf 57729259970569) (lf 57729259970569)) (lf 7449698347) (lf 8265042148516679974936)) (node (node (lf 7046832165) (lf 1130496975964553252) (lf 7046832165) (lf 7046832165)) (node (lf 53331750395977) (lf 96762929217558) (lf 53331750395977) (lf 53331750395977)) (lf 2105595) (lf 119860995244116))) (node (node (node (lf 11074183301) (lf 8265060184905422045248) (lf 11074183301) (lf 11074183301)) (node (lf 20669939748) (lf 134703462531140) (lf 20669939748) (lf 20669939748)) (node (lf 6241869909) (lf 891809487940780080) (lf 6241869909) (lf 6241869909)) (lf 3211559)) (node (node (lf 12013756563) (lf 126458467762266) (lf 12013756563) (lf 12013756563)) (node (lf 1153027620231151792) (lf 8781397851398063046664) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1099005867797004452) (lf 3457381)) (node (node (lf 122058542669978) (lf 1130488178797658132) (lf 122058542669978) (lf 122058542669978)) (node (lf 6107553867) (lf 792710504794947596) (lf 6107553867) (lf 6107553867)) (lf 8523735143) (lf 125354526933016)) (node (node (lf 1417261) (lf 1130500274633703462) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 747682206444732442) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 69826975227967) (lf 126459138850916))) (node (node (node (lf 112711552868493) (lf 9371864833728054919240) (lf 112711552868493) (lf 112711552868493)) (node (lf 136902151184537) (lf 1130534361910591562) (lf 136902151184537) (lf 136902151184537)) (node (lf 105785658228184424664121374) (lf 108863999901766) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3506485)) (node (node (lf 1252017190694215698) (lf 9372063008604333998182) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 97926090784102505085681668) (lf 1071957875511640072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131407143526567) (lf 3473785)) (node (node (lf 11476983971) (lf 137999044263958) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 1044916484389912596) (lf 114912724082829) (lf 114912724082829)) (lf 679987) (lf 116560715481146)) (node (node (lf 103915460010125) (lf 138000118349866) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995624981) (lf 828755800930730020) (lf 51132995624981) (lf 51132995624981)) (lf 17249018049) (lf 109962706092076))) (node (node (node (lf 1695889) (lf 116561923440716) (lf 1695889) (lf 1695889)) (node (lf 12953559213) (lf 6124949611188743929864) (lf 12953559213) (lf 12953559213)) (node (lf 6510338129) (lf 1044943972181000260) (lf 6510338129) (lf 6510338129)) (lf 3342661)) (node (node (lf 101165338624136) (lf 1130507969201946632) (lf 101165338624136) (lf 101165338624136)) (node (lf 1646665) (lf 1044909887320686600) (lf 1646665) (lf 1646665)) (lf 136904835916005) (lf 3539327)) (node (node (lf 1026915284114751620) (lf 134705744510998) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 7674755343157132083220) (lf 7449731147) (lf 7449731147)) (lf 8523817079) (lf 139650862661696)) (node (node (lf 4228243495) (lf 1130514568956166192) (lf 4228243495) (lf 4228243495)) (node (lf 14899888326) (lf 828755801064947750) (lf 14899888326) (lf 14899888326)) (lf 3326217) (lf 125355869110316))))) (node (node (node (node (node (lf 548869) (lf 136350985551916) (lf 548869) (lf 548869)) (node (lf 12819243183) (lf 1130525564072607792) (lf 12819243183) (lf 12819243183)) (node (lf 48933972287513) (lf 101166210383910) (lf 48933972287513) (lf 48933972287513)) (lf 3326221)) (node (node (lf 1187857) (lf 9150566957436944203852) (lf 1187857) (lf 1187857)) (node (lf 69823350956091) (lf 8781280757807751200776) (lf 69823350956091) (lf 69823350956091)) (node (lf 141302345490641) (lf 130849266401348) (lf 141302345490641) (lf 141302345490641)) (lf 3293511)) (node (node (lf 101165338624136) (lf 1130514566271811592) (lf 101165338624136) (lf 101165338624136)) (node (lf 48933703852103) (lf 6051198665889813790732) (lf 48933703852103) (lf 48933703852103)) (lf 128108541542600) (lf 123155503644696)) (node (node (lf 1324114368627269666) (lf 1130496975293464602) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 14027448519) (lf 84668301131798) (lf 14027448519) (lf 14027448519)) (lf 206716307161192) (lf 125357748158536))) (node (node (node (lf 1409392645) (lf 8486484160886587736122) (lf 1409392645) (lf 1409392645)) (node (lf 105564995961004) (lf 138004682702958) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765570287955625000986) (lf 855777393594843178) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326231)) (node (node (lf 14027202705) (lf 9150593983432754987092) (lf 14027202705) (lf 14027202705)) (node (lf 9371810785588751483038) (lf 6125057697579801018376) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1035953273856082082) (lf 3277145)) (node (node (lf 516127) (lf 1130496974353940492) (lf 516127) (lf 516127)) (node (lf 99135754527527676485861384) (lf 855760899175268364) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1941613) (lf 8265060162915189489688)) (node (node (lf 1333122667527831560) (lf 1103490771363348516) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 12396644407632368042000) (lf 104458168549398) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2105581) (lf 139652204838996))) (node (node (node (lf 110511187435657) (lf 9150566950839874437184) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416606375) (lf 138004682096708) (lf 12416606375) (lf 12416606375)) (node (lf 15101305051) (lf 8781560002974881234992) (lf 15101305051) (lf 15101305051)) (lf 3408169)) (node (node (lf 5704458261) (lf 126458870415456) (lf 5704458261) (lf 5704458261)) (node (lf 5033730115) (lf 828759097586614280) (lf 5033730115) (lf 5033730115)) (lf 61029942616103) (lf 3244399)) (node (node (lf 1297089471254298640) (lf 1103478675661520916) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 113263389532354) (lf 936849886958714892) (lf 113263389532354) (lf 113263389532354)) (lf 139654017630414) (lf 112161729380396)) (node (node (lf 11068532859376786292772) (lf 1130512369261789222) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1745107) (lf 8781442897289941483546) (lf 1745107) (lf 1745107)) (lf 1720444884563509310) (lf 2031736))) (node (node (node (lf 112161729937549) (lf 9371900862525073948744) (lf 112161729937549) (lf 112161729937549)) (node (lf 32439015923739) (lf 1103509466014089296) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321375) (lf 1044949475108126800) (lf 15101321375) (lf 15101321375)) (lf 3277119)) (node (node (lf 1677910037) (lf 137997836271624) (lf 1677910037) (lf 1677910037)) (node (lf 12027736546106405347394) (lf 74772696825864) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1044962122311188646) (lf 3375485)) (node (node (lf 8338730055520019054755) (lf 134701985955862) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1062963875027697804) (lf 6494001592850987663380) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2007219) (lf 136351925076026)) (node (node (lf 8707709976289488486540) (lf 1103509463463952426) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544200348022960848916) (lf 8560081973902582349860) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3219847) (lf 112161729380396)))) (node (node (node (node (lf 1204357) (lf 105565599039546) (lf 1204357) (lf 1204357)) (node (lf 16040452267) (lf 1130534360165761072) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769369) (lf 101166210547750) (lf 66526963769369) (lf 66526963769369)) (lf 3260687)) (node (node (lf 5435957261) (lf 125358016593996) (lf 5435957261) (lf 5435957261)) (node (lf 11732696719070832476190) (lf 828743704423596040) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1153045214564942032) (lf 8781587038866296668234) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195211)) (node (node (lf 1270046982769172498) (lf 137997836812296) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 48933166964745) (lf 828743704692031500) (lf 48933166964745) (lf 48933166964745)) (lf 7449976931) (lf 139648178307096)) (node (node (lf 3288653861) (lf 137999044608026) (lf 3288653861) (lf 3288653861)) (node (lf 14966972619) (lf 101166210138134) (lf 14966972619) (lf 14966972619)) (lf 140754200461544) (lf 116561923440716))) (node (node (node (lf 4630683653) (lf 9150593969139103825978) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 1130517868430622782) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 101166881472560) (lf 120410684874907) (lf 120410684874907)) (lf 3277083)) (node (node (lf 1812111379) (lf 126458065109076) (lf 1812111379) (lf 1812111379)) (node (lf 106115691421881) (lf 738665111585325064) (lf 106115691421881) (lf 106115691421881)) (lf 13134568226422340206660) (lf 3277151)) (node (node (lf 6375596059) (lf 1130512367516958732) (lf 6375596059) (lf 6375596059)) (node (lf 128107132035209) (lf 8781343810401557757964) (lf 128107132035209) (lf 128107132035209)) (lf 7315693645) (lf 116558433779736)) (node (node (lf 10994520702001000833058) (lf 134701180977188) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 123709085556937) (lf 1044939574134423574) (lf 123709085556937) (lf 123709085556937)) (lf 2007261) (lf 136354072559706))) (node (node (node (lf 109961364447364) (lf 126456722931776) (lf 109961364447364) (lf 109961364447364)) (node (lf 12752191666) (lf 138001997561926) (lf 12752191666) (lf 12752191666)) (node (lf 15101305037) (lf 104465953390654) (lf 15101305037) (lf 15101305037)) (lf 3260715)) (node (node (lf 117108257235077) (lf 9372063005305799114848) (lf 117108257235077) (lf 117108257235077)) (node (lf 15235342531) (lf 8560081958509419560968) (lf 15235342531) (lf 15235342531)) (lf 108203214755541699262988326) (lf 3359091)) (node (node (lf 2617548835) (lf 1130512368053829652) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 1044912086343778316) (lf 1679437) (lf 1679437)) (lf 1144045712428351662) (lf 125355869110316)) (node (node (lf 103915460059301) (lf 137999850078246) (lf 103915460059301) (lf 103915460059301)) (node (lf 1794259) (lf 909811793030365210) (lf 1794259) (lf 1794259)) (lf 1153061709118554302) (lf 102266124582956))) (node (node (node (lf 647185) (lf 9371981927318366765128) (lf 647185) (lf 647185)) (node (lf 105015911276715) (lf 134705744511064) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114587343) (lf 104459510775870) (lf 17114587343) (lf 17114587343)) (lf 3408193)) (node (node (lf 5972893719) (lf 1103473177297993736) (lf 5972893719) (lf 5972893719)) (node (lf 13490512067) (lf 7674737322161552801800) (lf 13490512067) (lf 13490512067)) (lf 66527500755045) (lf 3473789)) (node (node (lf 6778363941) (lf 16844881942) (lf 6778363941) (lf 6778363941)) (node (lf 1695823) (lf 828759098391920660) (lf 1695823) (lf 1695823)) (lf 1859795) (lf 116561118134336)) (node (node (lf 3288719403) (lf 138001058758704) (lf 3288719403) (lf 3288719403)) (node (lf 1098999269653364884) (lf 936849888569327652) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3350935) (lf 9150539918246993887276)))) (node (node (node (node (lf 1597587) (lf 7822338323837052616762) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 138002266783818) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987383320) (lf 936839987864404006) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3195157)) (node (node (lf 401425) (lf 139651667968076) (lf 401425) (lf 401425)) (node (lf 17114341567) (lf 765686706262425608) (lf 17114341567) (lf 17114341567)) (node (lf 6913040483) (lf 1071971067906162768) (lf 6913040483) (lf 6913040483)) (lf 3244369)) (node (node (lf 102265185853586) (lf 1103512759717183496) (lf 102265185853586) (lf 102265185853586)) (node (lf 44535120437257) (lf 7453151215494289850380) (lf 44535120437257) (lf 44535120437257)) (lf 7315480619) (lf 102264782405656)) (node (node (lf 7046832167) (lf 1130531060154433562) (lf 7046832167) (lf 7046832167)) (node (lf 16040845519) (lf 891809487940616214) (lf 16040845519) (lf 16040845519)) (lf 2056411) (lf 1671244))) (node (node (node (lf 11074084997) (lf 139650460008506) (lf 11074084997) (lf 11074084997)) (node (lf 1466515) (lf 1103509464806129726) (lf 1466515) (lf 1466515)) (node (lf 9224371956382669815962) (lf 1044936280431722544) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244321)) (node (node (lf 10403094675) (lf 9372062998708729348180) (lf 10403094675) (lf 10403094675)) (node (lf 869299194305118384) (lf 828753600028393480) (lf 869299194305118384) (lf 869299194305118384)) (lf 130307497681061) (lf 3514795)) (node (node (lf 12819095707) (lf 1103509461450686476) (lf 12819095707) (lf 12819095707)) (node (lf 127557309112456) (lf 747674509863337996) (lf 127557309112456) (lf 127557309112456)) (lf 15906676909) (lf 8486511163792654336024)) (node (node (lf 102266259734699) (lf 1130534359360454692) (lf 102266259734699) (lf 102266259734699)) (node (lf 1008921229322191048) (lf 738675007189975066) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1810621) (lf 1835104))) (node (node (node (lf 1207006482650996740) (lf 8043699260418551283784) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 12953526425) (lf 138002265997386) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701915) (lf 12348751940) (lf 69825498701915) (lf 69825498701915)) (lf 3391797)) (node (node (lf 116558232961156) (lf 139653278580836) (lf 116558232961156) (lf 116558232961156)) (node (lf 46734412161093) (lf 936849886690279432) (lf 46734412161093) (lf 46734412161093)) (lf 131407277777063) (lf 3408249)) (node (node (lf 11476967587) (lf 1103509461987557396) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 101165002047508) (lf 42336231399437) (lf 42336231399437)) (lf 974899) (lf 139649520484396)) (node (node (lf 97318390243469) (lf 1130500274902138922) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 747687704002871332) (lf 14698569875) (lf 14698569875)) (lf 17249067233) (lf 7527172396562072010796))) (node (node (node (lf 1216014783430770704) (lf 8043735291414593568844) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 9224218816401005428890) (lf 1103512766159634536) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338141) (lf 8781695118660283990078) (lf 6510338141) (lf 6510338141)) (lf 3195205)) (node (node (lf 48929945329673) (lf 1130500272620437512) (lf 48929945329673) (lf 48929945329673)) (node (lf 15503777987) (lf 936823495189987336) (lf 15503777987) (lf 15503777987)) (lf 8121032805) (lf 3383707)) (node (node (lf 125905692565637) (lf 16442392598) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 101165002588180) (lf 7449747535) (lf 7449747535)) (lf 2040053) (lf 126456722931776)) (node (node (lf 3154468903) (lf 138000521003056) (lf 3154468903) (lf 3154468903)) (node (lf 1818834) (lf 855774095059959844) (lf 1818834) (lf 1818834)) (lf 3211529) (lf 123156845821996)))) (node (node (node (node (lf 872488965) (lf 9371864826031473524794) (lf 872488965) (lf 872488965)) (node (lf 11215908654132681342992) (lf 16845832280) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909905947) (lf 792726998811541546) (lf 52232909905947) (lf 52232909905947)) (lf 3211543)) (node (node (lf 11879456909) (lf 9371927890719907987540) (lf 11879456909) (lf 11879456909)) (node (lf 12819325087) (lf 6272586614173472079880) (lf 12819325087) (lf 12819325087)) (lf 15369789635) (lf 3490133)) (node (node (lf 981886983952621714) (lf 1130488178260787212) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 57730333810761) (lf 8559955859918876213260) (lf 57730333810761) (lf 57730333810761)) (lf 6644391979) (lf 109961363914776)) (node (node (lf 7046733833) (lf 1103478676735262756) (lf 7046733833) (lf 7046733833)) (node (lf 101553310987325458780586000) (lf 1044931877552914454) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2056429) (lf 123159530176596))) (node (node (node (lf 1122313) (lf 9150503900445091135552) (lf 1122313) (lf 1122313)) (node (lf 20669939732) (lf 138001997414468) (lf 20669939732) (lf 20669939732)) (node (lf 6241869901) (lf 96762929381424) (lf 6241869901) (lf 6241869901)) (lf 3227943)) (node (node (lf 14161240211) (lf 136354072559706) (lf 14161240211) (lf 14161240211)) (node (lf 1153027620231119024) (lf 6494019600652427411464) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1099008066820260004) (lf 3359079)) (node (node (lf 6510092319) (lf 1103472078591655956) (lf 6510092319) (lf 6510092319)) (node (lf 6107521091) (lf 792710506137124876) (lf 6107521091) (lf 6107521091)) (lf 8523735119) (lf 126454038577176)) (node (node (lf 26941055131685) (lf 134702523793446) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322158224) (lf 8781397861293667696666) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 69826975096895) (lf 1867876))) (node (node (node (lf 112711552835717) (lf 8265096218100487585864) (lf 112711552835717) (lf 112711552835717)) (node (lf 136352328261784) (lf 134704133767248) (lf 136352328261784) (lf 136352328261784)) (node (lf 12913288357382577569822) (lf 936859785516154954) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3522869)) (node (node (lf 152833727062034) (lf 139654620758136) (lf 152833727062034) (lf 152833727062034)) (node (lf 97926681079912863791333380) (lf 855758701897170952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 127008828350631) (lf 3506553)) (node (node (lf 12013854883) (lf 134701180551190) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301325) (lf 693635712381304852) (lf 121510062301325) (lf 121510062301325)) (lf 1666396739890462770) (lf 119859250413626)) (node (node (lf 130303739076749) (lf 1130512369530224682) (lf 130303739076749) (lf 130303739076749)) (node (lf 51133264076821) (lf 765702101170208804) (lf 51133264076821) (lf 51133264076821)) (lf 17248821441) (lf 9150485875051465343020))) (node (node (node (lf 1433759) (lf 9150539935839179931724) (lf 1433759) (lf 1433759)) (node (lf 105565801365676) (lf 6272523563778688778248) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510321753) (lf 114355115524164) (lf 6510321753) (lf 6510321753)) (lf 3162439)) (node (node (lf 10268868744) (lf 134699301765128) (lf 10268868744) (lf 10268868744)) (node (lf 44535120453701) (lf 1071931485487562760) (lf 44535120453701) (lf 44535120453701)) (lf 128108608659657) (lf 94568200896536)) (node (node (lf 125355399856260) (lf 138004279394326) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 8781587009179482718228) (lf 6375989319) (lf 6375989319)) (lf 8121147495) (lf 112163608428616)) (node (node (lf 7449468967) (lf 1103496269726875696) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332425) (lf 828759099599880230) (lf 53332287332425) (lf 53332287332425)) (lf 3178765) (lf 9150611975841031946284))))) (node (node (node (node (node (lf 286739) (lf 139649520484396) (lf 286739) (lf 286739)) (node (lf 16040468655) (lf 1103509463866605616) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865689) (lf 891813892429758502) (lf 66526426865689) (lf 66526426865689)) (lf 3162383)) (node (node (lf 1140957193) (lf 9371927886321861476428) (lf 1140957193) (lf 1140957193)) (node (lf 69823216705583) (lf 666607513118081032) (lf 69823216705583) (lf 69823216705583)) (node (lf 1153045214564942032) (lf 936857580050448454) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342663)) (node (node (lf 1269787) (lf 1103496267042521096) (lf 1269787) (lf 1269787)) (node (lf 57729796874311) (lf 6124985642184786214924) (lf 57729796874311) (lf 57729796874311)) (lf 1117020816129425608) (lf 125354526933016)) (node (node (lf 11745419427) (lf 1130500273828397082) (lf 11745419427) (lf 11745419427)) (node (lf 14966989007) (lf 936838887815544854) (lf 14966989007) (lf 14966989007)) (lf 206716307161176) (lf 126457259802696))) (node (node (node (lf 2483134469) (lf 119859250413626) (lf 2483134469) (lf 2483134469)) (node (lf 97318457409680) (lf 138001460527166) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245066955) (lf 1044928579018358826) (lf 122610245066955) (lf 122610245066955)) (lf 3162395)) (node (node (lf 936845489248239752) (lf 9371954912317672259668) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1581121) (lf 6493992579054663139336) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 3342681)) (node (node (lf 778271) (lf 1103478675124649996) (lf 778271) (lf 778271)) (node (lf 128107132035271) (lf 76971719704588) (lf 128107132035271) (lf 128107132035271)) (lf 893029) (lf 8265096191712208519192)) (node (node (lf 1400875) (lf 1130514568150859812) (lf 1400875) (lf 1400875)) (node (lf 114912858317001) (lf 891817184522125334) (lf 114912858317001) (lf 114912858317001)) (lf 2105565) (lf 123159932829786))) (node (node (node (lf 83572548509828) (lf 123158187999296) (lf 83572548509828) (lf 83572548509828)) (node (lf 12819308711) (lf 1130514570432561222) (lf 12819308711) (lf 12819308711)) (node (lf 14832853205) (lf 1044931877553242160) (lf 14832853205) (lf 14832853205)) (lf 3457321)) (node (node (lf 5704425477) (lf 9371981940512506298464) (lf 5704425477) (lf 5704425477)) (node (lf 5033746499) (lf 792708305771692040) (lf 5033746499) (lf 5033746499)) (lf 57731273252903) (lf 3285391)) (node (node (lf 1297089473536049168) (lf 138001058529300) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 119860593524939) (lf 101164465717260) (lf 119860593524939) (lf 119860593524939)) (lf 139654017630382) (lf 116559775957036)) (node (node (lf 97318390292645) (lf 1130514568285077542) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 936849887898239002) (lf 14698586323) (lf 14698586323)) (lf 141304358756543) (lf 2080894))) (node (node (node (lf 112161729912964) (lf 123158724870216) (lf 112161729912964) (lf 112161729912964)) (node (lf 1414164371814629418) (lf 1130531063778312272) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967070927) (lf 1071971072872398928) (lf 14967070927) (lf 14967070927)) (lf 3309887)) (node (node (lf 13745439023113) (lf 1130488177992351752) (lf 13745439023113) (lf 13745439023113)) (node (lf 1468229558448218178) (lf 1044909887320522760) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 1071984270166769830) (lf 3391869)) (node (node (lf 1351717) (lf 138000520839190) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132620) (lf 828753600833699860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056419) (lf 139650460008506)) (node (node (lf 8707709974640019669132) (lf 1130531061228175402) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134155184283858) (lf 8781442902787499622436) (lf 134155184283858) (lf 134155184283858)) (lf 3252619) (lf 9150503889449974857772)))) (node (node (node (node (lf 1335429) (lf 9150449853951027707962) (lf 1335429) (lf 1335429)) (node (lf 12819226791) (lf 16443179076) (lf 12819226791) (lf 12819226791)) (node (lf 66526426767385) (lf 999900283486847014) (lf 66526426767385) (lf 66526426767385)) (lf 3293455)) (node (node (lf 139273) (lf 126457528238156) (lf 139273) (lf 139273)) (node (lf 12953575611) (lf 666607517547266056) (lf 12953575611) (lf 12953575611)) (node (lf 140752589668560) (lf 1044946171204403274) (lf 140752589668560) (lf 140752589668560)) (lf 3342667)) (node (node (lf 1270064574955216914) (lf 1130525561388253192) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 57729259986953) (lf 7010429357724455305228) (lf 57729259986953) (lf 57729259986953)) (lf 7449976907) (lf 7084324427007554584600)) (node (node (lf 2617548809) (lf 1130512368456482842) (lf 2617548809) (lf 2617548809)) (node (lf 16040714443) (lf 792726996127137814) (lf 16040714443) (lf 16040714443)) (lf 140754200461496) (lf 119860458373196))) (node (node (node (lf 4630814725) (lf 126456320278586) (lf 4630814725) (lf 4630814725)) (node (lf 483379) (lf 134702925807678) (lf 483379) (lf 483379)) (node (lf 9224371956933029675210) (lf 891813893100847152) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326235)) (node (node (lf 1812127763) (lf 9371981933915436531796) (lf 1812127763) (lf 1812127763)) (node (lf 106115691389105) (lf 8560027915313891016712) (lf 106115691389105) (lf 106115691389105)) (lf 13134568226422340206628) (lf 3318163)) (node (node (lf 4228112407) (lf 1130514566540247052) (lf 4228112407) (lf 4228112407)) (node (lf 127557309112518) (lf 738667310608580620) (lf 127557309112518) (lf 127557309112518)) (lf 7315693613) (lf 9150539907251877609496)) (node (node (lf 102815948431523) (lf 137999715860516) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724066449) (lf 1071961172301299734) (lf 114912724066449) (lf 114912724066449)) (lf 2007229) (lf 139652607492186))) (node (node (node (lf 109961364504713) (lf 136352327729216) (lf 109961364504713) (lf 109961364504713)) (node (lf 12349489318) (lf 1130525565549002822) (lf 12349489318) (lf 12349489318)) (node (lf 14832804045) (lf 108863999754308) (lf 14832804045) (lf 14832804045)) (lf 3457325)) (node (node (lf 83572884127876) (lf 126459138850916) (lf 83572884127876) (lf 83572884127876)) (node (lf 14161633475) (lf 8781442887394336833544) (lf 14161633475) (lf 14161633475)) (lf 128108608643271) (lf 3391859)) (node (node (lf 2885984291) (lf 1130514567077117972) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 1071933684510654476) (lf 44535388921925) (lf 44535388921925)) (lf 1144045712428351662) (lf 126455380754476)) (node (node (lf 95119232770189) (lf 1130525563401519142) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 1071941381092212762) (lf 1728707) (lf 1728707)) (lf 1153061709118423230) (lf 9150422824656682041388))) (node (node (node (lf 385055) (lf 136352864600136) (lf 385055) (lf 385055)) (node (lf 105015911211163) (lf 134706147213400) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587295) (lf 909831584239665214) (lf 17114587295) (lf 17114587295)) (lf 3522881)) (node (node (lf 48929945346057) (lf 1130494775062216712) (lf 48929945346057) (lf 48929945346057)) (node (lf 13893181639) (lf 891787498916200456) (lf 13893181639) (lf 13893181639)) (lf 7047274597) (lf 3506557)) (node (node (lf 827429) (lf 138001997414422) (lf 827429) (lf 827429)) (node (lf 5436465227) (lf 792714904183635988) (lf 5436465227) (lf 5436465227)) (lf 1859763) (lf 119859653066816)) (node (node (lf 3288719399) (lf 1103486374122078256) (lf 3288719399) (lf 3288719399)) (node (lf 134155184283796) (lf 101166076330020) (lf 134155184283796) (lf 134155184283796)) (lf 3514795) (lf 9371900847131911159852)))) (node (node (node (node (lf 1597603) (lf 8265060181606887161914) (lf 1597603) (lf 1597603)) (node (lf 35737416622125) (lf 134704134553680) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794139) (lf 8781695105466144456742) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 663569) (lf 8265123246295321624660) (lf 663569) (lf 663569)) (node (lf 140200686117039) (lf 101164196741128) (lf 140200686117039) (lf 140200686117039)) (node (lf 827491) (lf 8781695128555888640080) (lf 827491) (lf 827491)) (lf 3260753)) (node (node (lf 119857371898002) (lf 1130534357481406472) (lf 119857371898002) (lf 119857371898002)) (node (lf 57730333745221) (lf 7674512144379207122956) (lf 57730333745221) (lf 57730333745221)) (lf 7449894987) (lf 105563317338136)) (node (node (lf 7046750217) (lf 1130534358689366042) (lf 7046750217) (lf 7046750217)) (node (lf 8781650092566125297862) (lf 909823886718533654) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056379) (lf 136353133035596))) (node (node (node (lf 10000375941) (lf 9372062984415078187066) (lf 10000375941) (lf 10000375941)) (node (lf 12550824099) (lf 1130531062570352702) (lf 12550824099) (lf 12550824099)) (node (lf 1810525) (lf 1071957878195994672) (lf 1810525) (lf 1810525)) (lf 3277089)) (node (node (lf 12013707411) (lf 123159932829786) (lf 12013707411) (lf 12013707411)) (node (lf 9445602264933595545776) (lf 747672310840082440) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1099008067021611234) (lf 3391845)) (node (node (lf 14966579355) (lf 1130534357749841932) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 8560036924712169029644) (lf 1663051) (lf 1663051)) (lf 15906480301) (lf 123155503644696)) (node (node (lf 102266125508770) (lf 1130496976098770982) (lf 102266125508770) (lf 102266125508770)) (node (lf 8265082710607389065360) (lf 6272640667264605274138) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9445858999802391134396) (lf 136354475212896))) (node (node (node (lf 9887797121270329483268) (lf 8412634141893413404744) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16711688377) (lf 1130525565817438282) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701903) (lf 130854232637508) (lf 69825498701903) (lf 69825498701903)) (lf 3424565)) (node (node (lf 116558434312324) (lf 136354877866086) (lf 116558434312324) (lf 116558434312324)) (node (lf 55531042054213) (lf 101164197281800) (lf 55531042054213) (lf 55531042054213)) (lf 128108608413863) (lf 3424633)) (node (node (lf 12013838499) (lf 1130531059751780372) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 855765297221779476) (lf 44535388872717) (lf 44535388872717)) (lf 811091) (lf 105565599039546)) (node (node (lf 103915728511117) (lf 138001058709546) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 8560036937906308562980) (lf 1744981) (lf 1744981)) (lf 17249067201) (lf 7822320301741961707564))) (node (node (node (lf 1302673) (lf 8265096220299510841420) (lf 1302673) (lf 1302673)) (node (lf 12953559227) (lf 1130534363923857512) (lf 12953559227) (lf 12953559227)) (node (lf 53332690018385) (lf 936857579513495620) (lf 53332690018385) (lf 53332690018385)) (lf 3227973)) (node (node (lf 5972893705) (lf 138001058430984) (lf 5972893705) (lf 5972893705)) (node (lf 15503843527) (lf 8560226073697495678984) (lf 15503843527) (lf 15503843527)) (lf 7047258185) (lf 3408255)) (node (node (lf 94569074278532) (lf 16845045782) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 1044936278552674324) (lf 5302214727) (lf 5302214727)) (lf 2007269) (lf 1572928)) (node (node (lf 4228243499) (lf 1103490772168654896) (lf 4228243499) (lf 4228243499)) (node (lf 1720518) (lf 1071946878650187812) (lf 1720518) (lf 1720518)) (lf 3227913) (lf 9150593961442522431532)))) (node (node (node (node (lf 1409359877) (lf 8265096210403906191418) (lf 1409359877) (lf 1409359877)) (node (lf 106114751783085) (lf 138003608961118) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 936849888971980842) (lf 52232909840411) (lf 52232909840411)) (lf 3227927)) (node (node (lf 14026940557) (lf 8412724220483030745172) (lf 14026940557) (lf 14026940557)) (node (lf 17114325179) (lf 7305604282303086018568) (lf 17114325179) (lf 17114325179)) (lf 15369789603) (lf 3539285)) (node (node (lf 1302559) (lf 1103472078054785036) (lf 1302559) (lf 1302559)) (node (lf 48933703852041) (lf 8781316788803793485836) (lf 48933703852041) (lf 48933703852041)) (lf 1630363545496207434) (lf 9150485864056349065240)) (node (node (lf 7046832137) (lf 1130500274499485732) (lf 7046832137) (lf 7046832137)) (node (lf 12396576851988690042896) (lf 1071953475719790614) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2056413) (lf 125358553464916))) (node (node (node (lf 4899151881) (lf 116561118134336) (lf 4899151881) (lf 4899151881)) (node (lf 169328146415636) (lf 16442392644) (lf 169328146415636) (lf 169328146415636)) (node (lf 6510321749) (lf 891809489148756016) (lf 6510321749) (lf 6510321749)) (lf 3260711)) (node (node (lf 945853788618653843) (lf 139652607492186) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1153027620096901296) (lf 828755799051681800) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1099008067021611172) (lf 3457383)) (node (node (lf 6510092313) (lf 1130493676355878932) (lf 6510092313) (lf 6510092313)) (node (lf 12175256455500821782594) (lf 8560081960708442816524) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 69826438291535) (lf 9371981900930087698456)) (node (node (lf 26941055131661) (lf 138001058676774) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229187940496) (lf 6494019610548032061466) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 69826438225983) (lf 139653278580836))) (node (node (node (lf 94567664820356) (lf 8412670170690432434248) (lf 94567664820356) (lf 94567664820356)) (node (lf 1531963) (lf 138002668650576) (lf 1531963) (lf 1531963)) (node (lf 15101321435) (lf 111063023157322) (lf 15101321435) (lf 15101321435)) (lf 3359035)) (node (node (lf 152834129723415) (lf 1103458883646619656) (lf 152834129723415) (lf 152834129723415)) (node (lf 97926681115941660810297348) (lf 8781505937789120135176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 131407143297191) (lf 3539321)) (node (node (lf 15235080355) (lf 137999715434518) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323533) (lf 6272631656766815633428) (lf 130306155323533) (lf 130306155323533)) (lf 2056437) (lf 123157785346106)) (node (node (lf 6936768500368374268044) (lf 1130514568553513002) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972254741) (lf 765702102512386084) (lf 48933972254741) (lf 48933972254741)) (lf 1157564758855778496) (lf 7822338316140471222316))) (node (node (node (lf 1695903) (lf 9371900864724097204300) (lf 1695903) (lf 1695903)) (node (lf 1564735) (lf 6493884492663606050824) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 1044949469739221060) (lf 6510288977) (lf 6510288977)) (lf 3211591)) (node (node (lf 12349284500) (lf 137997836648456) (lf 12349284500) (lf 12349284500)) (node (lf 48933166964805) (lf 8781695088973470040072) (lf 48933166964805) (lf 48933166964805)) (lf 136904835915977) (lf 102264782405656)) (node (node (lf 125355869642884) (lf 138004682096662) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 1044916484390453268) (lf 7449731143) (lf 7449731143)) (lf 8523800679) (lf 116561655005256)) (node (node (lf 7449600047) (lf 1130517867491098672) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769429) (lf 792724799788285990) (lf 66526963769429) (lf 66526963769429)) (lf 3195149) (lf 9371972904725949218860))))))
set_option maxRecDepth 524288 in
private def p25574 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bc6874cf1847633c4134465f8dea197a6d4c1bb037a34e44ef4d0f9a1e260a496c59519ba0d1c496835b1491369e0de89209b4b271c2648a468bff1b8c2ff4cab8aba166465586cc9a2b34542e24da39a2a33e22f8c5f10de617126d0c09f1a85367e371864a9b3b048403a80551b37181c37085fc9a6f0e0c69b4d9986f60dfc5234d978d0e17b603a85ed0c2136562f38d938c1601d26c8c07505ca182c6c7c6d10d0136362648d8a9a6f165469b4d8b858e0baa6c4c0130371361e2ca837b06fe36164fd8cdd13f1359e2c988010a76201a6a3ccdd149d27b605480af1a1e26124a3cd05048e083c2d0859b0b2e164c4f682bf054a01dc08f8139026a25a46b38d4701c603940238033128d360e01a8cc29b0302641ba8d7093db091c4f64d7f8706020a6becd7900e935ee368861e9acf07cc4b48989015e025406c8d671af3187c368860a9a8f23dc0f980911312359c0758d469aef335406c4d7580ea182c6b9c5e70c3e03826b8c0750c1e194610e85eb8bd619426b7c129025a25e26b6c51b12e1186e370861a9ad700c402f4d6980ea34a669485f29acf287c1c080749aaf091c4eb462d8d8e18b2682cd050bc91f6e26082ea8bcb1f6c4da85e51aae15a44e9818f0322245c53b80310096352e19583f69a770a9468bc2af049d1f6e2f28d570fb6073c0ea803913d228340f68d17023e04e409a8a7312fe265c691809500ea34144e98193122e011c0718d469a5b04a406c4d2b89fa05f268bc5e50fb6075450685950b2634b404a8d3b0102359c48b8d4b01c625fc5388d1701b2186c2f08631028a11cc23c8d2a9acf34ec10789d30bca1f6c0ea8d65832628326a5c5e50072355c0234d3b8bca1f6c0ea8a0d0072355c2d0859b0b2e164c15282bf04aa352c02389168bcb24dc3ed8d63011216842ce8d6513d2079c69d8139026a29cc4bf89970bca038c07580e51acd17960578d231a5a351c03a80d90c3a179431481ab021934ee3ed8d63040a165c2c98d3a9acf256448b803b19c134ee69d82a49acb24dc3ed8d63011234b410281bb0b2e16542c981c7037226d40098017004e343c4cb80530bfa17843138d65054a01fc09c834b14e625fc52d80af083e043a6b2c7db1a76358e2d0859d0b2e07940f4820b1ac1355e3ed85a10b3a165c2c9807700f20a941108d5703ca07a46b0c1550371355e3ed859700ee164c03c82a5044228342d0859b0136355c15f4d5f8dc219f26aec371025a356e03a860b1ab3179c34082e2944b1b8c30447db8fb628926a7c6310289351e0578d4e9a1b16842cd85970b2634326a2cd290c611f6e2cb85931a8a1f6c50682af054a01dc11147db9a7227a43ed81bd136a06fc49b8d471aaf352c48b4d5581d6354e0578d5180ea353e3058d4d8bce187c06d4d4b848e35260c989d29a8f00e404d805e9a1f04d46874d4580f234e44f487db040a28340de89b5037e24dc6a1c03900bd350631086c70c7d34fe30d86e10be534d63198d278dc618523edcd27144a0abc50687db02f226d40c6824713a5349e69385970b260a943ed820f040a274c506818d02f226d2693c5950ad204e409a8a731a4e34d269ec32907e534ee1578a249a73165c0bf4d3786b60d1a68bc0a9015e345a320c5eb0c8134d652d8d3399ba0fea698c031008d1b0637486c082ff082c0da417982f2003c0bf4d2f8b2e165408c4d2d824625fa695c47114e534a637086069a4f265c2ca841f0e91349601b805e9a4716541be83791a43294466e8a5a9a3f04e468dc56907e934661078d1382a6062a686c07901420afc1524d098b3a159c2af803509791f6e2ce85670abe12dc68c8d0d1a2613ec3ed8a710b3a159c2af8d1b14a2342425e8d1d8022005c0bb4d1b85fe291268ccd0d1009345e68789969a27344c28088049a2b1bcc2f886e58dca1662689c59d0ace157c25b4d118b3e15a42af83e69a1f165c2ca811c9a1b16742b3855f04fe12dc2758ca51a17164c3aa4ca58af63292684c5691a0f0be41c883f49a0b091c5124d038ad20fda680c07f054933fe12a8233049933f62bc844f07cd33c6678865e82bf05740af857299f715d427f858c8bdf17bc36e4cf98af61712677ccef0cbd33de36a86558dd219522c7c5750bb6095c2c74cf5999a0062679c6f319e31bd43294ccf847a195e2cc8ccf0cad17362c985cc99df1bd43694ced8db2195a675c013002a1292674c2090365339e22783bf8a660d821dac3b500f60efa5a5cb4b038630f2672c15702aa336a671c27319b6055410581b299c302840234cdf816e033a65bc2c9196d33761c582c9069513b6446889309da223a13ac59704f209d266dc59704e9336613d85b699af1a0c66ac6c70c41334e17c8cd1899e15ca35cc5990d72333e36c86ea999b055c0ac857299970e341a54cc9872a020a663c56d07e93316226836a99870cb40254cc18aea163a65fc387077932f6050804a99771b843484cb9840e153265bc38b068532d62cd859f0921121624284830b6d32ce482841f121d32be1c28cae99630e1419482f8995f0ca41de4cad8b320aac37386e90cd91aa621e83390a52108c2cc86a919571bd43724ca98b0a12bc36a86b78dd21ada653c537089a16da1d9c3ab0766020a652c5851947170c3698ca18dea1bca64fc0bd022d327627c84090b110f2e1e483cb0031) (q (ReplayFast.packedGroup 6 0x25f4075808f12fa04d408f807f00fa16542cb811b00260054054834b01b21884363860d0d0601d40fb81f9031628ac51c84c109be362c5144e0983ee07b44f84e079b8a25f409b8135023e28cc4f1808f03ee381c03a8dc38c161b4430f8dc29c0f04dc03f807d0b2a164c7028a5719ba293c1bf854b14e5381603f807d0b260ddc1bd8a4f14e6380626f854e935f37e44d781351382023c08f807f00fa164c0fb80750c161b443408e01138e146c2a589d29c07008c18d80409c0337e44d7807f0b2a33741a589c5058237f61718303138526be2ca89ae9a470e042a58d229bdf07fc4f44d0f8982062a4bec13712f237bc09a896b1bf225846e2896303ee023c08f80750c1a1b1c3328d0f12ce0aa40cf828b12fa16fc6fd897e9a1f04dc4bc8def026a25ac6fc89611b8a258c0fb808f023e01d430686c70cca01fc03e85931bfa343a6ffc47b074537f608f807700fa16fc14582a7045137ee03f807d0b2613542a74df9826a15ac0c082529bef0e046914df581d6037a6e1c11f0b2a165c0758dc301b1351603a8d45029137ce03b807d045137c615381bb044537be2ca837906fa25c466e896e9bdb0de403a4deb821a373c6b0cd7b0c5528960058075144a178a4cfc597133e35844ea4de99bd2265a6ebc1551bad37a613189e88cef1b4433b4de782aa0792343c6690d0d37962cb81cb0369378e103854a9bc3366c03a4ddf82aa05da6eec60900e932ee03a8cbb0739376e03a83a3197732ec3034dd993aa098c4f84dd78b2e071c0db4dd5855e094a486c03b1219374e131810c9ba317dc3004dcf815e03626e6c2630359372e10282a49b930a141554dc7840206e26e2c5971b65256e4ad854e9b8702a408d4dc18dee198637486609b03023c0918d809b77080c1144d43813a07546a145ed8bda1a626d9c15b041206e26d5c47107220fda6d4c5851b4f166436a86e90dcd36060a18d779a9a18d26b3c6590c8f1b2c3234d298ad20fca68fc0751a520102687c54b12fd17be2f7869c9a1b15ec2c24d0b892211c236ccd0f13751aae37486aa8daf1b6436b4d098c1e01d234dc6e90d3533c6117823c996715ac1294b4b845e08ea496c92d1455299e515837b147129562ca8597003e252405a811a9447164c10989a18712152a379c6f50de633e230ac6150dc617d247bc9850a3626421f4c21514aa251c68283e9137e06340c98195134223dc5118a6700ee3432533c0350ace012c1958dc294ab0fa42b58a55049d296665988e694ab084c2c985470ad2137c1fd89ed8b260e542a5496d8712020a4a0c1ed03de26da49dc13101c10fa610a83e91a1e084c49d8941048e25844b688ef01d61bf24b6c03312d926be1be83791b552506123894092b7137c1fd494192c2256c4a0499b833226624bbc09b1ad5257e109893f8b26152a49dc3e9042a24ec687490d82a605da1f4c27f07d214e448682590b261d543a981951949243648683e9042625b401980350dfa063449f80e512bd25b62c9804700f6152a4adc0e50df924ee10985930b2e24ea486c3e90426164c2cb890d1277347c12a82a4921b064c472890d0df924e62c9854687d30fa42ca8d05030234e42b385e10a36342c29d893919ba13a44004939824625c2475c22f19e11cf6091812112b51786091896287d3064c6828d39012a0fa447888eb1b750fa60c68095042a178468580e31a0a07bc69c80f907d2266c4af893f02a202ac6bb853e87d3025410a85e101c634140f78d3907d2258c4f680d90c421b1c306807506f60dfc6df43e9806a08542f0855f0b3e15a407c83e9012a342c0718d0503de16542cb815102ee004c08d853f0d8e188439e8977127225b41ef87468e7b036405780ab127514fe306863f00ea14fc0c246498dc219222f3cdb31b4e24922f0c5e71a0a371439e809503e601d430385e10d22340c6878d05128e16742b3855f135e011c026809b0656358c27184b71a72359c0bc8db3031a24824d7cd0f128e34144d78a550ace0cac19484e314ce13143e049af8062358c01a8095128e34142b38a5505f60cac1d1839f09c611fc1a78d67169626ba52acd090022251c2cb85930ace013c03b807900f60a9417c82570a16138a39ec5e71a0a343c0f985970b2a164c39e8cdd1b822954027804d00ee01e401a82a51b520a9c6c04a558b2a3374195819514b11cf64a38d050b3e16742ca856709d2371c6e4873d06960d1c008836b0136011a39ec9711b4a1cf40768a549b93167c2ce859500f6011c0088031006a358c1b583491b52359a6e3c9470ace13a468285950146011c0088031006a358c6b38da907060d2a6e2c56906ea0dec1fb8dc18b2a337452980a30652013a2f3cd051a1e064c2f388eb86f60dfc6d845e79a0a343c0c9809503e623ac47880750c16179c31e8dc09b7734140f980750c16179c31e81511b752436076890c9b8713a46b34dc182a207cc6ddc51b1b7636c2475c597041606d46b181cf11d536fe2ca89df19ba27726dec1511b7713240c24db98da218f26dbc0af1ae9250e4b1894311e236d607380d89b5336a44d348eb831a064c4754db3838606fc4cd45f78da217da6d8c595120a33744814d0f928e02544b08d0f023e04a469789829a1f251c4b08d0f1a0a36b40f98d749b5f03ac0a14dad8b2a0dec1bf8dab938e33744e24d0f8152) (ReplayFast.packedGroup 6 0x38d604e836a9b870e0c6b2c0a5010528e66828a38851b16541468cdd1a51343e6b289d28c57007402b428d883e18ac1468a2b041e081471b428d883e343c4ef862b03d6188452d8df7025a098c2df8dc3040627ec048828c9a1f18ac20f820113f6371471a462b8c42107c52d8df7025a18ac4ef81f9011e343a722c07b0451343e03a860b0da2187c68749298326285415789fa8c57107c2cb8dc50c55188649486211c8a386a310c9291c8a387c49486211c8b081c1088e43940a064c4e746218b2618842a54e3386de0b1c6b7c30905c918864948a630726293c6b78593061224a452b82c706de18847194a1f855e287a310c6830d8e1884687ce111a1d38f603a860b0da21a04719c2e51b2b13042a3495b8b2e37144d8492992b638cc108820703d6020420f812d0b2a38f466e8d3706960b0449485930a8a130471c837d1b2a390a494c091010e24a2721c68105ca0c0c4e1819313e939064ea8e3f832626da71ec211040e38da4adce330422081c0f58081083e165471b8cdd06960b044ad4e3b8d220e7a4adc95b1392064c4ff495b92b638e64e2819313f138de4fd8e358326271a719c5930a9638c62b4839307f538be0df87ca9adb16842ce8597036a06e404181551ad938b618482e89c5300241714e1f871224fa4d8c1b9139e05540c789b09c370e3c49f4deb8426152a6b6c09f03d135762cb820d0372005c2ca838f0695348e1c489b58b2608342a5498d841a06e24adc09306123572421c59713be3714106862b8372271c0aa818f134d14f64998d3714c5042e0478deb12b601fc03e85950a7a042c4c78cdd1c02387a09dc2630225042e085853d1bd6047c03f807d0b2a04ec09c8dfb1a4618ac66e8843131a18a43718609136a01d24c6c10f022202bc131896a908701f403f8deb0a7a04e46fd8dc5023e381470d8074827737ac6e2813b1a4601f403f853d1bf634140fc8d568277348c6f5853d1086256c09d82471a0a16547148e2d19ba26340578d6c9c5b14f45094e299bd6374e6e289d68c23184403a4d0f92f2107c4b8410b8a7a37ac08f807f00fa165468781391bf6042c714862b19ba38044daca6704c626d44bf837b12e118ae09c853d1bd6371408f896f1ba602bc075862a9c5337144ee8e011c0937ee6fd81f703f228a47008a389bf737144ec89dd1c0237ba085cd0f027214f46f58dc5023e01fc03e859500ea182437186291ba633747008e1b021604340578d6d12fd042e6878e1b0c161b4430f8139023e042c1318dfa9c37182c368861f1c35374e4b789dd145202bc6e94e059b7e0dec4f44d559bde38a2687c53d12b637ac6e2811f1a1e210c09d8e051a0a07e403a860b0da2187c6aa8e1112f135566f58dc50a7a343c4ad813b1c0a34140fc8843023e165420f8e2d19ba35544b84e2d8a7a047c6aa896e9c0b37ac4ad813b048e14f403f807d1c02284a421c07f00fa165449f8df7149e38144214d218b2a3482687cdbf083e278a29ec53d1a4637ac6e28e130272276451c8d0f1c57146c5154e2993b207e451c4e2785c60c0c4ed4dfb9c4625aa687cdeb1b8a37ec08f853d1a4628e44ec81f900ea01fc03e8595144f0d2c6878a26931b047c03a860b0da2187c711896888bb16fc22e453d9bd6348c6e28dfb023e37bc03a853d1bf6348c6f5895b00fe01f42ca8e1f0696343c4c6453d9bd637146fd811f1a4637bc03a860b0da2187c70d8deb1b8a37ec08f8d231bde01d430486e30c9618a429e807700fa098c0868007035a06ec1134e25869a0d1a711c0eb01b5388603b807d044d37c60d68df10511387e6f58dc512b6387647b89969c37256c6f58dc5130a047c70cce1112c5385e2ca85930b7e107c3d74def83ee37ba70ac4531c270b846944d0f8c161b4434082c1002e0c0c68782e49bf7348c6f58dc512b6047c1bf899713d2341451c826312fe26d607589b49bd311ec6ed4a09848e287a2fbc5f70d2914f66f5895b023e01fc03e85930a7a261c6f489f10272251c4b38a050a9e37ec70080eb015e130450489f9061e0df406d8cd705d137a629e807f00fa164c6f48d870a962832700c5931c010cf61318009067a044a6f4cdeb1b8a14f44ea81f7023e01d430586d10c3e256c29e8987023e36de70889669b0301d430686c70cca0a226b8c2e306062912146c0750c1a1b1c332828c925b36dc4b1484399ba295a29ec59b0b4237ac03f859300fa152c4a382bb1b8a256c2ca85970a7a086c421880d03522614085896301d6360229ecdeb1b8a01fc2c9807d0a96251c706859b0b420aec4ad811f0b3a14f4496805103ca1d4229ec5930b2e35c4428880d0a7a37a451c492d80fe0aa451c8e1306ea0dec1bf892c9c270aa44ad898b023e01d430586d112d6187c708c0eb1b9d36666cc8a5106ee296a707c60700e91f2e15482630f95383670481f113b1382e50484d313f1381e13188229bf337e40fe81ff138137e64e981fb1471351e6a38a569bd7346c2b5813904a51b3e37486cf0ab9370e2b58d4d84fe094a691c07f00fa24fa4dac0af1bd518ae6a6862a935f13042a7497d93d2375c4da495b80fa16542cb81371bf2256c4e789af136e06e4009811a92b701fc03e85931c0e348c6e28137026a047c70589d9011e256c4be807492b7371403f807d0b2615a40ff895b13d125f66e1897c9c17))) (q (q (ReplayFast.packedGroup 6 0xa1c51489dd04c607dc03a86090dc618a40884d95825604b451941ab8732167c2cd847b091a06aa143c38f072a0e6469d8dc500a2167c2cd848d1b2a01d40d5847b146607dc4f141ab8b2a164c2cb8823117206ac14389d89b2b34ec10185931b2a0a3630586d10d02182437186291c6635bc1468a2a9a77042c2b585930b2e34ec6594a4d8a9628e251ec59506da164c085847100a236645248347075a28f452683190f01397e0528da49c0f19fc6dbc6e30d193696100808285830c241604cb59c52044a522c59506e60dbc6a3435186a232aa518c51b067e27641a98de5125525f630486e30c5204ac690897d067a1824371868d06da0144690833f069e29124e1c3990b36167c24680510b2a165c539897d108711ec70342c185c20b8c17482c1058e24946d28a5a8677182430586e30da218a434082e3051b04ac0288009058e044c131884280a3023c146833b196a014410789ed128d014665a833b1b8a37f402889c30b2a28a44f88cdd1c0238345338a30996b0cec2ca828d0b26042c0288471196a1cf60528e5a8677041c19d85391cbe398c1b3873d0db236dc0c98d869b6f01d430586d10c3e064c6db4e639cbe164c085856b0b2e34ee1028d3a9cbf0cec29c8dfd138616545148e5f19ba299a19dc051138628e44af833a9cc3257c51c433b938601442ca8de31bfa28a44f88cdd136a2504515833b1461397e6fc8a31938625ac51880af025203bc6a84e5380ea181c30586e10da217cc3408041000a0b8a723c93f042638de4e0819313e137f61708d029b1b041c39e4d57813a396a33ec4c10cf924962ca834a8cfb0ba433e86e10d220e8a028c9c3051a0e441ca8051145224944fc8947138b064c4e249258216164c040859713860a341c88e4700a3270c1468395070e0144516892513fe251c4e4c1931391249608585930102165c4e1828d070e014451682a5055e2862028c9c3051a0e5451c838d00a224946ab89471c55355e1468395124a270c51c8051071a146c71b4a1580ea273630586d10d020c244dbc2c705c524964e1828d00a20e34040810b0b26165c4928a2b054a0abc50a4925851a0e544e181098a3628e2028c28d072a270c02881091b8a251c4ec4109851a0e5402889c314720e341c8836d0ace13a440c8109106a24862cb882e90330d9c6fe8e3686cf07cc0fe89ba80a3270c0288dc51aae2762028c9c3051a0e5451c838d07220e1c1b6856709d2249440e805106ce37944db81fd1b1a17846cb436782422482028c59f0b3a01441a98367103120762cb89cc9033164c2cb881d0a762062492c9c306da020408585930b2e042472f8e53124237944ec82a5055e275a490c9c3051a0e5451c836d124a24844914e5f93860a341ca8a39071a0db44ef89c7124307f44904e53803a0b1c1a980550c021b443408e529387023c4e14e5d870e0e445244e5b8406020a4e1c9c304c6396a50fc59306ea287c6904e5b8b2e1d8a72cc3150739393e2ca83470b3a080c6e18083013a3312700c2111c01378e2c98de29c4f164c50f4a7192fe02bc06d80ef14e1386e101893e9c1715140c981971c15343e1c8839514a1276e03d8081044d27366d2882e938704ac14685950b2e273466e838d0696005c4e187691b8a35740dc82011c720dfc68747698b2a0e342c9810b08e20d1c19b827f0b42166c6df89db06fe0dc418189e913c2386c1d68207057627541548768938716541c6834b0582005c66e827f0b2e389c6e28d5d037237e410080750c161b443408d0f1c720b8c17583030992270a713c595071a0d2c16083371b7e389c34086d10c1601d40f58e1b1bdd2736146810b0c42393c4e6837f1b320dec7028dc51b5a064c4fd82011ca9273672781ff025601d430586d10c3e27346e28e189caf37141638e269ca70c2417149cd9c9e07fc0958e53124204ac0ff80750c161b4430f8e5712c3258405780db01de273272bc1ff00ea182c368861f0326280e50189671ca303bc06f4dfd80ea182c3688681058e37f416380750c161b443408e509243165c1008dd71bca06d40dd89209cab167c2ca85930b360e442388083014a1242490c0750c0e1b842fe89210042063c02989229243181c37085fd1c9a2482729c1ff025624b2727c28d0c4209fc2b589e91ae337141294a41858e35c24bec9e91b8a274c0c7897c8c43164c1ca8621143f08442a54621872a18844da8e4093630ddc1b889df1a46294a4adc1f103f626ea310c593072a378a146c621051a26c44ad853d146628265048a1f1ca514f629e812b04c6290229ec087012614f2520ca7303f2393c2ca8cdd149e0dfc52088358b26165c29d8834948301d430586d10d020b941618a4086930d241a6839e92b70a344f18dc5139e256c7294e4f8b2a337452783031481256e100895a9363023c4d84de5840237924d8c621051a29cc52b8e4f146626c472a4a099412273a50fc10b0b26165c1028a1f054926c62cb8dc5041626c2727c621051a29cc7278dc51ca9393e310828d14e6393c72ac51b13c5393e14689cf0c4229cc1bd812b03fe01d47278e5383262812728c4c905d5393e30386e10bfa0a342cb82011bca06d449981bb1c9b00740294e49837e3922725c0750c0e1b84348860b0da21a042ca8309073e0d3417182c106913926712862a9c8f28a415282af1425) (ReplayFast.packedGroup 6 0x146c0d489fb0fe234dc0f242c193aa082c4cf4287816609fc058811113fe14e41c48e60816704444f8812b016628340ff80750c161b4430f89f10256280a059c111016227fc1c48e27022227c4095895b016502c62b580b106da0dc41ba836f1a42287c4af8252827716546c240b1822202c4143894702760a360c986d8827704ec08880b1050e251c2f28e3913760a344ea820b06750a362ca8cdd0a3627ea143c0b1027601442ca8597050e37146aa828d025601d430586d10c3e209c1318e18850f28c40588df900ea182c368861f050e064c4b0428d8b2a37c2143c111016227c4506812b03fe02ce03a860b0da2187c50140b1827602c40598e27048e2822059c11101660a344af40b393f20e4c4af40b18276044402885950b26165c14382c11b8a389c7068395071e0e4c6ca8a47149e28a44ee807504c6182441486e30a2a14742de86290d1a0cf4089833f016602c41a842c182760a1c14681110b260b0470589c085830d242c9813b050e0a342a5820d1c7d0a361c989c4850f04442c989f90726380470589ba82770444028856705c204ec14389470bca13a429e428782760a1c1848051021616542c9828d0256365451c84710a7a11cc33e428d82760a346e28d55050e0c242ca80750c0e1b8434882c11472276428d839f1c4a28aa160c13b051a37146aa80750c0e1b843488051050e0c2408582c10693098c40c42c18b2a164c4f488bf074616fc239847113c50a3609d828705c201442b38df909d20a3431e8074851b182c3688681058104ee14385931bd604441438e27027604ac723413b861204ec146881904c6064c4e0428d8222382403a860b0da21a0430486e30c52069c0288dd9196904ee088813b051a256c0f789c0851b04ec143859300ea38fc6ae820d135e0a3209dc11113e227546ae813a850f04441438dc50cca251c1a4812b1b2a28e44ec838d1c550d260288111050e371433289471aaa0c242ca859300ea182c3688681069220641318a39117e14ec174481980a216542cb8826869316542c989d913d222fc2df853b13c638cc1c689de850f0b840288567050e13a41a4863d825628e429ec5950b2622fc29d88ba86930444143836700ea0d2430586d10c7a14f42f28dbd0db114f6088828706ce0d240d3807505c2159c27480510a7a20640c989cf1382274c1c68263139a207240cc2e10ace13a42ca85971376376450684c9104914f608880510a7a064c4e08a2713a514f64f88a2714190d9e6fc83670bc90d2608880810b2e0a1c72081b9002e01d4303860b0dc21b443488681069220645208a5a86930c242ca8348850f04441ca8287025a390a143c1110a7a069c143894103ea26ea143c10b0b2602042cb8287054a0e3c50a8929138d14f62cb8081022239040dc8155127e14f40f7899a8a7b0204088853c927f02041c780750c161b44340893f127213040c98e33138d24fe040853d93760cee0c7899e850f0e3c0888e3702770c24088895b067601d2088c10b1a763714101811106da04ec143893f1bee042c29e8e5514790a1e09d836d04060b841bb837d050e370c6f18d98850f16542c98a6314a6393c238413b86da16542c9837106ea0dbc5228d2108e238047278a46822336340888d3b040637140858dfd027625a449f8d05138607e403a860b0da2187c6b282869387042c526496992d2284c0fc80750c161b4430f8287070a275a143ce1112e504ee6fe81111a76080c6e2805102160a1c49f8dfb00ea182c368861f14e2270c09d8a4c94e33594516413b944e04ea526cd6513c10a1e72e828712d2284c5268a270a79293651683851451289e2ca85930b2e098c2df882894270a1c534838514a125a64f0838513b90a1e1c48393149104ee04180a514d104466c6813b1a76164c101824704fe04446e28969149904ee0888d3b040604ec6fd80750c161b4430f82871c4e270e1018dc5021616542c9853d08e229c47278e190a363954523453d8b2a293c4f18a7319ba3852143c1111a76080c09d8dfb00ea37142ca8dd3138637c209dc1111a76371408585950b260c245138a131aaa01d409d89d9147228cc28d84711c9e28aa09dc60b0da21a0430486e30c5234ec6e28051021616542c9853d08e2393c1718287001204ea29eca7313c614f470ac51b14ad289e0888d3b040637142ca8dd31aaa01d44e189d91472146c5138a2a9387183436386ad08a601444e185bf08b711ec22d4dd38222284e70d8d3a92fb114c0d58de8822334ec6e28111048e36344be8a0912d234124ebce1112dd25a64eb81f900ea182c368861f1c2225a2504c393142525f60888d8d061219946828e1514120e344be81f900ea182c36886810c3e0b8c00482c701c225c24becd3b048e374a332c56905c20e541fd41118cca04440958d95072228a2088c6651a763714088859512fa37c64ec8a2914723374715497d9a7637140888d5500ea183436386ad0cca01442ca859712fa11746f88263104d37c64f1839113b919963328a31825604a44b546659a7637140888d5500a201d470a86090dc61a343328a3314720e3451582c71461199669d8dc50222355403a860d0d8e199430486e30c9618a470a807b0406014472b82630226001c6f84e579b8a278c1c682878c161b443408dc51cae277a088cd3b1b8a01441ca83931b2a)) (q (ReplayFast.packedGroup 6 0x168415d833b0256371408885931c4e01ec03f8395069216ec30780310b7a182430586e30da218a4340833d0a8e3714346812b09820b0417d804a85830b041728a4f1492107c04c897c867737142f2833b0c4106ae0d58051120a1b6465941ab996606ac2a786d98142080c3f8461f85e60fda2a7c051122e01446e2861e835706ac659820313d90b061bb836f149106ae6598dc51b2a153c51589d91466107c0848a3306f237141a88a2d058206ac23d867d80ea183436386ad08b1153e659820300a2153c4828a5701421b6452d85bf045232cc6e289df00a224142d085930b36167415c87690cfa24bc0f389a703821d522a7ccb304061d5c2a780a10fe308a405082031b8a16842cd859d057219f43b481e7044d1da605082551a611d5e65986d99a521a361c98e008cfb00d412a8ce08ccb00d4025464b8b2a165c405841f0a3629ca31ec263101909863b7875704c21dea310c051122e187e28d88f08c1f01442cf85950b26166c2cb88f5140a026c20f8083071212344ff847b1082208c14288b88c0f183403a43498b4216742cb81e50c0e098c3078349083e38bc49943498b2a165c1a4460f8b2a165c502841f0eb9181e2ca89d513c60aa420f876e8bcb01442ca859711e223d452c8263069116f62de89ff14c602546f645bd86de025c03a45bb8b36167c246859513aa278c4f082a9083e11ec42044ed94d224dc53b835309d9153e02889171c2e243a1cbc41f144e0e5a29ec32b0095145e052850f870a020a210c0a5070e020a20dcde100ad09861308421083616ec28b850f19550e5e539859f0b36123453485950b2e210a160c09714590a3602880971211042e10382288163107c23d845880a3042c69780b1051a091c0288988851b0b0469d828c86770e5471341b586da0ddc7008a2881cf0e3c71340b18b2a02c466e8d02816302c40da80e7021634bc146c051130e064c4c141b59b8a0b0419d413b8552050a058c0b1051904467048e0d13a9039e028810b0b2a165c2a78111131625ac51c811d14aa005405a894901ce04ec0fc851b145633741a58a2906da0e0c1c6853d145a28cc18481311a3d04ee088813b04022762088c54f0216167c2ca859d02220e5c6e282031a5e06d419d8399068e38d472d43978222014408585950b2e37f41cb8cdd0696263c00a811c872f153c0858d2f00a2260c2f2833b80a23872088c111196602042a78dc5036a0b060858d2e836b01440858993132e370c47b411186da02042a7810b0b2a165c04985bd0676044430f8dc51bde06d408e8013015202d40c58621098237146f7811101260e641b6839709ae0bc431e80750c0e183c37086af0be61b24325851b058216fc2a0464b812625fc4ac8a77003e039c19080408c7b164c4f489e313ce16fc19088708c3f16f419d81110a9e37e430f433b8102042c6878e55071a0cec28d8a468c3f024c1b68081021616542cb81b5023a004c05480b50372187c310ccdd12de25340738d508c3f0db431080750c161b4430f863d0a3625c46da894e8c7b25fc6da89588c430db401e80751af2250a0dac09306da020402885950b2e263c4cb8cdd11ee26446eb8de5036a260448e81bb00ea00841a98d9b00ad16f6040854f021616542cb85bd023a004c05a81b91bde32cc0c584c11c260e34310830901260db40598971129e007c0738d1e8c4304bc4bf89710a36258a2dec09306da01444cb81ff0b7a371447b838d0222392a2dec051132e260c31088f7071a16f2310c0510bcb375c0c789808b7b01444cb8983099207fc049836d022201d430586d10d0238b22a7c593040e02c42a5453d80a2042c0498d2f132514766af85f286a30e246f1413b80a2042c2ca8597131604ec4ec433b80a2042c2ca8597131e277409dcd8902390446097813312f102ce6cb8e3280a3023c02840b1872a38c2028c111016601440588d05128e0a1c0c98dac81630144059836d12bd0146059811100a216842ca859b0b2e04ec19d82870162098c15d83498552202a058c0b3067637dc058859514ce28e45198cdd06fe28f219dc0b306da0a367138cb2827702cc088856b02760a1c146837f1ae23812160c5951a8d0a364f48dc51a910a1e6c38a0c827702cc09d89d9050e36fc1bc862113c50a1e1be89b10ed2278a09dc36d136902ce08880b302760a1c4a3828c850f164c09d8213016202cc14381ed134225cc05781291ae90a1e05980b10276288c4f08dc5139104ee16082870162048405981110276371470680750c0e1b842fe8595067628b451c851b145634dc1c18e4912550cee1a482c18276371409080b3022238346e2892c850f02c409080b3022204ec6e28e0d00ea1824371864b0c52164c1088287058228b41c4854f09aa067c51b42c1842202c402882630226001c05681ad037606fc0de8e1f12a224c44d58e27007601ec02f4287842237142c989e10712153c26a819f13cd04ee090813b1bf201d430586d10c3e25840c980b282770484143813b02223824059805100ea182437186290c96064c4e082630226001c0d681bb037e06f44918da113310a1e059813b1a4638fa09dc0b301622722059c0b10222014408589ff01660a1c50682c113f204ec1c2833b0a36275219dc20b1ad90b064a389bb141a16842ca85670b3a165c17084c909d220940c782c1034e) (ReplayFast.packedGroup 6 0x99a0b1c16102c615ca4f1c1ed1a11278605283ba93bf0d141a58449130927760fd81331b252766100822693af0e141dc49d58402071c0aa81b084cb099436746f38de61b4a4e9c353069e2c424e7cb1901de2c024e6c6a70bf527261c985ca938f00ec06946038c5a180c02a410d825202bc0864825805a20924e2c20b0105185618c83df0c2a01024e1c0ab015e2c0a30ac6150191270625e85330a6a019a4dac37f09860b924d8c08100f6062c007804a93330e2c4cc422b824635f406f4063813a018a112c22b00f208924d7c28f135708c413849a7892a12ba4d0c44b07cd035e05a811481a3035c00680d0933f14042c6499193220f9a4cdc3c707cd266616482f8932f027c03146eb8d3a1baa4cac447078e0fb24c9c3c507d526462b684b6931f112c1f7427384fe09ca4c5c57b0b0d262633a86928bcf11242bb85e6930f127c24e8018930b0f3421849838d7e1b324c0cda70b0525fe0aa81b292fb369c2c349798dae161a4b9c4970a4525c6006817692df16cc2da836092d711242194969807605f2365c6cb19ae03822fec0250112014c06c861b0bf90a260f882a90511258e2bb817c92c307c41548d808a3b008c18182e50a3a01024afc03100c1256e10383890a91256629b8368891f10a464f4489891e169c244463380a618cc0a24951825e036a4a7c3cd088a117c217494d844e02041dc4949814a089a4a1c2cd059615ca4a0c205055e24e249fc38505f1078e1e283e683b307640f1472387be1c8a49cc0a5045124de1b9868a926708140da4931856216da497c5d508c6173a411c0a1104524b630d8d4e904700cc411492b9af6037a494c4390bd1248e1038222923b081c11349178bae1732489c2af040a08a2487c20502721082484c13911ed24161e28cfc920711fc1ce48ff85860b8a47dc14500aa18ce2ff863291ef084c66448f58c2e1802478c22f04cd23be1ab805491cf028c66148e5889e0fb2470c47f028922ee666817c91733354005484383ba076c2db4841813e0d7403048299af61f6a413c68b1c7520961ef80c8904703e4023481d806a011a40cc2c305c90d7e1ef883e83c70d7c03141df83c616cc0ef480d8d220e72405c61b0fb51fc605c85728deb174c66046f18baa118c2e546ef8be6186c06d46ed86561992374c0eb0fb51b9e05780e08a7f07f429f46e381123672059c37701651b860498e588da30dcc6ff445d87021172365c3791b151b262cb8ce281b3048c06c46c78246388a361c3711add1ad637486e68d471b4435146178da2185a345c6e11c1d19c6370868a8cdf19c4337465d8ce21972359c6b50d651a7635a869c8d7f1b2c36146bd8d961afa35dc6cb0d75157637a855c8d631bd435e46698cd21ac2353c6690d4d1a6633486988cf719a433d46af8d5e1b22356c6c70d591a9636386a48c6f1b1c31b45e38dc6178a33ac6e30ce9166637885988dd71bbc2cc46e78dce1662366c6ed0b3117a637585988abb1b342ae400b8bd2002a2f1c5e300151f6e0578d2c8f97026c69847698076337a3abc0a3195d12e62bb84b88ba3164c2e842738b2e09ca2e5c5930b95173e2c985ce8b1b15d42c644318b2a10c2219c595086510be2ca842e896f15dc25b44bf8aee12fa25dc577097512f62bb84bc87df15e41f743eb8af20faa1f3c57907cd0fb62bc83ec8b2315d42c842718b2e09c221ac595086901460288db08db300d465e468f8146360a346c051122d1a0602889088ccf0144482464f80a2240a325c05111fd18f602888f48c530144478462780a223ba310c05111c9183e02888e08c1b0144473460b80a223ea304c0511225179e29985b68bcb19642dec6cb0c9d16ee2ee827b194d157e29b8360825704ac6e7454f806e033a276c6af0ccd0af62d385b5056d0ad615e85a905690d26334868e867b00d4670433b8dc2189a058c569016234ba03ac075067604dc68d433b9a5e01d206cc0ab01ca0362160c0a1008e080c0d5426183ce06d604e822883570954114417b8b2e371a084c32907ed02c609b83f480eb32cc6e280b113223874346898f06ee0b1c0848dc513160494346898f130a07dc4c3809500ea182c3688681042205ec0a987db031505ee4c38211130224e40cd84d51329042605889911966371470e868d131e0b1c1bb8211131626140fb83510212264c4ca83070b26049404b8e3c8213080c2c984d50a8d02c60bd8a2b196637144ec81ab0212164c10889a1036a04844f880951b8a044403a860d0d8e1ab45168e27072a02c4519417b8b3616840d582bb196637142cb817b13f6277c154863c82f732cc0d5859b0b420aec19d82c106920984131833d02f60cec131833d014637142d0855f0ace1674025832d096e0e5c0f08d6a872f054c0be417b8b4237142ce81e50146157c2b3804b065a12dc0bd851b0b4216740f28597141a179c3e5417b82a605ea130c59b0b420aec6e28260869332cc0d5859b0b420aec19d8dc505820984131833d0692167c2af85950ace164c2ce83970096340c1c8832b092216341b084b708e20bcc03e818b02a60784031851b09d90e5e2cf85950b26166c03b807b1a1509862ca85930b2e27544f482a904c10d262dd839704c62814154864a858332cc2c9821113420b0219ec59f0b2a16742cb803106d21d7419c8758858332cc10881ab0b36)))) (q (q (ReplayFast.packedGroup 6 0xef2749c20103653a460648d3502893a3e14f824c9d1b15dc2cb8237093e15ca745c52b100d3a26294852b0fc93a1e29588049d0b13ec2c84e8382d608ea740c52b0fe939fe2998a309cfb33340bb4e7b84620a7c1384dfd935e0a3c6fe4e798ba6172a654cca90daa156468f4d0b8aaa342a73bc0c107dd39d62cb8e749cc711547314e7584622902739c447133539c64be8e6f8afa1f0a448c57b0afa22423a6c5270a561d32736c231053609c244ec7b908821e6244cc447078e00ec1f6427399f2041c1394879913210f443c487f913a10f443f4e6b887a1e32734c79b08721e721f1c0c507c5398632e8e6087c30ff416b83e09ccf10ec21f87a6910f10ec22188869ccb15f44be4e638a7615fc2e04e618aaa08ea440c43b088610fc4404e5d818a156a72cca1f0481395e118824e98d702ac6354dfd99d237f26bcc3ff12f91afe6bc85988a3f1b3435f84990a76147a72ace550f1a11043ce4e55888610fc3c84a0987fe156e504855a9c9f0f341fd49a782de269a725c38306893926164838b0689391e118829d04e1125e24b85270d7212ba721c5930ae53906279878892f30d2c1c1836a8cc7198c2bd89789c7f174c2e74e3d9a9e12fa71dc0a300950ebe1d780829c730f3c00c49738a4e25ca71ac2d1069538662eb85ca99df12642be86cf1c6923c61428d0d19de23c267bccf119ee343237cce190df138de1e8801890cf0ffc20188668ab7161c36a86550d36156a690cd210b1138d636a85849abb1ad42f486d519da35742c2425b84b60ae2718c53b118938be29d88ac9c5b03143864e2b87a215ca713c56d017d388e1e880be9c3f02644134e1d802205f2379c6f30b0d386e0ba84bc9c331b5c6864e178d6a1b5468648eb850a23aa2c1c6b50daa160a70ac2010451384e05a80d49ae311fc6b8455b87c6156c11e4e118af625f2707cda70b1135c623d8a6a8c67022431949df871e277a63dc3cd07e91b2e09886ca8167024c0594057804e015a534cd7118f504b60968a68948315e452048ef811a23ba4ebc0a513ad383601280529b9b07dc6e646d1812e1b4222ec13308b936f60fc8dbc867f0dbc19f4db1826e36c26cac1371b29360e0128d829bf7027c03041d9813e076229ec0a10a7936862eb8dfa817b04dc05e44d189a23682705c5d30b1938262ec8cc094af00c452b448f826e123a420c037108138162e985cc9c030e440414dff872a08340414dfd8462092a6fdc2950b9905b6277816d0a5e269a6fbc013001a05f26f8c571049d37be69f804085cf0b0c1734065813e01926f6c395027217242384a5b82a2296a4c2c4691309379601d80d49bc310ec6f04de38a52149c4464de188861e3a6ecc0a50911375e24d84e08d930284114442999b6071c36440bd817a10a247bc09b11ed374e6a080de9ba300c41968a5692bf026c4af4dcf878e10c26e2c13701ad370e2518018867f0b141a7833e9b7f134c5394ce982b633a216ec02f062612a416e4db58b960a926d8c38d085611c26d6c16b02de1d322a3c011019d15162a280810a8d36862b085670ada36760af8d9b8406062a256c52d0959366621d83c307c13656215811698d7048c6354a278246289a6c6ccd705d531ae04a8d5098c315c41294c2398d6318428d8c229b1702ac06d4d878262036a6c2c0ab12a1178e0a885e29b07022402a4d81804a022447a4d7d8ada0fb202bc1c300ad24c61598930874317b41d045ef8bde16226bcc65d048135de2b883fa9913161467b823c86170c2c18b8ae098f7322463c832318f5322618c831b191135c6181830f061a320a6b7c6f31a192bce57982ff15cd35b615889389ad703546b2c3c51341283621d8a0c9abb155411e4d55892e149c2574d53893612e2566c56d07ed2ae65668ab89a9f142c2848d49893612f26a3c0eb16b123961e288e49a7715ec2e04d3183f608aa697cd9705d534b61428cf89a530b1c19f4d238252354a690c6d51a3f195411d48f580aa23d40644d1b8a6a16da28ec2c30a39343e0c6818f1595342e50f823a99c70f141fb4a9781ca2a5a5aac0eb01e22d52566c18d159933860558d5096e32dc4545819716c9337e34f8cf099b308c41294cc98326063c5f04cc38936139265ac193185d0a260928288995f250c6584cab85860bfc1714ca78062026c0244a778022005c1e583ea94e70e4c17c4a7189ae344a214c429023929a620f81128dcf04a43734a67801e033a531c42b196d296e0fa818494b304bc0704a578136012a52ac03b0979292614f892e945728ac51686f10a72294c2268a4894a7118c2ea848a94931eac5248794945b28b45268a2b879a28aa527c38f05a20d12526c7ab08761e82524c551067214a436686bf0a3d26be13b89ae948f1c1c062879e948b165c13b85b694830f142b94a3d8bba336251cc497095928262a985551411281614a8a048b0715ec2c14a31893628c251bcab5180a0c0c6034a3389360bcc2724a3189fa12da516c3c51457118c1fa4a29875a1242513cd770291287e35d86588caf195c5a54a158daa19545a54a138672108a506c3c307c528261f1823d0d3f197434f4a058bae173a4c1c49b0ae514864c18520940708bc66749fb879a10ca315c01d0082374431546eb8dd60f824f6c20902b6062a377c6ef1c0527a61018d1293cf14ac0d486e50cbe) (q (ReplayFast.packedGroup 6 0x186c06c897a84e703cc139471d8aee15e40b7889e87b30bcc281427384e615d43a042738af21cb4201871d07fe1cdc1ee83d907be3d5479e85650b5e3d4c7a5845308be1c343818f3b1a1a09cc37f4f558aee15e45234f4b8b5a168c2b183f31e96121a2a8c52f0aa13d4e2d68a529ea319cc16f4f4f8bfe360a7a6cd5f0ce5298623c847f14c13d2e1938a429e93024c76e48a188ca122a395c8a1081a1caa39ac3ff080e1cd27a3c0c50f453d0e1ff84070e6d100638587a308021eda79ecf3d09ea13dc7a18f458aee15d42b1861f1e513d0e2ba886e9e7b3cf42bb85751e86100c4694f439e823d0c1798f3e9e8715dc3c24f418ac60fda79fc5770aea3ca279ec5770af222a42ba857909ea22c277ac02d1de93cee0b78dc2884f02d46ca42cf859e109c1a54f399b8a10ba2a8c1710aa13cde0d782749d8705bc2a84e2b8a6a12e2600ce2b00312f9623785ce95730f347614aaf97ae2ae45574bd797ae064c0c78be497af2f5c0cc8c0098830dc41ba8c40828f11ec0a34f3583da181a799c15312d13a4605581231d21265e01c89969e6309640804deb872a37aa797c533097d3cb609280970c213aa62a28ea90a913cae008804a9e533ca427884f5119d3ca646984ef11ad3c9e27b88d2966f064c59b4f2580420102791c15f03153c8621e87aa9e3f33344b44f1d82b613540c54f1b88b202a478cc417022d35160f88d448c1b02c43064f178bf21a942084f15803a0102789c07700fe0ee2788c44b09213c3e09b81148c0b19ec3024f0d806a05f40bb8f0b8a6a12da784c0a3065a0ef452b83b507060da2783c5d90921238604b88e09b7702846dd4f058652012a685c77b0f7204fc3864ca9840e391465c44d189a227a425e4903860a240a2a8cca90aa2342a654cca90b093c0e1b7839e886715b4218843305a23a6a780c57107e93bfe14982b49dfb0f441fb4d33999634ca77dc5d90b19002e162802f00150b761a782dc9b1704c46c54ef986fa32aa77bc371195526de1bb89b68c2b007c30a4ef585860bfc779c3df05b53bc604f838306b6018400883429b9f111c6e74eef8a6a28c2679ccf319e109a611782688d731ae42564eed8ade093a2aec22f0ab93bae55a84c915a53ba62b782529dcf14d46be84bc9dcb094c2b883f69cd3137c38d425b8bb6096a733ce671cd13b8e29b8e1a9473149c51c4ee18a6612f247bc13911ed015e045805693af0c9c4eb4e0d8112383254bc535152d29462ec8eaa92c316545288d0519ba01d247ac12512c10d9601288f486c70d942d883629dbf0f7c16f4edd862a008c0204edb8442087c0414ed9887a17a276bc03300910a6614c829701053b5629488929da707a40f3821f037134ee5348ae51a762bea768c999127e0d82683cd0707ed38ae3f68e2a9d9f0fd4766c57104993b2e24e84b696ab15bc1264a97893e05cc25c41c582ee054c12741a983520712546cb55152e2a321f4c63d07d2183a764c22f1a710f261e483ec8b8b15542e249718b2a25c25efcbdf183a2cf40e08be297bf2f7c0de81c316712f7e59781bf17bd34e6142826892e31fb474e4223810201ec11143e99a720fa40df862891df00a4477481f8ade12da409c01312e1204640888130806207a408c3ff10213b1e24e84bc9a8f3b1c6a38a8e9d8f03940788a989d8b082c0dc4925924a01d2761c2cf06853b062b684bc8d9f2b5c61981931819107633086cf083a09a275fc16b0fa53af6127824d1d77083c0c548278242209a75cc2a917853ad61c882f8906f20dc4044d3b86022bba635c37b18d533263f6857290bb21745548cc917a520462048810914b05ac5a5486382720fe2422c07900ee0a9241bc1a9106d1f5e3ec83ff0fad1fb611988448fbb1f743fb83fd0fd9217669d8eb4908b08d400c43b7870e0eda38dc21103151c6638d8719081a217238dc40707fe1c6a38fc57b10c5102e422871f0816229269dc199031a2ad2439cad9186a064c608486b87a234ea39cc87310d61ce2466c22f1a4122d62b8824a90e721cc45a83fd119921ae20183ff10d5313662682a918653ade14282669d6b2ff46648ac490e321c41cd88948fe302dc3f84887910e2ff40cb8ac49d670f3c1694dc3942a343269dc2350ae5221e0ca819f15691be637c8d3a90ff221c43f4cfb871e020a44dc57b117d22162ec8cfa90fb221421d843d10f9221644d844311090ea61d883a90105342e68584ae884b12846e142738daa1b4c3558ca104e61092379c57b0de53ac667482529d5f02641cf4ead881a1cb2718ce31119536de6ee8db7067d3aae12c8cc09d530e542e743af88da0bbc1fc43a7874e0eba6d5cdab07e9328e2808e0a90c7328c2c3440b8816218a753c20d122d3a961e78e42868f0e341a34ea3879e15ca750c2590b213a7e12382708b831ad437b85c09d3b0f342b94e9b871a0d1274cc49b11013a5e2d284be9d2705547494e5d880e397244bc49b0975220617984e090eb220443a4877881221823efc5290a561f7a43ac877088210e443a487790ee10f444b49838aee260a4bec5990cba08ec2aa897c8fc314a429587e0908b211438f48a787fe100c203871a90d314ac3f54845880210144344739914e1024432471f8e721c7c1fe872e847308dc11c8018907b127c0b246a9908a1aa441e497992f20da274ac369013e) (ReplayFast.packedGroup 6 0x33544e1893b163506ae0c48b1d03562c2c0cd8b051f3700d40be849b1e193e5e03b807d1a26062c582800f002e011c02580e31f2e2c740cd8b0d161609546dd4f9986fe2c7a7cbcf83065a2c645888b13162e2cfc66b8ef6815f2c045868247015d3e4e0ff8f8c815f02bc58e8a79011e2c3c03e891b12323e4c58f81ff1f1e2c4c26b818b10123e5658d838104553e4e03f807d09aa15227c7c1ff06fe08aa729c51d162102be53c808f161e047c0578b1f033a2c147c98b131ca62c6c09b89c31f1d27560cc8b04815f29e404780af160604dc58d838113aa047c5888d691c053e4e03e84df1a25394e047811f00ee01f4187837d1ca607c40fb8b0b16123e460e38226815f02bc08f8a791f1f1bbc58849d594f207e40ff81f316122c3c58589d5033a2c124eac29d13a93e367b88b0e9f17056c0d54d9783e207fc5858b1f014a0e2472d42c1825e3dca0d5c0a10406062c0d58047058203fa399cb710d3218920d5cb010142080c58e80351eb2225c5868f8b03560284101804f162e2c7458c832f08fe03b426f82f10e662c7c041848906ea04dc6cb8b029f172c4426080a1163a2c6418b80ed1f16013c1948b13167e335c1734f8b814206aa7c4c21107261522655c3710d2a363c6554d8d841e028c091804b1622003c161818b0982363406f4f8792860be2003c12f1b2635d46dc800703093e1658f807906ea0dfc1c0837b162e2c4c58d8b1505e6337422f8cbe9a7f34fc6fa4de986e637a26e9c4dd0ae51b9e58880a30096298c58986e715731a0c66a80de94c700d4582818d16162c04050804f0246038c0c88b1d029a2c440088dbf163e07f45318b17127e13046e9818494c72c04091804f01c62c6404b8f85062211fc1ba8b150716348c58185ed073a0d345318ab907e93e161b780970656012c58889d3002236fc58f8f83160e07f465dcb19160211fc188812319753e0e19584d713620be27c0c0a101053dfe581825f02293dce0fb8d929cbf07bc0fa8b0b1cbe2c227adc6af012e3d6c34a8b7116313c760f581ed03de07cc5848b071e3a2c7a0aec15b02a6077c58b83710376025c7bf827b02ba2d961578b0c82bb056c584815d0296004c58782711ee607dc08a8ddd16ca2c0a7bfc15b02a636ec0ef4f7d86ea2c7a7bdcb051ef3066c5854f7780f602845858f7706563db27bbc01705f2135c7b6c19b1639278e196804e8d8b02641d146af860a2c62174cf6d160e02643628d8f0d5e0dfc17484c113da344c584820f13c63dd65878f73825e2c02174c30906fe0ba2167c38d059d3dc61238b0c9edf06540c68193163a2c1453c8f6d0d1e2c5a7b6c4c906fe026458c8b71060a3dae45386949ed310ac66e4f6782462c027b2c13116013d8e053812512122c3a6b0c2a9161d229e6c782e88e4f097c0d646e789920b0c1bf82ea821b1b9c6b0810c8e331c64572830918f91c6617e830315e9102e2058719114e103c20487268e0b1c0438283ff0e1520261f8815e8fdf20243fc83ff0fdd36be0478dae84eb09e413a4f0387fe1dc23a3c6fd018a1d1a5bdcf0316f60d5458b4f0386ae0d3c58a400b99aa002a6cbc09701da11fc18e83a310521a525f8c2c313690e5e2bb839696e30dc423f830507452da600882f895b30dd456c4b659b3e373259fc12301bd18ae043862a966f00dc06a4b31869e3c0a42dc5bf10b52b66049831f074617dc0204ab3803629b2541c9ed13d2079a53fc35b1c9129ee6a88d971c51221e4438bf11822063c56c4887910e065c0c88aa8910f2f4c0ce8ab484eb09d409a827090e721cc4438a7f032a29ea443c197033e2cc2439cb3f166e2a0a1dbc88710e50d7604f835d076d2a460c8819715612a265b88a891522064c5b44aaf81760452544cb65032a2a22552caaf15662f445528aaf15662f445534ed781463b5a42fc4a910bd2ace557819b033a06445594aa5832a2a927b0c1f71aa12d960cb819f16c93d7e0e081bf16c13d7614a892e97a3065c0cf819d17a13d6e6c789b69eb32c142548b109eaf363c1724f55879a10d27a9c533096d35f62278d7d1dc13c3e3af843f0eb525ae00a83d312d63c3c21747b78f4610fc3db4ec389ea3b0a3aec75d08761d6a7a5c75d08721d7a79ec4410ebd386e29a8e1a9d23079c04e80609a4f127c0b98ee09a3f11a42e54a398b5a168c24849a985b228e248fc3151485156668f855909610f662bb85750ac60f641fb47f38be6186c06e471d82de05ac3f943658ab208ea139c5770aea140a084c3270a15006e13980c101fa3cf400d83df148600ae2b18d4b0191006e00d802b0e3a11fc13980e31e7a158c1fb83f50212295c064893514ca25ec04480a3076e02ac1a6836482130cac1948a64819315dc2ba850a805709cc0718f3d005626cc4ae80ab01b218743128d270d4e042452b891f004a0322084c2fb065a104423f89a8805709cc0718f3d0ac6227c17d802b12f6036431286a7082211fc0848a64805715dc01a817d02aa05e40158f40913f15dc01a817d02aa05e42d785ab14ae1b640f247379abe1a82015c5af0b560cac29e8a5703c9006e2d685a308e6124401580a304e6038c39b866514ae012c48f801b01123a444ae402b8b5a168c248847304e63cf42bb857500561cdc52b850b01c624d40448e9112f51cde13980e31e7a0bec19684110d42))) (q (q (ReplayFast.packedGroup 6 0x34c458b81f5161207ec58780a904be09bc581841f025a18bc1a4833f162101be0fe8b1f071e2c541ca8b1b1a622c5c0fa8b0903f62c3c039806f03d602a400985b90372097c1378b03083e04b4317866908b534c60fe8b1f000e0e2472f467d88ee0dcc04b868b0d221b8465c834d196e105c33e4d239236246458f815b1612332466e83cd02bd332628d8b149977049c6f44cab8a063ca458e4b3f86ea0dfc58b8ad98a2e2c4a4eac207010608a41ca8a048d872c2c108819f163a13540c1cd1313a9001609780eb000a34fc04b80db83060102002c12f012e0014000802101b62c143128d7b13d21a1c26086c31626137c58f894986ea07fc6c945e38be63dd434541ad8be6357c2fa82fb12820c9c5878b13162207ec1618ad9161205442f180a9035a081c58f864986fe132417241ad95b22c244a08b0f0be619240038949037606b46e68f7e95b308047d046d196260bec58c8cab0da1293e5888b1305860dc417d8097000e0e345278b1f15b202847c08e5b1b4a08145838b09161e13240928f571ee52b661cc8330949f0e341cc8007040e3e0419844598cd21a1c58884591dee2c4a22cc2fb08fe025c5278b1b06e6049c1ce834d08b232da527cb1108fe293c1958cbb14f22c7c01180f715b1293e16482fb08fe025c1cc83350d8a0e941ba834d163e293c65b8b3f160a00d448c8970997711fc04b8399042a0cac53c80a7162203dc76e85f90c6e3d8c4848d61029132e604b8399162a2dec1b7839c967f3db4195819914f1270e1c9800712db081c7c0493b81da049c1b9847f012e001c0f786111a4635443348f1b1605116620b84588a7b0cb4052804f000e243c58f893b160e038c1c08b1b024e14f249dc0a5065a013c6dd82551619243e103896c91cf06340ca8b050d1e2c7242cc02310ab023c07b80408e67049c184809706fe07e4303861119aa1a1c5808e291275095e2608733160e080c114822704f62a0c29a850304ae2c32399c4c109922c7c1ca85bb840e15221c0cb19070216ec5858b1d01461994373c19b160916ee1c380a3000e2c7472d812b160d0e060518387000e0e0458580831cb6243c1038b07161e2c7c092853d8dce2c021c0c68f01460e1c16e8b13000e2c4416182ff01063c7404a8b051602048c6ad837f163e08440c68b0685bb0b740088381163a239c21ac0110a7a2c2c78e809505922c545888b1716f60dbc65d438185ba0b24588838106c62dec58b831310b10e0616e80a31e550b761c88eb516322c0416e8b0709be135c58f8b1d05960e0421a8b1687030dd41c042cb800e07ac0f982ca886b2c7400380a30cca396c7bd43818246025c23f831d1bb50b761f88eb5123624640958b1d099e298c66442cb9f022c2a095c191032a2c1436c8b0a800f001c0958b1716320c445884183863e2c62057cedd1621001e58c812b162e001c1b98b1b02722c3c58081371386025c23f80ed015e289a003c12b162e047c0038b0f026a04e458089c316363e3c06d86250d321b42003c12b162e025c0c18007160102be03b807d054e0aa41148b0a800f02bc583812b162e025c0fd8006830713041c08b1302562c5c0578b07030629e4165832b163a2c4458c84c508fe2c7c1c08b1302562c5c08f82dd086a181c34586ad0d220e741a68cb7082e11ac22c8b1a886b0e0458982c9015e2c1c0fd8b0f026a04e44ef42dd82562c5c0578b07023e01f458a8b7b058a0e7434a86910cee1a2c16e81f503de2c145848b0b02aa071c0d942cb87022c4c0958b17015e2c1c03f807705f2266400882cb162a0d8c02489d301c62c046988b0f026a04e458184351636107c42a41838b7602bc0c18b068b772c444e7812b162e047c6b48edc8a7f0bf447f438196022c640958b17012e1ccc2dd412b815e2c1c03b853f14f204ac58e8191160a199458c838116021b1e3418cd50b7703b459f438182562c7429f8a79015e2c1c17d832916262c4426382e6825714fc53c80af160e246c48c825b161607bc04a812a84b70cb403f807700fa089c49c83bd0b763c4a095c53f14f20cb403b812b029b038c027412b8a7e29e4196812b1636096c363412b960204dc5818139161e04ac6a0814c84b70df41c08b12829b02bc583853f14f21a3c582814d065a01dc03e8185031a1304586804f161635b449c825b0a111b1e08f860719aa2c040578b070d8e270c09a8d31161d1b1e08f80da8a7f14fc58781351602270c65c8cd50d8d32e67ce8b1d0a7e2c3c09c8b1b139e2c0409a89c3011e37bc7d28b13070202bc583811f031e2c147d1860687030e041bc8b1f19722c527d1c0af160e01f40fa81ef1f453e9629f8b0f026a2c0c047813916362c044e780af160e01f41be81931a462c2c0fa8b09031e3e845824def85f62c440118def1b0d14fe29f8b0099730b246df453f939e047c06f80af160e07ec08f807f00fa188c66a84ed0c82063c0c98b051616252449c81c7054e2c24145808f02a2296c2dc853f098232e458f4fa396122c2c7d0c1c712913e7e0b181b89f3b02bc7cbc197160d363626b818a83573e3c58040af960206ac53c89cf015d06ae7cb84c10356135426b8b1f162636347c7c0ed163136361bf8077162201f47ce8b17065a013c6c68b0f1f1e02545868b0b04aa24e27cec37f0586025c17e8f8f05ca2c3c34181350272) (ReplayFast.packedGroup 6 0xdc426086691ed61b12039c14d163a0574583822300f201ec039422383222c4c0a68b1d02ba2c1c263812b163e001c0ca822316150656583814d032a2c7222dc191162604ac58f814d163a001c111c0e1040e1abc58b8083162a025c1b88307072a0b1c58d82e508f6363c34a89d3073905760c88b1302562c7c003821113da1c6c6898f671612003c582845b0106011c025838901c60bec0ae812b163e0e2458b8395163611ec04b836d074637a434b81ed0c6e2c2c0a482a70445116e0a68b1d01423de20c8c12b163e116c2618191160a14f45838f770e3514f60a68b1d02562c7c4e1819516150646261814d163a04ac58f89c31616116c03c8d130321139e1898b30898704ac58f89c31616053458e84df0321128601a8dde88b704ac58f8393000e020c0958b1f13862c2c0a68b1d059708440c8c195160d04ae0a68b1d000604ac26084c509862c1c58989ed16120644582803502a600641648cc88323053458e812b09862c4c2628b070982064403c8f77031506460a68b1d025613042618b13098a2c1c4f68b09000e33241c58e5b1ef1061602589b116d104ae0c28b1702562c4c1bf814d163a2c4418082c305ca1a1432082cb160e028c0a68b1d14b606540c88b09086b2c2c582838184023e42165c38102562c4c1bf814d163a2c4418082c305ca1a1c4f68b0903f23d9c3088095161627a416543818256053429c800309ce0e0401a81530032128427043818a72053409584e7163a2c141658f8b1ef10b760f98d928597053458e8185162e028c0038b091ef6396c1c18cc8830b2c640958b13029a2c74183809706fe3dac5b8412b829a2c74095838507162c5c58a818516160b2c17886d916220d8c4e988971eb20c4c42b42cb82560e1458b8391163611ec24488c4830b04ac10a807b0102053458e819503362c1c582845b05e21992095c14d163a000c0958b0b032a066c5838b05006a054c00c82cd1e1904ae0a68b1d0596001c0508da51f02396c5848205160e0544587812b024a0ca458b8185012e36e44a4414d829a0b7458f838116260cac21a8dbe87030e045858f1d029a2c5c04b8b0116320dc409180ed060a29ea16ec38116163c740a68b17012e2c04091837505ba2c4c58c85ed16e10b76195853d05ba2c6a29ecb0d0a7a2c1c1c08b0b029a2c5c580893b163114f648d89191f0609144a143818a7a0e0458f453d829a2c5c00389c30d5e2c4c7ad8b1487032c44050853d009600441c08b131f061b0a1c0c14d162e2c641888375012e2c0409182e11eb60b0c6ad838107f114f6588814d162e0cac58986d11eb62c6c5278b1487032c541c682ca829b053429e8b0a829b3c7404a84eb00da2c7c1968b01014605341c08f948d87298c58346af871e25b2334c47f163118be1b882fd1031145e1b8839516361abc23d86c488b72c2c0c581530dcd0d264f48b0506920e4c22c819d163911666918d8c86930d2400380828853001c1c8842904060d2404144299236246458588091602273c31785f30c36062c10780df025e2c3a1a4c0a5061f2c5c002cb0d048e2c040028b0e825b0dfc0f98095025a06b658c830d048e2c3c58089cf025e29ea096cf6f160d01b60d680a314f204b403641ad825a2c2c1c48007035a2c1c0c988e714f106b61088082825b2c741c4891b12320294103895b025a0ee40988b0d014a24e44988537044d04b626a8b070a7a29e417d8b191622008c5868855035a04b2098c3b9089a0ef2034c9cf160200f41878069157204c2187ca79012a2c2c1018f968263001c0428097162e0254585890f163e145c0418b13070604c41638b1482630c3c4da40e1814a243a037c00700de081c210406f94f201b658581930d862c1a006c2451619000e77e8b0100de02a4001836d07220e1458d8b170262025c6ba4003801a01b40018b1701c238ec53c40e181c22c2c00a806d05f2064c58384d704df067c58e40e180062c5c00a806d05f2001c1a480a50a2e243c7c24003802a01b417c84c100de025c0708b1b16320b7453c84590852273c18f8b0b0c46335413786410bf22c1c0208003030911662148cd5139e17e431740e1812e2c0403780a902620dcc6ba406d81c233542fc845914f201b4583826f1616025422d8b17139e18be04a80ae88b70c9c4e78b1d1c062c42137c013000e0d24101826e80db116453c80e119aa17e40c9845b161601b41a4445981c2189434c82fb06522c5c5888b1908fe32e422c8b0b0692270c7be445b832e2c7419389cf015e2c5a070cb0102460382214cb010152273c06e40e1960202a40704349960201bc05480150692081c101820504022c7c5838b0f161204bc6b98d93012e2c5c2148327163a131452d86410652188c53c89cf12a110a617c84c114b2350452d4349960201bc054800701063e040428a7901d6048c6a8426f967e2c7c26f818a84d725045864073800e06540cb8b0b1f0229e2037c06f00e63e4c58f425f8d962c02039c06f03d6004c03981b9161207dc7c6407383d601bc00a800d0026246c48c823907a2062c26d857280df07ac00a800d000e2c1c0fd81ef03ea2c3c5858b0900de3e0453c8073047209bc1358429025b063c5824073960e07ac0fa8d89161101be58381ef161607ec58781eb000e01bc03982a5046a345a039c1fd163e0e3c58a83951636)) (q (ReplayFast.packedGroup 6 0x27ea125c0371bf5089e01b806082a305bc0a88240844700a40448603021d087e01a804c8413082460b8bf9031e2bfa104ca91157606745ec41ad851e06ae4f68252832b0b642564191893613f425d41838b4e0daa0aec23d018203f20a8ca1f096105362d485b5114104ce01d8035020104c644d8a2b116d04b623783fa825700542a3410b818a1e8206dc0c50f3502ce39a872a815f16942d982b680e70eb466240718e320c54577406f8a6a12f2036c56f049501a607180d11519003605a8116800f025416e4005812e24da001c09d03962762000c00100e629e40018b0703de07ec0fa818f16162c3c5848b05161a0abc0344003800201cc53c80071ee22c3c0f88d97061e2c2a000c00100e22c04006808500e629e40018b07000a03ac5888d3f1db90016006807314f22c5c05281931615000e006807314f2000c5828005162e02940cc8b0a800b0014589807314f20dcc1ba8b1b163e137c214400580e60dc41bf837d162e2c7c0378b1a8007054c006807900e629e40c580031616067c58e8a7109aa3e645894003801a01e400380a5167e2c5c58f837109be2c4a000c001160e3dc4001400196020034042807314f2064c58580a5162e03ac091868b0be600140008d50800b0034042807301b629e2001cb0f00da2c1c580812f001a021403c807314f2364c6c78d7b000600145858b11033e066458e8b0514e2344c58984c10c5d000e580800d010a01cc53c8003000e2c5c0528b0b0dd23dfc47a400580e6001453c406d96022c3c097800d010a01cc53c81ab03262c2c0528b170d1617cc0574069838e0892006c069001a2c1c039819314f100360398a7900d2025403681eb04222c7c0068b1701662c4c1ba81ad161902ce085806d04122c241088b1f0166135c0ae40b3816601a2085c07314f201a403681eb001a2c5c0cf8b1d0256042c589412b80e629e426b819508522c6a085c073001a0b84198400d80da084458f806900e629e4006819f163a2c34193812d16250036034800d01672c74039819f14f1003648d891901662c4c26b893f059a003475140b380e629e40368211163e01a40968b0c80db01a404a807314f2001c0598b171afe2c540858b1306ee0b1c0cf819900da2c145868b1f1a26091c0f984c1161e2c040978d2e821702cc58b80070a1d02ce034807314f209bc034807314f2001c0858b1306e204ac26084d5163e07cc0cc8b05161a0ba41238541161e2c042df812f163602cc58a838d010504ae0348073030629e2085c459000e0e4c041406980e629e45858069163a04cc0858b070406135c1a4410b82562c5c5858007029a042c1ba821e821705440988b0903ea04ac58b80971616042c0c88d9282a32c3458589131ee905360988b09161604cc1c58393029a2c52098c07314f2063c21a412b9616001c0348133070a396c583812b1b4a2c240a8806d163e042c1148225040a06ec5878a5b0c7618fc6cf86ad0a36373458a8b03163e33747b4841708ba2c6a095c069163a04cc1c2832700da2c7c0038da5161204c44eb812b06b23322099cb1300d204cc0368b1f06fe042c0398a7904d62c3c58c8b1116020b0c09782eb19ae39420a6c51b163d04ce5898b1706e201cc53c8309012e04cc085814d04462c241148205161e3dd44538f728447001c6d2414d8266001c72d8b071626053410fcb1f040e020a0c8cdb914b505361b8807314f2025c0c78b05161a0abc587812507022c247b98db91b7904ce589810b06da01cc53c808f139e394a095c91b123224c4586410b82663854099810b163e04ac58384c9162613040a68999162a146c584414d85f604ac5838069163a04cc0858b1f03fa0c9c58b8b11029a001c0398a7900462c5c04b8375010608144e785e3008105361c88195163504ce0958b07098201cc53c8133123a089c58f81eb040a08042648b0916262c44011814d02bb2664664414d80d22c740398a7905f60c9c58b8b19012e0dd42f18854826704ac5838069000e087c0a68b17026605745898191161207d40ca8e01163506565888b1905f601cc53c8f650cf9064600382ef1b490576099806902562c1c10f814d163a095c58d8b1706e20bec04b8b1105862d945878d5913b904ce034812b160e087c2608b1d0a1204cc58984c904ae2c7c5b28e3f0a8904ce03484c102562c1c0a68b17000e2664041839102660e4c58f413396362c541b78097054e07f45b28b0f0b7e04cc68484ed05150536003806d163e132456c412b8982080c4f489ed02562c5c49c822704f6079c29a858f195504ae2608069163a27b45848007029a2c7c0958b1300e629e43998257163505364ea854480d301a4260814c8257080c039834914f101a60398a79000e04ac0cb814d160e2c3472d824706da01a4588831b02ba2c4c4e7851c82bb2c445878b1f07220e2c1c282f1163617441b18b7b10b504ae00382070256020a0a6c07314f2065c0ce8b0713d22c12095c00701c22c5c0398a79071e2c541c98b131c661a1c2fd839516360c8404b812b139e0102095c00104bd01ce03984c102ba04ac22d8b0a825705740958b1f029a2c740038191162e0e2416580828323057403984c103222c4c0958b1f029a2c740038371060e06541088083071e145c58a8695058e3d5a0aec073029a2c740508b0b01462c5c0c88b13060e) (ReplayFast.packedGroup 6 0xcec13d8279026a044c1e685b504d210c4229823d06821f2409a85b30f721d9c3bd87a5087e0ffc1b686b50cae383c73285530dee059c27587c30dd6354c217423d847a0f72214c5b503c50f7619d87c4847b09ec11e8776868316d44cd423d84f20d0411e8441087e10a43ad89050eb108f61a085b5079a09a42188453086634b411786cb0dee195411e80c107ba26543ce443384f220aa1a0c5b5079a09a4218845304f2044c6d1828510560f342da82690862044c2298da30af60db414285b504f2078c410426984f2044c0838c7b08a637142198269068211ac2338e11132a20841ff882a88d7044c219827b04f209a40838c7b08a637141a087711c220ffc4ca876c868309ec13c83410ebe1dc46968dc11d910d062358995068111ae21489951e1d09a613c8c7b1b8a04d413487b9087e26543d2426984f204d41348766885f12a43624269822609e409a84330dca197c083826904fe31ec2358aaf1b8a0f341fb89950f721e941ff842f1ce110ce13c833b026a1f2413c8c7b1b8a114c083833b04f6044c2194467850a1b9468a865f0aaa34e2219c9950f6e1ad437286f70cbe1d943bc82850b8a34e220dc4410f690cee374827b0b520cea1cfc56f08b90d063b6843f0ee10cee75582f18e1207363da813f0eed044e13d85a918f6117c17881131d56267c368411385e231ec22f845304f204d47398529079a09ec08981cd0e661e5c30f889106760d0441c83ff10750d0627585850da632846968798867720541ff8816839b044c63d845f08a609e409a8e730a5216d413d85af0b66073440f86030866041c76a84bf02ce0cec43d83ff0e650cee41d881711d6222a111c5b3146107366f181138f8a16d413c834105e231ec22f81351ce614a42d785b31032044c2818545039a12f4111836106d636c40e881d700b6017422f846b0ade13ac17d846708a60f34041841b130e07ac19580a9017e0344071833b073e1be43318acf173e023c3f98f248cc7066457c8afd0c8311fc465439f8a22198c06e86250d320e7c561819918350e7e1ba8641073e023c55e4663952a06645c7433b86762ac45538a9315562a6c090809506ea35d219dc08f067603745c18b8b170e0dd4413433b99aa17e4020802317ee14445ee4223879a0c9c1fb41cd8b5e16d413c834102ea12cc4b841138b5e09ec13c813518f6117c23582f1103216d429483cd082e16842d981bb10861cd44fd835b0ed612fc25b81d302ea07342b7854505f6198c12e80e307ee261c3ab80a90226091c34282230c5621ca111c87302420cec1118ae88d0b15143428511177e2edc0c98a9c8d0b2ef45e281931545044e37781130c560cec2888a9c8677048428882231581044e089851114f9044e047833b0be6186c089868516410cee0208023169a067c59d41138242186c19d868502262c941318b228ddf215c42d8a85165a2ca45a7808f02421bba42dc62b15d22a8c56f81250445215e57f862b16a11cd66e28aaf0e6a097407e8caf07ed210e3b585b50b5e16842d485b31e5e210c1b548199cfe1daa39acaaf08b90bc663d846704f20f342da827b07ee1cd44fd82c9103215bc1a282f10ed520664cc83cd0b42260c3b5c5270f791cd6235846708be04d41e685af0b4210ac557860312863ad424d842f108a0ef44b78de28da31b442938707027e1dca399c76b0f321ccc3cb441b959a25c2045c08b08351cce36587588e57059c25e46639306117226cc6631d9110be2d785a11ba6094a1c7c2a9174904d61e685b50b5e16a42348d1f0b9e04d4150842f071e13641fd47198ab61bfe3ad80c50dfd1ba622f8c7a89b313642a446e78a4e2352368c5270f6107de0fd81f717f51a7e6798d2c847f1a7c11f46cb850a1bca09ac3cd08d226142e78e43026a2aba362cd2d0f7d1b0e72087bc8d5f11b44e446ad99fa1e42065c0cb019a00622f1c1210bc507767a981dc85a30b444ef4685824637d21f0c43f07c10d061a0896a835314ac0d4467d89ea3cea334cbd117ad194e0918dae8c830dd4757463f86ee34a229fc3710a7d18ee26f8f8886bb120c1ae462f814a248a1f4cd6307d118560438f1481d303a46c5461184aa3bfa302c27b1da50a5e14b8ea68c07165474e45f1889a28a22f6c03b19e9178e04481448b7f062c0f58d508a8f03e476b4541889a12442d28360837f06fc726453d8856332a180c30117e101c60388719061a0c1417f8ae280e301c429e831906222bb229ecc77063e2b82038c07118f114762268533075a0d820eec4bb096e07744cb4517831627a424f84b88a1f27b4138416583120592261c2311d1d12c62bb8d1a895f0a842e6407180e2321a256c4ff0b2105660ac84b312d1128629d88d688fb0e241de44759026379222ec24d049e083c7914195892a065222dc15f0e35071668e81330fda07121b2c16f06c911662348c7a870315ec5a583810ca611e42f8443580520b6c302805486cb1b342cc86bb0cba0d942574429850a11d423e86f2870328544c5436d887e35e21acc5c91bd50d260798824861f03143b64307825612946758a6685e315dc771897085d7175c15c42e986d611241a5836285bb177452242cd838e1282165c37d08f20b8c39b8410856f16d42d4848a851703cc4708d35104909be056861484d702e471c425f896e12744bc42579e72))))) (q (q (q (ReplayFast.packedGroup 6 0x9e408985a904fe2f9408c85cf08da173406d80c10e060aa407e804513aa020c106814e827b044c3d583ff00ba036c117813d1a4213d427887c104cf16cc51887bc827b0f0c21f810f00ba036c117816f027a0b440cd8cad0556099c33642d187860ffc21f85891c1e1b54133c6610d56099c28a8422827b16a422985cb0b9e059c1ff83d701821604089827904f60a8c08c813d148e09745e4841f18be0b44037413d8b52114c2e7816707fe16cc1fa83f9198e0f3c179813d0b121b7c23d866f01fe03f415582471962063460a413d89d613c425c87ba821f030400585b5021e0fbc09e87b907fe1e9209ec0c10b6a0fbc06d8113050a04f41ff838107c211543cd43e1850a34b46b786fb0cde066c6e4413d8af6036c1428113001603042da83ef1cce0174117867d0f6204f468684f104461eca09ec6d50da6198435a8ca104ce14442e1410f81b608bc0058113021e04f43dc82850af61b2c4c5871f09b21b5420c86b50a1a107209ec0db0226002c08785b90f8d043e11787a70f5e0a14365898b08ae136409e81410daa1b7c056810e80bb036c117811308d6144c2a980c300ba0f8414286cb1316115c26c85b9027a050436a86df021f043c330866f0c5a099c79a8dc887c31e2c3d783c307c21efc27c83c31a42059c037849b19de1f0a1f0c4f30bde0f8202ec05d02261eaa02ec55308d6044c00585b501820fbc73380db045e0f0c2e285891a42383c36a81670d36366425585fd05aa33bc02e87bd025b126c037405d822609e42da85b30f761e4c037856d093a127c7688979025a017408c836d003117f63c2806f093633bc3c345c589f21e222dcc4550d95154e2da80c107de1e82289c5b501820fbc005879d001616d406083ef0f0611ac0898e6701b608bc3d383c309f2162470786d50d363664690816709561ec4037849b19de1eca235c46b0b6a03041f7800b0f06100c00588a288d716d406083ef07fe21da233c00b0f6910c62da8e7681ef11941fa40f381ee03cc0768a86801716d4529800b0b523aac06d81d30f8e0adc22984311b920a143e28cf91ade1bdc32a819b169510c63358ca11a5a1f12217c7a508061e2a0edc1db096d002e00585b50b5210bc6b284310916118c38687a5080e1f22219ce2d0f4910c6005843101e61c22218c0db03a610bc2da85a90862114c24544318d3e1f12217cd6500161c240688efb0f4216d42d480c501ee03b4248833b150d0f76294881a86db15bc713430f81fe040c01980d484973ad456641ef9d56033a0edc98702ea12fa0ebc6f1042615220e9c27b0eed07461088252801716a42da800b0921053e5e18263183905361fb8ecd041e37c206dc2790ec5002e0a782790226036c0a6811903ae002c0e981bb170a2cac5da802701c611cc0918632829f09e408980db029a04640058b851786038c23981bb1792076c0a781ef154202440e8812f01be194431141d183a22f220f7c0e301f22d7404a80ab144d076e0f881ef1796091c5dd414f84f2044c06d814d0232002c5c285b50b5206ec0a78aa101f2122c75c8b5d0bfa2f2c5958ef111ee0c3a0a7c2790226053408c800b1786053c0e8cbcb048e064c5dd414f84f2044c0a681191d72002e2d485b50016122a094c3271b7d002e1b6800b168e036c00585a9085e040a005c47301b61194231836d0252038c13c827b03760484047800b164e1f6c30e8d7b1b3e18d40a481d1167a07240e98b39165e053c0c78dcd166a2d2410182a483a30aa45a4824703262cd2005c0db025200f4239846508c203f46b280e3022616a42d98ef103a2076c0eb824b166e027c2f880a90106002c1ee8431041e3aac6a7866888632eac6378c2517ea31b43ed82c5029e008445c400b983a2f8c6218c3d1736053c00587da87bb023c09082a90292066431a8829171104a61b680db01c611cc1ee812919aa1f6c21843dd81b60db407186351af61f6c2d48a99085e2c9a094c47301b60db41ee80e3025210c60908145012a2c9c0eb8b9a82531934060836d08c6119406d80e308e616a409480fd086210bc13c827b0376051404a8b3d03922ce46e68dcb169110c609480e308e610c40a28095167a07240e98b39029e2cba218c0c101fa16a4217c95f0be2295a1eec0e307ba1f6c6bd8635085e0f7409480e3012a0512217c42f01f200040eb8b6e885f2a040eb8aca86db036c071847303760db409085e30c6618d4012801d1af61f6c1eecb5901f22a621b6c0e317460d063ed8d7b0c6a178a187cb85179a2f0c5e780e518d5036e089827904f616d42d4870906da16e415b845301b609fc4228491061e1bcc3b283dd085d0c3e2da85a9056e09ec13c811306da16e406d88450922114c384830f0d960f744c78341085f3bec4f18d4687bb3594068430f84f6044c3848d65061d036e13c8113056e16a42da827b06da1c242488d6501b50436101825281b7119408c80d1021a0344187828501b62de41a080f11df62b7419dc0a313c50c3e3b7876d061e0cea086c6ff16b204345ae436d87ba0db4529876687bb294c3d7436d8916118c1b68d650f490db6716833a86831eb409a87a306761d9206dc0db0eba1c643ad40db8af6161c36a86610caa08bc1428cf109b21b2c13380db083210742898e108677337c50642698ab608f60628708826b3d1c38541138dd2) (q (ReplayFast.packedGroup 6 0x119e2be8da888470624271441b85860b6a1cbcc5b181a1324634438f88a216da1b6c5011df50d0e20b834286bf14b424a86b885bf37c41fb42cf83322ada160c5010b1a16942d389908557140474b899e8513127c0a984b883bf36cc0ef42838066012a122ca21043b1b0c793886e83bb232443388a283b7002c0f440a9806a054c054804b00f2344c0ed81851f35076e0a98035072e0b020d0c2fd07a9041e29a81e48153041c01a81531a56054c1558107015203e40c2814d0315041e05482ab01f2054c2408ebb09b50376403821b10a102a60a9838f1b3627b475d871b015217342d2803502ee16a40f285a70ba2164c0be83970342091408382c1065203720d0c153071e3aec01a839709b606141604107859e15cc24e89870a7a02fa06ec36112bd02a60ee846702a60e3c38d8035031601e4023817d094e038c0f58ebb1b360d7c17d839702ce060401e8177037614d416082e10dda0ca420d8ea11e1a076c249836d198e02a40838f6901ba187431186750bd606841418289043a30e4622812f012e0dbc2df428999022df4646802d07be0b1416f421d8132087426e84f1106623ac46e4283992e31d4625847f05520a220d0c14f0506068426e86430afa1ac426641dd82a600d41cb81dd05830fdc56685690ae20e8a0eec1dd071e00d40a9818b00f2011c0be81770a6a119c4f680e31d76366c1af81670dda0ca420d8ea11e1a076c1b680a9029e041c06e8d7b0506324c1ba82c0850713c426e41dd871e00d40a9818b00f2011c0be81770a6a1c6c4f680e31d76366c1af8c4918e632145c08d850c4a1a640ee86ed06520bb478681db19363254211836d050614f464841dd82a60e3c6cd89ed006a062c03c804702fa05dc29a800b03ca038c1af84a1159a1a3c0ee44a18e363aec64a8c4918e62e046458371013204bc05585be88cf054c1c78035031601e40238ebb04aa136c0c2814c884732546248c73170230a464c809901560dcc21143ed843620121e5c3cb07d90f5616184a087473a8c600438f82a600d4695848086bf0e8c155815309563aec1af80f909b50d7e1d182ab09563a840a98ebb1b36136c12a8f0d0ada0fac1af83d5071e2d4c1548b5687ab2eb41548b9c871f0e8c25581531b360aac750803502fa3aec26d82551e1a15b41f5871b06be09140bb853503b602fc24e89ed07aa139c23383df071d139e45684f111610f561fa853d07a90d7e2738bb106be2d6a273c84d09e2213a1afc84d109e13c41af8bb289bb213446c88eb105d136e5aa8f0c89570e8c24044a186fe3642235cacd1e190f4e06583ea87470e8c239815308d6062c040807d030a00d41cb817d096612840a6824507a611c41fb8ea51c6d12860c283f887470aac235803502a612840be84a7031607ac38d8ebb1b36061419684eb01c60bec0b38181007a137426d828917520e8c2554289812a04940a481a10c721914276865516960a221d1c0950cf219dc31b869502920e8c0928bae89bb2e645ca8b9117362d4c5c98c41012e049401682c307be1a2c7a844db812a0aa45d48baf095626241d144d987be00b416f44ab96ae2e9c5d58ba5005a0b0c76f44a182a611ac0c582ab030a03e40a6446b806a11aa1eacb8f173e146c5cb43d38b2a15cc1ea83d3003112060a98f9a88d7054c69542ab806a011c03c8d1302a60aac26a84db1e190aae155818508d50aae01a804700f2344c0a982ab02f911ae01a804700f2344c0a984dd1e19106e0a98ebb13da00d420d817688cf0aa45d544578a521e52218cecd07ed0e8e1ba83a2884704bc7b042c1988e309c63880990581107601a817c883709e44d54419927202040b440b9817237921f0cde509790e0601c817c861f14042c842d188361e52155c4fd1bad06161958f8309ae005c0c2807903150a0e04c84e6850301dc03f83bc8497092c663426788060ffc3ec422388861dfa085c10b0e11074e1ba8e1e83933d7c00041a599ae1f6a0b4c0a50779053e25088dc828318fc70389b68263359c0d241138a5e14b43f240db99fa15b4770405d846a02fa005c00b0f8a16a475581d308ce04fc384400b80ba036c678865d0dbe044c0058429193a13e43ce84030b11044e2da81e300ba04c4089800b1cce28243d0413d81fe0c3c00983d1016e187c75e413180ba036c678865d0dbe04c40058783044604f43d9413180161ec429380db045e0174005811309ea280c73383c5191204c421e86ac81b709e4005882b04f210a4089805d00163d2c06d83ff1041036e13c855b0eb5017606085b507de09ec02e883f04f6044c02e876f0786050406d822f0b66053c0b384bf09d601bc24d8cef0ee9053e13d805d00163c0c0a084a701b62d2c32e86df0b12161c2e2857d04ce1dd20a0c05d01b6002c13d81411e061dcc27a816f11990506218827b00ba20fa09ec57d09e21612087c4fd1aa5030e294887a80bb16d406083ef0f42002c3da82790226043c2d4813d04fe2f9408c83ff01b6160402e80c2818f2fbc619818d1819030e13f827b04ba31345e481c904c6308202ec05d021e0ffc062813d029e16a413f85cd17ca173c06380c301b603040a084f108da03f402280830a861f020a0c3c30b5209fc2e7845305060a041ff843f045e162469086d50dba05040b4869b0d561acc6cc842309020b141b78a24829f) (ReplayFast.packedGroup 6 0x385c18e82228a1b177412a850d0b6a170c248473184aa1cc2032c065093601bc74484f50f02359428f473181fe1cc408140658b021e3403245839d12383a032c0650e8e1e5c6b284f505a33a2416885828f2f16043c6851e8f270ae42d984bd097e1d76268806c8e8f175c14a86eb9b42081c754451f9d120afe27a81b78d0a383a032c51f093601bc27a879b1aca019206bc0d7132905fe2e186ea80cb3a2427a875d00ca177415f879280cb3a240328e5504ad019628f85b90f2616c444b817f0bba0954068849100ca0cec3a34165846605920bfc17f19d206dc0b082528f27352428fc5810f1a13d43cd851f0f261e5c28f87a30c22147c6b281e3088e1e723d1c295057a078a3cec3c51b551e5e27a87970f373a243c047998e42094a3c8c3c50f220fba3cbc2550a3e1e4e4c783c50f2304ac683478f851e3b123c6c5351c791e2e74485838b0639bc4c0451f8b021e2c284851f0b4a0afe2d982be8a3f147c25c478b89ea160412a80d10a12042c5bf450d84aa143215ac25505691d1e5ef874716de2a3c0cc8b628f0f05ac6e1478584aa04023c1c2550cbd1b1644a88b310fe1b1445f478185a2383a050c0a103d11dfe5f78ad7033230ca3bec53503d1035e09580d684c327b40c3826083731d14113807903711de63a1840711651dd643a80b28e4327b474f462d8c5a219420387208ee71a7c20187de888b177422247599e7a1d62267c52b0f9902ce0598e0e88cf133c56643638f960cec1b140b388ce02ca3b8c07d054613b23b7c7cb067a07923b6c63312711dae4af80fc87db0fb442747058b4a12f2031c03900c5082e2c9816304151ac615784ec86bf1c1420686b085b30b641af43c9932a0f22297c52f11811d9e1e68e428ecb0ecc19842759bc21b5c13a475f83922d7a3aece551c1d1b0e2338e170d851d6e43c843b0886220a297c52f0fe91d5e71788b28e9301e403d854c8e8b3a440f044458b2a1112298c3ff1155044e08987fb0a62223239ac3bb065d1cc60198cbc8e1b250c1fb446188c21222304c50b0c11188609186208c130874304440f991e1cc4613431d8806103c39a43138e8a0c4c1918317063a2b8a185cd3b14d20c2c386474586261d1418c831115ed1d16573831f18fd1cd670b862c8e670f9c2d884bc864302fc037431386421ccc189831515f51cce57a831b19250c866418c7d06422b92167c2cf1a1e2ab40c98be2859f2ffc1678bd483832f4c59981c117f51cc628d8c9a8e33071c7494169870a05a2386ca6915e51c06052894c89431a0432582fd0c9d123675d824e887b219c2468860881f1c0420784a087930f246be43cb888210f43d343c9889e14cc1e4897900720f2c693805f00f6027c1a58ce684eb09d43c6470b8e8a10f43a44707887a1e422abc57d0af61aca2a9ca5703d10f962ab83e48a53295c55a42758a52154a11bc279046e06bc66d827500191c0e2998d4f1e5d1bfe0858b748df7079c6e381e88def14ac3e844dd88de1372365c6cb0f1d02fe24d80be837f021c0df438d812e0e320a3c097028d1bce27e8e988ddf13f451946eb8bba3c42211c4a308451b96091896682f716842ce81e902f6079a0e9c1f303a5145e101851684bf14cc12f426f81ea09ba002c12700091b76190891e871b0dc44814147824e051a133c2670fb90d163b98707027e1ec2133c7d704ce10243f4425789ea383a06bc257068a01fc06b838c8da313d46d4462d8806103c398448d8b0218b21d4c3a909190a6648b846d05310a4614884ec83ab16942d481e080c7075403146cb88721e42342c6850f4110fe3d0843f0f691b161e18a128d8722bc203873e8d73231c206873e8d6722bc1ff88c68d63101c3ce46ad84ae265234fc52b0a521f5234dcf210f291a1622187948c7327b431c40a7814e330a33ecedb0cf309ec15d46438032261c75141d189da07442e645c5925e1bc415083af0a91075e0eb892e89eb190c2e284f509d619be24d82f31986062444b8f0d066519b6294888e8cd70f4468341dd8b02294c0ee886710ed19a629a8a3c8a5b253c724852c8cc714ac389465f9e863ab445144bb938e12ea278c4f10ca323141ff88ac8c9b12fc322c5b103c5190e27887c08c7f1fb412746398316080c0f0463380f202041dd462d88120772311c1e3088e188c1fa4471827211c2311c1391b550a7614e82508c071f841ff87de8bfb15b424f83d28a3f15bc28f40bf893a092a058c7ed00320e8c1e880b1017d147e75e8289049d0ce629483390a3d029e054833280cf019c053450f8462143a222c4450b6d143e28782528bdf27b468981e08bd73b34791438d9b9e0e3412b45c381fe040c0198e3a84af0f1c22382568b7f01dc03d84708b7308c41478eb1135d0a6e14d829d0105161e00581e68ab707841c081e48aa73b643cd44f589ea1ef2270c3f9159a0f347668ded09c1150e50283951b4114b622f8e4e8a2b08d412742eb852a0baa253c2f319c5088e253822310a5144e22684908a1b177415f44a189421dfa175c25505d513b675485cc89cf16a42e644dd88da020a1a9c4dd09ce0d4c1a78b4089cf31441ab8b4289bb2d1462e835518a5098613081e089b7087453644ab889a294a253c4430ef90f8e2348a04847f10ec1e180c5047e0f8a105c1b9131a082c2e644a188761e02240c3ff1c1d))) (q (q (ReplayFast.packedGroup 6 0x183c028864b0c1a18a41bf802903f21b8a1f2c69d07c918462bb84bd0b3a15ca302ce0b07f236fc1e783f48c0705ac3f345ed806237ec1d68a56839307243af45eb930e3d4a2f2c179136617760b7816b0ff917562bb86428b8716647308da88b83095c75545bf88a216ea0d4c21b02d606a42f288a489cf39ec14f84e6880f101c425458382ea05cc00c417f8ade05fa2abc1f907a9060e2d281828a5b13ac2c8452187ee0fe41e685be8a3f079c0f482010d9114361f88cd286170c4c49f830a89fb0fc466644e18fe2271a268c36f069e1b82261c4c309a21c3a079c0f31a8d134610d871289971fac10d883e8987086c38b44b18df624cc0f0445181023912221c33b1e0d10a63e580a1009d04ae095863e88370e242a6437d980e0df4607440b89ea3292203c21b0ff50d662e0835882cb06bc0b243e187c203fa138c9ed1d7609c21f5c5770ada159c24e87ed08b90f4e29a849f02e612f21e5c12b14ed0f1e67182ed01950e7e11a8e228673235c46e88bd0672224a1acc83711b61264290431d878e16542bc88991cf90bae0d4880e852713ac794829304390b660b7849685a315d42f58250839300040e481c316d50afe22182d8857b058c3a242b99e9a106a15aca570cca0ac6051836a85270bcc270861e84fb09d42f642778a1629b213ac0171c3909a6338880c84cf002c13e40c381861bea130c5271d85095e2d381e284430f2c36541dd802a19aa0b2c4a302c9075e21c870683730f1431140a789fa029a0dbc097197505fe6ce8252827b01946f18ec30f790196032812d00ca05fc09e41ab9c9235da09ec065093612f42d8819109ea3a240db81dd027a14b421e413d9d1206ac2bd842e821f098431c40f784620a7c13c82530e42130a061c0370371019606183c500ca16042bb8733093e127409e83c507a5030e08780f70186164c005853508b2114425884bd0ade127c66386390b8e094a061c22101ee1604032810f1caa155c27a800b0b0a36a406183ff0db61af42ef853503ae114425885670979075e3368535079a0fdc17084bd092638c426540f783ae03da09ec25d044503de032810f001614d409e84bd0ada15bc24f863901ee095c129413d821e14b4005853509ea12f4663850f08a609fc6b7813d0cda15f42c286d50d561b1212bcec51b960782110c457057d043e08784f503ae395474482571caa36a42be865083af17540eb84630d5e0fe2087c4f504423a24087422189ea3a24296813d827a06ae2c282751b51043e72a85830aae36a206bc0811a010196032810f01ae1bcc179835907f1043e08780d705260a5414781ab0a19043e08780d7052a0a3c0d584f5056a088409ec57b1cdd043e06b8065021e0abc09e42219caa170a087c0d7051e088408742238ada159c1cf410f81ae0a540d5810f0aae395427a86031b51043e06b828f035613d408782218a6a09ec18e81e0821f0a5472a878a81af019408781910c9a035c11182b30dd60882111c2d10b4a16cc15c422181ae01940878e73032206ac27a82b104d2088c29a806f044215b424f83eb044e1812111c2770daa16146868e6e81af043c06b85d70579035e08780650446099c0c881ab09ea035c36a85851a1a15f435c42678c9a064412a826705a216c476683e685a31d7425e422380ca043c0c882230bae36842a185bb057b10a415d422380ca13d411181910b121b5406b82bd0a6a01bc25f84d11dd10af627a81ab0f3509a6118879881af01940c880d704d2147a06bc10f035613d42bb80d704ee14d413d81e903c201bc2b685671f3e01e411382bb0b4e3b9a13bc407113a1d643c3870a84d3064411882770f31088e032810f032206ac27a82550c9a099c134822305a109a629a875d00dd099e15e80af1d820f9a087c0650322043c0d584f504ce17741f185431b42175c2dd82bb04f6180c3ba42678356043c1338e5509ea09a428f861084d306ac3c14267881609541288cff1b35043e08781ab09ea06dc72a82690185043e03282670bba043c2d982ea8bbb150c6d085d704aa3aa42dd8211015e01b425e42678356395403284f504ce043c2928e0e84cf06ac72a84f50f1614d4133451f935e27b4128440b84aa02bc13344079d121ad2133c25516aa12f20d5cd6500ca06440d5828f052a147c27a8267056b101c34286c284cf099c03241ab9aca06ac0c880648357177415a86eb00ca147c15a840b09ea1a140d586118d86101e061840702160f7467b8742856b3d742ee86790a3e0ad474484f50d0a385c3bc451f9aca147c29a8065021e13d4308857d0cda06da308c6850b87115c4c041ab846206ac4d7440b8bba095415c85b3021e1e4a18ec06f093e3b12133c2550279088e2a18da10b7605fe24d83c50e6501962c0806502fe0a546d082670446102c12a8cff04a23b3473483f684cf3d740bfc5810f1a05fa111c3c5017e1cca0bfc267044605fc710850d017e39d2133c22302fe112c2ee87010921088e03284f50b021dcc13382230815099e398817f8b021e34133858102fe0f1418e849b0e650c761e287910a1216c47658d0682ff099c308817f063a1436671879d1c921ab2190c7e108121a7a18ec2551bf905fe12a817e84cf0c842c080650b720c7472a840b04ce204412a822f017e279c13f80af09790c76032877309ea1434111c52d0c5a) (ReplayFast.packedGroup 6 0x17fc6c18355180902d606c8b8c80b309bc6024057801a2e345b380ad03f23014412880b0c25014e04a813a80533d242fb84d0801b2e3400680b7049d00366028c0d000a003417d831901750036014800d1772014c55a80331ad5014e6028c0d005211cc0fc803d10b2040c2fc86370bc6153c599400d801a30340298c07180a00a423981f9000a122402b8ab5020621642fc86a508220f5c068405780663c12006c053180e30140148005072204dc6ca848f001a020c60489a1082e07ac0688103024600cc025832918160dbc04b8db680a700a46b28b8d00a6001402b8b331a4a14dc1708c05005207e44de89bf07f2117c232800b001a12145dc81471815015e170802908e607e45c683f908be119400683411771014e5c6805318120ddc0028227166630141aa8c0d05fe07e447f81410d06105c66a87db177202d4006829d0235014e002822716660b84014847303f22e34029837d0682109c5dc4053981a301417f802908e607e447f868319aa1a943ed8415177204f405a8de480530164095800500520d6c113402980522ad4002805302560ca41968c1100b20e0c1dd8591159a3d4c1494029966600a405a8bb900a60bec0fc86150be6186c0784029825601641c180530052379417d8b3303f218542fa85ff000a2f4c1dd834d0c56015c0dd81c117fa38846d2405998123014095805305f60164193832d181a301c55a8023136e058634385fb10a901666068059006600ec4434059971a302402c805305f604ac1948c070d8e26da02ccb8d00a60bec01481f902c217cc30d87db00b1058655a81f90c2a0edc4438d43166504ae6028c0d1816014c17d8161181e2e34093809706e611dc0fc812b073a24ac34a4161971a302c606847f012e014c17d812b02c22ee405a81371b2a09a408b41619816014c0b08ab5181a11fc17d802903f21f6c0a38625180e1a9c19582f3082a13c460841619816303423f809700a60bec0fc8f490bf61a6409583a4828f069429f412b800a0d341ab82271665014e0298c05181a2ad4090c3190f1102ee1418ab480b3384c5dc402980522ad402c8c0b181a06841eb8c0508fe07e478b8f48805300a4029c005050500a602c80bb00a6301c48282fb18160f5c0028227166600a460240f18fb62e32014c53f00520d5c15c4053920a0bec60583d703f200141958ab5180a39cc0118f49196e089c2fa8c0906a619d402940bb85f6303402c8c0b07ae07e40028c11017624142c8822716660cbc17680cb02421a942fc8615156a39cc23f80f0824307e44de89bf0822104c23b813d09fa303a078c95f196e0d4c27a8888817701644828c0d181607e46028e73065e32dc604834f08fe1c9202cc905076a016460482fb180a0b141eb81f903c62104599802906aa0b6c339867b1abe17ec4db8615180e0ca455a4059920a00141c183ba80ab1cdc2094053858a0b6a01fc03f0f11009e32f8400803b0d5c21a4005800a2ccc04d8ab5003a038c0788b67006e04aa00ec0051666026c04e8bfd0176303c0298c0b037e009c5fd801d039e2172013c1ed036d00760028b33013a2ff405d8c0f024e014c605847b06e6093c042807902c206c41368c0305523512002c0bb181e049c0298c0b08f60dcc0df8085038e0e7434986910d2e17fc31b8147028a01540718027003a00145e98ab5067a2ff410b80588177093c0298c0b180a07e40908ab51e9217cc2fd861b0d3230345c687db177202ec23f84d11b2a3022090c1f9180a06fc0298c0b010a026c5998c0d171a11fc091812116ce00cc14386011af61a8c3ed841117720f5c709428780a623bc60541f983f23032134cc09082e0dbc134833e83f303b45c641c780a6302c1ab8c04837f014c6058c0d03430c446024121925a0362088c3191809014e6068085014a028c04f8b33180a2ad400e831910aa21742fa85ff17fa01e40df805317f606ec4bf40e792ae25542db408b89ea35ba03ac2090b7e2a92028c5670a6a12dc2cf8597069a14d40dd80751b66039c0b981c7039e3b144c6895906d637e419b868f00a2192c306863d0c1e1a341bf80290242022a073c56b0ace15a430840758ace3b8c2d0853500ea27040f340758b42167c2ca85670a6a07e403a81e512b20dac1a88cdd07060294347868d0c9e020c39e860d0c52081431384e90c161324131892080eb016c0fc856b0a6a01d40d080e70c4202a412940e78a6a07e402d80750342167c1b081111966039c054868c8223350c08885950b3e0d8466e8337050e0b24054864b0c1a18a430584a1051a014413188350aad0a1e29c863d13f227fc4fa828713e202a416182fd1e5a26ec3438648834316542cf836119ba350c1698d05128e0d9c24089f913fe1b944fa89bb0992025c0d044819a0a16542cf836119ba13ac2b385930ad213a416485e10a22188452b83e70a0217c47338757029e120471842d3842633ea164c5950b3e0d8466e85670b2615a41a6853909d20b2452b83e705f614042f8875703a6053c71883ff14bd0b2625081d30d0101d669b868f059201d20fcc5350b3e165403f81f9002a24941a583610d1e0b2651186290cce146c34641f98a6a160c0fc82c90ace15a469b868f05a601d4333862905c2288c28d89608593167c1b082c91a0507e62d0859f069a14d40f2895906d60d4419b868f0d1a)) (q (ReplayFast.packedGroup 6 0x3aec552402d803e3cbc032800d00b214e40a7802d001a3cbc0328059029e14e400f8015154a3a5c2e68247052a0fb45628c35033a2f8202cc01500b22a9401e863b042215241ca83f880b33cbc032800d003e08944ed85bb1b420ce201ec03d00b22bfc0cc8bf880b3067c0cd8ab0808f175c10882951d5100f66258acf033a2f9a016cda1044900a61128517122e0abc443401f801a3cbc0328015152e002c71585350ade126c31c8029005a078404e80310a72053c00f8229040a094a018c887041201d42a2820705661ac2016c1cb154900a629a8a97001638ac24d863900ca00940f386fb040200a407b814e8053221c10480750a8a0acc1484015802a3cbc032800d0f890096005877c803f0a6470c4015802a02a43778035130e007c785817702ae00942a4821304a500961c98389065d007e0128045002a02a43778035001a15dc4c385eb1e1612dc2ce85a50b62078c014802d0652011400f83bb070e0fe200fcd1d1c9600d40bb815706523a2402280a902ce0eac4a783f904a6114c13f829b003e235c3ad808b0cae20c200fc01f0afa15fc3e4401f9d12007c0a7887d06b100b62bb800d006a02a43778025008a00542f589871e1612dc2ce85a5005216c40f1832f05da16942d8859d006a006427e8487087e059c66683cd005a0ce4744857d0da100b621f8e8911ae13d435a86d51a1a10fc359897c805317142e5817708da13f439a4025802a00d40238987096e16c40f185a51e1601e44bf85eb01521bbc03d85490146003419784911c921f1427a865f081d007e27a86851b51005605480150a2900760858b76802b0f4400a80a9006a003400e82ef06521fb41fa82530272007c02280f900ba020c4e2853d10260a84102800b0a6a07943b585410abe1124238401f8f960cf412e80130f1e0ab40838812803b004c235400d8b2209642c685db1df60bc2004c10b15110016602800d000a0024599801f181611ec00e8c0903f200a4294400d803e0014605847b012e00746048379001a2d9c17d8c05005a0b141a7839d0d2a19dc7798c0c800b001400e8c09180a007c1bc8127181a023455a8061003a3024602801f06f2049c002808d156a00345b383df058a07e417d83290596301a002cb8d003a3024602800d16ce007c06c8005156a02dc5998a57001a2d9c055801d18120de40fc82fb06520094603400599aa17e46bd863500d607ac0068b67180a00b400f812703f2001401e8041146e0bec1c283bd08e60524153821912722ff200fc01d181200345b38c0d00620ddc1bd8c07182601640318ab5003e21542f9861b0169018e00e8c0900620ddc603836f18160ca46028061801a2d9c60683df003a30240fc8b8d01fe02ac653811b16650166606800d000a0bec0888ab5180a0c5c6088dbf002204ea018cc0d0062044455a801d181203c405d8b32806303a46098061180604946068c0f001a2d9c0028031156a007c047812b03ee37fc09b8059177100c60748c1300c2300c6068c0f003a30240068b67000a26f44df803100c607c40fb8bfd1bfe0b3409b8bd3177202b4044825b1822301425482c50692136433d8618811300345b38c0f01d2304c0028061180600c403181f71bfe04dc5dc80ad024a3034605828b180900c66078395181a00345b381f9012e022404a8c0b16662ff40188dd103b230446a180ff0bda2f4c25f8c0513c212a447283df0e51018e0748c1300c2300c60681251bba17fc345863102822ccc6c9867703f2014c4708bfd18163744608806318090506092800d16ce07e40048e0d00a6050c0dd8bfd054e18ba074c0e9180904ee07f8048825735a442a411b86aa3602074c01d181230340308c03024a07fc0468ab5001a2d9c07480f1166602241aa8f4f1bb903c617d8a5681d330340308c03024a07fc0468ab5001a2d9c1ef8c0f01d2025c044809518162ccc5fe80311ba2076460880630ce6357c1808c0706521b641ae8bd3097e0fbc42f4063803a3024162800d16ce0f7c01684d905b612a41a6806317a503a600e8c09024a07fc0468ab5058a00345b383df005a364c33b82db069a0d544af8b32811b0c640478d6910b10186607800500c224246094061981e04e4002808d070e271400e8061181102366068c0b181e0074604800d16ce02346038c05069e03c41a78ef4811b00144848c13027200746048391138a018628d8bfa80af105c1a5405585fa0dc4012cd870c4a1a1c47f401d804a2ccc02a803101d2303c606800d16ce07e4002806106b6302c602831108ee0f7c208800d16ce0074350405581d2303c0128b33181a2ad404680570122302c5fe835b14fe018c603830d001a2d9c0fc813d180a0f7c02a8ef881d3046c0068b6701d2303208dc11b00223a6a08dc0251666001403040f18cee1a541c640e9980a23941ef87a080af2ad4049808c804b30340068b6703f200940048c0f0706015c5dc842b180a0f7c5c680ab1c4a360202bc05718190096078800d16ce009460681f9000a0224093847911f600240a2834d0c6a30146c78ef9180e0ca407440f1956a021c04640e987160ee2046cc0d156a00345b3801f03f2301418c80410be6007630d80e9171900266058c0500120c446064009981630140fc800d16ce303447786010c2e02341ef88250012007205dcb8d016f00345b380d90c3a) (ReplayFast.packedGroup 6 0x2c6b2801d06261e2200ec3b5050205a400e40a18092020c520809d0946092a04ec049010615e406c408380160094037805b0c1101b603680c280df01bc0248d11017e2902037c0491a22290424f83c51306016c0058579132626840f180150b4e01bc05d817f05760f1c07a406f9326241403780491a22290424f83c5130614d402d800b0c72030c1e38cd9051e0972037c0491a220f144c1857908b901b600782bc80b701241e281e31326169c2cf858d1d5629040ac83cb00b6119c183405b93060aac12540498ade08d40248e1b00b6078c2d381ef1325016e02d856f009214d425b8e1b19c6142417a87ec80b715bc0248e1b046a08cc4c983c7019d012611a8233046215ac00583c50af224144c983e704fa16c406140278a0a1642012cca70142012200fc30b0f11007629b81e90ab6016c4e24015802a064400e85d7052a36842768211003e0954128401f803a005414a81910bae36842a185bb003e16d415d401f803a0a542eb801503221dc40a4801f1946078c1f182950bae13b414b89af1b4208442a185bb057616cc25e8e35004a019432f8363059d009621f8e87026a1664667865d045e09040b587ce803b00540128ca304ba007401384bd0a4a16c429981e300ca093421f822d026a333a013c01503220094651825d003a127c036871b0b9a169c0f180d1004d007601280150322328c13f829f003a14d41e98ec500dd007600f84eb04ba0074482843f013a02cc3318e81027e1bda00ec22500ca00741f6809d17c21104301406f801612c2012c0150322009404180b10b4a12f40378cc6816300540c88025010601bc2e74083959a0fdc25e85710b4a0742037c015032200940378459003e328c1708cdd064e0cac1f8811b010612f430885250a6608b42cc80650cba08ec0b588048107007c2758ca3092615bc0e882530b4e06041df80651d12235c36685990d7a1974266855502b901be005806f0a6a15bc0a24025875e00540c88ca30aee0a7c15082a301061524022801f09d6009419882ed0172171c1f880b10416050c11240b9998e1c146da40b1853e0a8413f85930aee171c1f8820b1e4602e40588143801614d41e984b0817317f439940b18236027407e80c11aba21a474083ff059d027674383ed028632b475f4025802a0ebc15182a10106007c22c827f19460c9c1d3876d013e0fdc1fc8ce300ca00941e08453087e3a1c1f68cad0d51009e0a8835f0dfd00560138295002a328c1198153049e09742bb8593199a055c05c81a0802b164c2bb8ca302ae009c14a8197053e06840a3886b0546045404e801508d21d9c0d58f54813b0a546518e7f0a66027414a825d05460a841d3829f04ce3b14780846d0162004401c82e8816305dc3b78a8d0e110056013829f0b2615dc6518157052a065c0d0814710d609fc00a85d5016215c41768eb3068e0fea00ac43f02ce05d412e8e89002a050c275835f1c1d068601382a305420ebc041804501f9065e0ab802705460a8414f82950b2615dc01d826b032e0fd41fb845909ba0bb402287ed0ae612cc19a83a70b8e12d4133838e832f055c01382951946164c2bb814709c1055e01382951946164c2bb8993078a333405383c70ed202720a3c16701ea10fc0a38e87026a1afa0a3c4f50b8604664348e5d0cc503d624d817504ba0faa013c0270966126c24f856f0ada059c65183f504a611642378d1313da1c6c05485cd09ce0cd42d3863304be00e44c38119073e0304120865d0dbe1f1427a85850afa1f02013c147001e00d401d899301ea36841f187851946059c2bb80a70e363184721822d02ae009c3a088b1047e22f20abc22d09ea197c69040f58076264c0ba8167194603d427a819704ba093432f8156832f00ec01a80fc81eb089401d803507da03f412e8c33185a2db456283df01ea1cba0abc5890daa1954116823a828f051c17683cf07ed054609a840116e905262a185d70cf9051e2c9857710d61fb400c815304a50516087825282870fb43668cad0b7a0bac3e940a785e6029a0a0c035066104ee0a98380827305bc0b587e2826f0c7c3c44131861a1e22095c7cb103a07a2093c16f1cb1046e21b83e7087d044619d80f2820f1abc7c340ff969620aa07dc16f048205441f2865a81e3036c03240e98d6e05bc2ac4053824a014a06cc3cf0e1902ee6b281b8816f158411140a7814e064205ac2d50f1101462cd8050815f329c158804e815b04c45a5409d84ba123204acee100c90036280800c811f2afc60c819917b5023661b8bf303322b6a045c16f02d61ffa018c16f0061022600d89ac80eb10b464f406b89ea1612031c5770cd1018656d8193186d01767758ada80b3087c21440478a2200f6142840a806305ac38840298f7a1d443e2855109ea1f1200ec8490fee06a44164015803a00a4002800d0dde13d446b84c7098a00541db819715a62b6c17785ba805b055c127401d8052005400f8eed049e3c2c119881f02ee16c401d80fb03c60072014c66f003e005468c89e9005212dc2d88535015e078c48681c5151a130c0858b6c8053007c68c8b54803f064400f8f2f00ca00540068029005a10dc0f1887c805315dc2ca83cd005200c42a282091b3a00f2018c3cd0b2a11a402c82250062011c70c4059954a116c01e40298a72053c68f84690b4a174425c8029093e)))) (q (q (ReplayFast.packedGroup 6 0x8679f8007821a001c0b289ac800f0244010810d01de0424017800705f621542f98d5f020e000c0cc818f1371001e0868021000e02440778109005e0bec12388550be6357c50882e7141d041e17d89a505ce268a077c021021a03bc04883271366000c0cc8a0681df008419984c104e502462ba85771222140c08380218aee15d428581571221001e0a784c1021a042408b82fb000e23a44d289ad005e268c0928003133a024402080ef12b9001e08b82fb0212053c2608003004223cc48888f9120223f4161818d11da135448a837f05ca363c00188f3000e04bc47140218212000c010819913ed00860a78109022e05940018333004206644f9402180420bec2608003058606640c789b909aa282c1bf816105c90596001890b0332280208bc1090aee15d413b8789022e240417f88fc822f1e2418c830d147504260a781170aee15d40844117922229b417981170f11057600d80e682af1e2408b8a6c829f000c1398a0712220434075c199136500be07588fd005e23a2086c14f0aee15d4794814f021a0bcc2758332829f04342d685af0b4616ac0a783271222055c0738003140e15dc7998159832627420abc10d029e0c9c559414f821a053c19941518ab605e20a7c5750aee140c0a4c107021b03243c481431222045c08641438aee15d410e41258be6357c173411786460c64521410d947e0c6c53640eb804600844d140e592ea29744e58a2f1496254c04b81fb06e23382070ca2f048e286a06fc4e51e5102162ba88928007000c04285651baa093a001c0030ac6037c26b83f681bf060404282a7042a15d408682af04aa038451a897b024a03943a080df009235ec36d86350c8e194c0d140e58b5a16bc2d185ab01d60394488882301cd03862ba80030aee158c070410d800615dc2ba85631442038630f821c810b159404282050219021600189390d92041c2ba85770f12142c10e8a65123e2442001c5770aea140c001406d8b5a168c45040038aee15d4794808514420abc00185a301c22f9403640e1810a000c0708a21055e168c76d811700d903862bb85750bc902162bb85751e5237cc510825d01c625ec0a4812301be33542fc8085040e038436481b50286244449a82fb0c2902162d18a750b9a172c2578247084213744e88a65010a07f41ba822a829315d42bb8f29000601b62ba8545029e29d2001c579002a15dc27a854514ea1d5c03687191366000c0a380490daa1adc3608195092a069c2d685ab0a76149c2918895066e05c41b481cb100d051e29d88d4800715dc46784f5034e15e400a854514ea1d5c2d685ab00921b5435b86c1135225cc447833700060da2036c579002a13d42a28a750f8213d44f28579002a15dc29d851111aa012436a86b700d905162ee893c82872994488891f0f1103de1128be0802b04fc0a280f70286005414f823104a627b473d84e70b5208447544015827e00542c080490daa195421f86b50a4a1d8c5a581671c7903de02486d30daa050c09f843f0f3e1eec24c857d0d6a1d3422c87a90786157407b8760828704fc0a180490daa195424d843f0d6a1494295875101ea1d8c3958b4a8287050c3de414589ea10fc16c414380921b5409f843f0a4e1ad2066c403019904fe02486d50caa2924255813d02ce046c51686b482372d2c1ee409d8b02019404e8e2a822f173c1ca85cc81eb018c24d82310b2e15dc08b83a280a704940f880530c6e181a06cc5931cf9029e74485c280c705cc0b24051889a0144031406b9b4e01260538d6509ea343406c88cb0092029c27a85890812129c3c4404981b2029c00e83c50af213d42c4806b0afa343440188c70092102420688d110da1cfc0788d11132633341e340d989ea162405380d901e2059c00a8905003a116411083210b850366053805b803a016a053c0d901ea13d42c4811b014e10f208dc4f50b12036421f813f07fe046c460413f887e22a408dc4f505b103d607a806b145601ac2be84f50ca2162206cc0d901eb01ac2be84f51a1a236427a85891a1a03d4217411782ea3b8c032410785e63d0207ac0f5014e13d468686e71d8503d605384f51a1a2352053ceef09ea1624035857d1a1a160407a80a701ea13d468681070dd222fc21d88b2820f03d4035857d09ea343446c80f509ea16246868581020e149445984030f1228c401441078bd233b407a84f500d615546868e83100d03d60358a2b09ea16242c0843d002a00a206cca2b00d5029e39c86b30fde029c0248531118601243fc40cd8812228a065cbc11832098c61540c3879e0bb41f940bb8ba6164c2ba810680b3110c2da80588173118c30286f081670c143c440b185fe1e22050c037083902767708502810710143c4406d89de269a02dc5810051012627a8550806f379c0f44025822e006411c8f36803b0074012803b132500961e285791a2201bc45d801d920a0074024800b078a15e44c983e7019a16c42cf874501b2058c065401d878a0f9c00e8993120a01bc024800b078a15e42d8859f088e29040368237094e0364252401d93261914037805b0092002c1e28579003a003c00880370b0e1bec0bd8e75094a338c6e98eed04a61e3c12e401d80de01241e285790106290404e801d02be12946e983f6803b02740248083001600941298ce301420124520806f094a0bdc1e2857919a2) (q (ReplayFast.packedGroup 6 0x3fa035c5b90029017e00d806f008d006e00a80470036017c032c0f50b71017e00a801b135e08c40d6401b80ca012436a8003087e006c023865510422d2c6788167021604b400a804700be0272032c0470006005402486d50caa10fc72e8763169622940b38751025a0274384805f84aa02da02dc0130199014674586b4807b1d543a58e630e9d00560018047007a0054035806f087d00560008047000600f402880150f8d014613c80f50f8e16042cb85df00921b4c65084f500a238c4064405188ae1f042f38e630f5500f601e852b0ea100f627a80510006385c01e843f00b6088201ec0030079014600087c6807b241421f400380021f1c27a857b007a1ba40018e890d3636a2001c6e9007a011c299844d0006014403983ad077e25dc01c805f19ba01e403b876480a300f4001844d008e14cc37487ab120a11d4028843b00da046415a80fc80a313d402840038dd2011c2c080030e0501464348a4d1c2d00f627a80470a6a00f40288065012610dc22b8e1680cb011c01e805100ca059c29a827b013213d468686d50caa046c03281670d36170a01ec0a7007a00563b184f51a1a1b54330822f002a1dda01ec047014e13d468686d50caa00f43b180d90f4100f62bd84f51b52343436a86610eee1d8c67b8ec9007a23c41ed851904c9029e023823104f213d407a80c304e21f0429d8d4d1949016e023806f063a03c2023c2610f7900560238eb680030054000805a805300740144001802a0074000801501e2059c18e87ab027e13d40eb80a68003005407883c9007600741e2800081b7160418e813d01b600a206ccb4b02ce03c2036c43b00d50096212806d0049033611a8ebc8193329413f850e818714d413c823102e606bc41e89af021d030637487aa817310ec73540af9c16118c37880b901860fe40948488815703f407984c280e301c419887888003000406c40a38002143204dc00109f9026600084448127000416e409180022022044c0011e3d02160008f2280db00044b840558002057a029c00102c501160008942805f0004666402b800215ca00dc8690d69001e16b87888007025428e856d093a34ca000c01b000616b42bb85af0b4615d42bc85ab0ac6000406880070c3e0112003c02b000d000600d80070ac6352c003805301f2000400d85770ac215d401788811e51014e036801a808b3ca40ae401b8aee15d4064821d010a001c00d8547005f000c2d685af0b4616ac0ae401b8f12000c2bb857501920874521831114c9000e2bb85750006136c064800385f600045378003140207cc4ba80070aee15842ba801b06560cb45258a3f14ba026428184c109d20f5409780e0803715d453685771e5200040018a0114da001c2b084e30152066c4d640018ac60fd400385ab0b5e00042bb8179006a258c0018037013602a42b2890904a50006017801b00a6011401780c10002001c00185770b5e15d42d589ad14da0cb41958a5d149628fc2ee81e903c2026c3e5820d01c625d409180ab00aa29ac48480e509aa17ba029c02f008a006c2bb8575135a28fc25488d2805f000400385631a9615e401780d10b56000c2d7805303d201142bb85750289014e01787cb000d00be0178007000616b42d785a30b5603e449e89450336039a000c007000616bc2d580530aa60002029c89f000d00060038a57000e00bc02980f9008a02440008089008a15dc2ba85dc8003000c49e894503860002048c5750ea5014e022802f000e000c2bb85af0aea15e42d5821f194e07a409a80a3028901162bc80150a72014c229809109ea1be421980530122024c0178255000e011429c845309ea1be42bc801512121dec00d8003145e0aa450040938f1213e4048801b000e000c2bb8575140229b4283889f09aa26b40c689ca812300bc00385ad0aee16bc2d185750b5602443c4809301f2254c20180af0a16039a057c5770af213cc4544093800e16b42d5821f015e04f2048c4f5005e028c00385ad0b5e168c2d585631a96039a029c0070ac6024c69e802f0146024c0488579002a14e400180cd01be03ac5008a6b14ba02641b98d71114603143dc80530e3d03ae2bc83df14c2228a06fc0a3000e16b42d785a30b56158c1f984f50656039a066ca3f0036252a051c0070af203e40684093812215e43c480cd012628fc2bc80cd0aee29746b888a305ae1ec2049c093000d02462d685a3091500be017806d87b23d14510402f80da001c0488a210126285c0518a11005e286a051ca170f120bf45074093814611f2048c789141e0c5c50d406d9472001c2bb85610aea021419683291442037c042821100da0eca042c5770aea142c2ba8577048900be003832b141e00861888788800f052400380030aee15d42818f29122205645034007800615dc2ba80070a063ca44f68911140e03ac00185770b5e16ac0a98150800f3d040178021000e15dc26b84df1222299453a8199144226cc36e813b048e290c49a8a3512f60d5c09781d2805f008426080070006281c4fe88f309ae135404989f714160c244f5824713de25940ff812f07aa27ca010c007000616b42bb85ab005e27f4042813b13e60dac0108926810b000c01788f3033a2672017c19f000e241c2d685770b56066c474813b06d6237c47e802186ae13d40424007805e001c275833305e60082017c143000d) (ReplayFast.packedGroup 6 0x18c071843f0096034c05580f30cc632b404d40298a8a036c000804100520754046877f011e1d5c01881bd00da1fd201bc025001e012c0384031800204dc56240258032003c0188025002e1fb401b8185049d00de06d80330a4100c60118019001e0096075804c803f1ed402387948033007400f80250a0a01ec00b8013001e006401282f900e200c406a804101d600aa018c00f0026261c03d80770b4a169c2d480bd097a033467280751d19007e0128017003d006600b8019004a007a00cc07b002e009417c801900e100ae07987088033004c00b800f004a14144c38031003a00cc07580d3003213ac03d82f9014a027c1da80af023200dc25e8167022200aa018c02500f6005c00c82f90a41006600780170fda01ec0128013007a03dc49280310032014c017883d0a0900c603b8013018201ac007801d01f2034c05e84eb00f6005c01282f900f215b4018848b056e02846ec84890b620d0c04f8505006e12f40b3802b007e0364022810b151d011604180b1025203ba018c01700f6009417c8031090601c2018c0f9001e004c00e80d301e601e4012807b002e0be401e80f71dca344c27580fb014a027c0ef802b02d61bf2015c0870e2a04d407780ad01e2025461f402581da004c0078425002e1fb40c48067014a027c07e83e9005602e401280f70066011427485c907f1009600e83b1087e062400780170fda0264275801300ee093c07580d3004a044401840b980ca007404c84eb0026003c03b8017076a00f407c80f701a6044405c80be81fb062400780170fda094a033c189001e005c3f680ed00e2093c0a080fd04a603dc03b80170026003c012808700cd03f600780170fda062412780ed00e203f40a0c593008903f6009801d001e03540798189002e1fb412980ed01ce144c21f80fd013213ac03b80f7017f0094018c031017d01262978048827f05e442e40f18162048456440ef958e30ec0988c3c81db03bc03d80790a96108a064c8711195011626980f101da0bdc1218044815f14cc28240a7814e032201ec0af007902ae05380aa8007029c001413d86da00f205dc0bb007904ee750803c81af029c06b405980b200f206ec0a701b904d605384c2825f029c203412d814e1142094c0a7099504960538df282473a1401e411d814e106208dc2d1007904660538266822f029c3b64113814e0732087c30f007904360538dca8213029c3644107814e36ea080c0a7195103fe0538d0a81fb3cc401e40fb9e0e00f207cca51007903de053884481eb221401e40f19cf200f2077ce0b007903b6702803c81d7096401e40e78b1600f205ec5d90079028e053883e813b029c152409b814e1c5a04cc4fb0079022627f803c810f029c11240558a0200f2020ccc1007900e60538846804f163401e401980aa0062006c00d0079006e04180070131004677d803c800300045f6816f007a004437a80230a0213fc013801b18cd009e01e80110dea008c27f85448047164401e4001807a1bd40518c6501120fe400e801101463194013832b18a62b540008e1318c6039c5b9810107be1cb2000c0230022318c073803900762d145b9808707be01044e68000811300f40088cc10b4e16946318e09003a14040138a1901ce36c462e809d01360fc4629836102fa022401c813316e60d4c391409d82f206ec0138011143231640a08377058e05f404e814b02aa054c017867f183e001405e8d9f03ea1c9a051c52d0079009e01e8591007a009c5f680110a021bd4256854518ce05bc00d402d814e043a013c03d002214046fb8275004e00640a9802c804f00440138c63178e010c01c803b15aa314c5a28b73010e09ba019c6f50079009e06d80e0802300f405380111d0a33042d285a9004e295c00a851f007a029c0088e85004e33042d285a9002a2fb452b8e0918c6089438e80a300da00743f54015802a05e2013c02718c500466318011004f2b540908c52802300cc0758011007a33042d2807b05f23b1c0134033807a03ac00e8c630dea38242c886ed0e92319c3ab806d1c61004601e80eb003a318c37a804b18a600440198a7316e6319c1ef875681d7316463180b118a5039e63180ed1741039605380dd01ed038e01e800d04b23aac2d28e8503ba02dc1f040e1814e0bc206fc00701f5036e704803c81b32bc4575841f153d033e02387f4819b3a541da40cb95ae315404a8c5a8193089426180cb0e29030e2ad815303a902fe24b873a814f163c01e402997de04dc554401d807a170400e803d058200a427d81dd03c6264c2d880cf017e2952014c03d04ae163200ec01d03c6169c21b844f0052163427580a702260d92053c1e3089600a42c785a71d560d12051cb451862070c5f640a1889a0ea2020c2fb0081000617d8000813b0bec1714099864a1e2204ac3030f11024e184878880e70c543c4406f89ee1e22036c3fd0f1101ae20b811c80cb0f343d54045808a028a031c0630185017e107808480a3295c0ed404990561c7432b404787361e22000c001082500f600087c48037051c467401594ae1b6405040039002086c42640018002000c00d8047007a126c04a8167002a019403780490daa195427a831d01fe1eac21c80511c2e2d2c267403d8036011c037801b01b61eac02486d31942000c000805f007a01ac02486d50caa1b5c295892902d6))) (q (q (ReplayFast.packedGroup 5 0x9c00080410b4a036c01a8029070a0ef404f801903b605f401d810501c100d606d8027000201042d385a50063048c02980298052032a00fc0410b4e169401180db14ae3c240008183003d008602085a50046169c06d8f09003a00840bc8035001205da010c01d01b601042d280230b4e3c240008021008e033c0188039043630b2010c0db0082169401185a71e12000452b8183007a048c063813900422fa201ec0db0082169401185a71e12000452b81830066151403a803c806f114c22a847700ca000419383f2805f00cc021400b806600bc01b802b024a04b40438041001616940218d571505010e1288e57021900de01980a1003a22cc01b81230086235201bc03301b6232c017811d000221c402085a70b4a0284080802711b200dc0838396805f00cc01780230112010405e801d0246235402288b30087001c62a402f80662364011805d00c601b402a808b0086287406386cf072e00d40be8213116a00ba021c06d00aa01ec031805d010201f403c808d008216942d4812b0086023c0ea89c504a1023e13a863e811b01b402a803300c621746fb809501b602344828de5020a03fa045c06d0066018c19583270d9e024c000406d80c601740408079011e019c009800101b60ef2031c05d042227b404080790066036c0c380410b4a16a403683bd00c6000406e8027015218e2036c5a90b4a0154061807a80c700cc61b806d18650176019805d00e2344c06d802300c6037461b8c3317c2022c02a806d91960074036875680bb008c02e808f01b6007421f803300aa13ac16c88d4811f023c06380a18066007406d8044811f295c019868f0002036c02081830191017603186cf076e023c02e40958066024e06d8640811f00cc06d80410b4a169c3208001064e014a02ec00500ba0182046c0330002045c1da86330056106c087807b00e200140118327065a018446c805d80ba132465a407b806605e404580e480eb225429d888e80e727b4611407193da344c0ea8040805702240114015808216a42d280230112048c00a802b0d9e135c62d40159866295c00a8bef03d201ae0b7812e80cf1b3c33280c680c700cc2a24053870a2664066404b8a4232fc1fc4045919601b4459403d98d2008462b403793320d82018c0b5008e228a015c0b301262b5a014c02915a604846274029816204c4568402780262b5c0398c548027008409b8ad080130094007804b093e004c0148a97004e04ec25d80870b4a0a240044029801e005c3f68037004a012c009809905f202ec040812d0062094c538815b005203ac069804b005500c601b800f002e1fb405d82f908c20094009827f01ae) (ReplayFast.packedGroup 4 0x20c50680c08003002c00280410b52166c01980171dfa0064000802b010a15c4009824c8003007c004812302f20002004c019002e3bf40058005008216a42cd802301b60074019818b0a0a00940048cbf00263b3a000c01f002e036c01980150096000200ac123010e00540598c2f00d62faa00fc019000a01042d485a500460084044801f021202a402840219a2600b200fc017005100660a680178046001426b805b13da061400580410b52166c2d280330026046c10180170186015401a4017800a01042cd802309ae00cc2d4800b00b6004c08d89ed1cda0614005801d00d2045408180a6802727b4107805f049202740328f1919b5002e00280410b52166c2d2803301b6007421f8023001601f403f81250026135c5388d8d030a02442a689ed010a01c405b84bd002e391c032850500ae01243bf803700e5004e4318430800b0064092811f00fe01f401184eb0066036c00e8005002600ac087854d003e1b3c03081fd0042000419382de8043025c23f83751146231446082bf0741007e00c801300460cac4318ee48027006409280770082169406d828100ce00040098a57004219940ed40198032007c011832b05bd007e00c810f005e217413a80db01c2093c09987ec803300bc02085a70b4a036c00f802700020064018813e8033)) (q (ReplayFast.packedGroup 3 0x14384400f807e006a006c01d087e0014004c01d0f42007408580088007001400180130f79000e3848003003a003404187a08007007400580030a6a0034384803f01c201640688a8f018a003a001c01d0ea2001400140138026003a000c0010015004e002823d09de05bc0938d5480230224005400f803a1e82005c00500220382004c06f01bd00060738000800b03ac000400381a206ec08580030e120384043821b000a05e46d68b60800b06ec09e803f1516295c026804f043e072400780790365000e04d811301a2042c0dd816b0482196435d800501ea04f4043817916c2000c0b6812e800b090432d869d0146) (ReplayFast.packedGroup 1 0x801100050006000800b0132000e00187c08003001400e87bd00021a1400440018f7a000400e800d0a260e643d0800b09d6001c0748689001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25574 : (runProg 6 (evenMask 217) (s25574,get4 s25574 0) p25574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h56 h64 h75 h78 h84 h90 h91 h98 h107 h108 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4109 u14 14) u56 56) u78 78) u120 120)
  have u67 := (R (R (R (R Z4110 u14 14) u56 56) u78 78) u120 120)
  have u5 := (R (R (R (R Z4111 u14 14) u56 56) u78 78) u120 120)
  have u69 := (R (R (R (R Z4112 u14 14) u56 56) u78 78) u120 120)
  have u20 := (R (R (R (R (R Z4918 u14 14) u56 56) u78 78) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4949 u14 14) u56 56) u78 78) u90 90) u120 120)
  have u53 := (R (R (R (R (R Z5051 u14 14) u56 56) u78 78) u117 117) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s25574 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5304 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1158 71),(R Z6518 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2255,Z7586,Z2255,Z2255⟩,Z3375⟩,⟨⟨(R u71 Z332 71),Z5725,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1555,(R Z6727 u108 108),Z1555,Z1555⟩,⟨(R Z2475 u64 64),(R Z7811 u98 98),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3645⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z6002,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1821,(R Z6884 u75 75),Z1821,Z1821⟩,Z2706,(R (R Z4741 u14 14) u78 78)⟩,⟨⟨Z917,Z6240,Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z7169 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3071,(R (R Z4994 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5548 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1222,(R Z6562 u28 28),Z1222,Z1222⟩,⟨Z2313,(R (R Z7648 u28 28) u108 108),Z2313,Z2313⟩,Z3427⟩,⟨⟨(R u71 Z366 71),Z5769,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1597 91),(R Z6775 u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2547 121),Z3725⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z6048,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1837,(R Z6901 u75 75),Z1837,Z1837⟩,(R (R u53 Z2741 53) u61 61),Z4848⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z6364 u28 28),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z2054 u56 56),(R (R Z7252 u28 28) u75 75),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 Z3199 126),(R (R (R (R Z5018 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5625,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6620 u98 98),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2362 62),Z7717,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3505⟩,⟨⟨Z440,(R (R Z5840 u56 56) u120 120),Z440,Z440⟩,⟨Z1659,(R Z6821 u98 98),Z1659,Z1659⟩,Z2613,Z3803⟩,⟨⟨(R u16 Z778 16),Z6120,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1902,(R (R Z6993 u28 28) u98 98),Z1902,Z1902⟩,(R Z2850 u56 56),(R (R Z4901 u56 56) u120 120)⟩,⟨⟨Z1082,Z6416,Z1082,Z1082⟩,⟨Z2083,(R Z7343 u28 28),Z2083,Z2083⟩,(R (R Z3232 u61 61) u64 64),(R (R (R (R Z5048 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z5669 u56 56) u120 120),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1459,Z6678,Z1459,Z1459⟩,⟨(R u107 Z2432 107),(R Z7756 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3591⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),Z5956,(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨Z1765,(R Z6856 u98 98),Z1765,Z1765⟩,(R Z2660 u123 123),Z3866⟩,⟨⟨(R u65 Z854 65),(R Z6184 u75 75),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1971 u98 98),Z7084,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u121 Z2951 121),(R (R Z4973 u14 14) u78 78)⟩,⟨⟨Z1124,Z6476,Z1124,Z1124⟩,⟨(R Z2157 u58 58),(R Z7512 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3318,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5312,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1167 71),Z6528,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2259,(R Z7591 u28 28),Z2259,Z2259⟩,Z3384⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z5736,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1574 u27 27),Z6735,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z7828 u108 108),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3653⟩,⟨⟨Z615,Z6012,Z615,Z615⟩,⟨Z1825,Z6889,Z1825,Z1825⟩,(R (R Z2717 u84 84) u120 120),(R (R (R (R Z4748 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u91 Z958 91),(R Z6256 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2013 71),(R (R Z7211 u75 75) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R (R Z4999 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5565,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6576,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2334,(R Z7684 u108 108),Z2334,Z2334⟩,Z3443⟩,⟨⟨Z387,(R (R Z5776 u56 56) u120 120),Z387,Z387⟩,⟨(R u16 Z1614 16),(R Z6796 u28 28),(R u16 Z1614 16),(R u16 Z1614 16)⟩,Z2576,Z3733⟩,⟨⟨(R u7 Z716 7),Z6060,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1851,(R Z6916 u75 75),Z1851,Z1851⟩,(R u62 (R u53 Z2780 53) 62),Z4862⟩,⟨⟨(R u53 Z1032 53),Z6382,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2058,(R Z7260 u75 75),Z2058,Z2058⟩,(R u126 Z3203 126),(R (R Z5030 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5636,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u91 Z1378 91),Z6636,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2382 126),(R Z7729 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3517⟩,⟨⟨(R Z462 u14 14),(R (R Z5850 u56 56) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1698 65),Z6832,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2632,Z3824⟩,⟨⟨(R u16 Z783 16),Z6136,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7005 u108 108),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R Z2874 u117 117) u120 120),(R (R Z4929 u14 14) u78 78)⟩,⟨⟨Z1104,Z6432,Z1104,Z1104⟩,⟨(R u121 Z2117 121),(R (R Z7358 u28 28) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3257,(R (R Z5056 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5691,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6688,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2439 107),(R (R Z7765 u28 28) u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3613⟩,⟨⟨Z550,Z5974,Z550,Z550⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z6862 u98 98),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R Z2665 u123 123),Z3875⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R Z6196 u28 28) u75 75),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R Z1975 u98 98),Z7105,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u121 Z2959 121),(R (R Z4979 u14 14) u78 78)⟩,⟨⟨Z1128,Z6492,Z1128,Z1128⟩,⟨(R Z2185 u108 108),(R (R Z7523 u28 28) u98 98),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3323,Z5270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5522,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1174 71),(R Z6542 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2264 u43 43),(R Z7595 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3390⟩,⟨⟨(R u7 Z340 7),Z5746,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1583,Z6746,Z1583,Z1583⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z7839 u108 108),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3689⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z6022,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,⟨Z1829,(R Z6893 u98 98),Z1829,Z1829⟩,(R u53 Z2723 53),Z4778⟩,⟨⟨(R u20 Z974 20),Z6272,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2021 71),(R Z7239 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3121 u108 108) u123 123),(R (R Z5005 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5580,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6588 u108 108),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2344,(R Z7692 u28 28),Z2344,Z2344⟩,Z3469⟩,⟨⟨(R u1 Z404 1),(R (R Z5786 u56 56) u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1643,Z6805,Z1643,Z1643⟩,(R Z2584 u58 58),Z3757⟩,⟨⟨(R u7 Z723 7),Z6084,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1866 u98 98) u108 108),Z6960,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u62 Z2792 62),Z4867⟩,⟨⟨(R Z1070 u69 69),Z6392,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2071,(R (R Z7270 u75 75) u98 98),Z2071,Z2071⟩,(R u126 Z3207 126),(R (R Z5036 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z5651 u56 56) u120 120),Z247,Z247⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),Z6652,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨(R Z2396 u78 78),(R (R Z7742 u28 28) u98 98),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3550⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5856,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u65 Z1704 65),(R (R Z6840 u28 28) u98 98),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2643,Z3854⟩,⟨⟨(R u1 Z823 1),Z6152,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1926,Z7036,Z1926,Z1926⟩,(R u57 Z2939 57),(R (R (R (R Z4934 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1110,Z6442,Z1110,Z1110⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7490,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R Z3263 u123 123),(R (R Z5244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5706 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1495,(R Z6700 u108 108),Z1495,Z1495⟩,⟨Z2451,(R Z7792 u108 108),Z2451,Z2451⟩,Z3620⟩,⟨⟨(R u16 Z557 16),Z5984,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1797,Z6866,Z1797,Z1797⟩,(R u20 Z2675 20),Z3879⟩,⟨⟨(R u26 Z882 26),(R Z6212 u75 75),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1984 7),Z7126,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2963 121),(R (R Z4984 u14 14) u78 78)⟩,⟨⟨(R u7 Z1137 7),Z6500,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2226 107),(R Z7529 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3341,Z5287⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5537,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u20 Z1187 20),(R Z6552 u28 28),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2299,(R Z7633 u28 28),Z2299,Z2299⟩,Z3420⟩,⟨⟨(R u7 Z344 7),Z5763,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1589,(R (R Z6760 u75 75) u108 108),Z1589,Z1589⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7850 u108 108),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3696⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z6030,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1833,(R Z6897 u108 108),Z1833,Z1833⟩,(R u53 Z2732 53),Z4839⟩,⟨⟨(R u20 Z982 20),Z6352,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2030,(R Z7243 u75 75),Z2030,Z2030⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5011 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5598,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1280 121),Z6600,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2351 62),Z7704,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3473⟩,⟨⟨(R u65 Z422 65),Z5822,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1655 u80 80),Z6816,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2608,Z3778⟩,⟨⟨(R u71 Z751 71),(R Z6104 u75 75),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u53 Z1879 53),(R Z6978 u108 108),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2825,Z4887⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z6406,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z2079 u120 120),(R Z7322 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3211,(R (R Z5041 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),(R (R Z5660 u56 56) u120 120),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,⟨(R u91 Z1430 91),Z6668,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2423 u43 43),(R Z7749 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3568⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R Z5867 u56 56) u120 120),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z1729,(R Z6846 u28 28),Z1729,Z1729⟩,Z2651,Z3861⟩,⟨⟨(R u65 Z847 65),Z6168,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1953,(R (R Z7049 u75 75) u108 108),Z1953,Z1953⟩,(R u57 Z2946 57),(R (R Z4968 u14 14) u78 78)⟩,⟨⟨Z1118,Z6460,Z1118,Z1118⟩,⟨Z2140,Z7500,Z2140,Z2140⟩,(R u126 Z3302 126),Z5251⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5712,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1535 126),Z6713,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u16 Z2461 16),(R (R Z7799 u98 98) u108 108),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3637⟩,⟨⟨Z586,Z5994,Z586,Z586⟩,⟨(R Z1814 u67 67),Z6877,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u20 Z2686 20),Z3883⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6224 u75 75),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z7141 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4989 u14 14) u78 78)⟩,⟨⟨(R u7 Z1145 7),Z6508,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),Z7566,(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,Z3355,Z5297⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5306,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1161 71),(R Z6520 u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2256,(R Z7588 u28 28),Z2256,Z2256⟩,Z3376⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5727,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1556,Z6729,Z1556,Z1556⟩,⟨Z2482,(R (R Z7813 u98 98) u108 108),Z2482,Z2482⟩,Z3647⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z6004,(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨Z1822,Z6885,Z1822,Z1822⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4743 u14 14) u78 78)⟩,⟨⟨(R u20 Z924 20),Z6244,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2007 71),(R Z7174 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4995 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5559,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1229 u84 84),(R Z6564 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2316 u61 61),(R Z7649 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3428⟩,⟨⟨(R u71 Z367 71),(R (R Z5771 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1598 91),Z6778,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2548 121),Z3727⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z6052,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1838,(R Z6905 u75 75),Z1838,Z1838⟩,(R (R u53 Z2744 53) u61 61),Z4849⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R Z6370 u98 98),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z2055 u56 56),(R (R (R Z7253 u28 28) u75 75) u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3200 126),(R (R Z5019 u14 14) u78 78)⟩⟩,⟨⟨⟨Z182,(R (R Z5629 u56 56) u120 120),Z182,Z182⟩,⟨(R u91 Z1368 91),(R Z6622 u98 98),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u62 Z2365 62),(R Z7719 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3508⟩,⟨⟨(R u26 Z450 26),Z5842,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u1 Z1663 1),Z6824,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2619,Z3806⟩,⟨⟨(R u16 (R Z779 u14 14) 16),Z6124,(R u16 (R Z779 u14 14) 16),(R u16 (R Z779 u14 14) 16)⟩,⟨(R Z1919 u69 69),(R Z6995 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2869,(R (R Z4902 u56 56) u120 120)⟩,⟨⟨Z1088,(R Z6420 u98 98),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z7349 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5670,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1461,Z6680,Z1461,Z1461⟩,⟨(R u107 Z2433 107),(R (R Z7759 u28 28) u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3593⟩,⟨⟨Z546,(R Z5962 u75 75),Z546,Z546⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z6858 u98 98),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R Z2661 u123 123),Z3868⟩,⟨⟨(R u65 Z856 65),(R Z6188 u75 75),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1972 u98 98),(R Z7091 u108 108),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u121 Z2952 121),(R (R (R (R Z4976 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1125,Z6484,Z1125,Z1125⟩,⟨(R Z2159 u58 58),(R Z7518 u108 108),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3319,Z5262⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5513,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1169 71),Z6530,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2260,(R Z7592 u28 28),Z2260,Z2260⟩,Z3385⟩,⟨⟨(R u7 Z337 7),Z5737,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1578 u27 27),Z6737,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z7829 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3661⟩,⟨⟨Z618,(R Z6014 u108 108),Z618,Z618⟩,⟨Z1826,Z6890,Z1826,Z1826⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6260,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2016 71),(R Z7214 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3115,(R (R Z5001 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5569 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6580,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2336,(R Z7688 u28 28),Z2336,Z2336⟩,Z3445⟩,⟨⟨(R u1 Z389 1),Z5778,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6801,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2579,Z3735⟩,⟨⟨(R u7 Z719 7),Z6068,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1854,(R Z6928 u108 108),Z1854,Z1854⟩,(R u62 (R u53 Z2781 53) 62),Z4863⟩,⟨⟨(R u53 Z1038 53),Z6384,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2061,(R (R Z7261 u75 75) u108 108),Z2061,Z2061⟩,(R u126 Z3204 126),(R (R (R (R Z5033 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5640 u56 56) u120 120),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z6638 u108 108),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u126 Z2386 126),Z7732,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩,⟨⟨Z470,(R (R Z5851 u56 56) u120 120),Z470,Z470⟩,⟨(R u65 Z1700 65),(R Z6835 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2634,Z3830⟩,⟨⟨Z811,(R Z6138 u98 98),Z811,Z811⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7012 u98 98) u108 108),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R (R Z2875 u117 117) u120 120),(R (R Z4930 u14 14) u78 78)⟩,⟨⟨Z1105,(R Z6434 u108 108),Z1105,Z1105⟩,⟨(R u121 Z2119 121),(R Z7366 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3258 u123 123),Z5222⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5692,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1475,(R Z6690 u108 108),Z1475,Z1475⟩,⟨(R u107 Z2440 107),(R Z7767 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3614⟩,⟨⟨(R u16 Z551 16),Z5976,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6863,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,Z2666,Z3876⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z6200 u75 75),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1976 u98 98),Z7107,(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u121 Z2960 121),(R (R Z4980 u14 14) u78 78)⟩,⟨⟨Z1129,(R Z6494 u28 28),Z1129,Z1129⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z7524 u28 28),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3326,(R (R Z5274 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5525,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1175 71),(R Z6544 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2266 u43 43),(R Z7596 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3412⟩,⟨⟨(R u7 Z341 7),(R (R Z5750 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1585 91),(R Z6750 u75 75),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2507,(R Z7844 u108 108),Z2507,Z2507⟩,Z3690⟩,⟨⟨(R Z625 u5 5),Z6024,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1830,Z6894,Z1830,Z1830⟩,(R u53 Z2726 53),(R (R Z4781 u56 56) u120 120)⟩,⟨⟨(R u20 Z976 20),Z6276,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2022 71),(R (R Z7240 u75 75) u98 98),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z5007 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5584 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6592,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2346,(R (R Z7693 u28 28) u108 108),Z2346,Z2346⟩,Z3470⟩,⟨⟨(R u1 Z405 1),(R (R Z5787 u56 56) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1650,Z6807,Z1650,Z1650⟩,Z2590,Z3762⟩,⟨⟨(R u7 Z725 7),Z6092,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6961 u28 28),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u126 Z2815 126),Z4883⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6394,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2074,(R (R Z7288 u75 75) u108 108),Z2074,Z2074⟩,(R u126 Z3208 126),(R (R Z5037 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z5653,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z6656,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2401,(R (R Z7743 u28 28) u98 98),Z2401,Z2401⟩,Z3563⟩,⟨⟨(R Z490 u90 90),(R (R Z5860 u56 56) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1706 u98 98),(R Z6841 u28 28),(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2645,Z3858⟩,⟨⟨(R u65 Z840 65),(R Z6154 u108 108),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R Z7042 u75 75),Z1928,Z1928⟩,(R u57 Z2940 57),(R (R Z4935 u14 14) u78 78)⟩,⟨⟨Z1113,Z6448,Z1113,Z1113⟩,⟨(R u121 Z2126 121),(R Z7491 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3291 126),Z5245⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5707,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1496,Z6708,Z1496,Z1496⟩,⟨Z2454,(R Z7793 u108 108),Z2454,Z2454⟩,Z3632⟩,⟨⟨(R u16 Z559 16),Z5986,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u107 Z1799 107),Z6867,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2680,Z3880⟩,⟨⟨Z897,(R Z6216 u75 75),Z897,Z897⟩,⟨(R u7 Z1986 7),(R Z7132 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u121 Z2964 121) u123 123),(R (R Z4985 u14 14) u78 78)⟩,⟨⟨(R u7 Z1139 7),(R Z6502 u98 98),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z7530 u28 28),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3351,Z5292⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5539 u56 56) u120 120),Z35,Z35⟩,⟨(R u20 Z1193 20),(R (R Z6554 u28 28) u108 108),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2304,Z7638,Z2304,Z2304⟩,Z3422⟩,⟨⟨(R u71 Z361 71),Z5766,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1590 91),Z6765,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2535 121),(R Z7851 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z6032,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1834,Z6898,Z1834,Z1834⟩,(R u53 Z2735 53),Z4842⟩,⟨⟨(R u20 Z983 20),Z6356,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2041,(R (R Z7244 u75 75) u108 108),Z2041,Z2041⟩,(R u126 Z3195 126),(R (R Z5013 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5601,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6602 u98 98),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2354 62),(R Z7705 u98 98),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3500⟩,⟨⟨(R u65 Z430 65),(R (R Z5829 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1656 u80 80),Z6817,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2610 u98 98),Z3780⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z6108,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u53 Z1885 53),(R Z6984 u98 98),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2836 53),(R (R Z4891 u56 56) u120 120)⟩,⟨⟨Z1076,Z6408,Z1076,Z1076⟩,⟨(R Z2080 u120 120),(R Z7328 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3229,(R (R Z5042 u14 14) u78 78)⟩⟩,⟨⟨⟨Z289,Z5662,Z289,Z289⟩,⟨Z1439,Z6672,Z1439,Z1439⟩,⟨Z2425,(R (R Z7750 u28 28) u108 108),Z2425,Z2425⟩,Z3569⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z5868,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1734,(R Z6847 u28 28),Z1734,Z1734⟩,Z2652,Z3862⟩,⟨⟨(R u65 Z849 65),(R Z6172 u75 75),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,(R Z7051 u75 75),Z1954,Z1954⟩,(R u57 Z2947 57),(R (R Z4969 u14 14) u78 78)⟩,⟨⟨Z1119,(R Z6464 u98 98),Z1119,Z1119⟩,⟨Z2143,(R Z7502 u28 28),Z2143,Z2143⟩,(R u126 Z3303 126),(R (R Z5255 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5714 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1541 126),Z6718,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u16 Z2463 16),(R Z7801 u98 98),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3641⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z5996,(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1818,(R Z6879 u108 108),Z1818,Z1818⟩,Z2694,Z3886⟩,⟨⟨(R Z913 u84 84),(R Z6226 u75 75),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),Z7158,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3019 57),(R (R Z4990 u14 14) u78 78)⟩,⟨⟨(R u7 Z1146 7),Z6512,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),(R Z7568 u28 28),(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,Z3359,(R (R Z5300 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5310 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1163 71),Z6524,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2257,(R (R Z7589 u28 28) u98 98),Z2257,Z2257⟩,Z3380⟩,⟨⟨Z334,Z5730,Z334,Z334⟩,⟨Z1557,Z6730,Z1557,Z1557⟩,⟨Z2488,(R (R Z7814 u98 98) u108 108),Z2488,Z2488⟩,Z3649⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z6008,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1823,Z6887,Z1823,Z1823⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4744 u14 14) u78 78)⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z6248,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u71 Z2010 71),(R (R Z7184 u75 75) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4996 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5561,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6568 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2318 u61 61),(R Z7656 u108 108),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3430⟩,⟨⟨(R u71 Z370 71),Z5772,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1603,Z6793,Z1603,Z1603⟩,(R Z2556 u117 117),Z3729⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z6056,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1844,(R Z6908 u75 75),Z1844,Z1844⟩,Z2772,Z4852⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z6374,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z2056 u56 56),(R (R Z7257 u75 75) u98 98),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u126 Z3201 126),(R (R Z5020 u14 14) u78 78)⟩⟩,⟨⟨⟨Z185,Z5630,Z185,Z185⟩,⟨(R u91 Z1369 91),(R Z6628 u98 98),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u126 Z2377 126),Z7722,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3509⟩,⟨⟨(R u26 Z456 26),(R (R Z5844 u56 56) u120 120),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u1 Z1666 1),(R Z6829 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2620,Z3821⟩,⟨⟨(R u16 (R Z780 u14 14) 16),Z6126,(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6996 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R Z2872 u117 117) u120 120),(R (R Z4926 u14 14) u78 78)⟩,⟨⟨(R Z1098 u30 30),Z6424,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7352,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R Z3234 u61 61) u64 64),(R (R (R (R Z5054 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z5671,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨Z1464,Z6682,Z1464,Z1464⟩,⟨(R u107 Z2434 107),(R Z7761 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3610⟩,⟨⟨(R u16 Z547 16),(R Z5964 u75 75),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R Z1788 u3 3),(R (R Z6859 u98 98) u108 108),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R Z2663 u123 123),Z3873⟩,⟨⟨Z859,(R Z6190 u75 75),Z859,Z859⟩,⟨(R Z1973 u98 98),Z7096,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u121 Z2953 121),(R (R Z4977 u14 14) u78 78)⟩,⟨⟨Z1126,Z6486,Z1126,Z1126⟩,⟨(R Z2161 u58 58),Z7520,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3320,(R (R Z5265 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5518 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1171 71),Z6532,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2261,(R (R Z7593 u28 28) u108 108),Z2261,Z2261⟩,Z3386⟩,⟨⟨(R u7 Z338 7),(R (R Z5740 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1579 u27 27),(R Z6738 u28 28),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2504 u80 80),Z7836,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3663⟩,⟨⟨(R (R Z620 u5 5) u14 14),(R Z6016 u108 108),(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,⟨Z1827,(R Z6891 u28 28),Z1827,Z1827⟩,(R u53 Z2720 53),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨(R u20 Z971 20),(R Z6264 u98 98),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2018 71),(R (R Z7217 u28 28) u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3118 u108 108) u123 123),(R (R Z5002 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5570,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,Z6584,Z1235,Z1235⟩,⟨Z2339,(R (R Z7689 u28 28) u98 98),Z2339,Z2339⟩,Z3446⟩,⟨⟨(R u1 Z392 1),(R (R Z5780 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1633,(R Z6802 u108 108),Z1633,Z1633⟩,(R Z2581 u58 58),Z3754⟩,⟨⟨(R u7 Z720 7),Z6076,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1863,Z6931,Z1863,Z1863⟩,(R u62 Z2789 62),(R (R Z4865 u56 56) u120 120)⟩,⟨⟨(R Z1044 u5 5),(R Z6386 u108 108),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2067,(R Z7263 u75 75),Z2067,Z2067⟩,(R u126 Z3205 126),(R (R Z5034 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z5644 u56 56) u120 120),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R Z6640 u108 108),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨(R u126 Z2388 126),(R (R Z7737 u28 28) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3522⟩,⟨⟨Z481,Z5852,Z481,Z481⟩,⟨(R u65 Z1701 65),Z6837,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2637,Z3833⟩,⟨⟨(R u1 Z814 1),Z6144,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R Z7014 u98 98),Z1924,Z1924⟩,(R Z2876 u120 120),(R (R Z4931 u14 14) u78 78)⟩,⟨⟨Z1107,(R Z6436 u108 108),Z1107,Z1107⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7384 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R Z3259 u123 123),(R (R Z5232 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5701,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1484,(R Z6694 u108 108),Z1484,Z1484⟩,⟨(R u107 Z2444 107),(R (R Z7772 u98 98) u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3615⟩,⟨⟨(R u16 Z553 16),Z5978,(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u107 Z1793 107),Z6864,(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2668,Z3877⟩,⟨⟨(R u20 Z877 20),(R (R Z6204 u75 75) u98 98),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1977,(R Z7118 u28 28),Z1977,Z1977⟩,(R u121 Z2961 121),(R (R Z4981 u14 14) u78 78)⟩,⟨⟨(R u7 Z1132 7),(R Z6496 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2187 u98 98),(R Z7526 u28 28),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3328,Z5275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5532,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,(R Z6548 u28 28),Z1182,Z1182⟩,⟨(R Z2267 u43 43),(R Z7623 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3413⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z5751 u56 56) u120 120),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u91 Z1586 91),(R Z6752 u75 75),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2509 57),(R Z7845 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3691⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z6026,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1831,Z6895,Z1831,Z1831⟩,(R u53 Z2729 53),(R (R Z4823 u56 56) u120 120)⟩,⟨⟨(R u20 Z977 20),Z6288,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2023 71),(R Z7241 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R (R Z5009 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5585 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6594,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2347,(R Z7695 u28 28),Z2347,Z2347⟩,Z3471⟩,⟨⟨(R u65 Z418 65),Z5788,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1653 u80 80),(R Z6808 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2593,Z3763⟩,⟨⟨(R u71 Z745 71),Z6094,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z6967 u108 108),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u126 Z2816 126),Z4884⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z6400,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z2077 u120 120),(R Z7316 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3209 126),(R (R (R (R Z5039 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z5655,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨(R u91 Z1426 91),(R Z6660 u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,(R (R (R Z7744 u28 28) u98 98) u108 108),Z2404,Z2404⟩,Z3564⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5861 u56 56) u120 120),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1723,(R Z6843 u28 28),Z1723,Z1723⟩,Z2646,Z3859⟩,⟨⟨(R u65 Z843 65),Z6162,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,(R (R Z7043 u28 28) u75 75),Z1931,Z1931⟩,(R u57 Z2941 57),(R (R Z4936 u14 14) u78 78)⟩,⟨⟨Z1114,Z6452,Z1114,Z1114⟩,⟨(R u121 Z2128 121),(R Z7497 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3293 126),Z5247⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5709,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1498,Z6710,Z1498,Z1498⟩,⟨(R u16 Z2458 16),Z7796,(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3633⟩,⟨⟨Z561,Z5988,Z561,Z561⟩,⟨(R u107 Z1805 107),(R Z6874 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u20 Z2681 20),Z3881⟩,⟨⟨Z909,(R (R Z6218 u75 75) u108 108),Z909,Z909⟩,⟨(R u7 Z1987 7),(R (R Z7133 u28 28) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4986 u14 14) u78 78)⟩,⟨⟨(R u7 Z1141 7),(R Z6504 u98 98),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R Z7535 u108 108),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,Z3352,(R (R Z5295 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5541,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1206 u56 56),(R (R Z6556 u28 28) u108 108),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2308,(R Z7639 u108 108),Z2308,Z2308⟩,Z3424⟩,⟨⟨(R u71 Z363 71),Z5767,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1591 91),Z6767,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2541 121),Z3713⟩,⟨⟨(R Z651 u69 69),Z6040,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1835,Z6899,Z1835,Z1835⟩,(R u53 Z2738 53),(R (R Z4846 u56 56) u120 120)⟩,⟨⟨(R u20 Z986 20),Z6358,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2052,(R Z7246 u75 75),Z2052,Z2052⟩,(R u126 Z3197 126),(R (R Z5014 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z5606,Z141,Z141⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6604 u98 98),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2356 62),(R (R Z7708 u98 98) u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3501⟩,⟨⟨(R u65 Z431 65),(R (R Z5835 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1657 u80 80),Z6818,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R Z2611 u98 98),Z3784⟩,⟨⟨(R u16 Z768 16),Z6114,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R u53 Z1888 53),(R Z6988 u108 108),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2839 53),(R (R Z4895 u56 56) u120 120)⟩,⟨⟨Z1077,(R Z6410 u28 28),Z1077,Z1077⟩,⟨(R Z2081 u120 120),Z7331,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3230,(R (R (R (R Z5044 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z292,Z5665,Z292,Z292⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6674 u108 108),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2427 u43 43),(R Z7754 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3570⟩,⟨⟨(R (R (R Z517 u3 3) u27 27) u43 43),(R (R Z5872 u56 56) u120 120),(R (R (R Z517 u3 3) u27 27) u43 43),(R (R (R Z517 u3 3) u27 27) u43 43)⟩,⟨Z1735,(R Z6852 u108 108),Z1735,Z1735⟩,Z2655,Z3863⟩,⟨⟨(R u65 Z851 65),(R Z6178 u75 75),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1965,(R Z7064 u108 108),Z1965,Z1965⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4971 u14 14) u78 78)⟩,⟨⟨Z1121,Z6468,Z1121,Z1121⟩,⟨Z2149,(R Z7504 u98 98),Z2149,Z2149⟩,(R u126 Z3306 126),Z5256⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5715,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1547 u78 78) u90 90),Z6719,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u16 Z2467 16),(R (R Z7808 u98 98) u108 108),(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3642⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R Z5998 u98 98),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1819,(R Z6880 u108 108),Z1819,Z1819⟩,Z2695,(R (R Z4734 u14 14) u78 78)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6228 u75 75),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z7166,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57),(R (R Z4991 u14 14) u78 78)⟩,⟨⟨(R u7 Z1148 7),Z6514,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2253,(R Z7578 u28 28),Z2253,Z2253⟩,Z3372,Z5301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5311 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1165 71),Z6526,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2258,(R Z7590 u28 28),Z2258,Z2258⟩,Z3382⟩,⟨⟨(R u7 Z335 7),Z5731,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1568,(R Z6731 u75 75),Z1568,Z1568⟩,⟨(R Z2501 u108 108),(R Z7823 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3651⟩,⟨⟨Z599,Z6010,Z599,Z599⟩,⟨Z1824,Z6888,Z1824,Z1824⟩,(R Z2716 u84 84),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R u91 Z954 91),Z6252,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u71 Z2012 71),(R Z7210 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4997 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5563 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6572 u98 98),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2332,(R Z7683 u108 108),Z2332,Z2332⟩,Z3441⟩,⟨⟨(R Z386 u80 80),Z5773,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1606,Z6795,Z1606,Z1606⟩,Z2560,Z3732⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z6058,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1850,(R (R Z6913 u75 75) u108 108),Z1850,Z1850⟩,(R u62 (R u53 Z2777 53) 62),Z4861⟩,⟨⟨Z1023,Z6380,Z1023,Z1023⟩,⟨Z2057,(R Z7258 u75 75),Z2057,Z2057⟩,(R u126 Z3202 126),(R (R Z5029 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z5635 u56 56) u120 120),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u91 Z1372 91),Z6632,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 Z2380 126),(R Z7728 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3512⟩,⟨⟨(R u26 Z460 26),Z5846,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u1 Z1672 1),(R Z6831 u98 98),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2623,Z3823⟩,⟨⟨(R u16 (R Z782 u14 14) 16),(R Z6132 u28 28),(R u16 (R Z782 u14 14) 16),(R u16 (R Z782 u14 14) 16)⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R Z6997 u28 28) u108 108),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R (R Z2873 u117 117) u120 120),(R (R Z4927 u14 14) u78 78)⟩,⟨⟨Z1103,Z6428,Z1103,Z1103⟩,⟨(R u121 Z2115 121),(R Z7357 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3247,(R (R (R (R Z5055 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z5690 u56 56) u120 120),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6684,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2438 107),(R Z7762 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3611⟩,⟨⟨Z548,Z5968,Z548,Z548⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z6861 u98 98),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,(R Z2664 u123 123),Z3874⟩,⟨⟨Z864,(R Z6192 u75 75),Z864,Z864⟩,⟨Z1974,(R Z7097 u28 28),Z1974,Z1974⟩,(R u121 Z2958 121),(R (R Z4978 u14 14) u78 78)⟩,⟨⟨Z1127,Z6488,Z1127,Z1127⟩,⟨(R (R Z2183 u98 98) u108 108),Z7521,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3322,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1172 71),(R (R Z6538 u28 28) u98 98),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2262,(R Z7594 u28 28),Z2262,Z2262⟩,Z3388⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z5744 u56 56) u120 120),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u91 Z1580 91),(R Z6744 u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z7838 u108 108),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3670⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z6020,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨Z1828,Z6892,Z1828,Z1828⟩,(R u53 Z2722 53),Z4771⟩,⟨⟨(R u20 Z973 20),Z6268,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2019 71),(R Z7227 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3120 u108 108) u123 123),(R (R Z5004 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5578 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6586 u108 108),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2342,(R Z7690 u28 28),Z2342,Z2342⟩,Z3449⟩,⟨⟨(R u1 Z398 1),Z5782,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1637,Z6804,Z1637,Z1637⟩,(R Z2582 u58 58),Z3756⟩,⟨⟨(R u7 Z722 7),Z6080,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z6955 u108 108),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u62 Z2790 62),Z4866⟩,⟨⟨Z1054,(R Z6388 u108 108),Z1054,Z1054⟩,⟨Z2069,(R Z7264 u75 75),Z2069,Z2069⟩,(R u126 Z3206 126),(R (R Z5035 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z5650 u56 56) u120 120),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z6644,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R u126 Z2391 126),(R (R Z7741 u28 28) u98 98),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3531⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5854 u56 56) u120 120),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u65 Z1703 65),Z6838,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2642,Z3835⟩,⟨⟨(R u1 Z817 1),Z6148,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,(R Z7015 u98 98),Z1925,Z1925⟩,(R Z2877 u117 117),(R (R Z4932 u14 14) u78 78)⟩,⟨⟨Z1108,Z6440,Z1108,Z1108⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7394 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R Z3260 u123 123),Z5233⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5705 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1487,(R Z6698 u108 108),Z1487,Z1487⟩,⟨(R u107 Z2446 107),(R Z7783 u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3619⟩,⟨⟨Z555,Z5980,Z555,Z555⟩,⟨(R u107 Z1796 107),(R Z6865 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u20 Z2670 20),Z3878⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z6208 u75 75),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u7 Z1981 7),(R Z7124 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2962 121),(R (R Z4983 u14 14) u78 78)⟩,⟨⟨(R u7 Z1135 7),Z6498,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R Z7527 u28 28) u108 108),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3337,Z5276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5535,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1184,(R Z6550 u28 28),Z1184,Z1184⟩,⟨Z2295,Z7632,Z2295,Z2295⟩,Z3415⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z5761,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1588,(R (R Z6754 u28 28) u75 75),Z1588,Z1588⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7848,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3692⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z6028,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1832,Z6896,Z1832,Z1832⟩,(R u53 Z2731 53),(R (R Z4835 u56 56) u120 120)⟩,⟨⟨(R u20 Z980 20),Z6292,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2024,(R Z7242 u75 75),Z2024,Z2024⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5010 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5586,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1279 121),Z6596,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2348,(R Z7696 u28 28),Z2348,Z2348⟩,Z3472⟩,⟨⟨(R u65 Z421 65),(R (R Z5820 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1654,(R Z6814 u108 108),Z1654,Z1654⟩,(R Z2607 u98 98),Z3776⟩,⟨⟨(R u71 Z746 71),Z6100,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,Z6969,Z1871,Z1871⟩,(R u126 Z2818 126),(R (R Z4886 u56 56) u120 120)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6404,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2078,Z7320,Z2078,Z2078⟩,(R u126 Z3210 126),(R (R Z5040 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5657,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u91 Z1427 91),Z6664,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2409,(R (R Z7747 u28 28) u98 98),Z2409,Z2409⟩,Z3566⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5866 u56 56) u120 120),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1726,(R (R Z6844 u28 28) u108 108),Z1726,Z1726⟩,Z2649,Z3860⟩,⟨⟨(R u65 Z845 65),Z6164,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R Z7044 u75 75),Z1937,Z1937⟩,(R u57 Z2945 57),(R (R Z4966 u14 14) u78 78)⟩,⟨⟨Z1116,(R Z6456 u28 28),Z1116,Z1116⟩,⟨Z2136,Z7499,Z2136,Z2136⟩,(R u126 Z3294 126),Z5248⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5710,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 Z1530 126),Z6712,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2459,(R Z7798 u98 98),Z2459,Z2459⟩,Z3635⟩,⟨⟨(R u16 Z564 16),(R Z5992 u28 28),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u107 Z1808 107),Z6876,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u20 Z2682 20),Z3882⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z6220 u75 75) u108 108),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z7135 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z4988 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u7 Z1143 7),Z6506,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R Z7545 u98 98),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,Z3353,Z5296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5544,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1210,(R Z6560 u28 28),Z1210,Z1210⟩,⟨Z2310,(R Z7647 u28 28),Z2310,Z2310⟩,Z3425⟩,⟨⟨(R u71 Z364 71),Z5768,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1592 91),Z6772,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2542 121),Z3715⟩,⟨⟨Z705,Z6046,Z705,Z705⟩,⟨Z1836,Z6900,Z1836,Z1836⟩,(R (R u53 Z2740 53) u61 61),Z4847⟩,⟨⟨(R u20 Z989 20),Z6360,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2053 u56 56),(R Z7247 u75 75),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3198 126),(R (R Z5015 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5614 u56 56) u120 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z6614 u98 98) u108 108),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u62 Z2360 62),(R Z7714 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3503⟩,⟨⟨(R Z436 u75 75),(R (R Z5836 u56 56) u120 120),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1658 u80 80),(R Z6819 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2612 u98 98),Z3789⟩,⟨⟨(R u16 Z777 16),Z6116,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R Z1893 u5 5),Z6990,(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z2842,Z4897⟩,⟨⟨Z1079,(R Z6412 u28 28),Z1079,Z1079⟩,⟨(R Z2082 u120 120),Z7332,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3231,(R (R Z5046 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z5666,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1447,(R Z6676 u108 108),Z1447,Z1447⟩,⟨(R u107 Z2428 107),(R (R Z7755 u28 28) u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3589⟩,⟨⟨(R (R (R Z518 u3 3) u27 27) u43 43),Z5954,(R (R (R Z518 u3 3) u27 27) u43 43),(R (R (R Z518 u3 3) u27 27) u43 43)⟩,⟨Z1736,Z6855,Z1736,Z1736⟩,Z2658,Z3864⟩,⟨⟨(R u65 Z853 65),(R Z6180 u75 75),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1966,Z7083,Z1966,Z1966⟩,(R u121 Z2950 121),(R (R Z4972 u14 14) u78 78)⟩,⟨⟨Z1123,Z6472,Z1123,Z1123⟩,⟨Z2151,(R Z7508 u108 108),Z2151,Z2151⟩,(R Z3315 u120 120),Z5258⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5716,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1553,Z6720,Z1553,Z1553⟩,⟨(R u16 Z2472 16),(R Z7810 u98 98),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3644⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z6000 u98 98),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1820,Z6883,Z1820,Z1820⟩,Z2700,(R (R Z4737 u14 14) u78 78)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6232 u75 75),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R Z7168 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3029 57),(R (R Z4992 u14 14) u78 78)⟩,⟨⟨(R u7 Z1149 7),Z6516,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2254,(R Z7584 u108 108),Z2254,Z2254⟩,Z3373,Z5302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25574 ok25574)
