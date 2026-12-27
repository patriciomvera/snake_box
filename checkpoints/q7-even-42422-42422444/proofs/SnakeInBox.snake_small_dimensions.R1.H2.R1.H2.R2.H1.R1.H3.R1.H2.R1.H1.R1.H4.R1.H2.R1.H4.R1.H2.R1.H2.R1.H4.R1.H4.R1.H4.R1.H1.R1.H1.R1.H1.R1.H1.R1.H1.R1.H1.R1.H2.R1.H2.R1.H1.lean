import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s19542 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 1130512369127571492) (lf 548899) (lf 548899)) (node (lf 106114751783085) (lf 1044953873154637912) (lf 106114751783085) (lf 106114751783085)) (lf 15101272273) (lf 3408249)) (node (node (lf 1187981) (lf 134705745166440) (lf 1187981) (lf 1187981)) (lf 17248559295) (lf 893005) (lf 9150593961442522431532)) (node (node (lf 846763051944411276) (lf 1044936277747367944) (lf 846763051944411276) (lf 846763051944411276)) (lf 1044949476048404616) (lf 9445854497302812360888) (lf 9150611997831264501844)) (node (node (lf 7046832165) (lf 7969786155846221561878) (lf 7046832165) (lf 7046832165)) (lf 1728595) (lf 3195179) (lf 1130488178260787212))) (node (node (node (lf 4630618117) (lf 1103486373450989606) (lf 4630618117) (lf 4630618117)) (lf 170432221462550) (lf 57731139018789) (lf 3383707)) (node (node (lf 12013723795) (lf 1130525565549002822) (lf 12013723795) (lf 12013723795)) (lf 1613893) (lf 131407076245678) (lf 9371900854828492554298)) (node (node (lf 14966841503) (lf 8191020978444014092300) (lf 14966841503) (lf 14966841503)) (lf 44535388921869) (lf 1941693) (lf 2080894)) (node (node (lf 1417261) (lf 855785095276511268) (lf 1417261) (lf 1417261)) (lf 1098995421161226388) (lf 3408193) (lf 1130485979774369812))) (node (node (node (lf 1155085) (lf 1130507971483648042) (lf 1155085) (lf 1155085)) (lf 12953559227) (lf 65428391780423) (lf 116558702215196)) (node (node (lf 116558232961156) (lf 6493884492663606050824) (lf 116558232961156) (lf 116558232961156)) (lf 117111747289221) (lf 2023603) (lf 1572928)) (node (node (lf 12013838499) (lf 6124994653782087483412) (lf 12013838499) (lf 12013838499)) (lf 5436465227) (lf 17249067201) (lf 1130484879457419272)) (node (node (lf 103915460010125) (lf 936849888703545382) (lf 103915460010125) (lf 103915460010125)) (lf 1558297154291318810) (lf 3244369) (lf 1130494776001740822))) (node (node (node (lf 1216014783430770704) (lf 1130517867491098672) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 140200551866543) (lf 1908841) (lf 105564659515436)) (node (node (lf 10404224882845128286226) (lf 8560027915313891016712) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 14027382921) (lf 1040503) (lf 8486511192379956658252)) (node (node (lf 125355399856260) (lf 8560081965106489327636) (lf 125355399856260) (lf 125355399856260)) (lf 16040714443) (lf 3244301) (lf 1103489669972656136)) (node (node (lf 7449468967) (lf 882809992917844030) (lf 7449468967) (lf 7449468967)) (lf 8523604047) (lf 3457381) (lf 1130507970409906202)))) (node (node (node (node (lf 1597573) (lf 1103500666968145956) (lf 1597573) (lf 1597573)) (node (lf 105564995960976) (lf 8781560015069509140550) (lf 105564995960976) (lf 105564995960976)) (lf 1859683) (lf 3506553)) (node (node (lf 11879456905) (lf 1130512370872401982) (lf 11879456905) (lf 11879456905)) (lf 17248559281) (lf 7315497005) (lf 126455380754476)) (node (node (lf 4228112407) (lf 5534689831825006821388) (lf 4228112407) (lf 4228112407)) (lf 1663051) (lf 2089211) (lf 125359358771296)) (node (node (lf 1333122666856742920) (lf 999900282413105174) (lf 1333122666856742920) (lf 1333122666856742920)) (lf 116562394103954) (lf 3391797) (lf 1130494775330652172))) (node (node (node (lf 10000343173) (lf 1130512369261789222) (lf 10000343173) (lf 10000343173)) (lf 2031801) (lf 128108474179749) (lf 94568469331996)) (node (node (lf 1220629) (lf 1130534361910591562) (lf 1220629) (lf 1220629)) (lf 11953940561512599404548) (lf 974947) (lf 9150611983537613340730)) (node (node (lf 12953297041) (lf 6272568601973985820684) (lf 12953297041) (lf 12953297041)) (lf 100344827939109294114947140) (lf 1720444884563640414) (lf 9371972933313251541088)) (node (node (lf 59926403964965) (lf 999900283352629284) (lf 59926403964965) (lf 59926403964965)) (lf 6510288981) (lf 3178821) (lf 1103478675661520916))) (node (node (node (lf 9887797121270329483268) (lf 1130517867088445482) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953559197) (lf 131407277777095) (lf 126454307012636)) (node (node (lf 10604437650) (lf 828743704423596040) (lf 10604437650) (lf 10604437650)) (lf 1630279) (lf 1859795) (lf 126456722931776)) (node (node (lf 15235080355) (lf 6493992585651732906004) (lf 15235080355) (lf 15235080355)) (lf 5302214727) (lf 1157564758855778496) (lf 1103472077786349576)) (node (node (lf 8707655931444491223180) (lf 1071957877524906022) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 761933) (lf 3490133) (lf 134702523662358))) (node (node (node (lf 1433759) (lf 1130531061630828592) (lf 1433759) (lf 1433759)) (lf 1144019871287689374) (lf 136904835916005) (lf 112161729380396)) (node (node (lf 86871888846994) (lf 7969741112153366380552) (lf 86871888846994) (lf 86871888846994)) (lf 14564335813) (lf 17114783975) (lf 126457528238156)) (node (node (lf 11678310562) (lf 936849887495585812) (lf 11678310562) (lf 11678310562)) (lf 8781650092566125297862) (lf 3211535) (lf 1103496267042521096)) (node (node (lf 12819243183) (lf 999903583229689918) (lf 12819243183) (lf 12819243183)) (lf 139653010940110) (lf 3457383) (lf 1130517866014703642)))) (node (node (node (node (lf 106663500726404) (lf 1103512761596231716) (lf 106663500726404) (lf 106663500726404)) (lf 102266595197074) (lf 15504023779) (lf 3375485)) (node (node (lf 1204243) (lf 1103512763341062206) (lf 1204243) (lf 1204243)) (lf 5033730115) (lf 130307430383788) (lf 8412580091001303466042)) (node (node (lf 1302679) (lf 6493920523659648335884) (lf 1302679) (lf 1302679)) (lf 614467) (lf 2105595) (lf 139653010145376)) (node (node (lf 102816082665643) (lf 828753601907441700) (lf 102816082665643) (lf 102816082665643)) (lf 12544200349672429731908) (lf 3522869) (lf 134702523580428))) (node (node (node (lf 11074117765) (lf 1103500667102363686) (lf 11074117765) (lf 11074117765)) (lf 34638576050203) (lf 9003056068993060733092) (lf 112160655638556)) (node (node (lf 696341) (lf 1130534362313244752) (lf 696341) (lf 696341)) (lf 125908377182403) (lf 2023669) (lf 139650460008506)) (node (node (lf 123155906789520) (lf 7969759128750899150860) (lf 123155906789520) (lf 123155906789520)) (lf 114912724033677) (lf 140204310388927) (lf 136354743648356)) (node (node (lf 130304007577771) (lf 828755801064947750) (lf 130304007577771) (lf 130304007577771)) (lf 16711885013) (lf 3211591) (lf 1130507970007253012))) (node (node (node (lf 112710479093893) (lf 1103486374122078256) (lf 112710479093893) (lf 112710479093893)) (lf 69823350956091) (lf 135805726941351) (lf 125354795368476)) (node (node (lf 5972877333) (lf 6493929528659879837704) (lf 5972877333) (lf 5972877333)) (lf 1468229558850871362) (lf 2040053) (lf 9372062987713613070400)) (node (node (lf 368677) (lf 8560027921910960783380) (lf 368677) (lf 368677)) (lf 7449731143) (lf 3252619) (lf 1103475376321282056)) (node (node (lf 1433647) (lf 855785096081817648) (lf 1433647) (lf 1433647)) (lf 6510321693) (lf 3490139) (lf 1130514567211335702))) (node (node (node (lf 1187857) (lf 134703329247300) (lf 1187857) (lf 1187857)) (lf 1581121) (lf 136355080093924) (lf 125355869110316)) (node (node (lf 1286173) (lf 7969786148149640167432) (lf 1286173) (lf 1286173)) (lf 14564237449) (lf 206716307161192) (lf 125358553464916)) (node (node (lf 126455515504802) (lf 7674755343157132083220) (lf 126455515504802) (lf 126455515504802)) (lf 12396644407632502292496) (lf 3326223) (lf 1130525561388253192)) (node (node (lf 16040452267) (lf 972886383511928902) (lf 16040452267) (lf 16040452267)) (lf 1144037465621381278) (lf 3309935) (lf 1130494776941264932)))) (node (node (node (node (lf 2483101701) (lf 1103478676869480486) (lf 2483101701) (lf 2483101701)) (lf 20669825044) (lf 15504007331) (lf 3473789)) (node (node (lf 10403094675) (lf 1103509465208782916) (lf 10403094675) (lf 10403094675)) (lf 13624713411) (lf 140203773452495) (lf 112162668904506)) (node (node (lf 12819095707) (lf 7305577262904345001996) (lf 12819095707) (lf 12819095707)) (lf 13691871426) (lf 2105581) (lf 1884262)) (node (node (lf 95669055742114) (lf 828759099465662500) (lf 95669055742114) (lf 95669055742114)) (lf 119311307415701) (lf 3391803) (lf 1130517865075179532))) (node (node (node (lf 13221798021) (lf 1130534359494672422) (lf 13221798021) (lf 13221798021)) (lf 9224227824150620029098) (lf 61029942616135) (lf 116558702215196)) (node (node (lf 117108525670533) (lf 1130534363252768862) (lf 117108525670533) (lf 117108525670533)) (lf 15369674949) (lf 2007219) (lf 112163071557696)) (node (node (lf 1335331) (lf 882806691430170636) (lf 1335331) (lf 1335331)) (lf 1062963875027697804) (lf 9445881521099733975230) (lf 139653412798566)) (node (node (lf 103915728511141) (lf 855785095410728998) (lf 103915728511141) (lf 103915728511141)) (lf 6376022043) (lf 3342663) (lf 1130534358286712852))) (node (node (node (lf 918820095555379332) (lf 1130512369932877872) (lf 918820095555379332) (lf 918820095555379332)) (lf 96114251527134608856825886) (lf 8781695141208057757862) (lf 7527109346167288709164)) (node (node (lf 1269787) (lf 6272631650169745866760) (lf 1269787) (lf 1269787)) (lf 14564253893) (lf 8523817079) (lf 123158993305676)) (node (node (lf 125905692565667) (lf 8560036929110215540756) (lf 125905692565667) (lf 125905692565667)) (lf 14966989007) (lf 3514795) (lf 134702523547656)) (node (node (lf 3154468903) (lf 999900284157935664) (lf 3154468903) (lf 3154468903)) (lf 1826911) (lf 3490145) (lf 1130493676758532122))) (node (node (node (lf 3288473609) (lf 134704134553680) (lf 3288473609) (lf 3288473609)) (lf 12953575613) (lf 1630363545496207434) (lf 139649520484396)) (node (node (lf 10537361549) (lf 891813890416492552) (lf 10537361549) (lf 10537361549)) (lf 15638077577) (lf 136905775325369) (lf 8412724220483030745172)) (node (node (lf 3288653833) (lf 828753600967917590) (lf 3288653833) (lf 3288653833)) (lf 15101206733) (lf 3440925) (lf 1130534357481406472)) (node (node (lf 1450033) (lf 936859785516154954) (lf 1450033) (lf 1450033)) (lf 12986944728738600517712) (lf 3391859) (lf 134702523777060))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1130514568150859812) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 106114751766673) (lf 1071975470918910040) (lf 106114751766673) (lf 106114751766673)) (lf 17248821465) (lf 3424633)) (node (node (lf 11879456909) (lf 138004280049768) (lf 11879456909) (lf 11879456909)) (lf 12953559225) (lf 892973) (lf 125355869110316)) (node (node (lf 1302559) (lf 1071957875511640072) (lf 1302559) (lf 1302559)) (lf 1044953874094915720) (lf 9445854497302812229816) (lf 126458065109076)) (node (node (lf 7046733833) (lf 855785094336987158) (lf 7046733833) (lf 7046733833)) (lf 696403) (lf 3309867) (lf 1103472078054785036))) (node (node (node (lf 2483200005) (lf 1130507971215212582) (lf 2483200005) (lf 2483200005)) (lf 1573049) (lf 13134568226422340206660) (lf 3408255)) (node (node (lf 14161207443) (lf 1130534361642156102) (lf 14161207443) (lf 14161207443)) (lf 46734412128323) (lf 139654017433774) (lf 1523770)) (node (node (lf 12953313437) (lf 8559955859918876213260) (lf 12953313437) (lf 12953313437)) (lf 42336231399437) (lf 1153058959936815292) (lf 139654620758136)) (node (node (lf 26941055131685) (lf 891813892295540772) (lf 26941055131685) (lf 26941055131685)) (lf 1098997070629994644) (lf 3440961) (lf 1103473178103300116))) (node (node (node (lf 42334217805837) (lf 1130511270018580522) (lf 42334217805837) (lf 42334217805837)) (lf 12685107373) (lf 61029808136231) (lf 9371900838335818137628)) (node (node (lf 954848892909928580) (lf 6051198663690790535176) (lf 954848892909928580) (lf 954848892909928580)) (lf 125907840311429) (lf 2056419) (lf 123158187999296)) (node (node (lf 15235063971) (lf 828744804740546580) (lf 15235063971) (lf 15235063971)) (lf 5436465223) (lf 17249018081) (lf 1130485978969063432)) (node (node (lf 130303739076749) (lf 972878685722574886) (lf 130303739076749) (lf 130303739076749)) (lf 1558296054108602394) (lf 3342673) (lf 1130496975025029142))) (node (node (node (lf 1302673) (lf 1103500667773452336) (lf 1302673) (lf 1302673)) (lf 140200551866527) (lf 7047274597) (lf 7822338316140471222316)) (node (node (lf 87421711769747) (lf 8781388844198808289288) (lf 87421711769747) (lf 87421711769747)) (lf 15638143175) (lf 974951) (lf 123158993305676)) (node (node (lf 125355869642884) (lf 855785094202769428) (lf 125355869642884) (lf 125355869642884)) (lf 14966972615) (lf 3293453) (lf 1103490769484300296)) (node (node (lf 7449600047) (lf 891817192172601406) (lf 7449600047) (lf 7449600047)) (lf 12913288357932668928030) (lf 3539301) (lf 1130511268944838682)))) (node (node (node (node (lf 1335443) (lf 1103503965503078436) (lf 1335443) (lf 1335443)) (lf 105564995944592) (lf 6913040483) (lf 3539321)) (node (node (lf 1450129) (lf 1130514569895690302) (lf 1450129) (lf 1450129)) (lf 9445602264933595545776) (lf 15906676941) (lf 136350985551916)) (node (node (lf 6375596055) (lf 6051198665889813790732) (lf 6375596055) (lf 6375596055)) (lf 5167996995) (lf 2056379) (lf 126458870415456)) (node (node (lf 1400875) (lf 8560262110191096102934) (lf 1400875) (lf 1400875)) (lf 1744981) (lf 3424565) (lf 1130496974353940492))) (node (node (node (lf 11074084997) (lf 1130514568285077542) (lf 11074084997) (lf 11074084997)) (lf 16644571321) (lf 130307497435301) (lf 94568469331996)) (node (node (lf 5704425491) (lf 1130525566220091472) (lf 5704425491) (lf 5704425491)) (lf 11953940565910645915652) (lf 974931) (lf 9371972912422530613306)) (node (node (lf 15100780689) (lf 6493929530858903093260) (lf 15100780689) (lf 15100780689)) (lf 114912724082885) (lf 1720444884563509310) (lf 126458870415456)) (node (node (lf 26941055082509) (lf 1044936279626416164) (lf 26941055082509) (lf 26941055082509)) (lf 8120901717) (lf 3195205) (lf 1130500273425743892))) (node (node (node (lf 9887797121271134814221) (lf 1130525563669954602) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12684992669) (lf 131407277777063) (lf 1277980)) (node (node (lf 1237138) (lf 8559955857719852957704) (lf 1237138) (lf 1237138)) (lf 179225630400578) (lf 1859763) (lf 9371981922920320254016)) (node (node (lf 15235113123) (lf 828752501322055700) (lf 15235113123) (lf 15235113123)) (lf 6375989323) (lf 3187075) (lf 1130493675550572552)) (node (node (lf 8707709976289488486540) (lf 8560262118987189125158) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 761885) (lf 3539285) (lf 1130507970141470742))) (node (node (node (lf 1695903) (lf 1103512762401538096) (lf 1695903) (lf 1695903)) (lf 9371810785588751483038) (lf 15638257893) (lf 9150503889449974857772)) (node (node (lf 102265185861787) (lf 8560036922513145774088) (lf 102265185861787) (lf 102265185861787)) (lf 15638077637) (lf 139654621749478) (lf 9150621000632472748108)) (node (node (lf 126455515504802) (lf 972878684514615316) (lf 126455515504802) (lf 126455515504802)) (lf 1712209) (lf 3244303) (lf 1130517864806744072)) (node (node (lf 16040468655) (lf 1071961177267748926) (lf 16040468655) (lf 16040468655)) (lf 123160269275294) (lf 3391851) (lf 1130525562596212762)))) (node (node (node (node (lf 1089541) (lf 1130534359360454692) (lf 1089541) (lf 1089541)) (lf 2523172) (lf 15369789635) (lf 3391869)) (node (node (lf 1812111379) (lf 1130534361105285182) (lf 1812111379) (lf 1812111379)) (lf 5033746499) (lf 8523735143) (lf 8486367067296275890234)) (node (node (lf 1564831) (lf 828743704692031500) (lf 1564831) (lf 1564831)) (lf 113813212455107) (lf 2056429) (lf 126459138850916)) (node (node (lf 102815948431523) (lf 7969741127546529169444) (lf 102815948431523) (lf 102815948431523)) (lf 12544200349672429731860) (lf 3359031) (lf 1130507969470382092))) (node (node (node (lf 13221601413) (lf 1103503965637296166) (lf 13221601413) (lf 13221601413)) (lf 172627486793770) (lf 9003074083391570215076) (lf 8265060165114212745244)) (node (node (lf 5704491029) (lf 1103509466550960216) (lf 5704491029) (lf 5704491029)) (lf 14295867589) (lf 2056437) (lf 9372062984415078187066)) (node (node (lf 123158188507292) (lf 828759097855049740) (lf 123158188507292) (lf 123158188507292)) (lf 130305886822541) (lf 140203773386943) (lf 139653278580836)) (node (node (lf 95119232770189) (lf 828759099599880230) (lf 95119232770189) (lf 95119232770189)) (lf 16711950553) (lf 3227975) (lf 1130512368053829652))) (node (node (node (lf 112711552835717) (lf 1130507971886301232) (lf 112711552835717) (lf 112711552835717)) (lf 8523358271) (lf 131407143297191) (lf 126454307012636)) (node (node (lf 5972877321) (lf 828744803935240200) (lf 5972877321) (lf 5972877321)) (lf 15503843527) (lf 2007269) (lf 116561923440716)) (node (node (lf 6778363941) (lf 6494001592850987663380) (lf 6778363941) (lf 6778363941)) (lf 7449862223) (lf 3318163) (lf 1130496974085505032)) (node (node (lf 3288719403) (lf 891813893100847152) (lf 3288719403) (lf 3288719403)) (lf 6241820749) (lf 3277151) (lf 1130517865746268182))) (node (node (node (lf 1140957193) (lf 134703463465030) (lf 1140957193) (lf 1140957193)) (lf 175926223028272) (lf 7449976875) (lf 126455380754476)) (node (node (lf 15944730714125) (lf 8560081958509419560968) (lf 15944730714125) (lf 15944730714125)) (lf 15637979273) (lf 206716307161176) (lf 126458065109076)) (node (node (lf 3288653861) (lf 8560262109091584475156) (lf 3288653861) (lf 3288653861)) (lf 1513262256791076880) (lf 3408153) (lf 1103509461182251016)) (node (node (lf 12819226791) (lf 999907981276201030) (lf 12819226791) (lf 12819226791)) (lf 139652943691934) (lf 3342703) (lf 1103475378200330276)))) (node (node (node (node (lf 4630585349) (lf 1130500274633703462) (lf 4630585349) (lf 4630585349)) (lf 4228177943) (lf 1035953273856082082) (lf 3506557)) (node (node (lf 12013707411) (lf 1130534361507938372) (lf 12013707411) (lf 12013707411)) (lf 13624729795) (lf 140203773452463) (lf 9371864826031473524794)) (node (node (lf 14966579355) (lf 7453151215494289850380) (lf 14966579355) (lf 14966579355)) (lf 13826089154) (lf 2105533) (lf 136354877866086)) (node (node (lf 102266259734699) (lf 7969786163542802956324) (lf 102266259734699) (lf 102266259734699)) (lf 1098997070630109380) (lf 3277119) (lf 1130525561656688652))) (node (node (node (lf 1122313) (lf 1103478677137915946) (lf 1122313) (lf 1122313)) (lf 9224227824150620029082) (lf 61029942616103) (lf 8265096193911231774748)) (node (node (lf 85771907383428) (lf 5460866824533992112136) (lf 85771907383428) (lf 85771907383428)) (lf 14295801989) (lf 2056439) (lf 116561118134336)) (node (node (lf 2886000675) (lf 909828289194442764) (lf 2886000675) (lf 2886000675)) (lf 1062962225558880396) (lf 9408965512754617893054) (lf 139654620758136)) (node (node (lf 97318390243469) (lf 882806693175001126) (lf 97318390243469) (lf 97318390243469)) (lf 6375956507) (lf 3490125) (lf 1130488178931875862))) (node (node (node (lf 918828891648401540) (lf 1103492971191943216) (lf 918828891648401540) (lf 918828891648401540)) (lf 140200686117051) (lf 9076843046387410583718) (lf 102266124582956)) (node (node (lf 1946378259) (lf 6493992579054663139336) (lf 1946378259) (lf 1946378259)) (lf 13356277897) (lf 8121147495) (lf 125358016593996)) (node (node (lf 94569074278532) (lf 6494019607249497178132) (lf 94569074278532) (lf 94569074278532)) (lf 16040730831) (lf 3383707) (lf 138001058430984)) (node (node (lf 4228243499) (lf 1044936280431722544) (lf 4228243499) (lf 4228243499)) (lf 8523620447) (lf 3514795) (lf 1130494776270176282))) (node (node (node (lf 5435957257) (lf 138002669437008) (lf 5435957257) (lf 5435957257)) (lf 106115691389105) (lf 1630362445313294378) (lf 8412724198492798189612)) (node (node (lf 86322065875085) (lf 936849886690279432) (lf 86322065875085) (lf 86322065875085)) (lf 15638143113) (lf 141303956185305) (lf 123159530176596)) (node (node (lf 7046832167) (lf 7969741119849947774998) (lf 7046832167) (lf 7046832167)) (lf 14027432081) (lf 3408169) (lf 1103463281961631756)) (node (node (lf 3288719405) (lf 972888582535184458) (lf 3288719405) (lf 3288719405)) (lf 1585320401457348696) (lf 3473779) (lf 1130507971080994852))))) (node (node (node (node (node (lf 1204357) (lf 1103496268921569316) (lf 1204357) (lf 1204357)) (node (lf 105564995961004) (lf 1071978769453793374) (lf 105564995961004) (lf 105564995961004)) (lf 17248821457) (lf 3449251)) (node (node (lf 14026940557) (lf 134706147819630) (lf 14026940557) (lf 14026940557)) (lf 12953559217) (lf 7315693645) (lf 9150611975841031946284)) (node (node (lf 4228112411) (lf 8560262102494514708488) (lf 4228112411) (lf 4228112411)) (lf 1044953874766020744) (lf 9187586568371679461560) (lf 136353669906516)) (node (node (lf 7046832137) (lf 936849887629803542) (lf 7046832137) (lf 7046832137)) (lf 14295916739) (lf 3309873) (lf 1130493675819008012))) (node (node (node (lf 4630683653) (lf 1103489671985922086) (lf 4630683653) (lf 4630683653)) (lf 16644571321) (lf 13134568226422340206628) (lf 3539327)) (node (node (lf 14161240211) (lf 1130517869235929162) (lf 14161240211) (lf 14161240211)) (lf 55531042086981) (lf 1144045712428351662) (lf 139650460008506)) (node (node (lf 15100797085) (lf 8781316788803793485836) (lf 15100797085) (lf 15100797085)) (lf 51132727140421) (lf 2089087) (lf 125359358771296)) (node (node (lf 26941055131661) (lf 936849888569327652) (lf 26941055131661) (lf 26941055131661)) (lf 1777753) (lf 3522881) (lf 1130494775867523092))) (node (node (node (lf 9887652997286160605188) (lf 1130512369530224682) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12685107357) (lf 108203214782563847118798886) (lf 123155772080156)) (node (node (lf 116558702747780) (lf 6124985639985762959368) (lf 116558702747780) (lf 116558702747780)) (lf 125908377182341) (lf 2056403) (lf 125357211287616)) (node (node (lf 11476983971) (lf 6125057704176870785044) (lf 11476983971) (lf 11476983971)) (lf 6376005711) (lf 17249018049) (lf 1103466580228128776)) (node (node (lf 6936768500368374268044) (lf 999900283486847014) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 794717) (lf 3391829) (lf 1103478675795738646))) (node (node (node (lf 1433745) (lf 1130525564072607792) (lf 1433745) (lf 1433745)) (lf 864796144299262110) (lf 8121032807) (lf 112161729380396)) (node (node (lf 102814874558611) (lf 6494001586253917896712) (lf 102814874558611) (lf 102814874558611)) (lf 14564253833) (lf 17114800375) (lf 9150593979034708475980)) (node (node (lf 1368103) (lf 882806691967041556) (lf 1368103) (lf 1368103)) (lf 16040714439) (lf 3326221) (lf 1130512367248523272)) (node (node (lf 11879702699) (lf 936853188446388286) (lf 11879702699) (lf 11879702699)) (lf 140202833862863) (lf 3359079) (lf 1130512368456482842)))) (node (node (node (node (lf 1597587) (lf 1130525563267301412) (lf 1597587) (lf 1597587)) (lf 12550824099) (lf 827491) (lf 3187075)) (node (node (lf 1712273) (lf 1130517868430622782) (lf 1712273) (lf 1712273)) (lf 1597507) (lf 15906676909) (lf 139649520484396)) (node (node (lf 6375858207) (lf 6124985642184786214924) (lf 6375858207) (lf 6375858207)) (lf 630859) (lf 893021) (lf 1835104)) (node (node (lf 3959791659) (lf 828753601236353050) (lf 3959791659) (lf 3959791659)) (lf 51133264076869) (lf 3473717) (lf 1103478675124649996))) (node (node (node (lf 13221568645) (lf 1103496269055787046) (lf 13221568645) (lf 13221568645)) (lf 16644571321) (lf 9003074085041039229124) (lf 102265050841116)) (node (node (lf 237589) (lf 1103509466014089296) (lf 237589) (lf 237589)) (lf 11953940565911115702276) (lf 811091) (lf 126456320278586)) (node (node (lf 15101075613) (lf 7969732107153134878732) (lf 15101075613) (lf 15101075613)) (lf 114912724082829) (lf 141304358953151) (lf 136354475212896)) (node (node (lf 97318390292645) (lf 1071957877390688292) (lf 97318390292645) (lf 97318390292645)) (lf 8120967257) (lf 3227973) (lf 134702523645972))) (node (node (node (lf 95118293082253) (lf 1130534359763107882) (lf 95118293082253) (lf 95118293082253)) (lf 1564735) (lf 128108608413863) (lf 8412724189696705167388)) (node (node (lf 1294487) (lf 6051207670890045292552) (lf 1294487) (lf 1294487)) (lf 1468229558850871362) (lf 1728691) (lf 136352327729216)) (node (node (lf 1351717) (lf 7010501419716539875348) (lf 1351717) (lf 1351717)) (lf 7449731147) (lf 3195139) (lf 1103473177297993736)) (node (node (lf 8707709974640019669132) (lf 7969786166841337839658) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510321749) (lf 3359067) (lf 1130511268676403222))) (node (node (node (lf 1695919) (lf 1130534360165761072) (lf 1695919) (lf 1695919)) (lf 1144019871287591070) (lf 16712016103) (lf 8412670155297269645356)) (node (node (lf 102265051635858) (lf 6494019600652427411464) (lf 102265051635858) (lf 102265051635858)) (lf 14027366537) (lf 2039929) (lf 139651667968076)) (node (node (lf 15436406946) (lf 999900282278887444) (lf 15436406946) (lf 15436406946)) (lf 12396644407632502292496) (lf 3260687) (lf 1103500665089097736)) (node (node (lf 11745452199) (lf 909834889216999492) (lf 11745452199) (lf 11745452199)) (lf 139653010940062) (lf 3457387) (lf 1130534358689366042)))) (node (node (node (node (lf 872488965) (lf 1103475378334548006) (lf 872488965) (lf 872488965)) (lf 2523156) (lf 15369789603) (lf 3416479)) (node (node (lf 1812127763) (lf 1130514570298343492) (lf 1812127763) (lf 1812127763)) (lf 5570617411) (lf 69826438291535) (lf 9150449853951027707962)) (node (node (lf 1826975) (lf 7010429357724455305228) (lf 1826975) (lf 1826975)) (lf 113263389532354) (lf 2056381) (lf 1867876)) (node (node (lf 102816082649251) (lf 8560036937906308562980) (lf 102816082649251) (lf 102816082649251)) (lf 12544200348022960848916) (lf 3408183) (lf 1130512367516958732))) (node (node (node (lf 11074183301) (lf 1130525563401519142) (lf 11074183301) (lf 11074183301)) (lf 172627486793754) (lf 9003074085041038983332) (lf 8412634117704157593628)) (node (node (lf 5704425477) (lf 1103512765085892696) (lf 5704425477) (lf 5704425477)) (lf 15369609413) (lf 2007267) (lf 8265060184905422045248)) (node (node (lf 123158188507280) (lf 7969786150348663422988) (lf 123158188507280) (lf 123158188507280)) (lf 1062963875027697860) (lf 9445881521099734106334) (lf 9372063007504822370404)) (node (node (lf 130303739125925) (lf 7969786164642314584102) (lf 130303739125925) (lf 130303739125925)) (lf 136354476007636) (lf 3260743) (lf 1130514567077117972))) (node (node (node (lf 112711552966797) (lf 1103489672657010736) (lf 112711552966797) (lf 112711552966797)) (lf 8523341883) (lf 9076870068535266394310) (lf 136349911810076)) (node (node (lf 5972860937) (lf 8559964864919107715080) (lf 5972860937) (lf 5972860937)) (lf 126457663250626) (lf 2007253) (lf 8265096220299510841420)) (node (node (lf 827429) (lf 828753600833699860) (lf 827429) (lf 827429)) (lf 14027448523) (lf 3350935) (lf 1103478674856214536)) (node (node (lf 4228259887) (lf 936849889374634032) (lf 4228259887) (lf 4228259887)) (lf 6241820701) (lf 3318163) (lf 1130525562327777302))) (node (node (node (lf 3288473613) (lf 138001998348358) (lf 3288473613) (lf 3288473613)) (lf 21475369022) (lf 7449894955) (lf 1409068)) (node (node (lf 1279072873654419468) (lf 8781442887394336833544) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 15638143185) (lf 206716307046488) (lf 1736788)) (node (node (lf 2617548809) (lf 6272631657866327261206) (lf 2617548809) (lf 2617548809)) (lf 14027448525) (lf 3195163) (lf 1130531058946473992)) (node (node (lf 16040452263) (lf 1044943977549987910) (lf 16040452263) (lf 16040452263)) (lf 1843297) (lf 3482023) (lf 1130496975964553252)))) (node (node (node (node (lf 1409392645) (lf 134702523793446) (lf 1409392645) (lf 1409392645)) (lf 7986470935) (lf 1876069) (lf 3539325)) (node (node (lf 14161191059) (lf 1130514570432561222) (lf 14161191059) (lf 14161191059)) (lf 14161633475) (lf 139654017630414) (lf 116560715481146)) (node (node (lf 12819095703) (lf 7674512144379207122956) (lf 12819095703) (lf 12819095703)) (lf 1679437) (lf 2007277) (lf 139653412798566)) (node (node (lf 102266125508770) (lf 8560081973902582349860) (lf 102266125508770) (lf 102266125508770)) (lf 1098997070630109332) (lf 3350935) (lf 1103509461450686476))) (node (node (node (lf 139273) (lf 1130500274902138922) (lf 139273) (lf 139273)) (lf 9224227824150619963546) (lf 57731273252903) (lf 8412670146501176623132)) (node (node (lf 954848892909928580) (lf 6051162634893771505672) (lf 954848892909928580) (lf 954848892909928580)) (lf 15369543813) (lf 2023651) (lf 9371900858127027437632)) (node (node (lf 11208532131) (lf 936849886958714892) (lf 11208532131) (lf 11208532131)) (lf 1062963875027648652) (lf 17249067257) (lf 1103458883646619656)) (node (node (lf 130304007577765) (lf 891813892429758502) (lf 130304007577765) (lf 130304007577765)) (lf 1558297154291384394) (lf 3178833) (lf 1130493676490096662))) (node (node (node (lf 918828892453732493) (lf 1130514568956166192) (lf 918828892453732493) (lf 918828892453732493)) (lf 140200686117039) (lf 9076870068535266164902) (lf 9371783753541599313964)) (node (node (lf 3959660571) (lf 828752500516749320) (lf 3959660571) (lf 3959660571)) (lf 14564335815) (lf 991351) (lf 126457528238156)) (node (node (lf 125355869642914) (lf 828759098391920660) (lf 125355869642914) (lf 125355869642914)) (lf 13893198023) (lf 3178765) (lf 1103486371437723656)) (node (node (lf 7449468971) (lf 1071957878195994672) (lf 7449468971) (lf 7449468971)) (lf 6510338079) (lf 3375461) (lf 1130496975293464602))) (node (node (node (lf 5436219409) (lf 134704671424600) (lf 5436219409) (lf 5436219409)) (lf 12953575609) (lf 1941613) (lf 8486511174787770613804)) (node (node (lf 10537312397) (lf 972878683709308936) (lf 10537312397) (lf 10537312397)) (lf 1044953874766020804) (lf 136904835801273) (lf 9150593983432754987092)) (node (node (lf 7046750217) (lf 8560036930209727168534) (lf 7046750217) (lf 7046750217)) (lf 15101206673) (lf 3457321) (lf 1130484879725854732)) (node (node (lf 4362477613) (lf 972891881070067792) (lf 4362477613) (lf 4362477613)) (lf 15101321433) (lf 3252619) (lf 1103489671851704356))))) (node (node (node (node (node (lf 1335429) (lf 1130517866685792292) (lf 1335429) (lf 1335429)) (node (lf 97318457409680) (lf 1071984267011932264) (lf 97318457409680) (lf 97318457409680)) (lf 1153045214564909264) (lf 3473785)) (node (node (lf 1187977) (lf 138004682702958) (lf 1187977) (lf 1187977)) (lf 12953526449) (lf 7315693613) (lf 9371972904725949218860)) (node (node (lf 6375596059) (lf 8781695088973470040072) (lf 6375596059) (lf 6375596059)) (lf 1044953874766004360) (lf 9445854496202495295672) (lf 139652204838996)) (node (node (lf 1333122667527847972) (lf 972878684648833046) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 14295916691) (lf 3375413) (lf 1103473177566429196))) (node (node (node (lf 9463472261) (lf 1103490771497566246) (lf 9463472261) (lf 9463472261)) (lf 16644571321) (lf 13134568224772871192612) (lf 7527046286976412385308)) (node (node (lf 7748434236364146507923) (lf 1130525565817438282) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11953868503918561476612) (lf 1144045712428351662) (lf 123157785346106)) (node (node (lf 15101075615) (lf 6051207673089068548108) (lf 15101075615) (lf 15101075615)) (lf 44535388872717) (lf 69826438225983) (lf 9150612004428334268512)) (node (node (lf 24741897609229) (lf 972878685588357156) (lf 24741897609229) (lf 24741897609229)) (lf 66526963769429) (lf 3547567) (lf 1130496974890811412))) (node (node (node (lf 9887797112474236461060) (lf 1130514568553513002) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12953559213) (lf 128108608643271) (lf 125354795368476)) (node (node (lf 10604437650) (lf 6493920521460625080328) (lf 10604437650) (lf 10604437650)) (lf 8412670172895966150788) (lf 2056371) (lf 9371972915721065496640)) (node (node (lf 12013854883) (lf 6272631656766815633428) (lf 12013854883) (lf 12013854883)) (lf 7449747535) (lf 17248821441) (lf 1130488177992351752)) (node (node (lf 8707709976289488486564) (lf 1044936279760633894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 761941) (lf 3424597) (lf 1130500273559961622))) (node (node (node (lf 1695889) (lf 1103509463866605616) (lf 1695889) (lf 1695889)) (lf 1144019871287689390) (lf 8121032805) (lf 8412634126500250615852)) (node (node (lf 102815008776339) (lf 828753600028393480) (lf 102815008776339) (lf 102815008776339)) (lf 15637995657) (lf 16712130791) (lf 125358016593996)) (node (node (lf 843815) (lf 891813891221798932) (lf 843815) (lf 843815)) (lf 16040845519) (lf 3162383) (lf 1130514566271811592)) (node (node (lf 11879702695) (lf 972881985465417790) (lf 11879702695) (lf 11879702695)) (lf 140202833862815) (lf 3408231) (lf 1130514567479771162)))) (node (node (node (node (lf 1597603) (lf 1103509463061299236) (lf 1597603) (lf 1597603)) (lf 12550824083) (lf 843875) (lf 3219847)) (node (node (lf 14027202705) (lf 1130525565012131902) (lf 14027202705) (lf 14027202705)) (lf 4765294659) (lf 15906480301) (lf 7822284280641524072506)) (node (node (lf 1302683) (lf 6272559594774731063308) (lf 1302683) (lf 1302683)) (lf 647243) (lf 25502253148) (lf 136354475212896)) (node (node (lf 10994520702001000833058) (lf 6494001601647080685604) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 48933972254741) (lf 3506485) (lf 1130500272888872972))) (node (node (node (lf 10000375941) (lf 1130517866820010022) (lf 10000375941) (lf 10000375941)) (lf 1531963) (lf 9003074085041039229092) (lf 7822338307344378200092)) (node (node (lf 172037) (lf 1130531063778312272) (lf 172037) (lf 172037)) (lf 117111747289283) (lf 203417570787410) (lf 9371981919621785370682)) (node (node (lf 105563720745104) (lf 828753600296828940) (lf 105563720745104) (lf 105563720745104)) (lf 112713566560397) (lf 141304358756543) (lf 126459138850916)) (node (node (lf 97318390292621) (lf 8781695104366632828964) (lf 97318390292621) (lf 97318390292621)) (lf 15101272277) (lf 3162439) (lf 138001058529300))) (node (node (node (lf 112710479126669) (lf 134702523875376) (lf 112710479126669) (lf 112710479126669)) (lf 4362592315) (lf 131407143526567) (lf 123155772080156)) (node (node (lf 1543675913) (lf 6124994647185017716744) (lf 1543675913) (lf 1543675913)) (lf 179227241070663) (lf 9224480056518695862450) (lf 139650862661696)) (node (node (lf 3020202019) (lf 7969732111551181389844) (lf 3020202019) (lf 3020202019)) (lf 6375989319) (lf 3227907) (lf 1130494775062216712)) (node (node (lf 8707709976289488437388) (lf 972878685991010346) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6510321741) (lf 3391835) (lf 1130512368188047382))) (node (node (node (lf 113261375897744) (lf 138001461477438) (lf 113261375897744) (lf 113261375897744)) (lf 1144019321196232862) (lf 16712016101) (lf 116559775957036)) (node (node (lf 102265185853586) (lf 828759097586614280) (lf 102265185853586) (lf 102265185853586)) (lf 15638143173) (lf 1693419988264484952) (lf 123159530176596)) (node (node (lf 15436464295) (lf 1071957876316946452) (lf 15436464295) (lf 15436464295)) (lf 1513254010252525584) (lf 3293455) (lf 1103503963624030216)) (node (node (lf 12819226795) (lf 936856486981271620) (lf 12819226795) (lf 12819226795)) (lf 1144037465621381278) (lf 3285391) (lf 1103473179177041956)))) (node (node (node (node (lf 1409359877) (lf 1130496976098770982) (lf 1409359877) (lf 1409359877)) (lf 20669825044) (lf 15504007363) (lf 3441021)) (node (node (lf 10134659219) (lf 1130525565414785092) (lf 10134659219) (lf 10134659219)) (lf 13356277955) (lf 13503584176538181550126) (lf 8486421110491804434490)) (node (node (lf 10671579287) (lf 7231790286609372577804) (lf 10671579287) (lf 10671579287)) (lf 13826097355) (lf 2105589) (lf 136354743648356)) (node (node (lf 837765199746654370) (lf 7969759141945038684196) (lf 837765199746654370) (lf 837765199746654370)) (lf 12544200349672429617172) (lf 3359035) (lf 1130514566540247052))) (node (node (node (lf 13221666949) (lf 1103509463195516966) (lf 13221666949) (lf 13221666949)) (lf 105015911211163) (lf 1892455) (lf 112160655638556)) (node (node (lf 117108525670547) (lf 1130531064717836382) (lf 117108525670547) (lf 117108525670547)) (lf 13758931077) (lf 2007251) (lf 8486421113790339317824)) (node (node (lf 123158188490896) (lf 855785093665898508) (lf 123158188490896) (lf 123158188490896)) (lf 936861435992506508) (lf 9445881521099734106302) (lf 136354877866086)) (node (node (lf 130303739125901) (lf 8560081975002093977638) (lf 130303739125901) (lf 130303739125901)) (lf 6376103963) (lf 3293511) (lf 1130517865612050452))) (node (node (node (lf 774704907479523460) (lf 1103490772168654896) (lf 774704907479523460) (lf 774704907479523460)) (lf 8523341855) (lf 9076870068535266394278) (lf 139648446742556)) (node (node (lf 153937533632520) (lf 6125057697579801018376) (lf 153937533632520) (lf 153937533632520)) (lf 14027382981) (lf 2023543) (lf 116561923440716)) (node (node (lf 6778363941) (lf 7969741118750436147220) (lf 6778363941) (lf 6778363941)) (lf 14027448519) (lf 3449251) (lf 1130500272620437512)) (node (node (lf 7449485359) (lf 972878686393663536) (lf 7449485359) (lf 7449485359)) (lf 6241755165) (lf 3408225) (lf 1130534358420930582))) (node (node (node (lf 5435957261) (lf 138002266783818) (lf 5435957261) (lf 5435957261)) (lf 21475369008) (lf 7449698347) (lf 136350985551916)) (node (node (lf 10537361557) (lf 855785093397463048) (lf 10537361557) (lf 10537361557)) (lf 14564335753) (lf 136905775456441) (lf 136353669906516)) (node (node (lf 7046750245) (lf 6493992586751244533782) (lf 7046750245) (lf 7046750245)) (lf 15101206735) (lf 3244315) (lf 1103512759717183496)) (node (node (lf 16040583343) (lf 1071965575314260038) (lf 16040583343) (lf 16040583343)) (lf 53332690018385) (lf 3359091) (lf 1103478676735262756)))) (node (node (node (node (lf 2483134469) (lf 138001058676774) (lf 2483134469) (lf 2483134469)) (lf 170432221659174) (lf 57731139264549) (lf 3359103)) (node (node (lf 10403111059) (lf 1130517868967493702) (lf 10403111059) (lf 10403111059)) (lf 15235375299) (lf 139654017630382) (lf 9150539925943575281722)) (node (node (lf 14966579351) (lf 7969660049559096819724) (lf 14966579351) (lf 14966579351)) (lf 44535388921925) (lf 2007229) (lf 2031736)) (node (node (lf 102266259726498) (lf 8781442902787499622436) (lf 102266259726498) (lf 102266259726498)) (lf 9002984002601856041108) (lf 3375425) (lf 1130534357749841932))) (node (node (node (lf 9664798852) (lf 138001058709546) (lf 9664798852) (lf 9664798852)) (lf 9224218816401005428890) (lf 61029808365639) (lf 8486457122796149047324)) (node (node (lf 116558702747794) (lf 6272523563778688778248) (lf 116558702747794) (lf 116558702747794)) (lf 125908377247941) (lf 2023635) (lf 125357211287616)) (node (node (lf 11476967587) (lf 6051207677487115059220) (lf 11476967587) (lf 11476967587)) (lf 1695823) (lf 17249067233) (lf 1130480481410842632)) (node (node (lf 130304007577741) (lf 909828290939273254) (lf 130304007577741) (lf 130304007577741)) (lf 1558297154291384346) (lf 3211601) (lf 1103473178237517846))) (node (node (node (lf 918828892453707908) (lf 1103496269726875696) (lf 918828892453707908) (lf 918828892453707908)) (lf 140200686117023) (lf 9076870067985174806694) (lf 8412580083304722071596)) (node (node (lf 3959676955) (lf 7969732104954111623176) (lf 3959676955) (lf 3959676955)) (lf 15638077639) (lf 8523800679) (lf 1671244)) (node (node (lf 1026915284114751620) (lf 7969786154746709934100) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14966972619) (lf 3195149) (lf 1130507969201946632)) (node (node (lf 4228243495) (lf 8781695110963702595632) (lf 4228243495) (lf 4228243495)) (lf 69825498701855) (lf 3391845) (lf 1130500273828397082))) (node (node (node (lf 9731940489) (lf 138003608961118) (lf 9731940489) (lf 9731940489)) (lf 12953575601) (lf 893029) (lf 123156845821996)) (node (node (lf 12684861589) (lf 999900281473581064) (lf 12684861589) (lf 12684861589)) (lf 972891882010476680) (lf 9445854497302812360920) (lf 125358553464916)) (node (node (lf 3288637449) (lf 6494019608349008805910) (lf 3288637449) (lf 3288637449)) (lf 1008921229322190992) (lf 3522857) (lf 1130485979237498892)) (node (node (lf 11215908654132681342992) (lf 999917876880851032) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15101321425) (lf 3375481) (lf 1103490771363348516))))))
set_option maxRecDepth 524288 in
private def p19542 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b14411810f0fb614242858527170a205c11886a4970b045441a8069021e1f6c035850b033e003c18d83bb10552e0e01a80ba970301ac0348b2896ff21345ab881296fb129c4364b7b83b6074c4294b7980d601a42848349069a228445c845388a6129a5bbc4a310712dd60f1884c96e70a3416547f5968a2b043fa4b7180d601a44458a5f063605c44444ac180d22a3a549c069152505c6007828d158205c25b7c43702d52db603580690a12112c2534b6b86a62a5a5b4c06904112d9e1a5834f0fa2297c3e74b6590a6086c3e345838ade063c2ea858296c32d843f64b57827e2d5a5b1c11f01912d86118884c96bf0c6c42e45ad8bfa16b25aec111019106be28581af03352d6e0f584a294bb03f452e4b5995f201820d9c031036604fc0ad4aad8462018455680e096af142c0d6819c96ab128c4364b4f80d22d3a5a3c08b050e2d1a5a9c5150a26142c5a8c1cf039a07940cf4b458a162d122ccc6150b312d3e0318208969b022c1044b4b8b8616742b24b4981162d1e0f3820895fb020c0dd8afc8b47180c2d14b45828a07b40cf4b4387ea0fa25a0c1e702d12cfe2788b3d8a1e180430a86128afb17d42be40cb805228f204bc09701952cee25187d68ab30e0c1d583c70ab12ce60f38a8e966f05fc3ec460589b213c22e7c6150b9d180e3028602966b15bc03047cb8fc2045c3e545c58c2a171254dc50b033a066c0058069150d045e08b8a9a846b095411a4a9981022a6256dc35b09452b0e3ee84770fcd220e5618ac702c62a7440f817902f61d6c44184c309760b9c56d4a2f945e1d1a599c50903ee142c1374ac38a1607dc5614b318a120d9c2514b2f86b601ba596c11904dd2cae03f8af6965314242514b2780d6128a592c00514792c6e13e8087025d2c2e58d8b0b0f152b6e22f8ada9647211c52f884496430c5c588831d002a011a58fc07900ea1cfa58ec17302f21d2a58dc1ab034a1fd208ec11d01992c663b38a5f0ec92c5e23b882a962b01f40304b1380f201d45658aa10e7d2c4652f83170f2a0cb444f4b0f84262c3654084f09617068c3c24b099056110c44e4b078c1e157a582c82f15421e22581c7db0fce110c52f87e49603142403e8a2d105d288e257850f144617da2adc55b0a5529de2ad8a7695ff227c57d88aa95fb00c402b4afb86c62b9257cc5670c1a157257bc02700ad2bd628586ad01ba194a579c51515e3009c014810095430d5455045b9869a0d4444e45558b7201842aa857095df15ac0304aed80c20b342b58aeb8bfa16ca574ca9d10fd2b9e07e812e85a30a4c1684ae58a120fca571c44305992b86005819e95bf07bc0cf4add869a0d4442e8a5f10b12b6e2848ad98d122b5e249868c95ab297c4504ad380fa0d1c5664acf959e0d1c3b54ad1805200fa567c1d715962b36030856f0b0b07fc2a9c5530b092b2e03e80790ed52a6607e8a98959307cc0b44ac783e62b162858ac38a12044c1374ac1886e0b4255fc50b0a1209ec1334abd83de09ba55dc1f304dd2ae607c8aa6956b1454289850b0396073c0f78ab4956f073c55ac13f033d226e2848a5f065e0cb4451889b11620a3c55788b915670d7c1f94ab18c1a16ba557c343020e01842b585518aa216cc1654aad8aea183c2b44aab82262aa6285850903d209fc1354aa78a1603aa552c50b0a1209ba551c07f007d031e04b80c695430cb418b4a9f804e00fa2f5c6230c2a17aa54dc50b1535058e54e888682bb05740038162953b142c284827d04cd2a6e04f80ee953300bc02b4a97869e0d2c54ac8a314be22a2549ca8f10252a460f98a8f827a05a2546c1f3151704f40b54a898012187e007815a8ab7187c2ad86118c22143a262c4c509660ae41cd4a878a1603ba134c36307e5099e134806904cd2a1626a82b3073505260a38149099d15661c985c909e615643044a8389aa148a027c04f067929de26c852a8b2f29dc2cb4a818c02162630a85888a97152c2de836e94ff01b41f84a7d949e00422cfc4e10a55164e2cf858b8c42164a2abc58b04ea155c2d14a7b842a29462878a510b15171e30285c694f3142427285368b9b18842e64a778c4217fa53ac50b047608f410681988af315e4539c6050b1529c6005800d083529be0f6819894db122c15f833494d7134c1cd4a698a7a1402533c141027e2962532c23b14b204fc531c1ef03312986044803e94bf0d7414d831a94bb025c05d45078a86141a52dc0bb0016058211fc50b048608fa52cc50b047d295e284854114ab091c2914a5380ce01ac0984a518c0a185a527c1410286133a526c35f0635292e088812e94930d9c0374a4786b2291608a83ea948715142834a4189ce141251fc087022204c251ec087007d04de04b80bc826704dc031813294770ecc2834a3989a2141a51bc4d109ca140a51ac08b050e0822519c36d0b5e18342de4a3183d61292202c4050a4528be3b383bb0ee10fb62a3852287d30fb403583e8945b0454515c3ff06b20fba514c24b0a45289e1248522944b0f241868481077a143c2e68a238c421842510c6010bbf18542ef44b7898a12dc247852287870f2418683c2877f0f141df4a1f86ee0df40374a1d8bfe286e310861e943302940744a17899212fc22d8455142b07d40b44a138e1a0e9c37a4a1189ba13ca507c385070e0042506c24f0465282e0a281ed02e1) (ReplayFast.packedGroup 6 0x2e4e21b849e971f142c5a28b92843b2e3c10e81f503d6074403683bb020e2e5452f8aa106360a343c78509093a10dc5b88b9b869e2bb23c7c07900e61e3a5ccc83d02f2205a5cac1f503d62c8a5c7c21d03ea07ac0e8806d07762c8c52f831b051a2e3c4178b9182f221825c7caaf16e320a45b7c17910b12c8e42e81791055087628484a3043a0eec05e85090a160d843d0c26f111508762848adb0a122e443d081db16e20eec083821d0a120e2c452809500f60d1403085670ad215ac306860f0bfa16f42ba85810b66038425188a5068a01ec0338365113a2dbc591818e96e3142456d821d0a121e840ed8b910a122dc42514b8d868a0b3a5b8c3bb114a01ec083834500c215ac2fe85b30ad2183c2c085750ace18342de80bd00ce0d9444e8b6f031e2c8c070809101912dbe09c800102760b345b7882a964703c428981a11646015c02e803306692c8e45283450a12144c28583390f2e010c34d83db06d91e861dd8b8d171e2dc4591421d843a1e840fb8b95111d1e8605e85090a162e54137888e843b037406f821d17320dac5cd81d103d607dc0f88ac510821e844298073002a06945ac8044973b0d6c5944b99843a144c5cc8361062e0c6c1468299067a01045cd81d103ee2b145578adc97372e045ccc21d077602f4284850b11162e5e0fb826e972b142c118884b168a07c45c9c19f106a04fc0ba880c97230d842514b8186c22ca210ec3bb0a1608c45c087f5168a07c40cf813f043a2e3e28581f1033e003c1b0831a843b08744154b8184620eec06e80df017a0d3c5b8836b011a0d6c5c0884708ea0c5c039801500de0c7402381d116b12dc61dd80bd0a262e341b083170636003c1468299067a2dc40408aaf00de07c44244b8d8a16211c5a281f116cd2e061ad850916f307c42514aaf80f62aba5b8c50b03a20754037819f010620f25b3c19f105604fc10ec175100502f6284806900d6043c10e807300f602f43c087e91542128c5b340bd97020454089821d00f601cc05e8b4508ea2b141188b8d16e22de25c6cb8916da2e2e3cd8aa111552e263cf8aa111612de645488a716db149c5b64b71817a2d1410e807300f6045423a8b8116ab0eec23b88b8958b223c446879307762b1223ac84b0f1621241dd8aa1108d087605e810f00d601a423a821d0fca297c2298b66952f15c4030421d88ea02f45a2810300d601a40888113022a2b745b887f516aa08c403085690c1e15d45c08a9714be2de41c5821d012a038210ec3cb08ee229c1dc821c87170e2c3ea4b7991720eec54a4a9791420eec54b889c96e32dc40ed81dd1112114c4494b71968a21044228453166d2d56035806916522dac4508b7916e12b76444888f14be0eec44547f596762c8a23ac7f5170202f45a281131082224c23a8ac188ee222a23ac0bd168a2b0408187f51702224c42081dd00c201ac034817182e20c6a239c31d062d0876239847504391fd605e8b4517022b745b387f516aa211a3facb8115ba2d9c05e8b451582040c59b80610ad2183c2c082311712063c0d087f4971302f4034813902d11fd63fa8b7d80c62dde034820696eb10dc0b74b6d8a122e2a5b3c0bd168a043c5afcac30fd92d5608a8b3b8776212a59bc1db16e92b76035831b001e2b720b8c56b0bfa16cc0b84add817a01a40b44ac197020d441a78115117121a65a183728feb1fd4434811310a521a63fa806b00d214244348add16a921a605e8b450fea20f4035806910d2216452f885d08a62a4e23b886c88a714242294869817a2d143fa883d03b6040c030856b0bfa16cc0358a9310d22b04166828d05262d7a560c06b00d2142421b843916f92a4e08787f50fbe02f45a2883d04622db4549886c952f0c6c007816895271424285811510ca1a9629386a48feb01ac0348509094602f45a28ac70f9a2cec54987f5069a2dda3fac115017a2a4c3fa8527158205fc40647f5817a2d1456387cd020601842b685ef0b362a5c12c8b3702fe1fd259bc10f017a08c45608b36952702f40bf8a92952f02f45a28ac70f9a043c081806b16ce1fb408a88b9152e01842b585fd0b660eec4548a5f06362dcc4514b67821e02f45638b450f9a2d9c081806b171211dc5bb80610ad617f42d98b8f171a1f9c52f831b16e61f925c7cb770a4e124c08a806b114e297c18d88a1051a0b325bbc35316ed2e3628482311717142c352421d843a288a5c4c5090a1604544258527170b093c3524b7786a204542d74b7194be229a5b3cb45167704544498841111e11dc08187a100c215ac2fe85b316e116e62dc88a3069222a256ac56700c12b16550888a8f9b2dec0ea88408f7b21a422488588f430d2c1a7888b14be22223bfc77f03c2078c411477f9072077c44945af95aa229a0ecc3bb108d02f60888ac500d2142c3e080bd0f86067c09f81750f7902f6562806b00d2142459d8ac50f82076408a87d516ce043c3dd80bd07170eec3e840bd96ee043c3dd810300d6297c18b831b0f9e0c740068009051a0a6422187cd00360b342d785b10b66183430785fd0b5215342b582a7000601841c5809300e61e843bf80fd01792dde034850b027204ec0cf87c2958b2ddc10d8b77158a05e44378853050e2e125c3c06909452b160348ac4970b018c034820910a517e630a85f9095d2dde034806b0a122ddc08a883500d2)) (q (ReplayFast.packedGroup 6 0x28ac424421d8002006c10e430b95f616e210ec84d168a20e421f884d168a20e40ba8b7e83bb07540ef881a8037142405e801a82e3142400dc36707e5000610e801b02e20c2c0008ae9111d00060ee8105046200020eec07300f62e2a000c8b903ba297c450835106e21104432800102bf142428584930d610006030856b0bfa16cc2b4860f0b020b340c2817f00020a3c45b880d031e225c09e8429007206840af444194be22e4450835103ba01842b3860d0ad617f42d983710b7a02f40f383b9115611045ba82cc88830a3418c831d06dd0dc605e8835043603343ea430b8036212c5a28835061607945c74171843a006c45c88a702e201e403988650f360dc40d7c1e5035d05c610e801b1172229c0b8888f06e202f4284850b157905c610e801b117205c45a2837082e3087400d88b902e20dc623b884a82e3006c41a821d11720d3408281e300c205c4185c17910c905c62b4860f0a9a159c306855d0036142c0f281af0336067c3cd81a10272005406dcba7008a0c2c025c0db0005006e10e87a1003605c4025837100e601ec5638ac486e3006c10e87a102e2012c0b181dd16d6041c03085670ad618342fe855d0b7a16cc2208ac710a62b7412c888d06e22b12220c21d16d6041c00d87a102e2012c0b181dd00c215ac2fe85b30ace18342de80bd03ce0ee423a8a5f04b2110223ac88d157e21ea239c0610ace18342de856b0bfa16cc12cc36f063a0b2c14683188097041c118825903ce226c12c81e70095096601e81db03160964025cb6d16d6076c030856b0bfa16cc2b3860d0b7a157452f85090a16228c436847300961ac2239cb8911620dc60d2835508e62e9a12ccb6b00c215b42f7859b06e2149c12c82710a2a144c1048083167207341024371817a0ee45b580610ada17bc2cd856b0bfa16cc2b3860d0b7a297c45188b1009609641388b7500c215ac2fe85b3059a0a345b3831a82e3006c3d0821d02e20dc423a807900e601ec56281e90cad11d610e87a1003605c41b8816300da0c6c14681d114be2dac08380610ad617f42d9847503d22dc45cd84430bf511d610e816315ba2b8c411437180da0c6c14681d10976297c261845f16d6041c284850b04620dc4030807300f62c445c485270d5e110c58243718a12142c352856b0bfa16cc5b582cb114505c63d0817106e201e4039807b158a2aac32b4371803608740b887a114be02f41b88b7110ea11d41aa8b8090eb2dac083816303ba01842b585fd0b6621d42218b8c90eb208c2fdca9d103d0dc610e8b6b020e006c0b8816303ba01842b585fd0b66159c30685bd0f42297c05e83b908ea21d408381dd00c217ec1b8487594be02f4284850b00961fd6444826b04f621d22fdc5fb08810dc605e85090a16208c1b8826a8bf715bc2ea85f103ba2e7223ac0bd0a12142c137888c88832aac4444171843a1e8400d81070a12142c11886a502e201cc03d8b8882e320e40ed84bb14be130c22f8b6b00c2159c2b5860d0bfa16f42d9844114be228c5b580bd02e2012c45883b986aa023c03741718a12142c0b386ae80970f6c165836d051a0c7418c401b817a1424285801b00962d1455d88408097006c025817103de0794411817910a505c6025821d0036058c3d080bd0a12142c5d281710efe075c0f0826b10360dc613d881e82e3142c0cf800f06320c7418d8355027e066c0d084bb14be130c22f8b6b020e01842b3860d0aba16f45d38ba3065e01542fd83db15ea0dc44178443113d058e0b188928097006c4208aa5003621040f48b9880371e8410e8b6b020e1454289817100da074418b831b063a003c004828d0532012c5a281e70fea210c41e8aaf003601e423a80610082159c0e5860d0aba16a402482a9161610740af404b8f4205c4036831b001e074428583b903ca0674025889b80f201ec32bc78f15422182025c1a1043a1e8418d8299062e2dac08385090a16110429385fb06d62a8435880610ace18342ae8317063a03740258b210f12110c5ca45fb8a12144c285833d00aa2ea42848656888320e421fc17910d90ee63d0817100da0c6c14681d1043a1fd44268aaf174201cc23a41718f4208745b58107174a226c5a287f5166e01841dc835502e10ee61dc83bb168a21245b58107166e01842b785d50be2159c30685bd109a149c24b843f088212bc2fd85f50bda0dbc240847a974b02f4038807900e601ec23a806f06aa21840d7879891370874126877f0f422dac08385090a1601842b3860d0aba226c2938ba10336067c007813f06322e945d4c0dd0d612e9e00a8048974b0c740d080610ace18342ae850900962e8c02a865697471e240ba87849743149c10e8b6b020e09343bf80610ade17542f887f5102e2e762218496913702f4285884d0336067c0d0800f027e0c64409831d11360064024879e972b01842b785d50be2125a5c0c08d00dd2d9e03382088f4308741dd87a116ce211c5ca888b03e607a45914b67968a079459147a18776087405e85090a162d9c4238b810f412d9e2858b4516cd2e561dd8b81915208c45b6421d843a2e545d08b80972b08745d08b9d043a2e545d0c1eb03ea21940bc8834972b14245ca84a2973f0d041684b95843a229c4558b95111e2a9605e8aa4972b08741b288a105260d0403d8509020a2e3c42581db00c215ac2fe85b3059a) (ReplayFast.packedGroup 6 0x22ac22186ad8a4e1c722fdc13900da02f42858475022e03bc005819f0f6911d600087ed0fb61e24561430b8272000405e850b061611d42cd85fb168a2cdc3c286ac8bf7000418584750b3604e43bf87b688eb01b405e847515f60d7c2fd847711391ede03680bd0a161ab408b80ef0016067c3da8a5f1052086c3e747b58f2a1ec423b87a08f631f5c10d88388d5b01ec19f806d0002142c3f287ed14be2b0c3f38b57035e066c3ec87810342018400c832115f201221f7c07b067e0fbc188c3110fa10c2e09c86ad061611ce28580bd0f090c2e285806d017a03bc005819f022e11cc1af830b02121f5c3e8879988ee1f0a185cb370f621e64185844304361f5a3d8c07b067e0fbc3d0c69b105511ce164850b00da02f4077800b033e0dac19f80010b3611cc1b4454b80c2152c2b34473966e01ec2394799909a110c40b4795902e086c3e146ad80f60cfc00087ed03c61ab45a28ac306be166c23946ad80021fb43ed879515860d7c356479580021e265ab81750fb11ab600087ed0fb6110c0f1807b067e166c030856b0bfa16cc167413982720004251c7cb0fc2142c05e845381de026406787b0827314240f5845305a204e425142d1800202f4039807b0f322ae43f4413980020d9c2cd836506c20cfc16881db08a607ac05e850b02721e2435687e9022e03bc3e980990f27033c3db4789800202f428587e50f0b03bc0058b408d5b000405e850b0ade1f9c08b80ef0fa20264188c0cf0f6904e616881db00020d9c2cd833f00c215a4307854d06ca0d8422981eb06221ab409c88a48623000405e850b0fca20a444e80ef02760c4404880990006005c3d946ad80020d9c2cd8361067e15bc3f3882b022e1a6e10d87d085a3114c1688b450d351a9604586b08d3700043ee8697822e1f0c28580bd01de026432bc0cf0f4d114e1ad826885a309a416881eb00020d841b383650d2e17ec32b859b03be04e2168c07300f6114a09cc33f03d601842b585fd0b6604e416845fb800202f428587e50bf6211234bc001017a142c3ed85fb102d195e00080bd0a161f9c42385fb95c203ba2cdc109021a1f5408b87ea8adf14245c983ef8aaa2e7a1b8c06d04dd0c2e58b883884d701842b785d50be2149c24b41e18ada12720afc0bd155104e62848b9281bf0794037404b811601ba00dc2c905960b3c146829306362c2445440018002006c025807900f6037c55585fa8097000428480bd00960fca06fc509145a223206dc0830d61012e00d800106c6012c44480db10b22b1c0bc882881b702f4284806d0a16006c00083630fea012e00d800106b2012c44680db10c22b1c0bc882e81b702f4284806d0a16006c000835900962234135827b10f5012e00d800106ce058c1af804b01b62b1c56040db80020d9c06d801b02c6012c1af84771645036e00d800106be036c4458abf10ed036e00d800106ce058c23b804b8036012c5a28ac71081012e00083670096006c0b1835f06c60cfc26184bb08be2e6406d80df02be142c35640db81b6075c0f0881a8097006c0258b4507dd012e00d800106ce058c1af836306b2130c25d845f00960c2c09c8371035e0fbe555884086e3006c55587928273144c0208321067204e2185c50b06e104e6284850b0d36124c34b404b8036000419f806d017a142428580df01ba0c2c09c804b035e2104135827b107d012e00d800106ce058c1af833f0f16012c3c4430b803600041b3816306be0cfc423882b009707840254139802a0c84023855f0c1e16fc09c401b800202f4284801b00f60c2c51683d915fd0c2e000801b00e601ec35280790bf6166c05e803b0a120b2418583ef0cae2a8418b832f07fa0bfa358c1e700dd0c2e000835f06151a962848a2d0f31195e2848269145a229423b88b08bf7142451688608b37142451684538f3206bc424430b803601ec039807900020d6410e88a510c21e640d784771091006e0008509017a2acc00080bd0a12006c19f83f2852b07d422942698a122d6a00dc01b000202f42848295061611dc134443f8a1210fa2b6c17902fa1ef223ac36306ce228a14ac001017a14241f9801b03b60414030830b08ee15ac2fe85b30ace18342de823100020f641ac88a502be0b341b7829514491106033806d040d0dc658486ac861700042848371061622a41b3843f83ea128a1b8c37106162c8a1b8c0010a120c2c454836716b50c2e00d81db020a01842b3860d0b7a0004185830d02710c2e05e850907e608761ac8367116104e62848b4306d9006e000801b0a1202f4559401b800202f400d830b043a078c082800100c2159c30685bd02722d142848371017a2b921b8c35910d2212209cc21d03c604140008371009604e421f426984d2227221fc001087e02f42848269105110fe05e850904d22dba09cc1e3020a036e59180bd0a12036c40d813900da0fca09cc50b033e04fc0bf87f081b701842b585fd0b6602f42848443173e0fcc1ac8b908097018400080bd0a1607945ab81af0336067c0d0813900962bec44e85690c1e15342b3860d0aba20043ca801901b5012e03085690c1e15342b3860d0aba10fc00c817510561e24149804a887f15a4307854d0ace18342ae88030f0a0a4c00a804b809601121b8c1e3020a01842b585fd0b6602f42848847102e0dc4134884486e302f42848443173e))) (q (q (ReplayFast.packedGroup 6 0x21b2134c0870a1606bc1dc803e82e3024400081710ece20ac42e8259835e05cc4014171812205c418585150a26142c134806504b206bc1b8c1cf06e20672164c1af05910c3e000850b0eae021c0d7830f0773001c0138b5303390c3e000803f0ead05c60b8830b817a0962164c83902e6204a134c5150a26142c55b819a82c709a40b181f10a122c9a134c5130a2a02440b181f10a16066c0cf813f039e0204003806f06ce2a8c12c41638a12058c0ecc06b170d05c60488b3b05920764134416381220774082800102c61d9c4158847027608c405e884710ba00043b385150a12144c28581cb0f2e069403a818f0cba1604307856900c20f844538a2d114a0ce41a18659113a0c9c16d889482c702442848163145a05c40ec82c9017a14245168258859308c404881dd020a0b240d2807507760c3c41a80610276160a0ecc509145a07620b8c509145a2cea0b1c09102c605c4185438b86822c52185c0bd04d1024e04980e084d3145428981cb06722cec11882c904d20eec45542c987761e6a134c50b064219640d281d9877621920d7c02b1479058e0ee810500021d3c3b587530eae01f41a08231027601842b4860f0aea16040c781a1034a068c39f874b00622a64040874100ae024c07880e0812302440b187e10fb60444185416382c621bc143822282c702440d78091022a0244035826900c601a42858b5504b20e2c0b141af9056044434d416383b2212a048c09100020ee43a34091812200041dc875e81230244285816303ca066c0d081af16ae04141f7843f077200041648766887f023c1ab806e8773058c28581e50772067a164c0010ef20d3416443ef8a16058c0f2819f16ae06bc0cd81a1012204141dc85b900021d9c1648259011e0d6403743b981120dc21c5c19f06e3001c01f42c980021d3c3b5874b0e7e077c00f832100ee08765ac804882bf057c0974163843a0244164888b08ee058a164c0cd0f42087404880cd059211dc41c42c984360b22188c0010e9e086c3a1421d819a0872048c0cd01221f843ed830b84361eea048c0cd01210b46044806e812307ac0488a3510dd0246048838b05a2086c41542d187160eec10d883484b30004517421d8f2a21020afcaf3007d04e659280c8817b009c551404b90ee0eec43f401b83d60822000c5090a1602f40008abb000202f4284850b0096006c077800d06e20c6a00dc01b0271012e00080bd0a16012c077800b15be142c02580bd01de0014005801b0002057c0f08ab9156a220c0ad8b0a82bf000405e8b328097000405e85090a162af400080bd0a12142c025409186ce09a2025cb970615006e0af8000802f0d9c21f40018002128c00d8001017a142400b804b168a0b44188809114be0c2400080bd0a12142c10e8a950fca03bc006831b06be16bc2938720843b02f428583ef04b203bc1dc800d01320c6c18c833f06aa0c7403085670c1a16f41b7821c84b300043ef87ed00f20d4403085670ad618342fe85bd0b6609645b9831a87df000405e81170fbe1fb403c835100c2159c2b5860d0bfa16f42d9825906360034064425980021fb41a887df00f20d5412c87e886230d8421f40919566166a025c01b0272142c05e80ef0132045c02581790121012e3e3821b1035005e00b804b168a0c2c28580bd01de026408b83110592195c23b80cf0f710b263cc87d683c32174549883c8097006c09c81170a1602f407780990122006c09c811702f22d9200bc04b087e006c025801703c2045c05e850b01de0264048801b0096005c0f080bd0a1603bc0068179003621642b682d483c300043ed850903c1005e025843f00960b241f7801b07722ca40f8801716450fbe00080bd0a120fcc2cd43b9817a2ae43c7401785260d240ee850b017a03bc04c811700c215a4307854d0d2e005c048c7c1019e1e9200bc50b017a03bc04c80910276000c00b81790f550b26025843f003604e600087df000205e43ed404b803602f428583650096045c077809902721f3c06787b28273006c285806d017a012c077800b033e0b4404c811700020d9c2cd835b027205ac21b844b05910b465bd87cd10790b261f788af030a218209cc50b017a006c02580ef0132045c1ad821d02720c4210ec7930fa504e619f801b03ba00041b3859b06b60b44036856e809700041b3859b06b60b441b2833f00da1f7c3f387e90fca07542b7401b800202f4285801b0fc2114c3e5401b817a0874352821d000202f4285801b0096297c18d87e5001a03ba025c139043a02f423a804b03ca045c23987a10a1602f40778099022e11dc3d380cf0f85006e10e80bd0a120fcc09c877f043a000405e859b00360c2418d800d051a2a1c3f68b0306a20b342d985fd0ad6018403982d115421e0200dc4bb0272130c164845f043a02f4284801b0772045c02581e50f2a11cc23b8b090d5a229a239c1170f610ee600080bd0fd20c2c04780de803704e416485b90002166c3bf821d00f601842b585fd0b66006a185c00116bd0876185821d00da04e45a28473000202f43f487ed07722b0a10ec001061608740368139017a142c2fd871d022e03bc005819f0f6a297c1dc889e8e3b1fa41ab87e4843b01b400080bd0a160d6410e835f0fd2229407784770016067c42445fb897604e426182c908be0c2c03680bd0a1217ec1dc88b1105e) (ReplayFast.packedGroup 6 0x139c3dcc54507711ede05482168f6b11ac21647b389c6103c511475f8ebe0fea3d8c15704251eae10a85810c1613ca3d3c3af07351e862b3858c8f3f02b410a479b94a2084a3ccc6010b12084a3cbc40d08491e561c183928f270f3c2814741872608542e5c5810b950e463a083908a23079c545414b8a36145c288820d099e052c52c41d383a62cd23c7c185138d1e2e089806e8f130a1c102478581161e0608a806e832f04fc0cb477f822607a413f82648ef328842784775967a28423b8c91f01a624223b5c22306e11d9e00a8321008d1d9601a80c08ebf15d429a41ef83de01ba214c03908520582105c35108720b32041c08300b50816105806504091d6e12a8a11143a14aa3abc40b0849157e2af85dc8ea7151429140bf818a001405f474f85660e8a3a5c39b0e8f1324216474386ce12923a0c56f0a691cfe15c83a28e3b0afc1f046ad857229aa1e0c3db07811a9626981dc8d3702e41d04697882a104c00845a38486148a095c5a304e90496095812500dd197612682748cb32cf42774657827e0662310cb3d09e518760f782371659186e040806e8c3300140ad46178a420cd230ac03300b1184e01a81608c1f134c0b0460d804e01622fec09f16b917ee03b8021064e01222fbc08b15ce17d654c80fd005e06fc06284d50bdd17ce5b4812e8be3076c55645ef85120a1429145ed801602ea2f4c3c50a05179613f85e183d22d322edc1e90411176614782ca8bab0d8c16a41c3864e011a0e0c1c30382148a2e9c1f709490a5e14b82d48ba300ac01f4405851e0b320e4c405026907160e48521038914ce29983f08b9309f411145c3820e16422ddc53d146d16e610f858b0b0d16ce29a857507f1057e01780fd02bd16be03e836e8b5701ec1b645a7806a296a2d2c50b14c916761a182cc8b37134451d45078c2a141a001c5fd000516463068ad48b07169c2d245818b4e16422bfc5a70afd15d62ed85d88ae3176c2e8456f8bb617222b6c5db0b7515ae2fa85ec8ad317d42f445678bea1782257c621095d157e31085e48a9f16742f9454d8b3a170a29dc5d50be114e62f785d28a6f183c2d5450f8c3a143a29ac61b0a1d141e309850e8a0b186428745038c2e143a257c5f7095d000e2a780028a03044c58d44ff89a229a2251c4d10a0d11d62688a4088e71344521442f89a610ba229c5090a7510fe28485368477142c11d44358a1214d2219c5090a7110c626884fe873b13541ce442d89a610b21f7c4d308690fb6269843087c3134c21943a389aa0e8a1cfc4d5073d0e6e26a839a874313541d043b989a214021c5c4d10a090dc62688502847b142c11e42398a1608e21a6c1050b3500060008b18869700043bc431180021dc2187c0010ead0c2e000874e859300043a1429580021d02134c0010e8d0966000875e843b00043ba41e18a7e148a0eec48b0a45057e040805900ae04bc0af819d891e091c0e3418f822203320afc08100b2015c098812f091e07041f64139822204e208bc48f066901861ff8a46809704541fe8130803b04541f840178096005c000850b021e03bc0028a3d0ece1d7c0878aa701ee03c455c8117000214243ab8743163e1cfc3a081d5021200740af80450abe183c2b4838b00c21dac1a58a2d0ee1057e00081a1034a2a6c3a9404b8096005c285810f0f09012e2858017021e03bc002808b0002012c01f875e8097142c08780ef000a045c025413b807e0246000875a8097022c01f8310802f02445a280170fce2d7c0af87e5069204ec3ef87e100021d1c0438b450fba076c0d7803f0fb200140098027005a068c5ae87810fc61eec03a83230212087200bc18f0122005c0ce81e100960774443404b83ea2cc402541e1810e12cc25d8511007e2bcc099812f045a0ecc08a84ff05f2101a0cec017010e024409d85150a220a2c01f8007033a12cc26184bb0a2208a40b6846d09fe0b9422a419d802e0244043803f000e285200bc091168a06740008017145d0676000876706161de20c7c091168a04ec0008753010e211c41e85150a2606bc01f81c70052009c579802d0f4e1e2c5858843067603cc1918626827702445a285150a26022c0c781af027606720eec47710ed067604581e7040d063e04581e7041205c600082870eb5058e09e816082bf0d9414a413b953e0732049c02b14c1024604980910fb61f7c0008747035e05cc3ec40938122024c411885300021d7c0d781730ff5024e04880931056217400082590ecd024e048816302e204542848a2d033a024c0af830f069a0774082800102761d3c580882f010e04d41fa83730b8616742b8838a8277041404881dd02c614240b88a2d033a0454049815f061e04ec1a68509145a2b2c030856b0bfa16cc000834d022a2bec3b2829315c5057e048816302e206742848a2d022a024c185813b810e057a049c1dd020a21b441c88b1068201f403085690c1e15d42c08093000209a43bc409380021de40438105109a2d8409d818f034206943cf8af7153203c404987b8833b1424516810504e20b240f0830f033a02f40d780870a2a144c2858370833b0004285874f159e06840ce813f163907860ee85150592144c28581e1061606bc0e383b9102e1fc411881a30cb50ee62848a2d061606bc1388105017a2c2c5698173100d0c2e00084770ea50b2600087790592)) (q (ReplayFast.packedGroup 6 0xe9447944fb861a0f021dfc4d30a16083420a84ce86330ec4237887686271c8415c831906260efc295847d09a60914285852309f602e43a583e102b6299c07d833b0ccb120424186648a57120c345450d8902120c33543bf8e1a0c641ed83c5048a14d42ba83bf07820c3436f44d988d20e2a1dfc245091629b419d836b07f20e941cd83a30992133407d85a50e390c4e38683130a1a11f426c43138e1a0f6c1e282450a1e184453b85810b9a09341e283130fb613343e183be89b309141ed84d9095618042ff85890b9e286c295824d0fb60efc06c823b099a132c51d47db87022a7a3e1c0d904751d2e2648415082628dc1d0456b94820fb22adc42d14b60fba27dc3a3074213ec3a3450587921b8a255c4f309e20e94230874a88f701a40908a7488f3122c47f432b89a6122c3ec43198612297c386831908f60cac18b8361116e1a341ed866908f21a2223dc3190cf20c6438682450d160c241e088ab090219a2195c24509a6142c24582bf1116148c21684fb06560e6c1d1833d01f61f6a18cc70d09060f1418c43c1878a18442e685050ad60f6c1e087c301b212b4255847b0ab6062c53c43198a1e16041228a9d06312a7e51083a0953b122c15f888b14820f82455c8ab1117132414f4319842a0c64054829d11152a1e0a882128fb71324266829d0b4a0c6424583e086270e840548a7a82970e8426a806d00ce0c4c1aa833d005e1f6c02b851b0a9202dc07d8011029614b453a429f857e0e8424584cb082a0a7c531831b013201ac1aa8a8701d128ee1d0839b01520e9451d847d14f528ee1f0842d029a118427a48ab857e122c38e842d029a118451d44f5915613d254dc7a10ead2a561e483c50dc92a4e1ed852895170f6c3874a878d36004414c833d01f60e82531ca5914c608ea540c9c102f223ea35ac3c507921ad253cc24d047919f60a8867c94df00e401a83a0913f227c0cc47798b2a180410f84f102ca118422c4479890211e22f5c1550ff1108e23f8779084511e623c85eb0a51227e20a889e8fb3142c3ec45298926137c294439187060e42535c0b10f8d29a604080568fc702243f14a6589c612ba52dc4cb0b491e663cc8a108faf0a743eb4845908a143a384c3a70e11199e23f866688f3103c24984788ccf120c24086668c7702cc3e346338c66296c31783cf0c75296e1e883d70da918ce1e983cd07aa18ca52ac03100b1294642285e28f8f1f1c3d54a47810a0162521ca8109dd29060a6821294771e643024883910610ca26dc38309b50cae195835507360e1418d45a38a16168a09dc287027528de05b8010946b0c6c1aa833c945f01ac136469b85821a6a516c2470ea528ae129812a833f002c006819f00da0c6a510c0a9042928761bd806e940b02c410a496f89a2150c291496d83f209da2acc0b10ab1258e11687f892c30a7c18d48b98a8210d226dc40f09b617e445c445f89d2117a47fc2b50f6923ce3cc84f49173180427848b788d21044458484788d2211a458c4e708a922be2c382129157117430048a987061f0a2a5c07d0a95229e0048160914b080c0e7475389a21d4a451c0690269228612886a2913f04fc1f0489d856a0f8215bc2b7067920fe41f8a10825704ac508489b92c625bc293896c8cab195405987048b9707941044219872e172c10c489785ea0b7422c4895967a13d2424c22510f91f6e28587da8fa70eb43e9475b89c21d6a2f8c1050be1057e289815e8b5f0d1c2d7401f803e21223f1c1e70fc5070e03b81c287830f141e04893823603a2447c1eb1469167e129859e8b3701cc5d340ed8a86166a075c50b01da0034075806b0636046400b48438a7a210a446c53d14f1222e14c83a09113146443f488786ce07c40374883898208e243fc3af080d21ee28c839b097e0dc243bc39b097e10c20a9c46302a6121c3ab487583ce05ba437c1890eae177c2bd486d801600140b04869827a05b202ec08500b914ce1b381210a65219629f843290c3120423f86e690bb29640d685a48c1b01fc30644198832004242cc14514dd127e088808115cd127624e806d093d214e193802100ee0d0c14785d90b622bac29b85c1054e0ea41b64551851e0d0c2fd85510ac11f3609887cd025d21361e3881a9097056c1f045f7885a06de26483a082bf17dc54c81b702bd21260d58048908f104421648458b020862421c4e50861210658682148f2b0f1c3ca483f8c0220f62c482148afb16342be81889073103423f8424906b104421747ed8fda23aa22ec5890431116622e84bd08b120be2478055067920ae0aa821289ff139427f4829878a156a411c48d0a45206e0588396902f05cc0ba88f090271e84109480d82f203544a4480791a20344463480389ce11b42184801826a092409847fb91fe2624067896c8feb27cc2218a048fe3094c2cf82730c4b160c31247ed82e623ca3f5c961118e05f44a947e982f205d44cc47e78822116a3f2c17913a51f8e01f800702d11f86121823a8fbf019c09a47dd85320c520a4c14902d11f6e02b87d9848a148a3ebc29f099d1f5600380ba858b0b1401a83e08fa704ac27a463d815a02c431e47d18a16090429147cf89d210d23e6c54714a91f2e1d88a848847103421147c789561d023dac4110f691f0e1e283db07791f06125848f00aa072a3dec25304e9017e019805e8f77) (q (ReplayFast.packedGroup 6 0x24c22e6c92d034a265a0e1c0210385171e00586188b4b0a6400845878636005a2abc5570425038e47e89d702f2270a053c0e30222029a14fc24f0d65039605b80e5053d15de12985868ad715ac46e87e91321129e0328067094d15ae2bb856a8b0f095434a457782fe05cc47345719202276c0bc89c68adb283c00880b707390ce602a83388ad726cc3f488ee8ab70954347409b8136027426745338a6626cc0be88ee8a6705ec0c288e68a5f0eac37a452d85660de454283a3070a14b428c80fd067914b620380fd0a53293419b450d897e0e6a27dc06500c609b2255c47713f5049620383e5024911ee0f4826c884b0f2436b440d8a860ecc3b5411b881a288a001c00302361c5220cc8130849046e08d870c882f105c20c4453855e0e8208dc11b075a046c23f84528237046c1e083c508fe1e6a1f5c26d03ee07cc22c43dd96960db21e1ca7304260f060ab86768237046c3864393878e1bea08dc0030e2a046c1e284d10a8a1f4423e850314e61ec433a411b80060d5408d4391819e26021aac48308fe1a0a08dc11b0d820f14283862307b6167a08dc11b0e410c560aa83548237091408d831486ab204c3cb43158a7a13443ec822f07620e9423e86f5079a14d41c183cd0ade0c52195c16708890ca61b087d706350c361ba8a1c854702c453d422f89ca12aa10cc0b1043106560fa8148825711bc42140a381462d72083c35f062d000e0018195048a046c083812b000606542a2832b029e1c3412284810c22143c2e6858105460c344548a870cf1041e0958003032a1514195814f020e1c34122811b0a8a0cac3328611143608bc2a2832b0cca140c2e384e708620e943698383062b02c41c942a389f61c1a117c6ed15261ba20cac003032a11bc107c22309fd0656083870d000604ac1078479029e104427387210cca0652107c70d0256083c0a7822f0e0e19941c187b30e7108be332812b029e141c311824507820f6c18685290b3e1ada107c10709160fac15a820f08590656287858107b6065428c8431074a1d7a0caca41085d041e237800281c3002c0078388816b019c1f840ab86be0c52001c19508f61434095814f0a6a15b4296838300061c3c055830d144a0fdc194838f14f502ae286850314e62a1c33540038a5a0e0c095814f0a1a14d42b78391072602ac05a80e10cee143429a857107060a842818a7301e208bc3d9810707860a8c51283dd0005041e375841108d615aa070c3830a1a04ac0a7850314e614d42b880f1045e1b94340835505462894083800381c2084c00185768a5b04ac37b452b8a320fba275c3ab14d511ee0ca84eb08f5141620883ec89d713742ac44af87b210ca23dc12b029e12bc23d83ad0ee911ee09586fa829f0f1c23d4003829e000a257c4810906198a1aac6e506aa0f0a23dc3c507921b52107c4150826083a234c4830cdd0fae245800900a20b0c19d43bf89ba087a1aac3830df9065615a81948633052c11c404f811a013a0cac48b02560d5418c832b0916091419d83eb00a21304296819504710d56245812b048a11e418c833b06aa014427583bf02b60f8426580f914c50fae245833b06aa01441df820e832b227c0ca820e86ab091426484cd07120f8407285a48633003c00484131095046e272825b0ab622341b3811b07d50c4e1cd85190e8d0a7e122847b022608ea131c14b047509861b38a4482570ae4095420f848a052c00880e514c5052e106820f002104ae18982630256052c18c412b82560c4c122865d0242096c3ef83ea829704ac1898245065614bc32e814a825704ac13083a101520a7c33283c514f50c6633283a101520e6c1d282150b0229cc305850314222a5214fc26102970c4c195853d0a82122c1d080b9073609140a5426186260984131c53d06310986189824506aa098c130829f097e156c2648469152a19942818a73042605341f083ed0a3211ac21a87df094111a614f812b075a11a223dc101010204d2234c66508a70f143ba4355899a12fc1aa429f86260e1426684c902560914245832b0e3a10b429e85a5067603ec14f83a2867728d419d429f88c205341d288f30a56084c2c083c50a1d046e08d847a825704ac14f83a10152199410a85810a0a143a1aac35508a504ae14f84c9070204ac332872d0a0a11a2255c53d0ed511a628787b30b02084c0a683ed08d219f214fc31302560cac29e872c825712ac14f824506260e0430f865d049a048429983eb06c604ac1d283a30152137410a85870b1212bc3bc840f0e1504ae332812a8cbb133425f82390476046c1f5806d06ce227c28c843e8257093412d812a8c3f1334264824509160cac38e852f0b4a08e408d889f00da0faa14fc29f09570e84054839b074a20fa14fc313053e199425f855b0c3e0e8c05484dd042a16042c4860b0a1e168425586b50a321974219461f89920e0414f8665074a137427986210c0216242fc8213081e05341f6846b07921b821aac23903e20d522adc54104b610ca095c4dd02561ad43104355899a12fc21982390a32227a14fc4ed048a0c4c245832b0a820d541cd83a10d36052e0a58a6d06760bd407d855a8297122c14f814b0e3a187c18d43558916091426484cd0e3a10b42d2835514da0cec07d82f507450d5626682450916132438e85a5085a11840a6838506360d5419e80fb0746) (ReplayFast.packedGroup 6 0x24340dc82cd913e24420e4c28f06a210dc1668aeb074a2d1c488807902fe242c3b88a91122a1c2c3638893121d06e605588bb011e0fcc3be877b121a05d4489890b0f120a1c0de81b90391153e03d854e8a730b8c0be892287e70fcc29c890d022622da2dac0790a9f02ac45d453980d205a40038063007e22ec031806902d204f4485817f1222082445d891302fe0a1c48843e38da20f8c29c85b48a4b086c48643f3822224220d6c1ad040d07b60458910815707b40558923035e242c0c087e3122107b648680ab12461784488809302ee242a055c2e7123202ac49285d91226223c48841d3886e0fcc48e81ed121e079c48881f5124a07440e9853b092e01b403485250a4e24841ff83f087e7079c48881f5124a0744036806900fa0d1c54b854f092e149429383f3124122de10d8914915710dc167489383b62bba2ecc5d9121a17860d7817312151766055892503ea112c0b58007147902ae09c89090bb202ac48845d98bb2079c45445d9921a244c10d82870bc22452055c087007e0bcc48b835100120bec48f82f90bb22474575807d0b820dbc1b9831d11260fdc05548a9969a2296143891291470d4416748a1951e242a14ec35f0539227e0b9890b02f206bc45d46f981922422055c0ab12411b1e08180cc8d5f0eac1d686f8846308c412786ae8d571b1c12786aa8d23094c12a86908aef094c118429f8aee0a7a31fc2430c7d068e44f81a7034624aa44fc927034a25da449c89312e20c8c48e4893864e0c7c48d420b851e082a0b1c4d302c5222e1da887c90ef13441168790865f13444b140c3805e030a019c03309a6135414c832e90931344424484b96960dba402c4d1045a1d623f5c7511356271c0ba89008ea31d440be817711b91d464c8818311cd18fe11f8119047115c6058863e8a6714cc2b846cb8fd61b2c465817912b11b2e402817b11891af636588770ea2212c36588770ea2236a350c6a1049e1af243bc6cb0302060c0bb88e4909705ec46b4813816629ea406c2d70859107e20f8a228f8f02cc3e345979422165c506474785721d1c3d34625875e1cfa2cfc6250b3d20160be818512a51f7e0d381a512911f662478a288f07130426584548ea305f40c28183131d1d163a28751117a068c4604751834a069c46d4745917e23640d588ec8afb15f410b471d87621d3a108c00f001a0842380c48b085906de15f81b70cf90c5623f83148833119c20c41e18a120782377c7cb05660e1419d4159882a056433e40af89a602ba2f5c07b00f2217a2c2c6b108ad0b1e0c8823881b305540a8867a815f06ec0ae40458fb201141d583ad01aa02bc06c82c7101a02f4268812d109608b4440879105f20b9c2b1c87910a621ca163c4d309aa055437c40d9810e1e0c06c40af8fb201141d583ad01aa134426a8759045a203409686ee808b035406884d309a213543ef85eb01621c040aa80af0e3a04a40228813050e03643b0874902ba00e40b0800f027e1f0416340d9807e06bc01687fc808b09c426a84d109a61c040aa851f0f061d643a4827d050e1d7402280f903661d1406c8750808b1d540ea84d309aa134438081550e9205740d080f10e7a01d402285850ac51e0e05e81af0f06203c17c82e7100a214c3ff471d89a208b43e4871d0eb117ae26984d109aa04b4425822d071e1d6438081af0bd5212e268812d045a204e440887105e61d62406c4d50fbe0eac3f6c0ad0c711fa65198280865f0cbc163407f86060c1403f83310c291f7e26884d50ca9089e268822710e11f66268871f09a60a9e233871480ff021403f8304804b0094153432b89c60caa3e3c3d514f51f0e26a8a28853b0a7418d441982aa10623dec48d085d1ed604381308f670afc1cd466b86ce19aa365c6cb0fda2382365c6cb02f205d44ce46cb932a05fc4db4245801e001c122831880b7009c02d469f8b0e0a6400b4693806e0e6a119c255046508f624583ee84631b2c12a8692831712742508367086503660c580d9046208f434f47b18f6226ac4ed8173138d1ec63d8818102ee26ca3d8c99902f62642312c6250f791eae36088a10e411e163c2879788ca119c39747858e62118c39b4779813602ea309ca4f0c2509a607582688ed7077c2c8411f823e03323a5c02b02c2056c246842c8e3b021c08881348e1705140f6816886bb021c09a429b86ba0a6c16a46fd8306231237bc1eb16ce28c2254c1f502dd106658784a908311bae05983d50f8d1b96054839c8dc3110c21d89f48dab064400140fb81f603a2369c2d5001e05b2368c34f0bb10a4e1a185d885030d2414982ca813f027c4494279850209e429142a7851e0e3c15344af849a12ba35bc2b9091a1ed235ac9eb0886278a11dc24504751ace0598214873f28841cf469b875a19da1cbc3d5072d1a56473844311f11a3e17783a08d0312340db83e082bf14740af467d89161c7200fc075003d188e2468622855705d4406402380460a3c210838f0555140e1e485028cf313a424d843e8cef02b43d5466b83d61e12331c25f04ba01ba32ec96b11fa033c4c3404d809a229202dc07f00b50ac620982b10859114622884ce81cb052c07280108c4710540ac842e8c3f019445140ef821e03ba1b4c3e906d10a7e14f86d08c330ac41c283a08c23149c4d045cd8b9a273449a81a7133517362e681a30356))))) (q (q (q (ReplayFast.packedGroup 6 0x182c2c182730d7d08c62bb8230832b12e40ca47838f061164385863e8ee301743b8426b86a609aa02ec4670d21016e02e805a847b0afc11e491987960f2431b46998cca1a641e787748c6b0f2431a459780061b0c33f86a7031b06342cb4917949a10d245ec24b0f11208e1e388bc8fab119448b470188ca1ba624086e88de70afc38042b1829a1bca11ec461091617dc11e80b705611bce1f684c90735130e232871886ff0194036837e8563118415884d3085a132426184bd10451bc603387d487571194379405f87561bc202dc05f00b60c1a48bc3ab0de502d603180b491272bac449491591ee060c4d042bb85760c1c01483a28e131c2423386f08e13119c3844913817a0c0235fc4670d7d244626484170739243e0e388a503951a4e349839c89d70f4c275482390460e822acc5590de924361d6870c864714fc191482987b620a23c0c70b08ad10ce26a8a2686471e0421a431f864610cc190831f127110ce4f6832712750c8e49e89f9064627ba077c0ef020109862198261087d2386109814d12da2382484c24b1211049629f81249217123c52b48af891e28b23d0c1550816299445741538f42054a484c48f00aa073247fc129098d23f608780f7025d030e0618011141e0abe157839a91f3167407e80bb017e027454245cb8116172a479c0a9108123b64f889c30886280a472c1730e99231e4a988c702ea25221c8c39112bd23364678173119917363a285cd01a6068a470c24b00aa123c0e7465d8cba268a46ec4e706e122e64d189910cbb110c4d6464582fe23a2263c6630cb903761ed80dd0c89065626584c1098e133422d81950f0517de24582bf0bed1b3e15a8700862711bc15c83b1062610c2295c46f0a5611bc21884bd07d91ab625f83b10d59105620a813d085d09be190859a80eb01d449e807d126501d603a807713a9099613288b904dd1a3634681fd0d9d125e1a381d7092d236e12182388d1707f4345434186820c841b68b4b009122f645e864091b30ebc1d148d7941e0e82469c28f11830d4457648bf891e10a245ec3c707ae1b5a45dc4810c6d22de1a18347068228221b9c34706e522a6015816090cb045420347818a7e21943c08406914b00c40b0489f94261c7a3efc399017d1b8e44f863707a21b8a120c2410471152e1a3854a8e771f7c05246598cb21cea450c47f09061a1241ac1551056118c54d47b3870e02ea2c9c7b3099219f213ac59304e9175e26e884088d711ac41a45a189021b5a1fdc5d70b420fec13a44af934e275c0b989c287f712bc1fd459f87b2167a321c0b1015a190a406c2df1019227e1e783d70c9d223e0e28a0b0d7918b634e80b30c591aae23f873283bf014c05d41db83be076c4d8463b8ca21bfc31d87308d231a443554781811a1e02026c249009914b61d7852c8f1f05e43c743e58a7e0f922cec0fd0b39217612082628c2b020430a4823806a29f20f8c1f10cad09ae086826a882f02e405b84168fdb122c1bc82b506690fe60f9816e877b0fe41de836b06120cd23f1c41d08e119762a0865c82d705ac2888415085d1f56183829706091e2e23687ba8b47123c2d1478989a6208a3c0c35b01f50e5e05983968cb3124c39b41a38cb2068c494477d811604d23bdc70b02de07cc11c477184ce279a37cc0ad14f5197632e84328b27164c10f46c789ba2cfa1b7c34306dd106e29c841b14e21f52358c44b09510f9627483e5093210d232ec541051619ac21f46598082068c4ba81ab12fd15c605685708bc313a421945c9885a104c19d4099813203a22dac02f148d16760408555805e01622a7c3a70cb1082e10583510aa914e600680090175149605887ec888f0d7c3c0442986f20cf2202c72b07b61ce21f9c10f0f690ce632e833912860354469433981a6034446442d1891a0f820fbc4bf0d5907b6247800283a7021402b41c9891e0ce20dcc345021a164207dc1f70f1502ae04c80fa814b02942e48912814b02940f686c71212245429280a500ca14e2052c405088e02ac45d8405030a248c16889190852245c05588bb080a153c0bf890b037224741478869014a0fcc21b859d01922bac0e989088373153c0fa8925080a02ac45d817f12160614491891305be0bd41758919123e245c0dc81c8885302ac45d817f121604f4214454f880a14e605588bb02fe2282202c911080a02941f986b1121a229410481e9122a086c37c44518e162ce40e6440580da22a2168c2e3123e02ac2f088ba805b00b401f41ad83ca06b2166c36103d60b4213dc3430809074e2a781f303ea245449281090bb107264348446811f023c0e440a5801a029448c81d3067e14e20e9c2cd08a22444363890903a609ec486445183a6111e44f890c859b074c48686c71212086c48a81e90599074e228844703ce24442da86c7121207cc48a810903a509ee10d8915122609ec5a6453986920c6c48d4447801605b2052c6c712121dc448689130436245405588bb0a72003400283f30efa1dec3c4889f122209ec136826509d2052c0be81751246242c22384cf014a0814121885c8f1307a40bc89108ee302ac45d8539001611345a08923030a244229cc00d05aa1b1c005806d02d6243405588bb0a721dc2363c3f3019911460058168889f113c22845e1874a0fcc06687708bb30d1c0f18aee839307ac59741b98392) (ReplayFast.packedGroup 6 0xc62243c73b128d06560ca833487270f141c941998cc2121c362411980d2066411c811914b113ae297871e8347068c0678744898f01b451744c5923a279a261c2d505fd12b65458722875b0eb436c43eb8a26005c34f83ea893726144f2821b138107664b981d91209119646181731189117e54685110515114e2a288dc889f270c0698978884b109421d843d13ed10964de84391391107e20f881711be05e44cd441f936a19144c94391883e05e41c8441f92ae033c4bd440f93d2262410d89c487d70cf418b43e780ca01a409843e396ee04c21ebc3d70e190f6e24787cc87af0f6c39043cf93ee272421e8a06872b0f1c2124159879618c2042c1b7057e122c30c833b0062235c0ac805700ce021418d8a6c86330c641e5862e86d30f241e58626865712b41ca4323881e124c19543198902140a13bc665167d093e1e5864c832b0a6c17f4099848608340c98a590c7e02620afc53f0a121d3c54282b306320de45418385080e21940af8528831b01740c686c109ba13c430585830bfe162c300858904260854068822102e609da0c6c05d077a063409984dd09de18042c483cf0a4a08520c6c24f00ba137427786010b1206340ca41e183fa19d20caca0503290636360818d049e0ef4269824b091a078402e84dd09de18042c48a0506d10636127805d09ba13bc30585830c0216243608a05031a23842d0814f0c41093e12783cf0779093e19183bd00ba137427786010b12084c10a814d015206dc1eb80030b2e093c34c43d785721a02191c3bd079e0c8a1eac70b038d0f3e02e84dd09de18042c4821501521892191c3bd00ba137427786010b122a1c33083cf0646085410982bf0152053434043cf8d860ef402e84dd09de18042c48775042a084c1e780a9029a06dc35c43bd862a1c521d5c0b9016e1a5a1bfc17913a1072641785a503910dce0aa8838862b017418a418d8006137402e8597031a0ac4241824f0cb50da651587068647120435c431986f21e9c28d8617053a21fa127c24f0fa5029e5ae80cd0142029a183c07d06e503ae1c28452804f2bcc00280eb0a2a142c013802901dd0b5e1e283bc8577117c1b442b1879a153a0f3c1d70a9505ae0f3816a854f122c2e44265869e0f8a029c00900a600dc19d42518932131a0c6c6bb0cde063434e41d9819e262a0abc3cb0c7102ce28c851b038d017615382c7057201744868461107e1e64054814d074213241f6405d854e0174163852d08c20ae43a3847d0dbe0f2415840838376020a02ec1d908c202cc0ab805d12320ebc159874f01960c1a0efc3cb0c6907660ab80b3075e0174276846103b21e143a386250572222429c85d505f907660ab846101660ebc02e82bb03b20b5c43081df06a907661d784d50c4a104426281f70ef102ce0ec83ab07ce02cc3ea883e83b30a9c23c88230c960a9c23c81d90b42149453d41d9854e1f1c23c81d882af01741ea815704a2099415c846108f2122c53686bf067909961ea815704a20ae41328701064509961ea815704a21adc33282b908c214140a6879a84a3284c26183d502ae13743cc84f3029a1804235847d0a0d055e132871508fe1dd202ec15704a224640ab831900ba199415c832388c20ac628787750b020e94158821286330174332850f0b02192c3598195950e19ba0abc31902ae01741aa837905660f5426e850f0b02065410987db083d06561be877482af01741aa815706f206520abc8230a1e1604109837f02ae18ac409866e80bb0c8c02e8461091a1d1c1bc84dd12320f5a1f3c4650ca50f5e0ec86210a1e1f542c08a4108d50dfe37f87c70ca10c8e02e83790633218423386e70ca20f5c16bc6f90c95017602e82a7091a134c52b82a7091a118426e82d705721adc1f7814d121a13cc300858906321edc2fb431989ba1c04486891285af0a9c12882a708c20dfc56d891f0c66284c23286e90ee90996233837c82370d641ad826480bb118402e811b02660b5c246874685af1e5c29f83af08c213a419183e7143e126c33c81f30632116426482d70f4d0f561ea83cb0c9d0f561e8864a86fb0eb4392411b82360de40ca825188f2130a0cac19504a219041e886fa84a30f341ea864e832b1c2431d877482370174230811b0c4612340ca870109ba1f5431083c707550656269850909d210444068455032a1f9c50b844e8237208c43084dd04a2017c37a8383023509464118896847f05343cc405d80ba130a0fcc69d0d4209442ad41d989021b7a02ec05d06f204ca02ec1f90d6e07e4276822508c20fac1d781d904ce01743b8823f05ae0b8446c85a7122908fe1be823f05da23dc0698a4b130508fe1d788d915a20c0a0ecc37706fa11840ec82d70f4e1334275863f143208fa275c4c9097e2de43c043eb921a246a0fcc4ed09d60de423c854914260fac50984ed044a099c02e85770ee207e417b850c87d70dec1ba81d905ba21242d142c789ba15620ecc461032a0b1c0ec8782858f090c23083eb058e01ba48fc623082212340b4880d08b1077e159848f150a1d3c1c2838703be0cea48ec98301a623da48dc86109ba244e371862089d71b7c27586f4912f2184310463b89da11fc31d46bf8536244a286c9d1030a23da22bc2b306790c6622c889708ae0b5c28640e784860034002831904c60644073806e8aef017438484dd09e6)) (q (ReplayFast.packedGroup 6 0x65c07989bd0b5a0b94156838f138503ce19380770ac217040e1836d01e203cc1fa83f31319065e1938021051e0aa42d48ab10525035e17d82e71386214c4de40c78ae6035a046c347068a272433589c48103005401f4071864e0f740e14015810e239c00a89c3089e03544aa8063018d005600a806707fa291200ac08d1382271400a83f71386021c04588e7136601c44de82e30f1d01c6031806500ce02344e089c50c3624bc0cb89bf084e018c03280670c3624bc04589b30102018c0328067011a270430d892f010e239c1a280711096166a0cbc08d1382022c4d9806300ca019c30d892f010e239c0cb826f0ac22bac140419780ca02060d081ab034a264432b89b0802b02344e089c5010224bc043808b11ce26cc00a8237137e065c0fd8340846f021c473808b136608dc04689c1068a01c4270836d0b7e15ac583859b034206940f844e1811a27040338427863a0c9c3ee89ba846f272411b808d13820d1403881d7060e16f42c885c30216105211bc08b1365065e4738015136602344e0834500e20194190834106da06840d285bd0ad626c42e181b9032e263411b89b883e307c44d84415931a17f44bc430d882a28520e4c951119605d44ac4051891e0c3402881c887a3138412a882881eb0f4405680f50f3d0cae10b8a510b1e109c2b7832a890f18f418a865485830a7c18a86908347068c16084868adb001c2f6456982ba203c0f7c15502a21a120eec24909a614242a081dc824304840f744d989ce13621e6c3cd01620ea441e83fa89f713ec2ed43ab87561b122adc08114a91556193854f8ac216b4575828f04f60aa421b87e28a63146419e450d82aa054432f44f18a3614641028b4f01be0732276c1510cd913a6001819a89870ebc3a744b786f2115a070c0e1149d0aae06a82ab0943034c4a044998cde07f435d41e183c21b02248c06d16cd0d9e1b3810088b32d3c3be41d98d96076422c80d101aa23440bd88ce88b30e44474817b11e107660ec80d101aa235208cc70b10ea0712074c11901d2298a1a9c3f9095222321a8c35306a227ca20cc3d70ff5105e28d8101021e0d721f2c1b704ed0efe4de834f13890eae0fe8682870704b444f4367821e1df219bc4d10a1214f43ec4313806229a207ac57901e90b06052873b0356256a15dc53901d50ade0ef856d058202e41d142b18a420cea157ca850f661d3a028c051056d0a7605485d684d70acc19b425f801e229a12ec15d0235096e1bc82b310fe1e9c46c829d15320cda128c2470a8e12dc3d3424182360632101c79f0c99077e1c282ae83171ab418940c3805e030a0b2c1e304d5053e01788f8823710640c5825b0efe062c20c811b0a6201740ef824909da080c24c822911fd046e20c818b04b61dfc20c805d03be062c12d812904ba097c12685410cc6080c27483e50f9e046c0838363029e09440b284dd0481094615d84590992105c3478910848313c42ff858b077d053e26e8277083201740ef818b0252198c10183e5029e153a101c18b04ee13b423883f904521ec20c5c41900ba077c2a08241025a062c2f084991489062e20c84ed04ee01740ef84910a820eac10182010482094409688610492142423884a903160e0c26b814f0985094620c84ed00ba077c24885410756080c1208249056213a4114825085631064276805d03be12442a083ab0402090412484a103160d9c25888830362295a120c241083209dc02e81df092213b42a083ab025a10fc274887508e2080c124850905620e0e3e181bf070608a401f87ea85630174286424184ee106402e84ed0a8210fc0ef83ab0922130412081b1025a1424158850d829e21843634491883209dc02e81df0a1212441588555029e13b4333850c8aab017409681df83be11ae26e846b09e1077e13b84dd10c2077c59f441980ba156c2aa8419090a1bb22adc55504ee1cca2aac6050c02177c1b982770e29153e4308b3e89b7119c341446b8c0210262c4882a87570924114828a842308443eb43a782a226621a0c07706810c662788319167d0e7e26483ab07410e561f082f3085d0e0e00280b901dd0ac62a0843284ef01741588277074a0b4626e88f30e7d09de1cf8277056201741c182b905a20eac340438389ba13bc30185550cca19fc3c9866885630e541c182b1091a09dc0c6805d025a11ac2a783a709b61caa1c1c18d056212342698a5700ba13742778601091a156c15082d1081217e41c185690e0d156e02e84dd09de18042e2855b109a15a602e84dd09de181c2b4832308d61c0a2adc84d0e0d0ac602e839f0562284c2aa42b1873e199426e805d0cde0ac433f439f84ee04b40c6427784ee208c02e839f0a9f1684363439f89ba01741cf84f10c02162435988ba873f09dc411836980ba1b1a13bc4dd057209dc1d2805d09e218042c4839f09ba13c43008589150e19941b48b3e873f0b44264839e84ef09dc02e84dd0a9e1b8c44a4559891a134c52b455589ba290c543427780ba0ae43d384dd1232132416882768a9f120433b8636872f0e5c315454b8fd629843d84529861a0cf228ac48b1139024e05e80930395144634586cc8a1b227c44a40838062020a0afc3af02bd1416271871a8a071e5423444c394261882127c3c5049d0cd62aa85b500ce130a0e9c33b005e074c02b833500ce258218cc3c70c06) (q (ReplayFast.packedGroup 6 0x40445e86650f3503de23f836900bf0c5402f8197026214b402f83a500ba0b441e486e680bf0f241e386d702ae065c1d2805f09160ad423c80f682af017437a838d09ba108a098c315074a055c1e58647079204c40ac4157878e055a0cbc393074a01741e483ad053a1d3a0cac2bb03a5059620f81950556059406888cc832b231c232817f02f225120b2c2ab100d054e23784fe826f16e410a4131857e02142c98035008f011c1d1412f8b2609da093c4bd0d9d0496358830c823321a408c402589ba1412010c0210049047e2af832282230acc1bc825b153214c2087c14d048101de0a9882a80e301dc038410587621c7a081c67d04ed040615c8625075e00d402340f786f20cf405e819481e718444d440d786fe23da062c15502a21a1a051c09701460e82053c0970146029a055c24907cd027e37982bf073d02760b38014812b240c0bc89dc811f1a54481408d82261ed2041c15d01061a0c116808c8107023c2358082811f020c0ae84db044a119c046c20507560e9a041c2050a2205740f7822d133102064a5895d02fe2322025c04b0102241c0bf89ae810306140c088e28097277c47a8183133d00de00a86e1079d00a603281eb0b0900961a183270051008e08780aa803f0ef425640158046239c0408025125e008c4738073003e270400a8401006e04c40258103022626e417a82dd05d2271c4de83bf13760a3c1658aeb15de07540ed89b3035a1d4201bc01f13820ba44dd82dd137a0a3c17a89c708020094497802311ce01cc00a878f13661d4422c85e5006e06b409189b9131a076c04780f71392255410580cf013d00de4de8025125e008c4738073003e270422c85e5024626e40478105139210940f188c08047007c4e082f7003e270401b83ff138a270c17689bb05f20b844e389bd0da216c429b80cb035e25540118990806f00dc0658954808f02fc05d809d073500de05489c301a225e451f80150222200401285fd0201009600f89c1011a03f44aa8037063a0cb419889bf13760a4402388e705ee0b844e189bd069200942d48ab10595011e00f89c1006e0cb44df808d01f2263407e8955019e25e408f83bb138900de04680fd12aa00dc47380d51386007c4e082f5008e020c3f54047803e270404680fd12aa00dc47380d513860bd42994037806e023407e8955003e270400a82ed05ee0be41d189c301a225e40888046806f023407e8955003e270420089c301aa00da046c01f1382005405e88e7011a04c420089c3089e035404a8954811b02f4473801f1382043c08a8111131a27144bc80cf12aa167419683bb137d00de05e88e6803f00540468037003e0314097401f803e02f40888979011a239c22780cf12aa0ebc05f40c5806e023400f8015103a207c09380c511ce035c54c8a6912aa001406780c912f1035e40f881d002a007c0468037024e03142a381c10f9a06fc2b540c58c1a0f6c5954037803e02f401b89bd002a0234098811112f2044c4dc810314a604cc1f38343003e207440f88e700f6033c4aa859d153217d418e890b1366079c0ea89c915de129457588aa811b007c07e8955011a02f400f4037803e02f401b4095805e297201bc01f011a255454c802f01fa16744738037002a0254088849f026e09440984095803e02344aa80fd11ce113c171853315fa1faa046c08d11cd00de00f8015103a207c01b8955011b033c07940378b3a03f454c83330f9a04443ef844e803f24bc01b810f131a03140c78979003e26ec473844f019e25541cc8095022626e406b808d00ee02fc07881230be2172c4d840c5803e26ec00a802c806f063c4bc80d7003e26ec497836b002a00dc4e1844f11ce0bcc4e382db018a26e40f4827f04da04bc092877c818b26f40468077021203144e2866b139210942ec80ff95d6228a062c9bd00ee0fdc06282cd137e0c843f440c5939210940b24037803e26ec06b818f12f224bc03b8015103a207c17888e7019e255401b85e513720314097877d11fa03c407f83fd0806263429189c5012a0d141dd85f1137e26c414c81e50362098c0cd40c5803e26ec0c7897905e2239c0678955073200dc0cb812d0189065e06b8289031e25e440e8015003e26ec17888e7019e25542f289b9021224bc03b881f026203c407b8a27131a02540cb89c5068a17c44d881e5036213a20cbc077002a0b644de83430be226c40f28887088e27244df81e316b21d9a06bc01f1376005401688e701ae0202079c18f12f1035e00a801f137600b417785328103270c22780d5012e2552023c135142611cc38f402980ee212c023401f925e00a400f808d11ce0c9c2f28081034217ec2b2854d0b560fd422c8285051206842fd855d1372023440e881f01ae076c0d8852281af26e403b80d6810317944dc808d00ee005404080f10386157410381d101af1644084809f820a1052040c5e513720234473832700ee005404085bd040e07442c881b9021204144e28979013e2632040c5ab07ea0f8a00fc02911ce24bc4d9801f0b5a00a447389b3125e020400fc3270ac217042cd801f0b5e06840d2899103e22722040c9b311ce0c9c0108aeb0f1e15ac0408955052626f404b82e3089d020606a80cf138625e404082e31379020614782a9083a21b45ae4029925e020401580291322255406b89c708421ec41938021011a) (ReplayFast.packedGroup 6 0xa4037820909a2134c25a84b10a3e12cc28b84d50a3a0a1c44087850e0a0b4c058845b00b617d4228412b89a2022c269851f0a2e135428e812b0052082414387f90e0a21b40a04029896a12c40368201005204ba095c08b0255055e26882290ff104ae26984b5096213445be8441040e04ac0148784828714a408d411589a6147c28b84d109aa147405f811482831d94058805a825f12c425c851f0a2e13440f481e503d608e421f829f0cb22242095c4d309a215a2094c4930e650456243805a820b1d940774081886e0202079c0f3135900761af801c820708144cc4101822a00c6018818c81f304141da4031877a156401840e186c204ba018c3bd0252077401880e100ba03e409540e18916040c1f282bf032900c61de812903ba171c0188b83010900c654483bd0252122c08084d30a1203840ad82c300620cea094c05f077a08fc13b410182520ef40a08277025a135c080866500ba0c620a0c3bd025212f40ee82b509160f8418984288253017c02e84d709de18042e284bd077a050431087990252053405481030a05050602f805d097a0ef41c98141020602a40a684f4825318042e2805f097a0ef423e87990cca05340ee81b707c20a840944141897e0ef42a0850907260f941d082bf085610cc371413789ba093c310413180be08fa097c50904220c6a095c05f025611a4375805f09ba13bc3008589150e18a2095c05f07262252094c483072e11a2016c869005903e629f84d30a1203e413b84cb097a104c3f68329122d049e08282b303be0cea08fc0b1107903b607681a7035620ea076c7f3034a1fda046c7bb0a8a091c04681310a661ee425d84d1011a03b40de85ee81db091c2a287bb02621faa046c11f0f76151427f8247031e04c4076808d04fe0fa41eb840e811b021c01f81af048e0a2c0e2808d0c3a2bc208fc0bd0f76151412381310fd606ec299411589ca1c7a087c09d0e6d03e628a827681eb0e4c3cd40bb849607340e5876506cd026e1d9800480a7123c029407f8e4e1cd41e886a880ef29bc0b0406384be2d4202dc7ad0f5e148a02cc1151491015e2aa85fa809704f4452404382ee1bf201ec16f00da1b4a016c70b10ea071a005c04301e9001600285451005001638c800b005a015c025800502ce00f44368b5d10d2169c02c810f050e047a02cc719005a015c025800502ce00f44368b5d10d2169c46284a112ad00f60a6803b10c2059c02c8714800b1c6401e80cb0016012c1438077000a002c016803d0ada05b40b3830b017e012c268888f09ee106c04d80bb0d260e04097403d801600b400280570096063c13e805b050600f432386db015a059c05280430ce204643d280f8807b192c2318155015a24fc4a7845d01a615ec01e405b8c921b7438980ad02aa029449f894d0086086c339811912890166231886e8097063c2a2846f086212f402c812b093a002c3de852b057a00b40c580bf000a0a1c51e81570096282c2e68ad880b3002c434802d031602fc2378287031e06bc0ec40578a8a015c23781270861015e02b815d005a169c3a781af0a4a04a202bc05700ee1c6202bc00b000a091c2478287039d00160168545017a016c0028a0b02da21a40b78875000e019402c819d00ad016e237843100fe12f4367805b091a1ef440686f114a9001605e802d000a169c436825f15fa00c40b081410286156c0058b5d005a13443a7838903b213dc2928295099d001605e802d026e0014031874f005e0aba031c02d001602fc0ab4005823a2d740668005001a018c03580570b0e22ba09bc18f005a185400580bd005a04dc0abc28702c904de29c833482530a54457411f81aa0e42087c8e901a2063c46740f98a8a1e2438a40f787a6055424282a5065500b601680f708da1c6207bc02d0a8a10c427387188157055407b403d82ce0622016c03d005a11bc03bc67500ee1c52016c5450862210c25f84c109ae00b4390815702ce04dc12682550d4603e411d402d8a8a10c425e8437021e04e409481af147a00b400383ed02da1c540b384630155043e005803d0a8a10c44218437023e025c08782870d7a12a4505804b0b9a2b5a08fc00b086e0a1c0c781d9141621a40d18674821f05742e381f70ec900f6087846f08c20684138811f09be1c540978167081605541c0815708ba15f42bd85950bce00f40c3821f044211140ea8109092a2b320abc0a90162055a08fc7210e2a138c0b3833702aa1b7c24287570bba178c2c5857f0b0208840c480cf042d043e421810f08fa1234390871508c6055408f8756821f151421884bb04921d4a055c9cb12fa03440698959019623aa040c1310139002e0058159021e15141b884bf08a602ac096839b017e02740b6886902de21d40038065007e0202055c167002a04c4055816e833721b43b2400b82b2043c2a2845314720bcc0b38015026205b443488750492001c00580bb010105662a28a3908de05620cbc39b072505660ac8155021e085c2c685670a8a28e4230837282b3114c3974157873a1bd2087c0b1021e1bd2098c3f910ea0a2a097c7a10e29043e2a28371097e1b9207bc1510ce1017e486805f0e420e9429780f7025e053402e86050c0216243db862481ef03dc38a405f921a03dc297815f0262055c02f810f0f35055e24086da826314bc0af853f0a12017c1d2812f029a)))) (q (q (ReplayFast.packedGroup 6 0x126101869b0c8d0116018815f00830aec15980f907361d3c02384cd070e15b4029802f056203a201cc3c5095a16ca01ac72d07820f14422403382aa13b2010c58904261664394867b0d4e08cc11a875b03520edc283401b84a6155a00cc1110985004e26a801309a213aa009c0190026134417d822910f9006600d80330026134c25a851f0a3a0bc400c874b0042057200cc01305e20bdc01a801900260b940224035802602f44078899115a006c433851f0a3a0cf40e7879d064e06ac334403390c622cc00981af03022022010c13f0125006603780210066220400d884f0032004a019c01309a2135417d889f10f900860108879002600cc44082e705f60bcc439887d10e2214c05e87908067004c26984d100660bc443881af0ff2108402e87308067006c42780210026145c203808700b207d4014c17b0029008600982f91102006c4278019835e06043fc40138026008400c8029006600d401c806f0eb100e600d84d310da10dc26884d50bd606140bc882d106e005440a819b045a1e8c06a80cf10621efc17782e304fa2d8c4128827104220cc1a1827b021a224a01ac01b00de213a009c0190052006c26984d10082057409f81b30342183c0098039006a012442f875510321e3442a87a9028217ec19388670a9e215c06a82e310c50126020813f0c1e00d401c801309a605740d081b30042006401484d1009206140bc882d0f0e20943d188370bf60c9c2b2854f0a9a209c06a85af08920b8c45a4049805201040d9813f0c1e00e400984d302ba0684010801909a21da43a6873d0ec205042fd83270ee615942a7854d0ec616bc224877680830064019c033008202bc3a4404182fe2392019c01b0eaa01e43fb40218032006c26984d108e21e143b9886702f220da00cc01b09a6134400c84710f0a282c3b9886702b2006c269851f0a3a04f408a401989a60124010815d003202ac3a4401980e6012401080190066134c0ae804108960562020c4d302ba12d4258845505de05fc09788088067134426980490042020c138815d003200a4180844b0082006c01485eb086e0bfc1d2803302fe2042019c1d702fe1ffc3fe827b11a616dc57585530a7617040ff84970b5e0c1c244803280930064039844d0ee605fc096880e8043006403984370052134c26880210ee6112c3bb804902120bbc3a4876d02aa017c39840498ed2075c3b1807d0ec20bfc13d88d3074a16dc575853b0b82125c2d78307090200ce19283df0ebd008600c802102fe04b43ff4021805200cc020801909a6147c28b851d02fe01bc3fc8871009601c43c8805b015a0082020c4d1045221e2019c01b0a3e147408483d4803301cc014801b0a3e1474433885f089a215c02b83d5003600a421b80730eaa219c2268857089621ac42f80190f1a015c3fb84d309a2020c0f7811b063a010442a803310b6216423b883a808301ec13d8aeb0b820dba00cc01b10ce217c03d80570fee0064269851f09a2147402081cf010607bc08d831d00921c2c0764049809203fc2b040578036134c268810902c6012c0ae885500261e340d0805680e7006c269851f0a3a04ac00d80f100e61d52084c03902c503c60c2801b09a6147c28e818102561d22014c01b01e200a4084875503021d22084c029030a03c4014801b00e7060c3fb404589a612d425884d108aa1e12014c02905ea05da014c0f10962145c268804506b60d641bb843500e6017c2568029101501ce07881891011011603980f100360114084817f00f1042600d87f7015f05e43f7407982ea2062022c0f1008a01cc0c38079028a2b2203cc1f305d6006c28f851d038e055c26984d10a3a044c30d81ef0286020a039c0f10e92006c3aa88e501e21d2400d84d30a3e134428e807306f21d6438581c7015e0892039c0f10e9200a43b64045808a01cc17a877280e7011400d807305ea01e2039c04501e20bd4407404581e2055c0b2815b0036062402287550ee61d743b182eb0ec205cc3a6844b0eee01cc3b7810d0a4e00a41fa826480e70ffc014404582ca006c022817f10ad011600d804505d601e2022c15b02ca062400d8303008a05fc42a4045886e006c0bf885102ea2064225886b021201cc0a780448213078c00d88d3021203543e280970f51062600d876d02fe218a0b2c0f105be05920c3c80f003601e60bf8866808b01143d44073803601e4039878c82b703c400d815b09a61344238417781e2059600d815b8ee6219c0acc17f101d050600d817d02f61d52097c4d109aa13aa096c01b09a6147c28e812b827a1c2c08ac90f02b903c626882290036213c3ac80f111020bd443e811502f2005208ac51f0a2e147403880d500b503c600d8185109d02be12e81ee80e300d40b1402989a6134426a81550d5e1c5a00dc51f0a2e135428e801b017e00a4143852500b500a604585f2803700a408a812b01e2022c2688b4f045a201409a801b110a01c43c880af065e05d45a4801480e313441168071025a21f2038c3f505c60bd417783fd06a221e40388870825b147c28b851d01a603543e4809700b5045626884d5050e0452095c4d109aa0bcc17d82e705f202f40958287070621f2095c4d1045a089c43b856310f904560968383111500a6014806f00ba2202014c029169e0a1c091811480df1344114402989a2022c269812b03de) (ReplayFast.packedGroup 6 0x136400140978002105a049c353000502360008198810b0004263408380021eaa040c0010d2101fe000823080fb0004286407b80021bda03cc5bb000501ce4b7800280e3128c001406f88ea000a031c3b30005018651c800280bf14f4001405d8a86000a02dc4e7000501661d8800280af0004362405580020822029c001026901462368002809f0004102403b8772000a019c38b0005009e1b88002804300041078002803f000436040198006150c2cf8406802f006400b88fa8033000c0008087019604e401f8969130a001c06889fd0766187c1ae81690226126a00bc001002e187c22c89d500762a040bf8a8f1349005e00183b313fa005c4b48097130a034c06588fa802f035406888fb02722612007c00f0296064c46d40118002088a005c0010d1a040a002c1330003000401d801f000600141d2804e8003005c00f8003013600041c08021072600141d280b10e810006001809b0032001400584fd000213e41f38010802f000c0058019004202fc00284fd0a4a009c0a6800300420064292809b0726005c42240198006026c0018249000a002c27e8001004215141c980510d4a00641aa805300661e6a029c003000a002c27e800100a2151400c82490d4a0d5401083930545014636f8051003e02c407b871480a3000c002800b09fa00042a288bd0cea054436f8489004203d2019c0210065005e001847d000a002c27e80168017007c058800300a6026c028846f0f72023425e86cf0e1a19d400586de80a3000c0108051017e001402b81a1048e023417a82fb05c60bbc4b488c912ce25942a880a500aa252c0aa871480ab000c0288021017e01542a2845f15fa00540bc895c80af014401080bf02ba02ac4a540558f16000a029c64b00a3000c3c582490a8a020438c404388de000a00fc0210de900660018545003e0062018c1670ae1009e0e480430061005e001800105061d4a000c00300420014285850907660fa400080bf002e0c4413482950c5a037432140178006000425d87b9000a0ecc17b80bd0a02294c1f540018002009c51e4001800612ec3dc80a7043a0b240018509000a0ecc1f48311021609f41438259002e0c3c0ea8309162600041a78aef15d60b2c167828d0872161c1b0834a8043000c1d880048037000c028801b0726118427f871908c61c54029847d0a3214842468a39077208141d284c1097a015428787b10a6a0fb42c1877b0ade0a8440d802080a7000c230870d00a2006c38c84630e2a0e4c02b84bd071601541f782a1057a0bc4029854b0302060c0b588ee80af10bc216814d0542014a02ac8690139014e37a83a90431013e058811f018d006e001846109fe013c38a81550d82006c3904051800611840288719076211d2028c00308c6062c38a404f8006139c1dc851908ea104442382d908b60494458404d8a4e2762024c08f0e31011e47b89a102fe2742022c385073501060348a7e8073243c09e80b2806b09fc27d4031918605f44a2400380061c7a017c1290e5d00860fc8020804b1c2c0b683f90489008e34481fd0d91000e1de82c7000604c413b4021893209cc35d401f803e144c1248021039e02f400f8513049200840e38b45061e2c7418540218a26007c02682490a1600845a880070275008605e8170803f06bc048824904e209f412c8017050e068418781d51626007c18b8107067e0d34566401f8a16000c02a87c1033e0412009c0130c25006600987d88023004c0a4400380060ec40028019045e004200cc003076200143e584bf0819004600183b1000a088c00183b1000a004400c82670566028c38e80b910f6013c01f87ab09890066001871d01720ec400287cb070a0124072401180060ec400282b30022088c43d401180061c743e58387076215b406186ee8007000c38f801108f2017400c8025074a13bc300858914420212008c0110e3e0c5426e800306fa13cc02986008033122c00182b307361d3c02384c9058900460088519091e096a008c4c3096e00bc1d782af000714b415980a300220e8c001809f04520bec00c83e90831000e001801980620acc00880f90745000e00182b300220e841c383e9003e006412480ef00aa0e041d183a500460c5450886010c12180c2e78575004217a423e82d68047228403f870f078617a2008c023002202a41598479047a0e7c33e8025045204f4420810e8047008c00f83e9002208a401a848f02ba26a41de81ee806b0acc00780348033099c00c403581fa0cea011c011056600d41cd80fd002612fc007800305660cec28c802304d6293407084348047146425f837b06ea018413080fb0869004615b8035056603f401182b708ae0bd415380b9074a02dc1b58011000600e4125806280730ef41aa80390e59008e15b80350152123c001848b08fa008a01ac03101f1008e1de803500fd006611582c113d1000e00c802300060acc0f680eb0089000e00c802300820064159802303da012415b80b9016e115c17a82a70006015c0288123031a049a02bc6d502c22422024c2b303da003c022c33b0083015400140238a5a00661598023075e130c00c87a7117e02641c380c28047008c23e848b00820c5402f813680471c7c00980230fa20632011c04509ba0c542a4805f00ba13bc30085890092004c04282b30a160aec19d802f004609e442e40538b12)) (q (ReplayFast.packedGroup 5 0xb4014800f00f2002404285d3006a00bc16a80550e310026036802d0052004c013801b05aa003400480c1067100be299856b0086097a013c01300ce01ac029836306ae0112009c02d001e0054014804b0026009c0188048804f004c0078029005e00b403c83e90486024402e80270982236c039800f036a15aa018c00b012a05e40264013801e00a40178015005a002c03c809b013e022c06f88db0982009c02e83f1009200cc0ba804301e606ec04f809b005a024400780150052002c03c80df01ce236c26684c1041a009c28c805d014e01dc1f88013113602dc018402d8052003c03c802d0136027c03d80890152037c05e8039005e236c260820d004e00cc0538043115100e605e802d0112027c014829705ce0b840308039014d00be00a8079005e012e35a8718805b01bc02e83f500960be400b82f305ce010c0d781a100f202f403a81c510ca101c0438887011e00b400b800f002a002c0408447116e0c7c1b680830b7902060078015005201e40c8807f0102055432e408f810a0482041c2570ed501be025801d05f2005c173800f002a00a403c806d07d21c341fb87f50e3101b601480c2809706bc00787b0807301c401984bd097e018428c814d00520bf421681970536045c430879a805f059c03f402d93c624dc2a889e0801f00b4385802f001e016c04c8027009602ca007c02d005e1c2c0b683f910d212a400380b3001e018403c80bb010626840aa80ce805f026c04f80da805b1c2c08c805b0132009c28c851b08a200e2005c00b00f200a443a801502ce1ce2005c02900f21ce403c806f00da00bc03080330a3212f4005842d085e0a5c434849d006d002e01780610a361464005802d013900be04e806f03e600bc03c89d102da051c50580430016236c041402f80de07cc0b6814703ea282c03c80ad11b6010c05c802f0d5620d2037c16f0139015600a8095011e110c3f2400b80f20574062800a803b0074014c05100dd007603c802913fe02d402080bf00aa280c06389cf003a12aa067c043005d031e4eb8a0b002a038c257817b005604fc500804302c1007603c801c805301e420280291402031c03c86b1094e01ec07185d1095d031e06388ed005228040218079140621a40178155134d031e01e809c805300a40618a03087210ec4f886d30029030e03c849c805301b404f816f0052275a05fc0410e8502ee03c80b9810627aa022c05d080d006e16a829700890006000801a80470004011400382a6000a05bc001017502c600081e0815f000430f40ad80021a32054c00108f5029e00084f0814b00041d540a38002116204fc0010921026e0008b4e8133) (q (ReplayFast.packedGroup 4 0x1e480853313b605fc54789aa8007002c0038003001a1c4400487188007001c0068003003d0026049809c8007002c004805907260e94007810100be000c1e683fb08121bfa007c719000a138c0b3809d04ea00945c2400d803e1c640b38253001a0052003c00b0146002417d800f000e05b401587b0801f002401f82fb05ca0194033802102de129401b8718801b0fe443a8869008d0016002800b80c6002600480430019002600780290016002438c80b113b6004c4e9803d05c214ca009c00f005210f421c801509522772007c009009d002e01480090016013c007807100860574009801b02aa2664011883500320232006c00902ba013c055800c802701741ec8406801f005c009800f0086018401983050a3212f40d78394801f004c007800902ba013c0058079003605544d48999008202fc011816f1171006e05287f100ad004e004804f007a004c16a8a890f620b9c2b5401386ca0d8c03c8085007a00240278013008601840198519097a10b416d853280270074004800b02ba03cc03e80d904a60fdc4f4400f8012057400e804f07ee0364006c0b113310026007802d00120034035809f019215ac299804310d9003600980090bfa00b4007802900f22d74066800d014201a404d82d50fc2129400a80d700aa01fa009c11d0013) (ReplayFast.packedGroup 0 0x4400580050006016c028803b0012028c00080af000d002605e80cb012d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19542 : (runProg 6 (evenMask 217) (s19542,get4 s19542 0) p19542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h76 h80 h84 h90 h91 h100 h107 h109 h110 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4609 u43 43) u56 56) u107 107) u120 120)
  have u67 := (R (R (R (R Z4610 u43 43) u56 56) u107 107) u120 120)
  have u5 := (R (R (R (R Z4611 u43 43) u56 56) u107 107) u120 120)
  have u69 := (R (R (R (R Z4612 u43 43) u56 56) u107 107) u120 120)
  have u12 := (R (R (R (R (R Z4873 u43 43) u56 56) u76 76) u107 107) u120 120)
  have u20 := (R (R (R (R (R Z5162 u43 43) u56 56) u84 84) u107 107) u120 120)
  have u26 := (R (R (R (R (R Z5387 u43 43) u56 56) u90 90) u107 107) u120 120)
  have u27 := (R (R (R (R (R Z5478 u43 43) u56 56) u91 91) u107 107) u120 120)
  have u45 := (R (R (R (R (R Z5793 u43 43) u56 56) u107 107) u109 109) u120 120)
  have u53 := (R (R (R (R (R Z5811 u43 43) u56 56) u107 107) u117 117) u120 120)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s19542 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z6376,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1210,(R Z7764 u28 28),Z1210,Z1210⟩,(R u80 Z2498 80),Z3859⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z6562 u28 28),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u80 Z1642 80),(R u62 (R u53 Z2780 53) 62),Z5296⟩,⟨⟨(R Z703 u110 110),(R Z6846 u28 28),(R Z703 u110 110),(R Z703 u110 110)⟩,(R u100 Z1867 100),Z3119,Z5777⟩,⟨⟨(R u20 Z983 20),Z7244,(R u20 Z983 20),(R u20 Z983 20)⟩,Z2083,Z3519,Z6040⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6414,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R u27 (R Z1365 u25 25) 27) u28 28),Z2576,Z3881⟩,⟨⟨(R u65 Z427 65),Z6644,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1712,(R (R Z2874 u117 117) u120 120),Z5550⟩,⟨⟨(R u71 Z751 71),Z6898,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1928,(R u126 Z3208 126),(R (R (R (R Z5815 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨Z1076,(R Z7522 u28 28),Z1076,Z1076⟩,(R Z2187 u110 110),Z3615,Z6104⟩⟩,⟨⟨⟨Z247,Z6460,Z247,Z247⟩,(R u126 Z1530 126),Z2630,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6720,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1756,(R u121 Z2957 121),(R (R (R (R Z5622 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u65 Z845 65),Z7040,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1981 7),(R u126 Z3294 126),Z5960⟩,⟨⟨Z1119,(R Z7592 u28 28),Z1119,Z1119⟩,(R (R u45 Z2319 45) u61 61),Z3691,Z6184⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6516,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1594,Z2666,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R Z620 u5 5),Z6804,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u100 Z1851 100),(R u57 (R u27 Z3031 27) 57),Z5733⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7126,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u71 Z2019 71),Z3375,Z5998⟩,⟨⟨(R u7 Z1148 7),(R Z7733 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u45 Z2415 45),Z3780,Z6260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6386,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7822,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2507,Z3863⟩,⟨⟨(R u71 Z366 71),Z6576,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u80 Z1652 80),(R u62 Z2792 62),(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),Z6884,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1871,(R u126 (R u121 Z3151 121) 126),(R (R Z5796 u43 43) u107 107)⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z7254 u28 28),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,(R (R Z2131 u107 107) u109 109),Z3564,Z6052⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6424,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z2602,(R (R Z4928 u43 43) u107 107)⟩,⟨⟨Z440,Z6672,Z440,Z440⟩,(R Z1735 u36 36),(R u57 Z2939 57),Z5575⟩,⟨⟨(R u80 Z798 80),Z6905,(R u80 Z798 80),(R u80 Z798 80)⟩,Z1945,(R (R Z3232 u61 61) u64 64),Z5842⟩,⟨⟨Z1083,(R Z7528 u28 28),Z1083,Z1083⟩,(R u12 Z2255 12),Z3632,Z6126⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6476,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u126 Z1542 126),Z2645,(R (R Z5024 u43 43) u107 107)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z6738 u28 28),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1765,(R u121 Z2961 121),(R (R Z5644 u56 56) u120 120)⟩,⟨⟨(R u65 Z853 65),Z7084,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1990 7),(R Z3315 u120 120),Z5974⟩,⟨⟨Z1125,(R Z7596 u28 28),Z1125,Z1125⟩,(R u62 (R u45 Z2356 45) 62),Z3713,(R Z6194 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6528,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1602 u91 91),Z2694,(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z6814,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,(R u100 Z1855 100),(R u121 Z3055 121),(R (R Z5744 u56 56) u120 120)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z7132 u28 28),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,Z2024,Z3384,Z6010⟩,⟨⟨(R u71 Z1163 71),(R Z7738 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2448 u107 107) u109 109),Z3789,Z6276⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6398,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1282 u90 90) u91 91),(R u121 Z2535 121),Z3873⟩,⟨⟨Z387,Z6598,Z387,Z387⟩,(R u1 Z1666 1),(R (R Z2821 u117 117) u120 120),Z5515⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6890,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R u53 (R u45 Z1888 45) 53),(R u126 Z3195 126),(R (R Z5801 u43 43) u107 107)⟩,⟨⟨Z1051,(R Z7491 u28 28),Z1051,Z1051⟩,(R Z2157 u58 58),Z3570,(R Z6062 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6434,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1461,Z2610,(R (R Z5003 u43 43) u107 107)⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z6688,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,Z1746,(R u121 Z2949 121),(R (R Z5585 u56 56) u120 120)⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z6978,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,Z1963,Z3255,(R (R Z5860 u56 56) u120 120)⟩,⟨⟨Z1106,(R Z7568 u28 28),Z1106,Z1106⟩,(R u100 Z2282 100),Z3644,Z6136⟩⟩,⟨⟨⟨Z291,Z6498,Z291,Z291⟩,Z1557,Z2657,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u12 Z550 12),Z6753,(R u12 Z550 12),(R u12 Z550 12)⟩,(R (R Z1791 u3 3) u43 43),(R u126 (R u121 Z2992 121) 126),Z5652⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z7093,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R u7 Z1996 7),Z3322,Z5982⟩,⟨⟨Z1129,(R Z7688 u28 28),Z1129,Z1129⟩,(R u62 Z2364 62),Z3739,Z6212⟩⟩,⟨⟨⟨Z334,(R Z6538 u28 28),Z334,Z334⟩,Z1606,(R (R Z2714 u84 84) u120 120),(R (R Z5279 u43 43) u107 107)⟩,⟨⟨Z652,Z6835,Z652,Z652⟩,(R u100 Z1859 100),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5755 u43 43) u107 107)⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z7158,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R Z2054 u56 56),Z3390,Z6020⟩,⟨⟨(R u71 Z1171 71),(R Z7750 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2452 u107 107),Z3824,Z6352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6406,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z2548 121),Z3877⟩,⟨⟨(R u65 Z418 65),Z6622,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1692 65),Z2868,(R (R Z5539 u56 56) u120 120)⟩,⟨⟨(R u71 Z745 71),Z6894,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),(R u126 Z3201 126),(R (R (R (R Z5808 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z7512 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2177,Z3591,Z6084⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6448,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1495,Z2619,(R (R Z5012 u43 43) u107 107)⟩,⟨⟨Z484,Z6708,Z484,Z484⟩,(R u100 Z1752 100),(R u121 Z2953 121),(R (R Z5605 u56 56) u120 120)⟩,⟨⟨Z811,(R Z6993 u28 28),Z811,Z811⟩,(R Z1974 u110 110),Z3260,(R (R Z5867 u56 56) u120 120)⟩,⟨⟨Z1113,(R Z7588 u28 28),Z1113,Z1113⟩,(R u45 Z2308 45),Z3651,Z6168⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6508,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1577,Z2662,Z5224⟩,⟨⟨Z599,Z6794,Z599,Z599⟩,(R u100 Z1846 100),(R u57 Z3019 57),(R (R Z5718 u43 43) u107 107)⟩,⟨⟨Z897,Z7105,Z897,Z897⟩,(R u71 Z2012 71),Z3337,(R Z5990 u28 28)⟩,⟨⟨(R u7 Z1141 7),(R Z7694 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2401,Z3762,Z6240⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6550 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u80 Z1635 80),(R (R u53 Z2740 53) u61 61),(R (R Z5284 u43 43) u107 107)⟩,⟨⟨(R u80 Z680 80),(R Z6841 u28 28),(R u80 Z680 80),(R u80 Z680 80)⟩,(R u100 Z1863 100),Z3107,Z5768⟩,⟨⟨(R u20 Z976 20),(R Z7217 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u100 Z2067 100),Z3454,Z6028⟩,⟨⟨Z1182,(R Z7754 u28 28),Z1182,Z1182⟩,(R Z2475 u64 64),Z3835,(R Z6362 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6380,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1222,(R Z7765 u28 28),Z1222,Z1222⟩,(R u80 Z2499 80),Z3860⟩,⟨⟨(R u71 Z363 71),(R Z6564 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u80 Z1644 80),(R u62 (R u53 Z2781 53) 62),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨Z705,(R Z6847 u28 28),Z705,Z705⟩,(R u100 Z1868 100),Z3120,(R (R Z5780 u56 56) u120 120)⟩,⟨⟨(R u20 Z986 20),(R Z7248 u28 28),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u57 (R u45 Z2089 45) 57),Z3524,Z6046⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6416,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z2581 u58 58),Z3882⟩,⟨⟨(R u65 Z428 65),Z6652,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1717,(R (R Z2875 u117 117) u120 120),(R (R (R (R Z5556 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u80 Z787 80),Z6899,(R u80 Z787 80),(R u80 Z787 80)⟩,Z1931,(R u126 (R Z3210 u110 110) 126),(R (R Z5816 u43 43) u107 107)⟩,⟨⟨Z1077,(R Z7524 u28 28),Z1077,Z1077⟩,(R Z2188 u110 110),Z3616,Z6118⟩⟩,⟨⟨⟨Z267,Z6464,Z267,Z267⟩,(R u126 Z1535 126),Z2632,Z5020⟩,⟨⟨(R Z491 u90 90),Z6734,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1757,(R u121 Z2958 121),(R (R Z5635 u56 56) u120 120)⟩,⟨⟨(R u65 Z847 65),(R Z7043 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1984 7),(R u126 Z3302 126),Z5964⟩,⟨⟨Z1121,(R Z7593 u28 28),Z1121,Z1121⟩,(R (R u45 Z2320 45) u61 61),Z3696,Z6188⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6518,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1595,(R u20 Z2670 20),Z5258⟩,⟨⟨Z626,Z6805,Z626,Z626⟩,(R u100 Z1852 100),(R u57 (R u27 Z3033 27) 57),(R (R Z5735 u56 56) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7128 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u71 Z2021 71),Z3378,Z6002⟩,⟨⟨(R u7 Z1149 7),(R Z7734 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2426 u43 43),Z3783,Z6264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6390,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1234 u84 84) u120 120),(R u57 Z2509 57),Z3864⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z6580,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,Z1654,(R u126 Z2815 126),(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R u7 Z723 7),Z6887,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u45 Z1876 45),(R u126 (R u121 Z3157 121) 126),(R (R Z5797 u43 43) u107 107)⟩,⟨⟨Z1023,Z7288,Z1023,Z1023⟩,Z2136,Z3566,Z6056⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6428,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1445 u76 76) u84 84) u91 91),Z2605,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u26 Z450 26),Z6680,(R u26 Z450 26),(R u26 Z450 26)⟩,(R Z1736 u36 36),(R u57 Z2940 57),Z5576⟩,⟨⟨(R u80 Z799 80),Z6906,(R u80 Z799 80),(R u80 Z799 80)⟩,Z1951,(R (R Z3234 u61 61) u64 64),(R (R Z5844 u56 56) u120 120)⟩,⟨⟨Z1088,(R Z7529 u28 28),Z1088,Z1088⟩,(R u12 Z2258 12),Z3633,Z6128⟩⟩,⟨⟨⟨(R Z271 u5 5),Z6484,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u126 Z1546 126),Z2646,(R (R (R (R Z5026 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),Z6746,(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,(R (R (R Z1787 u3 3) u36 36) u43 43),(R u121 Z2962 121),Z5646⟩,⟨⟨(R u65 Z856 65),(R Z7085 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1992 7),Z3318,Z5976⟩,⟨⟨Z1126,Z7628,Z1126,Z1126⟩,(R u62 (R u45 Z2358 45) 62),Z3715,Z6200⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6530,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1603,(R u100 Z2695 100),Z5266⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z6816,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,(R u100 Z1856 100),(R (R Z3069 u91 91) u107 107),Z5745⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7133 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2030,Z3385,Z6012⟩,⟨⟨(R u71 Z1165 71),(R Z7740 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2449 u107 107) u109 109),Z3803,Z6284⟩⟩⟩,⟨⟨⟨⟨Z35,Z6400,Z35,Z35⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u121 Z2541 121),Z3874⟩,⟨⟨(R u1 Z392 1),Z6600,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u1 Z1672 1),(R u53 Z2836 53),Z5516⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z6891 u28 28),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1898,(R u126 Z3197 126),(R (R Z5802 u43 43) u107 107)⟩,⟨⟨Z1054,Z7497,Z1054,Z1054⟩,(R Z2159 u58 58),Z3572,Z6068⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6438,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2611,Z5005⟩,⟨⟨(R u26 Z459 26),Z6694,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u100 Z1749 100),(R u121 Z2950 121),Z5586⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z6982 u28 28),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,Z1969,Z3257,(R (R Z5861 u56 56) u120 120)⟩,⟨⟨Z1108,(R Z7578 u28 28),Z1108,Z1108⟩,(R u100 Z2285 100),Z3645,Z6144⟩⟩,⟨⟨⟨Z292,Z6500,Z292,Z292⟩,(R u27 Z1560 27),Z2658,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u12 Z555 12),(R Z6754 u28 28),(R u12 Z555 12),(R u12 Z555 12)⟩,(R u100 Z1797 100),(R u126 (R u121 Z2996 121) 126),(R (R Z5708 u43 43) u107 107)⟩,⟨⟨(R u20 Z877 20),Z7096,(R u20 Z877 20),(R u20 Z877 20)⟩,(R u7 Z1997 7),Z3326,Z5984⟩,⟨⟨(R u7 Z1132 7),(R Z7690 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 Z2365 62),Z3754,Z6216⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6542 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u53 Z2723 53),(R (R Z5280 u43 43) u107 107)⟩,⟨⟨Z657,Z6837,Z657,Z657⟩,(R u100 Z1860 100),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5756 u43 43) u107 107)⟩,⟨⟨(R u20 Z971 20),Z7168,(R u20 Z971 20),(R u20 Z971 20)⟩,(R (R Z2055 u36 36) u56 56),Z3433,Z6022⟩,⟨⟨(R u71 Z1172 71),(R Z7751 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2453 u107 107) u109 109),Z3825,Z6354⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6408,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z1358 27),(R Z2556 u117 117),Z3878⟩,⟨⟨(R u65 Z421 65),Z6628,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1698 65),Z2869,Z5541⟩,⟨⟨(R u71 Z746 71),Z6895,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),(R u126 Z3203 126),(R (R Z5809 u43 43) u107 107)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z7518,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R Z2183 u110 110),Z3610,Z6092⟩⟩,⟨⟨⟨Z141,Z6450,Z141,Z141⟩,Z1496,Z2620,Z5014⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6713,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u100 Z1753 100),(R u121 Z2954 121),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R u1 Z823 1),(R Z6995 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1975 u110 110),Z3263,(R (R Z5872 u56 56) u120 120)⟩,⟨⟨Z1114,(R Z7589 u28 28),Z1114,Z1114⟩,(R u45 Z2310 45),Z3677,Z6172⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6510,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1583,Z2663,(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R u45 Z606 45),Z6795,(R u45 Z606 45),(R u45 Z606 45)⟩,(R u100 Z1848 100),(R u57 Z3020 57),(R (R Z5719 u43 43) u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7107,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2013 71),Z3341,(R Z5992 u28 28)⟩,⟨⟨(R u7 Z1143 7),(R Z7695 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u45 Z2404 45),Z3763,Z6244⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6552 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1637,(R (R u53 Z2744 53) u61 61),Z5292⟩,⟨⟨Z683,(R Z6843 u28 28),Z683,Z683⟩,(R u100 Z1864 100),Z3114,(R (R Z5771 u56 56) u120 120)⟩,⟨⟨(R u20 Z977 20),Z7223,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u100 Z2069 100),Z3509,Z6030⟩,⟨⟨(R u20 Z1183 20),(R Z7755 u28 28),(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R (R Z2477 u16 16) u64 64),Z3839,Z6368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7767 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u80 Z2500 80),Z3861⟩,⟨⟨(R u71 Z364 71),(R Z6566 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u80 Z1646 80),(R u62 Z2789 62),Z5301⟩,⟨⟨(R u7 Z719 7),Z6879,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1869 100),Z3121,(R (R Z5786 u56 56) u120 120)⟩,⟨⟨(R u20 Z989 20),(R Z7252 u28 28),(R u20 Z989 20),(R u20 Z989 20)⟩,(R u121 Z2117 121),Z3550,Z6048⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6418,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z2582 u58 58),Z3886⟩,⟨⟨(R u65 Z431 65),Z6656,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1729,(R Z2876 u120 120),(R (R Z5558 u43 43) u107 107)⟩,⟨⟨(R u80 Z788 80),Z6900,(R u80 Z788 80),(R u80 Z788 80)⟩,Z1935,Z3211,(R (R Z5840 u56 56) u120 120)⟩,⟨⟨Z1079,(R Z7526 u28 28),Z1079,Z1079⟩,Z2242,Z3619,Z6120⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6468,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u126 Z1536 126),Z2635,(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6735,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1758,(R u121 Z2959 121),(R (R Z5640 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),Z7082,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1986 7),(R u126 Z3303 126),Z5966⟩,⟨⟨Z1123,(R Z7594 u28 28),Z1123,Z1123⟩,(R u62 (R u45 Z2351 45) 62),Z3708,Z6190⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6524,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1600 u91 91),(R u20 Z2675 20),(R (R Z5259 u43 43) u107 107)⟩,⟨⟨Z631,Z6807,Z631,Z631⟩,(R u100 Z1853 100),(R u121 Z3045 121),Z5736⟩,⟨⟨Z917,(R Z7129 u28 28),Z917,Z917⟩,(R u71 Z2022 71),Z3380,Z6004⟩,⟨⟨(R u71 Z1158 71),(R Z7736 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2435,Z3784,Z6268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6392,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1279 121),(R u57 (R u53 Z2512 53) 57),Z3866⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z6584,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,Z1659,(R u126 Z2816 126),(R (R Z5311 u56 56) u120 120)⟩,⟨⟨(R u7 Z725 7),Z6888,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u53 (R u45 Z1879 45) 53),(R u62 Z3191 62),(R (R (R (R Z5799 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u53 Z1032 53),(R Z7322 u28 28),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2147,Z3568,Z6058⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6430,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2607,(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z6682,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,(R Z1738 u36 36),(R u57 Z2945 57),(R (R Z5578 u56 56) u120 120)⟩,⟨⟨(R u80 Z800 80),Z6955,(R u80 Z800 80),(R u80 Z800 80)⟩,Z1954,Z3244,(R (R Z5850 u56 56) u120 120)⟩,⟨⟨Z1103,(R Z7530 u28 28),Z1103,Z1103⟩,(R u12 Z2261 12),Z3635,(R Z6130 u28 28)⟩⟩,⟨⟨⟨Z287,Z6492,Z287,Z287⟩,Z1553,Z2649,Z5036⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z6750,(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,(R (R Z1788 u3 3) u36 36),(R u121 Z2963 121),(R (R Z5650 u56 56) u120 120)⟩,⟨⟨Z864,Z7086,Z864,Z864⟩,(R u7 Z1993 7),Z3319,Z5978⟩,⟨⟨Z1127,Z7639,Z1127,Z1127⟩,(R u62 Z2360 62),Z3733,Z6204⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6532,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1604 u91 91),(R u100 Z2700 100),Z5271⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z6818,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,(R u100 Z1857 100),Z3071,(R (R Z5751 u56 56) u120 120)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z7134 u28 28),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,(R Z2052 u36 36),Z3386,Z6014⟩,⟨⟨(R u71 Z1167 71),(R Z7742 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2450 u107 107) u109 109),Z3806,Z6292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6402,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u121 Z2542 121),Z3875⟩,⟨⟨(R u1 Z398 1),Z6608,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u1 Z1674 1),Z2842,Z5519⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6892,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R (R Z1920 u69 69) u117 117),(R u126 Z3199 126),(R (R (R (R Z5804 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨Z1060,Z7499,Z1060,Z1060⟩,(R Z2161 u58 58),Z3574,Z6076⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6440,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2612,Z5006⟩,⟨⟨(R u26 Z460 26),Z6698,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u100 Z1750 100),(R u121 Z2951 121),Z5601⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z6988,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,(R Z1971 u110 110),Z3258,Z5862⟩,⟨⟨Z1109,Z7584,Z1109,Z1109⟩,(R (R Z2291 u76 76) u107 107),Z3647,Z6148⟩⟩,⟨⟨⟨Z293,Z6502,Z293,Z293⟩,(R u27 Z1566 27),Z2660,(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R u12 Z561 12),Z6762,(R u12 Z561 12),(R u12 Z561 12)⟩,(R (R Z1817 u67 67) u107 107),(R u126 (R u121 Z2997 121) 126),Z5710⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z7097 u28 28),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u71 Z2007 71),Z3328,Z5986⟩,⟨⟨(R u7 Z1137 7),(R Z7692 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 Z2367 62),Z3756,Z6224⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6544 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u53 Z2732 53),(R (R (R (R Z5282 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z6838,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,(R u100 Z1861 100),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R (R Z5758 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u20 Z973 20),Z7203,(R u20 Z973 20),(R u20 Z973 20)⟩,(R u100 Z2057 100),Z3443,Z6024⟩,⟨⟨(R u71 Z1174 71),(R Z7752 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2454,Z3830,Z6356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6410 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u27 Z1360 27),Z2560,Z3879⟩,⟨⟨(R u65 Z422 65),Z6632,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1703 65),(R (R Z2872 u117 117) u120 120),(R (R Z5548 u56 56) u120 120)⟩,⟨⟨(R u71 Z748 71),Z6896,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1924,(R u126 Z3204 126),(R (R Z5810 u43 43) u107 107)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z7520,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R Z2185 u110 110),Z3613,Z6094⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z6452,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,Z1497,Z2623,Z5015⟩,⟨⟨(R Z488 u76 76),Z6717,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u100 Z1754 100),(R u121 Z2955 121),Z5616⟩,⟨⟨(R u65 Z840 65),(R Z6996 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1976 u110 110),(R u126 Z3291 126),Z5954⟩,⟨⟨Z1115,(R Z7590 u28 28),Z1115,Z1115⟩,(R (R u45 Z2316 45) u61 61),Z3689,Z6180⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6512,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1588,Z2664,Z5234⟩,⟨⟨(R u45 Z609 45),(R Z6796 u28 28),(R u45 Z609 45),(R u45 Z609 45)⟩,(R u100 Z1849 100),(R u57 (R u27 Z3022 27) 57),(R (R Z5720 u43 43) u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7118 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u71 Z2016 71),Z3372,Z5994⟩,⟨⟨(R u7 Z1145 7),(R Z7696 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u45 Z2405 45),Z3775,Z6248⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z6554 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u80 Z1638 80),Z2772,Z5293⟩,⟨⟨(R u80 Z689 80),(R Z6844 u28 28),(R u80 Z689 80),(R u80 Z689 80)⟩,(R u100 Z1865 100),Z3117,Z5772⟩,⟨⟨(R u20 Z980 20),Z7225,(R u20 Z980 20),(R u20 Z980 20)⟩,(R u100 Z2074 100),Z3512,Z6032⟩,⟨⟨(R u20 Z1193 20),(R Z7759 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u80 Z2487 80),Z3854,Z6370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7768 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2501 u110 110),Z3862⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z6568 u28 28),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R u80 Z1649 80),(R u62 Z2790 62),Z5302⟩,⟨⟨(R u7 Z720 7),Z6883,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1870 100),Z3123,(R (R Z5787 u56 56) u120 120)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z7253 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R u121 Z2119 121),Z3563,Z6050⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6422,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z2585 u58 58),Z4926⟩,⟨⟨Z436,Z6664,Z436,Z436⟩,(R Z1734 u36 36),(R Z2877 u117 117),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R u80 Z794 80),Z6903,(R u80 Z794 80),(R u80 Z794 80)⟩,Z1937,Z3231,Z5841⟩,⟨⟨Z1082,(R Z7527 u28 28),Z1082,Z1082⟩,Z2254,Z3620,Z6124⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6472,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u126 Z1541 126),Z2642,(R (R Z5023 u43 43) u107 107)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z6737,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,Z1763,(R u121 Z2960 121),Z5642⟩,⟨⟨(R u65 Z851 65),Z7083,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1987 7),(R u126 Z3306 126),Z5968⟩,⟨⟨Z1124,(R Z7595 u28 28),Z1124,Z1124⟩,(R u62 (R u45 Z2354 45) 62),Z3710,Z6192⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6526,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1601 u91 91),(R u20 Z2681 20),Z5262⟩,⟨⟨Z637,(R Z6808 u28 28),Z637,Z637⟩,(R u100 Z1854 100),(R u121 Z3046 121),(R (R Z5740 u56 56) u120 120)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R Z7130 u28 28),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,(R u71 Z2023 71),Z3382,Z6008⟩,⟨⟨(R u71 Z1161 71),(R Z7737 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2437,Z3786,Z6272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6394,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1280 121),(R u57 (R u53 Z2518 53) 57),Z3868⟩,⟨⟨(R u71 Z370 71),Z6592,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u1 Z1663 1),(R u126 Z2818 126),Z5511⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6889,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R u53 (R u45 Z1885 45) 53),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5800 u43 43) u107 107)⟩,⟨⟨(R Z1044 u5 5),Z7490,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2151,Z3569,Z6060⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6432,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1447,Z2608,Z5002⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z6684,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,Z1743,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z5580⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z6961 u28 28),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,Z1957,Z3247,(R (R Z5854 u56 56) u120 120)⟩,⟨⟨Z1105,Z7566,Z1105,Z1105⟩,(R u100 Z2279 100),Z3642,(R Z6132 u28 28)⟩⟩,⟨⟨⟨Z288,(R Z6494 u28 28),Z288,Z288⟩,(R u27 Z1554 27),Z2652,(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u12 Z548 12),Z6751,(R u12 Z548 12),(R u12 Z548 12)⟩,(R (R (R Z1790 u3 3) u36 36) u43 43),(R u121 Z2964 121),(R (R Z5651 u56 56) u120 120)⟩,⟨⟨(R u26 Z869 26),Z7091,(R u26 Z869 26),(R u26 Z869 26)⟩,(R u7 Z1995 7),Z3321,Z5980⟩,⟨⟨Z1128,(R Z7648 u28 28),Z1128,Z1128⟩,(R u62 Z2362 62),Z3735,Z6208⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6536 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R Z1605 u91 91),(R u100 Z2706 100),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z6829 u28 28),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,(R u100 Z1858 100),(R (R Z3092 u58 58) u64 64),(R (R Z5754 u43 43) u107 107)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z7136 u28 28),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,(R (R Z2053 u36 36) u56 56),Z3388,Z6018⟩,⟨⟨(R u71 Z1169 71),(R Z7743 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2451 u109 109),Z3823,Z6350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6404,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u121 Z2547 121),Z3876⟩,⟨⟨(R u65 Z415 65),Z6620,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1689 65),(R Z2850 u56 56),Z5537⟩,⟨⟨(R u71 Z742 71),Z6893,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),(R u126 Z3200 126),(R (R Z5805 u43 43) u107 107)⟩,⟨⟨(R Z1070 u69 69),Z7508,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2162 u58 58),Z3589,Z6080⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6442,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1487,Z2613,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨Z473,Z6704,Z473,Z473⟩,(R u100 Z1751 100),(R u121 Z2952 121),Z5603⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z6992 u28 28),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,(R Z1972 u110 110),Z3259,(R (R Z5866 u56 56) u120 120)⟩,⟨⟨Z1112,Z7586,Z1112,Z1112⟩,(R u45 Z2299 45),Z3649,Z6152⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6506,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u27 Z1572 27),Z2661,(R (R Z5055 u56 56) u120 120)⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z6793,(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,(R u100 Z1845 100),Z3018,(R (R Z5714 u56 56) u120 120)⟩,⟨⟨(R u26 Z882 26),Z7103,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u71 Z2010 71),Z3333,Z5988⟩,⟨⟨(R u7 Z1139 7),(R Z7693 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 Z2368 62),Z3759,Z6232⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6548 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u53 Z2735 53),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R u80 Z679 80),(R Z6839 u28 28),(R u80 Z679 80),(R u80 Z679 80)⟩,(R u100 Z1862 100),Z3106,(R (R Z5759 u43 43) u107 107)⟩,⟨⟨(R u20 Z974 20),Z7204,(R u20 Z974 20),(R u20 Z974 20)⟩,(R u100 Z2061 100),Z3445,Z6026⟩,⟨⟨(R u71 Z1175 71),(R Z7753 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2459,Z3833,Z6358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6412 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R u27 (R Z1363 u25 25) 27) u28 28),Z2564,Z3880⟩,⟨⟨(R u65 Z424 65),Z6636,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1704 65),(R (R Z2873 u117 117) u120 120),Z5549⟩,⟨⟨(R u71 Z749 71),Z6897,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1925,(R u126 Z3206 126),(R (R (R (R Z5814 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z7521,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z2186,Z3614,Z6100⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z6456 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,Z1498,Z2625,Z5016⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6719,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1755,(R u121 Z2956 121),(R (R Z5619 u43 43) u107 107)⟩,⟨⟨(R u65 Z843 65),Z7039,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1977,(R u126 Z3293 126),Z5956⟩,⟨⟨Z1118,(R Z7591 u28 28),Z1118,Z1118⟩,(R (R u45 Z2318 45) u61 61),Z3690,Z6182⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6514,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1589,Z2665,Z5241⟩,⟨⟨(R u45 Z615 45),Z6802,(R u45 Z615 45),(R u45 Z615 45)⟩,(R u100 Z1850 100),(R u57 Z3029 57),(R (R (R (R Z5722 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R Z913 u84 84),Z7124,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u71 Z2018 71),Z3373,Z5996⟩,⟨⟨(R u7 Z1146 7),Z7732,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2411,Z3776,Z6252⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z6560 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u80 Z1640 80),(R u62 (R u53 Z2777 53) 62),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u80 Z690 80),(R Z6845 u28 28),(R u80 Z690 80),(R u80 Z690 80)⟩,(R u100 Z1866 100),Z3118,(R (R Z5776 u56 56) u120 120)⟩,⟨⟨(R u20 Z982 20),Z7227,(R u20 Z982 20),(R u20 Z982 20)⟩,(R Z2080 u120 120),Z3515,Z6036⟩,⟨⟨(R Z1206 u56 56),(R Z7763 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u80 Z2489 80),Z3858,Z6374⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19542 ok19542)
