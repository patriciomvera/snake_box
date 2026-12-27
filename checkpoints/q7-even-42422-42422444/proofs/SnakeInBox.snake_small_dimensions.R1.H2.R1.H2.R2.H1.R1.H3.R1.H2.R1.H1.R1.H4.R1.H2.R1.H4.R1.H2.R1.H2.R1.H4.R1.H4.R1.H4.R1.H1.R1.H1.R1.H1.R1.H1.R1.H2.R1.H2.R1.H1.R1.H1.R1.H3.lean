import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s34752 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 7969786150348663422988) (lf 90117)) (node (lf 1351106279510458404) (lf 1035913683047972892) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 42336231399437) (lf 918836584202731578) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449747505) (lf 138000118136864) (lf 7449747505) (lf 7449747505))) (node (node (lf 81000834017446539126980612) (lf 1053936877918584843) (lf 7969759134248457289750) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 126456722931776) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 1144024264971337800) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056427) (lf 1130525563669954602) (lf 2056427) (lf 2056427))) (node (node (lf 12215050386) (lf 13690830872) (lf 882806693175001126) (lf 12215050386)) (node (lf 106115691421881) (lf 819749695953223724) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690018385) (lf 1144037459110920282) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326223) (lf 1130534361910591562) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293657) (lf 123151745466392) (lf 8560181070686570725444) (lf 53330676293657)) (node (lf 1646665) (lf 139646433132596) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 1103512759985618956) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375425) (lf 7305676339897124077576) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1044916484389994516) (lf 1335443)) (node (lf 6936768500368374268044) (lf 11543412780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 9371981919621785370682) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 1103475378200330276) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 102260621656075) (lf 8191327228716233981974) (lf 1140957193)) (node (lf 1531963) (lf 125358016593996) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 1008918473160212556) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884563509310) (lf 1130525564072607792) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10330573011789929414664) (lf 1116987273641295896) (lf 7453367404769078444074) (lf 10330573011789929414664)) (node (lf 13356277955) (lf 918828887621337132) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 1130485978969063432) (lf 1859683) (lf 1859683)) (node (lf 3326235) (lf 5460866824533992112136) (lf 3326235) (lf 3326235))) (node (node (lf 1351717) (lf 1144039658134208536) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 7379562420672666271798) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 1130507970007253012) (lf 8121032777) (lf 8121032777)) (node (lf 3293511) (lf 7231979435594699227144) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 10469212167) (lf 999900282278887444) (lf 10000343173)) (node (lf 1071961176731369638) (lf 15033172020) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 6510223437) (lf 1116998268757901376) (lf 6510223437) (lf 6510223437)) (node (lf 8121147479) (lf 1130496976098770982) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 128649974677515) (lf 104465953177632) (lf 10403094675)) (node (lf 12953559213) (lf 15704342614) (lf 12953559213) (lf 12953559213)) (node (lf 6107586635) (lf 128649974726740) (lf 6107586635) (lf 6107586635)) (node (lf 1157564758855778496) (lf 1130512370872401982) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1286173) (lf 1116992771199516696) (lf 8560181059691454447664) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 1026915279752085548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1130511267736879112) (lf 1876069) (lf 1876069)) (node (lf 3260715) (lf 6493929528659879837704) (lf 3260715) (lf 3260715))) (node (node (lf 125355869642884) (lf 139648446742556) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455598217) (lf 1053942375477051446) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411962059) (lf 1130493676490096662) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359063) (lf 5682263784414951669772) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205138888510980100) (lf 688139) (lf 738672804677025814) (lf 9740205138888510980100)) (node (lf 12550824099) (lf 128655075131446) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 8265060189303468556360) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264484952) (lf 1130522264866586662) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 46732801122309) (lf 1144042956669141003) (lf 828755800930730020) (lf 46732801122309)) (node (lf 106115691405495) (lf 136354743648356) (lf 106115691405495) (lf 106115691405495)) (node (lf 12839366270349736509468) (lf 1144050653250650196) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3211529) (lf 1130534361507938372) (lf 3211529) (lf 3211529))) (node (node (lf 103364630315148) (lf 1053952271081603096) (lf 1071965575314260038) (lf 103364630315148)) (node (lf 1630279) (lf 105558753935412) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1130485979237498892) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 936823494652723208) (lf 3473717) (lf 3473717))) (node (node (lf 10994736881380184383498) (lf 837755298235498524) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 58829979607107) (lf 9371972910223507357750) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960551) (lf 1130493676758532122) (lf 7449960551) (lf 7449960551)) (node (lf 3359079) (lf 6051207673089068548108) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 155655) (lf 3252619) (lf 828744804740546580) (lf 155655)) (node (lf 97318390292645) (lf 85767947468828) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323595) (lf 1008908577555513402) (lf 130306155323595) (lf 130306155323595)) (node (lf 202317522141232) (lf 138001460477984) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 112711552966797) (lf 5637570567) (lf 882806692101259286) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 112163608428616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 8634112164368642523208) (lf 1777753) (lf 1777753)) (node (lf 2056381) (lf 134702523875376) (lf 2056381) (lf 2056381))) (node (node (lf 12215050386) (lf 15033171992) (lf 972878685722574886) (lf 12215050386)) (node (lf 141300197695665) (lf 7084387488397454164012) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510288929) (lf 1117021358502264922) (lf 6510288929) (lf 6510288929)) (node (lf 3326229) (lf 1130531063778312272) (lf 3326229) (lf 3326229))) (node (node (lf 87046201075363972919787536) (lf 136347495612440) (lf 7969930297422576746566) (lf 87046201075363972919787536)) (node (lf 40136939708425) (lf 123151745499188) (lf 40136939708425) (lf 40136939708425)) (node (lf 8781695141208057757862) (lf 1130488178797658132) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522881) (lf 7231916385199915925512) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 3506559) (lf 828753600833699860) (lf 1089541)) (node (lf 8707709974640019669132) (lf 125355869110316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376005711) (lf 900825484228100160) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 138001058660388) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 918844280247222283) (lf 891797393312579610) (lf 2214731785)) (node (lf 1414164371814629402) (lf 704596) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769417) (lf 1144026463994593356) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310388927) (lf 134703329247300) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50031738724379) (lf 123151745187864) (lf 855785096081817648) (lf 50031738724379)) (node (lf 13624729795) (lf 94564040474668) (lf 13624729795) (lf 13624729795)) (node (lf 7181459523) (lf 1103472077786349576) (lf 7181459523) (lf 7181459523)) (node (lf 3277089) (lf 6493884492663606050824) (lf 3277089) (lf 3277089))) (node (node (lf 29140078338053) (lf 100066027552796) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912455614661) (lf 9150449851752004452406) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899593) (lf 1130514567077117972) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244363) (lf 7674728314962298044424) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074117765) (lf 85767544340491) (lf 8560172037099036901396) (lf 11074117765)) (node (lf 4362477585) (lf 16643981364) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556937) (lf 1116998268757917760) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800631) (lf 138001058676774) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 128649974693899) (lf 122058139484192) (lf 12013723795)) (node (lf 1564735) (lf 15301640282) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1053965465221333076) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 1130525565012131902) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 102260353220632) (lf 882809992917844030) (lf 15944730714125)) (node (lf 112713432342723) (lf 1144008871808548908) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603336999258325028) (lf 1130514566271811592) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391789) (lf 7305586267904576503816) (lf 3391789) (lf 3391789))) (node (node (lf 1324114368157466630) (lf 8633850931400998748188) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128107668971721) (lf 1008906378532274230) (lf 128107668971721) (lf 128107668971721)) (node (lf 9224444023324234498218) (lf 134702523662358) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3178841) (lf 6272559594774731063308) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13422895236) (lf 15704342539) (lf 855766396733489174) (lf 13422895236)) (node (lf 169328347856916) (lf 12482936890) (lf 169328347856916) (lf 169328347856916)) (node (lf 5704933445) (lf 1026930672914825288) (lf 5704933445) (lf 5704933445)) (node (lf 136905775456473) (lf 1103512761730449446) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85771907383428) (lf 900805692213133336) (lf 8560081973902582349860) (lf 85771907383428)) (node (lf 140200686117047) (lf 139653412798566) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701911) (lf 136347495645270) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 1103500669249847366) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 1008918473160097816) (lf 999917876880851032) (lf 6375612447)) (node (lf 56630687948871) (lf 109956934729780) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029808136231) (lf 1130494775330652172) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408183) (lf 6493992579054663139336) (lf 3408183) (lf 3408183))) (node (node (lf 129204227498147) (lf 864776895999770652) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 9372062982216054931510) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324327) (lf 1130507970409906202) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391851) (lf 828747003226963980) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 828747003763834900) (lf 548875)) (node (lf 95119232770189) (lf 1144000075715526684) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 1008908577555562554) (lf 130305886871693) (lf 130305886871693)) (node (lf 811091) (lf 138002265882656) (lf 811091) (lf 811091))) (node (node (lf 112161730035853) (lf 139646432870411) (lf 1044936278686892054) (lf 112161730035853)) (node (lf 9076653868811560468630) (lf 125357748158536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 112156226519116) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007277) (lf 1130511270421233712) (lf 2007277) (lf 2007277))) (node (node (lf 18143619768329) (lf 16643981336) (lf 7305793449980110340134) (lf 18143619768329)) (node (lf 1153027620231151792) (lf 9371783753541599313964) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345490649) (lf 9150639029324633423974) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293463) (lf 1103509466550960216) (lf 3293463) (lf 3293463))) (node (node (lf 2886000675) (lf 128649974726680) (lf 8560262142076933308496) (lf 2886000675)) (node (lf 57730333745223) (lf 136347495645236) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 1130493676355878932) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 855785093397463048) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 196619) (lf 7969786154746709934100) (lf 4630585349)) (node (lf 1564849) (lf 139649520484396) (lf 1564849) (lf 1564849)) (node (lf 7449731147) (lf 918839882737614912) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 1103490771363348516) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 112155823800331) (lf 8191327230915257237530) (lf 5436088337)) (node (lf 105015911211163) (lf 15435874388) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930377) (lf 125351037157460) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445881521099733975230) (lf 134704671424600) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 85232590957989897477251082) (lf 139646432870424) (lf 972878686393663536) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 1053936877918912556) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 1130496974085505032) (lf 15369789635) (lf 15369789635)) (node (lf 3211559) (lf 828743704423596040) (lf 3211559) (lf 3211559))) (node (node (lf 10773348923200854310916) (lf 10469670940) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119311039013063) (lf 918834385179476022) (lf 119311039013063) (lf 119311039013063)) (node (lf 136355080093896) (lf 1130525562193559572) (lf 136355080093896) (lf 136355080093896)) (node (lf 3211601) (lf 7969885227341442498568) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221798021) (lf 1053928081825431563) (lf 7674755343157132083220) (lf 13221798021)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 15034097868) (lf 1116998268757950528) (lf 15034097868) (lf 15034097868)) (node (lf 17114800375) (lf 1130511269750145062) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 136347495645195) (lf 1044942872669356064) (lf 7748434236364146507923)) (node (lf 35738356211743) (lf 17046683738) (lf 35738356211743) (lf 35738356211743)) (node (lf 745549) (lf 1053967664244621396) (lf 745549) (lf 745549)) (node (lf 3318163) (lf 1130534361105285182) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 105558888153112) (lf 1071961177267748926) (lf 86322065875085)) (node (lf 125907571875973) (lf 9150638997438796218412) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 1130522262853320712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178801) (lf 693629111553441800) (lf 3178801) (lf 3178801))) (node (node (lf 127005875298467) (lf 1116978477548339228) (lf 127005875298467) (lf 127005875298467)) (node (lf 7969930299079227113608) (lf 1008906378532306998) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726117) (lf 1130512368188047382) (lf 15906726117) (lf 15906726117)) (node (lf 3318163) (lf 7231790286609372577804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106507) (lf 94561490010123) (lf 972859988789952534) (lf 106507)) (node (lf 34638307581975) (lf 128655343566906) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 1144024264971288648) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956185273) (lf 134702523826218) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10470203524) (lf 1035913683047514136) (lf 972878685588357156) (lf 10470203524)) (node (lf 17114325179) (lf 837764092583641132) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424664121374) (lf 1144037459110920278) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260685) (lf 1103512763877933126) (lf 3260685) (lf 3260685))) (node (node (lf 4228112407) (lf 6040485912) (lf 7305793463174249873470) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 1144026463994478644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643271) (lf 134702523580428) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391803) (lf 7969732104954111623176) (lf 3391803) (lf 3391803))) (node (node (lf 15772115115) (lf 900805693018800156) (lf 15772115115) (lf 15772115115)) (node (lf 15705145547) (lf 864793388808405050) (lf 15705145547) (lf 15705145547)) (node (lf 13503584176538450182222) (lf 1130517866014703642) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3285391) (lf 828752500785184780) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 101165002129428) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 102266124582956) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 1144016568389943354) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023669) (lf 134705744511008) (lf 2023669) (lf 2023669))) (node (node (lf 647185) (lf 100061598367755) (lf 8560172038198548529174) (lf 647185)) (node (lf 136352328261814) (lf 13690896460) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106505241) (lf 1053954470104957004) (lf 48934106505241) (lf 48934106505241)) (node (lf 2089087) (lf 1130514568956166192) (lf 2089087) (lf 2089087))) (node (node (lf 48930482233365) (lf 94563637493784) (lf 7969786166841337839658) (lf 48930482233365)) (node (lf 4765294659) (lf 900814489111822380) (lf 4765294659) (lf 4765294659)) (node (lf 123709958062288) (lf 1130480481410842632) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195163) (lf 1130531064717836382) (lf 3195163) (lf 3195163))) (node (node (lf 12013838499) (lf 1117015860944044056) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 7379535399074901999670) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274569) (lf 1103478675661520916) (lf 7047274569) (lf 7047274569)) (node (lf 3162439) (lf 972878683709308936) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 112155286503435) (lf 891813891221798932) (lf 2483200005)) (node (lf 1958059) (lf 13690830900) (lf 1958059) (lf 1958059)) (node (lf 1712209) (lf 9371864829330008408128) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 1103500666968145956) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 1053954470104891403) (lf 972868784883023904) (lf 1812111379)) (node (lf 9224218816401005428890) (lf 737366) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16644776136) (lf 139646433149012) (lf 16644776136) (lf 16644776136)) (node (lf 17249067201) (lf 138004682702958) (lf 17249067201) (lf 17249067201))) (node (node (lf 10470252690) (lf 100061329932312) (lf 7674728336952530599984) (lf 10470252690)) (node (lf 46734412161093) (lf 1008900880974135340) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 138001058430984) (lf 15504007331) (lf 15504007331)) (node (lf 3326247) (lf 7969660047360073564168) (lf 3326247) (lf 3326247))) (node (node (lf 125355869642914) (lf 125354795368476) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502125705) (lf 100061598613558) (lf 119310502125705) (lf 119310502125705)) (node (lf 1630363545429098570) (lf 1130534358286712852) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3277139) (lf 8560226073697495678984) (lf 3277139) (lf 3277139)))) (node (node (node (lf 581639) (lf 425995) (lf 8560289130689348747284) (lf 581639)) (node (lf 3959873587) (lf 12214550582) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 9150639008433912496192) (lf 6107619411) (lf 6107619411)) (node (lf 17114783927) (lf 1130514568285077542) (lf 17114783927) (lf 17114783927))) (node (node (lf 29139004497941) (lf 1144037459110920203) (lf 1044949469739221024) (lf 29139004497941)) (node (lf 11732417495893935570974) (lf 136354475212896) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 794653) (lf 1117019159478976596) (lf 794653) (lf 794653)) (node (lf 3514795) (lf 1103500669115629636) (lf 3514795) (lf 3514795))) (node (node (lf 86321998758028) (lf 1144019866924613656) (lf 1044942878038360132) (lf 86321998758028)) (node (lf 8412634141899923931268) (lf 1008906378532012084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 1103512759717183496) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309873) (lf 101164196823048) (lf 3309873) (lf 3309873))) (node (node (lf 58827831877675) (lf 819740900128636956) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1116992771199811638) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1130525562327777302) (lf 15906676909) (lf 15906676909)) (node (lf 3424613) (lf 7969660049559096819724) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1155085) (lf 94563637493771) (lf 7969732112650693017622) (lf 1155085)) (node (lf 105015777091763) (lf 12885606464) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775720983) (lf 1117002666804428872) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445854497302812229816) (lf 1130512369530224682) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84022336846697872777953286) (lf 426008) (lf 7969885242734605287460) (lf 84022336846697872777953286)) (node (lf 35738356162593) (lf 1144008871808237612) (lf 35738356162593) (lf 35738356162593)) (node (lf 17047486687) (lf 1026943867054456922) (lf 17047486687) (lf 17047486687)) (node (lf 3211535) (lf 1130522267282505802) (lf 3211535) (lf 3211535))) (node (node (lf 35736342732825) (lf 128649974677528) (lf 7969885257028256448574) (lf 35736342732825)) (node (lf 126457260597442) (lf 125351037141044) (lf 126457260597442) (lf 126457260597442)) (node (lf 135805324288199) (lf 1130514566540247052) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244351) (lf 7305658325498614562824) (lf 3244351) (lf 3244351))) (node (node (lf 26941055131685) (lf 8633995046589074866204) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 9371810782835944980538) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718439) (lf 134701180551200) (lf 17114718439) (lf 17114718439)) (node (lf 3441009) (lf 7453250294686092181516) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 1044936278015803404) (lf 155653)) (node (lf 1351106279510458380) (lf 1053928081825890332) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436448837) (lf 918836584605384762) (lf 5436448837) (lf 5436448837)) (node (lf 7047094321) (lf 134701985955872) (lf 7047094321) (lf 7047094321))) (node (node (lf 95118293049477) (lf 1144008871808172043) (lf 828759098526138390) (lf 95118293049477)) (node (lf 135802102669463) (lf 128655746220096) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 9150593976835685220424) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056379) (lf 1103509463463952426) (lf 2056379) (lf 2056379))) (node (node (lf 1237138) (lf 688152) (lf 891813892429758502) (lf 1237138)) (node (lf 106115691389105) (lf 819749696221659180) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018337) (lf 1053967664244621402) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195157) (lf 1103500669920936016) (lf 3195157) (lf 3195157))) (node (node (lf 87045020344130017658339344) (lf 125351037157400) (lf 7969930296323065118788) (lf 87045020344130017658339344)) (node (lf 44535120453701) (lf 6040502324) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 1130534357749841932) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408193) (lf 7453250292487068925960) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3408255) (lf 828752501322055700) (lf 1597587)) (node (lf 8707709976289488486564) (lf 11543429164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027648652) (lf 9150639005135377612858) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023651) (lf 1130496975964553252) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 1026922976333217803) (lf 8560262110191096102934) (lf 2214731789)) (node (lf 34638576115755) (lf 126457528238156) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426865737) (lf 1026932871938129996) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884026638398) (lf 1103509463866605616) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10330573015638421454856) (lf 102258474123288) (lf 7969876238833885413418) (lf 10330573015638421454856)) (node (lf 13624713411) (lf 918828888023990316) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 1130488177992351752) (lf 6913040483) (lf 6913040483)) (node (lf 3178785) (lf 630578716770140168) (lf 3178785) (lf 3178785))) (node (node (lf 29140078338083) (lf 1144040757645852696) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933703852041) (lf 864791189650931766) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835916005) (lf 1103489670777962516) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342663) (lf 7305766411889671651336) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074084997) (lf 774704900767711243) (lf 1044936278552674324) (lf 11074084997)) (node (lf 1450033) (lf 15301640244) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 1144019866924777536) (lf 6510223433) (lf 6510223433)) (node (lf 8121147447) (lf 1103478676869480486) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 136347495596043) (lf 107764488110112) (lf 12013707411)) (node (lf 12953559197) (lf 16643981398) (lf 12953559197) (lf 12953559197)) (node (lf 6107586587) (lf 136347495645268) (lf 6107586587) (lf 6107586587)) (node (lf 3162371) (lf 1130514569895690302) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 1144014369366392856) (lf 8560226095687728234544) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 1035922479141044268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 1103490769484300296) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309867) (lf 828744803935240200) (lf 3309867) (lf 3309867))) (node (node (lf 1368103) (lf 774704901304713244) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 1116992771199762486) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407411765419) (lf 1130494776001740822) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408215) (lf 666609712812425228) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205143287027277830) (lf 704523) (lf 747680004065984534) (lf 9740205143287027277830)) (node (lf 12550824083) (lf 139650191573046) (lf 12550824083) (lf 12550824083)) (node (lf 102157552558725185994768402) (lf 109956934828104) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 206716307161192) (lf 1130525563401519142) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 83417800140907063963435012) (lf 10469212184) (lf 7969759141945038684196) (lf 83417800140907063963435012)) (node (lf 12953575611) (lf 139653278580836) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 123151745499222) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 1130514570432561222) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 1117002666804314136) (lf 1044946176573243466) (lf 2214846491)) (node (lf 56630151028807) (lf 105559156588596) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029942616135) (lf 1130488178260787212) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506485) (lf 972852292208558088) (lf 3506485) (lf 3506485))) (node (node (lf 10994736881380117200906) (lf 837755298638151708) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99739700883462732043010058) (lf 9371981917422762115126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735147) (lf 1130494776270176282) (lf 8523735147) (lf 8523735147)) (node (lf 3424615) (lf 6272568601973985820684) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286727) (lf 3375481) (lf 7674521155976508391444) (lf 286727)) (node (lf 97318390292621) (lf 1008892084881113116) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 1026922976333430842) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317119488048) (lf 134703328296992) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 94568470126724) (lf 5637570571) (lf 936849887629803542) (lf 94568470126724)) (node (lf 9076653869361651925142) (lf 13422461000) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 9150620998433449492552) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105589) (lf 138001058758704) (lf 2105589) (lf 2105589))) (node (node (lf 18143619768341) (lf 15301640216) (lf 999900283486847014) (lf 18143619768341)) (node (lf 869299194305118384) (lf 837764094328520748) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510223393) (lf 1144042956669141082) (lf 6510223393) (lf 6510223393)) (node (lf 3162391) (lf 1103512764549021776) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 139646433148952) (lf 8560226107782356140102) (lf 1335331)) (node (lf 48933703852103) (lf 125351037190196) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076843046387410583718) (lf 134700106776596) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 7305703361494888349704) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3539327) (lf 7453250299084138692628) (lf 872488965)) (node (lf 8707709976289488437388) (lf 126455380754476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 900825484362317888) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 1130507971080994852) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 109956800512007) (lf 972862187813208090) (lf 3288473609)) (node (lf 1414162721943142426) (lf 737364) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769369) (lf 9150593979034708475980) (lf 66526963769369) (lf 66526963769369)) (node (lf 140203773386943) (lf 134703463465030) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 50031738740763) (lf 125351036878872) (lf 882806693846089776) (lf 50031738740763)) (node (lf 14161600707) (lf 1008900880974118956) (lf 14161600707) (lf 14161600707)) (node (lf 7181459491) (lf 1130493675550572552) (lf 7181459491) (lf 7181459491)) (node (lf 3227941) (lf 7969624018563054534664) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 102265050841116) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125765) (lf 900819986669961270) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117020816129425608) (lf 1103496267847827476) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293515) (lf 7969876220142187741192) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221601413) (lf 85767946993675) (lf 7674737328758622568468) (lf 13221601413)) (node (lf 1369129474381414416) (lf 17046683700) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 123159329734856) (lf 1008911876090445888) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986798679) (lf 1103486373450989606) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 139646433148939) (lf 127555697704992) (lf 14161207443)) (node (lf 35738356244535) (lf 15435874394) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765570287405265141786) (lf 1117015860944044116) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260675) (lf 1103509464806129726) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 1144016568389681176) (lf 936853188446388286) (lf 18143888187405)) (node (lf 125907571876035) (lf 9150593961442522431532) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603338648727093284) (lf 1103496267042521096) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3440941) (lf 7674521149379438624776) (lf 3440941) (lf 3440941))) (node (node (lf 1324114369164140550) (lf 837755296490618908) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 119311039013001) (lf 1026920777310191670) (lf 119311039013001) (lf 119311039013001)) (node (lf 9224444023324234301610) (lf 1130507970141470742) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391835) (lf 6493920523659648335884) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13422895236) (lf 16643981323) (lf 882787994900365334) (lf 13422895236)) (node (lf 1387137825643986964) (lf 12482986042) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5704933397) (lf 1035937872303784008) (lf 5704933397) (lf 5704933397)) (node (lf 136905775456441) (lf 1130534359494672422) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85771907383428) (lf 918820090991050776) (lf 855785095276511268) (lf 85771907383428)) (node (lf 17114341567) (lf 136355146301546) (lf 17114341567) (lf 17114341567)) (node (lf 69825364451415) (lf 139646433181782) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178765) (lf 1103503967784779846) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 1117004865827602456) (lf 1044953873154637912) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 109957203165236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 1130496974353940492) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 828752500516749320) (lf 3424567) (lf 3424567))) (node (node (lf 129205167038635) (lf 864776896402423836) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206375243971) (lf 7379562422871689527354) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076833871) (lf 1130511268944838682) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441003) (lf 101164465258508) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 7969687075554907602964) (lf 286739)) (node (lf 130303739125901) (lf 8634112140179386712092) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 1026922976333479994) (lf 130306155323589) (lf 130306155323589)) (node (lf 811059) (lf 138002668584992) (lf 811059) (lf 811059))) (node (node (lf 918828892453707908) (lf 837769590141796363) (lf 1071957876451164182) (lf 918828892453707908)) (node (lf 136902151184567) (lf 126457259802696) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769431) (lf 1008918473160163404) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007229) (lf 1103490772168654896) (lf 2007229) (lf 2007229))) (node (node (lf 48930482233367) (lf 17046683672) (lf 7969876236634862157862) (lf 48930482233367)) (node (lf 1153027620231119024) (lf 864785692092792876) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345490641) (lf 9372063008604333998182) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326231) (lf 1103512765085892696) (lf 3326231) (lf 3326231))) (node (node (lf 3422904355) (lf 136347495645208) (lf 8560289168072744091736) (lf 3422904355)) (node (lf 48933166964745) (lf 139646433181748) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274597) (lf 1103473178103300116) (lf 7047274597) (lf 7047274597)) (node (lf 3260741) (lf 882806691161735176) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409392645) (lf 94560952975371) (lf 8560081965106489327636) (lf 1409392645)) (node (lf 1958065) (lf 12214255668) (lf 1958065) (lf 1958065)) (node (lf 6375989319) (lf 918839883140268096) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 1103492970386636836) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 112156226453511) (lf 972867685371379744) (lf 5436219409)) (node (lf 9224227824150620029098) (lf 15704342612) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136354476007624) (lf 126450683002964) (lf 136354476007624) (lf 136354476007624)) (node (lf 9408965512754617893054) (lf 134705745166440) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 85232590957989897410068490) (lf 837769590141796376) (lf 1044936280431722544) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 1116987273641623596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 1103478674856214536) (lf 15369789603) (lf 15369789603)) (node (lf 3227943) (lf 7231790284410349322248) (lf 3227943) (lf 3227943))) (node (node (lf 125905692565667) (lf 10469687324) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035271) (lf 918834385582129206) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080077512) (lf 1103509461987557396) (lf 136355080077512) (lf 136355080077512)) (node (lf 3244369) (lf 8560181037701221892104) (lf 3244369) (lf 3244369)))) (node (node (node (lf 73735) (lf 1144000075715018763) (lf 8560226080294565445652) (lf 73735)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 15034097864) (lf 1144019866924826688) (lf 15034097864) (lf 15034097864)) (node (lf 16712130791) (lf 1103490771497566246) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 139646433181707) (lf 936857579513495584) (lf 1220629)) (node (lf 69823350956087) (lf 125359358771296) (lf 69823350956087) (lf 69823350956087)) (node (lf 745501) (lf 1117018059967332436) (lf 745501) (lf 745501)) (node (lf 3326211) (lf 1103490773510832196) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186389) (lf 1008911876090232856) (lf 891820490707484740) (lf 103914386186389)) (node (lf 125907840311429) (lf 100061195714612) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307766132933) (lf 1130525561388253192) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211569) (lf 738665108095631368) (lf 3211569) (lf 3211569))) (node (node (lf 15503646887) (lf 1144000075715215388) (lf 15503646887) (lf 15503646887)) (node (lf 8560226109437932765320) (lf 1026920777310224438) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726093) (lf 1130514567211335702) (lf 15906726093) (lf 15906726093)) (node (lf 3514795) (lf 7305577262904345001996) (lf 3514795) (lf 3514795)))) (node (node (node (lf 221195) (lf 837764092583575563) (lf 1044917583901622294) (lf 221195)) (node (lf 11437512784544503578662) (lf 139650460008506) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704818709) (lf 109957203279944) (lf 5704818709) (lf 5704818709)) (node (lf 136904835801273) (lf 138001058709546) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237015) (lf 1116978477548142616) (lf 1044936279626416164) (lf 1237015)) (node (lf 17114325175) (lf 94563637559340) (lf 17114325175) (lf 17114325175)) (node (lf 105785658223678075989245982) (lf 1035953265466703958) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293453) (lf 1130534361642156102) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 123151745450008) (lf 7674728344649111994430) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 5772050484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 1130507969470382092) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440955) (lf 8560027915313891016712) (lf 3440955) (lf 3440955))) (node (node (lf 129205167022243) (lf 900805693153017884) (lf 129205167022243) (lf 129205167022243)) (node (lf 128656552321218) (lf 864793389076840506) (lf 128656552321218) (lf 128656552321218)) (node (lf 140203773485287) (lf 1130525562596212762) (lf 140203773485287) (lf 140203773485287)) (node (lf 3309935) (lf 7969732107153134878732) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 882786895388737556) (lf 1204357)) (node (lf 130304007577741) (lf 105564659515436) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697860) (lf 8634085135074296856634) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056437) (lf 138004682096672) (lf 2056437) (lf 2056437))) (node (node (lf 253963) (lf 1026920777309929483) (lf 7969885235038023893014) (lf 253963)) (node (lf 16644513974) (lf 13690912844) (lf 16644513974) (lf 16644513974)) (node (lf 66526426882073) (lf 1117004865827668044) (lf 66526426882073) (lf 66526426882073)) (node (lf 69826438225983) (lf 1103496269726875696) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48929945329673) (lf 94563771711512) (lf 972878685991010346) (lf 48929945329673)) (node (lf 5033730115) (lf 900814489246040108) (lf 5033730115) (lf 5033730115)) (node (lf 140752589668568) (lf 1103463281693196296) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244315) (lf 1130534363252768862) (lf 3244315) (lf 3244315))) (node (node (lf 15235063971) (lf 1144037459110920216) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 837769591886659638) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032805) (lf 1130500273425743892) (lf 8121032805) (lf 8121032805)) (node (lf 3211591) (lf 999900281473581064) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 5637341195) (lf 909828289731313684) (lf 4630683653)) (node (lf 1564839) (lf 688180) (lf 1564839) (lf 1564839)) (node (lf 5436465225) (lf 105558888316992) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 1103509463061299236) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 1144026463994478603) (lf 909820588183601184) (lf 5570207763)) (node (lf 12953559227) (lf 15033172054) (lf 12953559227) (lf 12953559227)) (node (lf 136354476007624) (lf 123151745499220) (lf 136354476007624) (lf 136354476007624)) (node (lf 17249018081) (lf 1103489673596534846) (lf 17249018081) (lf 17249018081))) (node (node (lf 12483526811) (lf 100061598367768) (lf 7969876242132420296752) (lf 12483526811)) (node (lf 55530505183301) (lf 1116987273641639980) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 1103486371437723656) (lf 15772442819) (lf 15772442819)) (node (lf 3162411) (lf 8559955857719852957704) (lf 3162411) (lf 3162411))) (node (node (lf 1026915284114751620) (lf 126454307012636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147913) (lf 1008906378532257846) (lf 128106595147913) (lf 128106595147913)) (node (lf 1630363545429098538) (lf 1130488178931875862) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473749) (lf 8191327221019652587528) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122313) (lf 12214255627) (lf 693636808134836246) (lf 1122313)) (node (lf 12550856883) (lf 123157516910646) (lf 12550856883) (lf 12550856883)) (node (lf 5839151171) (lf 9372062987713613070400) (lf 5839151171) (lf 5839151171)) (node (lf 16577781943) (lf 1103496269055787046) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 1053967664244621323) (lf 999917870841004064) (lf 46731190542357)) (node (lf 11732696719620923932702) (lf 139653010145376) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 696397) (lf 1144040757645852756) (lf 696397) (lf 696397)) (node (lf 3547567) (lf 1130525565414785092) (lf 3547567) (lf 3547567))) (node (node (lf 103364630364308) (lf 109956800512024) (lf 1071964475802632260) (lf 103364630364308)) (node (lf 1026930679425286276) (lf 1144014369366392884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003056068993060733092) (lf 1130534357481406472) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375413) (lf 855758700152094728) (lf 3375413) (lf 3375413))) (node (node (lf 58827831861283) (lf 8412535038512355262492) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829174317131) (lf 1144014369366687798) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906480301) (lf 1103509462121775126) (lf 15906480301) (lf 15906480301)) (node (lf 3457381) (lf 8191020978444014092300) (lf 3457381) (lf 3457381)))) (node (node (node (lf 42334217805837) (lf 94564040146951) (lf 8560027923010472411158) (lf 42334217805837)) (node (lf 101717107957911) (lf 12885639232) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 1144024264971305032) (lf 65426915254343) (lf 65426915254343)) (node (lf 9187586568371679461560) (lf 1130514568553513002) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 84023517438318590189256710) (lf 12482723864) (lf 828755801064947750) (lf 84023517438318590189256710)) (node (lf 175926223028272) (lf 6863008545114027376684) (lf 175926223028272) (lf 175926223028272)) (node (lf 17047486687) (lf 1035951066443415642) (lf 17047486687) (lf 17047486687)) (node (lf 3244303) (lf 1130525565817438282) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777241) (lf 136347495596056) (lf 7969930293024530235454) (lf 53328528777241)) (node (lf 126457260597442) (lf 126450682986548) (lf 126457260597442) (lf 126457260597442)) (node (lf 135805324288167) (lf 1103496267310956556) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277119) (lf 7969741112153366380552) (lf 3277119) (lf 3277119))) (node (node (lf 26941055131661) (lf 9150503880653881835548) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448843) (lf 900822185693216826) (lf 5436448843) (lf 5436448843)) (node (lf 139654017663206) (lf 137999715434528) (lf 139654017663206) (lf 139654017663206)) (node (lf 3457393) (lf 7969759128750899150860) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 7453340366678639755276) (lf 286725)) (node (lf 1351104630041640972) (lf 1116978477548601372) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388872717) (lf 102260353433658) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522337872) (lf 138000520839200) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 112710479093893) (lf 100059182432267) (lf 7969786155846221561878) (lf 112710479093893)) (node (lf 105015642841255) (lf 136352327729216) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 8486529204579442917448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105595) (lf 1130531061228175402) (lf 2105595) (lf 2105595))) (node (node (lf 12215050386) (lf 704536) (lf 909828290939273254) (lf 12215050386)) (node (lf 141300197744825) (lf 8264961094718503436332) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332689952801) (lf 1053968763756265562) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227925) (lf 1130525566220091472) (lf 3227925) (lf 3227925))) (node (node (lf 87046200935750735069642768) (lf 126450683002904) (lf 8560226106682844512324) (lf 87046200935750735069642768)) (node (lf 48933166964805) (lf 123151745466420) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266394310) (lf 1103464382010146836) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440961) (lf 7969759126551875895304) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597603) (lf 3441023) (lf 7969732111551181389844) (lf 1597603)) (node (lf 8707655931444491223180) (lf 11543461932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465227) (lf 9371999934020294885434) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 1103478676735262756) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 1053944574500093963) (lf 101165404782618) (lf 3288473613)) (node (lf 34638576050203) (lf 128656551526476) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972287513) (lf 1053954470105006156) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304358953151) (lf 1103512762401538096) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1269787) (lf 5637570584) (lf 7969885246033140170794) (lf 1269787)) (node (lf 14161584323) (lf 8486421102795223040044) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 134699301470216) (lf 7181475939) (lf 7181475939)) (node (lf 3211553) (lf 6051162634893771505672) (lf 3211553) (lf 3211553))) (node (node (lf 55528357404707) (lf 94568469331996) (lf 55528357404707) (lf 55528357404707)) (node (lf 57729796874249) (lf 864791190053584950) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608659657) (lf 1103490770289606676) (lf 128108608659657) (lf 128108608659657)) (node (lf 3162443) (lf 7969849198544423469064) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 837755296490422283) (lf 1071957876316946452) (lf 13221568645)) (node (lf 4362477613) (lf 15435874356) (lf 4362477613) (lf 4362477613)) (node (lf 5436416017) (lf 105559156768832) (lf 5436416017) (lf 5436416017)) (node (lf 8523800679) (lf 1130500274633703462) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 139646433132555) (lf 114361557975072) (lf 14161191059)) (node (lf 12684992669) (lf 17046683734) (lf 12684992669) (lf 12684992669)) (node (lf 6107521051) (lf 139646433181780) (lf 6107521051) (lf 6107521051)) (node (lf 3187075) (lf 1103496270666399806) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 864793387331960856) (lf 8781623053369664536624) (lf 18143888236557)) (node (lf 97926681115941660810297348) (lf 1053936877918961708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603338648727339076) (lf 1130512367248523272) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3326251) (lf 7010438362724686807048) (lf 3326251) (lf 3326251))) (node (node (lf 56628540137507) (lf 774704903452196892) (lf 56628540137507) (lf 56628540137507)) (node (lf 119310502109321) (lf 1144014369366638646) (lf 119310502109321) (lf 119310502109321)) (node (lf 129207851638955) (lf 1130496975025029142) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424599) (lf 6051198665889813790732) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122436) (lf 15033171975) (lf 792716001010778134) (lf 1122436)) (node (lf 837769598262853778) (lf 105565599039546) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14161559698) (lf 109957203263560) (lf 14161559698) (lf 14161559698)) (node (lf 206716307161176) (lf 1103509463195516966) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 83418980732527781374738436) (lf 774704900767711256) (lf 828759099465662500) (lf 83418980732527781374738436)) (node (lf 140200686117051) (lf 128658296356966) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690034775) (lf 125351037190230) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260681) (lf 1103496271203270726) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 1144024264971190296) (lf 972891881070067792) (lf 2214846487)) (node (lf 56630687899719) (lf 1008911876090232884) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616103) (lf 137998104789004) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522869) (lf 1044909887320227848) (lf 3522869) (lf 3522869))) (node (node (lf 12550774955) (lf 8633913981795782049820) (lf 12550774955) (lf 12550774955)) (node (lf 99740291179273090748661770) (lf 9150639002936354357302) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960527) (lf 1130496975293464602) (lf 7449960527) (lf 7449960527)) (node (lf 3457383) (lf 6493929530858903093260) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155659) (lf 3408249) (lf 7969669061156398088212) (lf 155659)) (node (lf 130304007577771) (lf 1026906483659063324) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 1144016568389894202) (lf 130305886871749) (lf 130305886871749)) (node (lf 974947) (lf 134703462531104) (lf 974947) (lf 974947))) (node (node (lf 112160656171140) (lf 6040223755) (lf 972878684648833046) (lf 112160656171140)) (node (lf 9076626847213796245654) (lf 13422477384) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 9371981927318366765128) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105581) (lf 1130507971886301232) (lf 2105581) (lf 2105581))) (node (node (lf 13745439023113) (lf 15435874328) (lf 1044936279760633894) (lf 13745439023113)) (node (lf 9445602264933595545776) (lf 837764094731173932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332287299617) (lf 1144050653250650202) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227927) (lf 1130534362313244752) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 123151745499160) (lf 8560262136579375169606) (lf 2617548835)) (node (lf 57729796874311) (lf 126450683035700) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 137998641659924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 7674638242969750470664) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 85763786211339) (lf 7969759133148945661972) (lf 1409359877)) (node (lf 1450155) (lf 128654404042796) (lf 1450155) (lf 1450155)) (node (lf 5302214727) (lf 900825484630753344) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 1103489671851704356) (lf 2056371) (lf 2056371))) (node (node (lf 5435957257) (lf 109956800512011) (lf 828753601236353050) (lf 5435957257)) (node (lf 11584834533905444192282) (lf 15033172052) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426767385) (lf 6040502356) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445881521099734106334) (lf 134703731900490) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 85231410240267290920763402) (lf 126450682724376) (lf 891813893100847152) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 1026915279752036396) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 1103473177297993736) (lf 15504023779) (lf 15504023779)) (node (lf 3309861) (lf 5534689829625983565832) (lf 3309861) (lf 3309861))) (node (node (lf 55528357404677) (lf 105563585773596) (lf 55528357404677) (lf 55528357404677)) (node (lf 128106595147973) (lf 900819987072614454) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093924) (lf 1103500665894404116) (lf 136355080093924) (lf 136355080093924)) (node (lf 3342667) (lf 8560172030501967134728) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074183301) (lf 1026906483658555403) (lf 7969885233938512265236) (lf 11074183301)) (node (lf 12953460909) (lf 102266795671606) (lf 12953460909) (lf 12953460909)) (node (lf 123159329734856) (lf 1026926274868363328) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986798647) (lf 1130507971215212582) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 125351037190155) (lf 130854232637472) (lf 12013756563)) (node (lf 35738356244511) (lf 15704342618) (lf 35738356244511) (lf 35738356244511)) (node (lf 794715) (lf 1144037459110920276) (lf 794715) (lf 794715)) (node (lf 3285391) (lf 1130531062570352702) (lf 3285391) (lf 3285391))) (node (node (lf 2214830101) (lf 900825483422728216) (lf 972881985465417790) (lf 2214830101)) (node (lf 125907840311491) (lf 9371954890327439704108) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425541) (lf 1130517864806744072) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457325) (lf 7969669054559328321544) (lf 3457325) (lf 3457325))) (node (node (lf 10847144912192639614982) (lf 1026906483658752028) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035209) (lf 1116992771199778870) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224435015574619766954) (lf 1103489670912180246) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3178845) (lf 828743704692031500) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1638537) (lf 17046683655) (lf 891795194289324054) (lf 1638537)) (node (lf 169328347742228) (lf 125356808634426) (lf 169328347742228) (lf 169328347742228)) (node (lf 5973385285) (lf 1053952271081701448) (lf 5973385285) (lf 5973385285)) (node (lf 136905775325369) (lf 1103478677137915946) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10470203538) (lf 85767544340504) (lf 891813892295540772) (lf 10470203538)) (node (lf 12819325111) (lf 139653681234026) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451407) (lf 1035951066443415638) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195149) (lf 1130525565549002822) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 1144026463994478616) (lf 1044957171689521246) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 112155823800372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 1103478675124649996) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522871) (lf 7231862342004387381256) (lf 3522871) (lf 3522871))) (node (node (lf 12550758563) (lf 8633941003393546321948) (lf 12550758563) (lf 12550758563)) (node (lf 13691871426) (lf 7527136375461634375738) (lf 13691871426) (lf 13691871426)) (node (lf 69826438324303) (lf 1130512368456482842) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457387) (lf 909804095509102604) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 765693303332274196) (lf 548883)) (node (lf 103915728511141) (lf 11543150636) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 1035930175722438714) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 134704670638112) (lf 679987) (lf 679987))) (node (node (lf 139275) (lf 100061195714571) (lf 7969849206241004863510) (lf 139275)) (node (lf 12886417590) (lf 128656283091016) (lf 12886417590) (lf 12886417590)) (node (lf 53332287348761) (lf 1026932871938080844) (lf 53332287348761) (lf 53332287348761)) (node (lf 1941693) (lf 1130512369932877872) (lf 1941693) (lf 1941693))) (node (node (lf 48929945346057) (lf 94561490010136) (lf 7969885243834116915238) (lf 48929945346057)) (node (lf 1153027620096901296) (lf 864785692495446060) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 141302345441489) (lf 9372063010803357253738) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408153) (lf 1130534362850115672) (lf 3408153) (lf 3408153))) (node (node (lf 11208532131) (lf 139646433181720) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 1144037459110920244) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755045) (lf 1130494775867523092) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293509) (lf 891813890416492552) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483134469) (lf 102258473893899) (lf 855785094202769428) (lf 2483134469)) (node (lf 1400999) (lf 12482723892) (lf 1400999) (lf 1400999)) (node (lf 7449731143) (lf 8265060184905422045248) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 1130514568150859812) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 112156226453515) (lf 1044925280483049504) (lf 1204243)) (node (lf 9224227824150620029082) (lf 16643981396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15034163400) (lf 128649974693972) (lf 15034163400) (lf 15034163400)) (node (lf 17249067257) (lf 138004280049768) (lf 17249067257) (lf 17249067257))) (node (node (lf 102814874558611) (lf 864791188308672536) (lf 1071957878195994672) (lf 102814874558611)) (node (lf 1613893) (lf 1144008871808499756) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 1130500272620437512) (lf 15772475619) (lf 15772475619)) (node (lf 3260711) (lf 7305577260705321746440) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565637) (lf 10469720092) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614601) (lf 9371864823832450269238) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 1130531059751780372) (lf 1925227) (lf 1925227)) (node (lf 3260753) (lf 7969903241739952013320) (lf 3260753) (lf 3260753)))) (node (node (node (lf 188423) (lf 11543085063) (lf 8191327227616722354196) (lf 188423)) (node (lf 3959857203) (lf 12214501430) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 9371954901322555981888) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 1130512369261789222) (lf 16712130743) (lf 16712130743))) (node (node (lf 29138736029715) (lf 1026943867054456843) (lf 972886377069330464) (lf 29138736029715)) (node (lf 69823216705591) (lf 126458870415456) (lf 69823216705591) (lf 69823216705591)) (node (lf 794709) (lf 1144039658134208596) (lf 794709) (lf 794709)) (node (lf 3449251) (lf 1103496271069052996) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186381) (lf 1026926274868150296) (lf 936856486981271620) (lf 103914386186381)) (node (lf 1026932878649893058) (lf 100061329932340) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108474179749) (lf 1103509461182251016) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244337) (lf 747672307484590088) (lf 3244337) (lf 3244337))) (node (node (lf 126456052375714) (lf 7527091322972686172188) (lf 126456052375714) (lf 126456052375714)) (node (lf 8560262138234951729288) (lf 1035927976699183158) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726061) (lf 1103496267982045206) (lf 15906726061) (lf 15906726061)) (node (lf 3375461) (lf 7453151215494289850380) (lf 3375461) (lf 3375461)))) (node (node (node (lf 352267) (lf 918828887084204043) (lf 6272631657866327261206) (lf 352267)) (node (lf 11437512784544503578646) (lf 112163071557696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544182333624451366932) (lf 1008916274136924232) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9445854497302812360920) (lf 1130507971483648042) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 47832447000599) (lf 1144000075715018776) (lf 7305793448880598712356) (lf 47832447000599)) (node (lf 1144019871287689398) (lf 94564040212524) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1835231) (lf 1117018059967332438) (lf 1835231) (lf 1835231)) (node (lf 3326221) (lf 1103496271471706186) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 125351037141016) (lf 7969876249829001691198) (lf 6375858207)) (node (lf 127007083520195) (lf 6040485940) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777095) (lf 1103490769752735756) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473723) (lf 828753600028393480) (lf 3473723) (lf 3473723))) (node (node (lf 1053944578930204834) (lf 900805693421453340) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15705137346) (lf 8633941019886220738618) (lf 15705137346) (lf 15705137346)) (node (lf 16040943847) (lf 1130531060154433562) (lf 16040943847) (lf 16040943847)) (node (lf 3375473) (lf 828753600296828940) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 936830091722489876) (lf 1335429)) (node (lf 103915460010125) (lf 109962706092076) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 8634103149472806371386) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007267) (lf 1103473179177041956) (lf 2007267) (lf 2007267))) (node (node (lf 647199) (lf 918836583665713163) (lf 7969903249436533407766) (lf 647199)) (node (lf 136352328261814) (lf 13690945612) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287332425) (lf 1144026463994544204) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884563640414) (lf 1130517867491098672) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48930482233353) (lf 1008900880973791256) (lf 1044936280029069354) (lf 48930482233353)) (node (lf 5570601027) (lf 900814489514475564) (lf 5570601027) (lf 5570601027)) (node (lf 140752589668560) (lf 1130484879457419272) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277083) (lf 1103512766159634536) (lf 3277083) (lf 3277083))) (node (node (lf 15235113123) (lf 1035953265466703896) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745221) (lf 837769592289312822) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258185) (lf 134702523645972) (lf 7047258185) (lf 7047258185)) (node (lf 3227975) (lf 1044936277747367944) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 125351036649483) (lf 936849887495585812) (lf 4630814725)) (node (lf 1958055) (lf 704564) (lf 1958055) (lf 1958055)) (node (lf 53331750395977) (lf 105559156752448) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523817079) (lf 1103512761596231716) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 6040485899) (lf 101166881308704) (lf 1812127763)) (node (lf 12685107373) (lf 15301640278) (lf 12685107373) (lf 12685107373)) (node (lf 6376087627) (lf 125351037190228) (lf 6376087627) (lf 6376087627)) (node (lf 17249018049) (lf 1130511271360757822) (lf 17249018049) (lf 17249018049))) (node (node (lf 102265051635858) (lf 1008906378532012056) (lf 7674737344151785357360) (lf 102265051635858)) (node (lf 55531042054213) (lf 1144008871808516140) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 1130507969201946632) (lf 15772442787) (lf 15772442787)) (node (lf 3195179) (lf 675614713043927048) (lf 3195179) (lf 3195179))) (node (node (lf 125355399856260) (lf 128653330300956) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311039013061) (lf 1026920777310175286) (lf 119311039013061) (lf 119311039013061)) (node (lf 1630363545428901930) (lf 137998775877654) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3490133) (lf 8560262102494514708488) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 12482723851) (lf 7010456384819777716246) (lf 9739988966106397196292)) (node (lf 12282388643) (lf 125356540198966) (lf 12282388643) (lf 12282388643)) (node (lf 5839151123) (lf 918844280784126024) (lf 5839151123) (lf 5839151123)) (node (lf 1144050661371723958) (lf 1130517866820010022) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 46732801155093) (lf 1144039658134208523) (lf 1044953867785797664) (lf 46732801155093)) (node (lf 11732696719620923899934) (lf 126459138850916) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 696349) (lf 1117021358502264916) (lf 696349) (lf 696349)) (node (lf 3383707) (lf 1103509465208782916) (lf 3383707) (lf 3383707))) (node (node (lf 103364630364300) (lf 109956934729752) (lf 936857586492899398) (lf 103364630364300)) (node (lf 1026932878448541828) (lf 102260219002932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 1103463281961631756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391797) (lf 882780298318970888) (lf 3391797) (lf 3391797))) (node (node (lf 10994520700901422022666) (lf 9371765730346996776988) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 58829979623499) (lf 9371954895824997842998) (lf 58829979623499) (lf 58829979623499)) (node (lf 1067481769849749676) (lf 1130534358420930582) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3506533) (lf 8559955859918876213260) (lf 3506533) (lf 3506533)))) (node (node (node (lf 80999653353768227677749252) (lf 94564040146955) (lf 828753600967917590) (lf 80999653353768227677749252)) (node (lf 105015777091751) (lf 123158187999296) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 1008916274136957000) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854496202495295672) (lf 1130517867088445482) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84023517546408279848181766) (lf 12885426200) (lf 828759099599880230) (lf 84023517546408279848181766)) (node (lf 175926223028256) (lf 7084369473998944649260) (lf 175926223028256) (lf 175926223028256)) (node (lf 2080991) (lf 1053965465221333082) (lf 2080991) (lf 2080991)) (node (lf 3260687) (lf 1103509465611436106) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293661) (lf 139646433132568) (lf 7674737355146901635140) (lf 53330676293661)) (node (lf 15436677319) (lf 128649974677556) (lf 15436677319) (lf 15436677319)) (node (lf 128108608413863) (lf 1130525561656688652) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309887) (lf 6494019600652427411464) (lf 3309887) (lf 3309887))) (node (node (lf 24741897609229) (lf 85767679016988) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 900822185827434554) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449944145) (lf 134701314785312) (lf 7449944145) (lf 7449944145)) (node (lf 3482023) (lf 828759097855049740) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3473779) (lf 675621310113693716) (lf 548869)) (node (lf 1351106279510409228) (lf 1144000075715477532) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724082885) (lf 102260621869114) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317522337840) (lf 16443179040) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 112711552835717) (lf 102258474123275) (lf 855785094336987158) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 139650862661696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511405016791359471638) (lf 9150611991234194735176) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056429) (lf 1130534359763107882) (lf 2056429) (lf 2056429))) (node (node (lf 1491095) (lf 737304) (lf 936849888703545382) (lf 1491095)) (node (lf 106115557171377) (lf 9371765739143089799212) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510288977) (lf 1144040757645852762) (lf 6510288977) (lf 6510288977)) (node (lf 3277077) (lf 1103509466014089296) (lf 3277077) (lf 3277077))) (node (node (lf 87046201075363972919820304) (lf 128649974693912) (lf 8560262135479863541828) (lf 87046201075363972919820304)) (node (lf 57729259987013) (lf 139646433148980) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394278) (lf 1130485979774369812) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473729) (lf 828759097586614280) (lf 3473729) (lf 3473729)))) (node (node (node (lf 106663500726404) (lf 3473791) (lf 8560027921910960783380) (lf 106663500726404)) (node (lf 8707709976289488486540) (lf 123156845821996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465223) (lf 9372062984415078187066) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 134702523777060) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 1144019866924613639) (lf 855768595756744730) (lf 5435957261)) (node (lf 1414164371814629418) (lf 136353133035596) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865689) (lf 1117004865827717196) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204310388959) (lf 1130534360165761072) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 32437539397651) (lf 5771788312) (lf 7969903260431649685546) (lf 32437539397651)) (node (lf 15235326147) (lf 94563772039212) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 137997836353544) (lf 7181492323) (lf 7181492323)) (node (lf 3244321) (lf 6272523563778688778248) (lf 3244321) (lf 3244321))) (node (node (lf 55528894275619) (lf 10469408796) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333745161) (lf 8265006136212335362102) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835915977) (lf 1130512368053829652) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195211) (lf 7305793433487435923464) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 918820090991050763) (lf 7969849205141493235732) (lf 10000375941)) (node (lf 3288702993) (lf 15704342580) (lf 3288702993) (lf 3288702993)) (node (lf 101553310987325458780586000) (lf 1008911876090413120) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800663) (lf 134702523793446) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 126450683002891) (lf 118759604551712) (lf 10403111059)) (node (lf 864795044787617948) (lf 15033172058) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 52232909905995) (lf 1026943867054456916) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195139) (lf 1130517868430622782) (lf 3195139) (lf 3195139))) (node (node (lf 2214830107) (lf 102260219002904) (lf 8781695110963702595632) (lf 2214830107)) (node (lf 97926681115943860034904068) (lf 1116987273641672748) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1603338648727339044) (lf 1103492968507588616) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375405) (lf 7231799291609604079624) (lf 3375405) (lf 3375405))) (node (node (lf 1324087979878400006) (lf 774704903854850076) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 128106595131529) (lf 100061598629942) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234498250) (lf 1130500273559961622) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3490135) (lf 6124985642184786214924) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13422895236) (lf 15435874315) (lf 101165136347158) (lf 13422895236)) (node (lf 169328347856932) (lf 112162668904506) (lf 169328347856932) (lf 169328347856932)) (node (lf 48933972369429) (lf 1008916274136907848) (lf 48933972369429) (lf 48933972369429)) (node (lf 206716307046488) (lf 1130531060959739942) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 83418980840614172431630340) (lf 837755296490422296) (lf 7969786163542802956324) (lf 83418980840614172431630340)) (node (lf 12953575607) (lf 136354877866086) (lf 12953575607) (lf 12953575607)) (node (lf 69825498701915) (lf 126450683035734) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293449) (lf 1130517868967493702) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 112155823800344) (lf 1044949475108126800) (lf 4228128799)) (node (lf 56630687883331) (lf 109956800512052) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273252903) (lf 1130493675819008012) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359031) (lf 6272631650169745866760) (lf 3359031) (lf 3359031))) (node (node (lf 15772000427) (lf 7379562406379015110684) (lf 15772000427) (lf 15772000427)) (node (lf 99740291233317385855918090) (lf 9371999931821271629878) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523735143) (lf 1130500273828397082) (lf 8523735143) (lf 8523735143)) (node (lf 3359083) (lf 7969669056758351577100) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 8559964871516177481748) (lf 286731)) (node (lf 103915460059301) (lf 1053928081825939484) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 1008908577555529786) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 138001997414432) (lf 974899) (lf 974899))) (node (node (lf 112161729912964) (lf 125351036878859) (lf 999900282413105174) (lf 112161729912964)) (node (lf 9076653869361651826838) (lf 13422510152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 9371999941716876279880) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105533) (lf 1103489672657010736) (lf 2105533) (lf 2105533))) (node (node (lf 48929945346069) (lf 15704342552) (lf 1071957877524906022) (lf 48929945346069)) (node (lf 1153027620231151800) (lf 8633913990591875072044) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123710025179345) (lf 9150621013826612281444) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277079) (lf 1103503968992739416) (lf 3277079) (lf 3277079))) (node (node (lf 2885984291) (lf 125351037190168) (lf 8191291228506517274698) (lf 2885984291)) (node (lf 44535120453641) (lf 128649974726708) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 1103472078591655956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 7969786148149640167432) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 196615) (lf 828759098391920660) (lf 2483101701)) (node (lf 1450151) (lf 136350985551916) (lf 1450151) (lf 1450151)) (node (lf 6375989323) (lf 9371846814931498893376) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 1130511269615927332) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 112155823800327) (lf 7453250302382673575962) (lf 3288604689)) (node (lf 105015911276699) (lf 15301640276) (lf 105015911276699) (lf 105015911276699)) (node (lf 103971162662587912732344344) (lf 123151745466452) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9445881521099734106302) (lf 134704134553680) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 85232590831888008332066826) (lf 136347495333912) (lf 936849889374634032) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 1035922479140995116) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 1130494775062216712) (lf 15772459235) (lf 15772459235)) (node (lf 3162407) (lf 666607513789169672) (lf 3162407) (lf 3162407))) (node (node (lf 55528894275589) (lf 112160655638556) (lf 55528894275589) (lf 55528894275589)) (node (lf 110514274869385) (lf 9371846809433940754486) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 1103503964429336596) (lf 128108541542600) (lf 128108541542600)) (node (lf 3178833) (lf 7674737322161552801800) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221666949) (lf 1053928081825431559) (lf 8560181044298291658772) (lf 13221666949)) (node (lf 12886352044) (lf 105565330604086) (lf 12886352044) (lf 12886352044)) (node (lf 14027423944) (lf 1053947873035239488) (lf 14027423944) (lf 14027423944)) (node (lf 7986667575) (lf 1103489671985922086) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 128649974726667) (lf 972881979022753824) (lf 14161240211)) (node (lf 69823350956091) (lf 16643981402) (lf 69823350956091) (lf 69823350956091)) (node (lf 745557) (lf 1035953265466703956) (lf 745557) (lf 745557)) (node (lf 3293443) (lf 1103512763341062206) (lf 3293443) (lf 3293443))) (node (node (lf 1946329101) (lf 105558753935384) (lf 1044939579503476798) (lf 1946329101)) (node (lf 125907840344261) (lf 8634112148975479734316) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474425509) (lf 1103500665089097736) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522861) (lf 8559964864919107715080) (lf 3522861) (lf 3522861))) (node (node (lf 15503515811) (lf 1035913683047710748) (lf 15503515811) (lf 15503515811)) (node (lf 128107668906121) (lf 1144014369366655030) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444022773874507946) (lf 1103490770423824406) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3277151) (lf 7010429357724455305228) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13422895236) (lf 17046683659) (lf 936831191234117654) (lf 13422895236)) (node (lf 1499191) (lf 126456320278586) (lf 1499191) (lf 1499191)) (node (lf 5973385237) (lf 1117002666804412488) (lf 5973385237) (lf 5973385237)) (node (lf 141303956185305) (lf 1130500274902138922) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10000416900) (lf 1026906483658555416) (lf 936849888569327652) (lf 10000416900)) (node (lf 140200551866551) (lf 139654620758136) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364418639) (lf 1117015860944044118) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244301) (lf 1103509465343000646) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 5772050456) (lf 1071984267011932264) (lf 6375596059)) (node (lf 98531217821732469624815622) (lf 112156226453556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777123) (lf 1130500272888872972) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359035) (lf 7305649318299359805448) (lf 3359035) (lf 3359035))) (node (node (lf 15771984035) (lf 9371810766343270563868) (lf 15771984035) (lf 15771984035)) (node (lf 128656552321218) (lf 864793388674187322) (lf 128656552321218) (lf 128656552321218)) (node (lf 69826438291535) (lf 1130514567479771162) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539307) (lf 972854491231813644) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 792714901499150356) (lf 548899)) (node (lf 97318390243469) (lf 100067101294636) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 1053944574500356154) (lf 130306155323533) (lf 130306155323533)) (node (lf 1666396739890462770) (lf 138003608223776) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 253969) (lf 100061329932299) (lf 7969876227838769135638) (lf 253969)) (node (lf 136352328261814) (lf 136352864600136) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882121) (lf 1035940071327039564) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058959936815292) (lf 1103492971191943216) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 18143619751945) (lf 900814488306286616) (lf 828759099868315690) (lf 18143619751945)) (node (lf 1597507) (lf 9371810775139363586092) (lf 1597507) (lf 1597507)) (node (lf 1153045214564909264) (lf 1103458883646619656) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3490073) (lf 1103509466953613406) (lf 3490073) (lf 3490073))) (node (node (lf 11476967587) (lf 1053965465221333016) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 1117021358502264884) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121032807) (lf 1130496974890811412) (lf 8121032807) (lf 8121032807)) (node (lf 3342661) (lf 936849886690279432) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 105557411430411) (lf 882806691967041556) (lf 4630618117)) (node (lf 1564843) (lf 12885426228) (lf 1564843) (lf 1564843)) (node (lf 7449862223) (lf 9150503900445091135552) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 1103496268921569316) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 1026932871938015243) (lf 101166210138144) (lf 1543675923)) (node (lf 9224227824150619963546) (lf 17046683732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16644833497) (lf 136347495612500) (lf 16644833497) (lf 16644833497)) (node (lf 17249067233) (lf 134706147819630) (lf 17249067233) (lf 17249067233))) (node (node (lf 102265051635858) (lf 100061195714584) (lf 7305793455477668479024) (lf 102265051635858)) (node (lf 55530236715075) (lf 94564040491052) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007363) (lf 134702523547656) (lf 15504007363) (lf 15504007363)) (node (lf 3309863) (lf 7674512142180183867400) (lf 3309863) (lf 3309863))) (node (node (lf 94569074278532) (lf 123155772080156) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906183) (lf 100061330178102) (lf 128107668906183) (lf 128107668906183)) (node (lf 61030076604459) (lf 1103512760522489876) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342673) (lf 7969930263337716285448) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 11543085067) (lf 8560262109091584475156) (lf 319495)) (node (lf 3557187603) (lf 12214517814) (lf 3557187603) (lf 3557187603)) (node (lf 6107603027) (lf 9371972915721065496640) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 1103492970520854566) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004465171) (lf 1053965465221333003) (lf 1044943972181000224) (lf 29139004465171)) (node (lf 69823216672799) (lf 128657893703776) (lf 69823216672799) (lf 69823216672799)) (node (lf 794701) (lf 1053968763756265556) (lf 794701) (lf 794701)) (node (lf 3482023) (lf 1130517868833275972) (lf 3482023) (lf 3482023))) (node (node (lf 103914386137229) (lf 1116998268757737496) (lf 972885284000301124) (lf 103914386137229)) (node (lf 918844288368394372) (lf 100061598367796) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229124) (lf 1130531058946473992) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260721) (lf 792708304429383688) (lf 3260721) (lf 3260721))) (node (node (lf 1400875) (lf 819740899725983772) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 1053942375477100598) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676941) (lf 1103500666028621846) (lf 15906676941) (lf 15906676941)) (node (lf 3391845) (lf 7674512144379207122956) (lf 3391845) (lf 3391845)))) (node (node (node (lf 614411) (lf 94563637493767) (lf 6493992586751244533782) (lf 614411)) (node (lf 11437512780695877238806) (lf 12885590080) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775721031) (lf 1053952271081717832) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445854497302812360888) (lf 1130511270018580522) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 47832447049751) (lf 11543085080) (lf 7969876235535350530084) (lf 47832447049751)) (node (lf 1581121) (lf 1008900880973856812) (lf 1581121) (lf 1581121)) (node (lf 17047486687) (lf 1144040757645852758) (lf 17047486687) (lf 17047486687)) (node (lf 3162383) (lf 1130517869235929162) (lf 3162383) (lf 3162383))) (node (node (lf 35736342749209) (lf 126450682986520) (lf 7674737351848366751806) (lf 35736342749209)) (node (lf 13423403202) (lf 123151745450036) (lf 13423403202) (lf 13423403202)) (node (lf 131407277777063) (lf 1130512367516958732) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522875) (lf 7231871349203642138632) (lf 3522875) (lf 3522875))) (node (node (lf 1417261) (lf 918820091930968092) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9150449853951027707962) (lf 1679437) (lf 1679437)) (node (lf 17114718443) (lf 1130534358689366042) (lf 17114718443) (lf 17114718443)) (node (lf 3408241) (lf 828755799320117260) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 972858889278324756) (lf 1597573)) (node (lf 130303739076749) (lf 112161729380396) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697804) (lf 8634112156672061128762) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007219) (lf 1130494776941264932) (lf 2007219) (lf 2007219))) (node (node (lf 9961593097067841011718) (lf 102260219002891) (lf 7969930271034297679894) (lf 9961593097067841011718)) (node (lf 16644571321) (lf 123158993305676) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769429) (lf 112156226535500) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640382) (lf 1103500667773452336) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10330573015638421454868) (lf 1053936877918584856) (lf 7305793452179133595690) (lf 10330573015638421454868)) (node (lf 5033746499) (lf 8486403088396713525292) (lf 5033746499) (lf 5033746499)) (node (lf 140752589619408) (lf 1103464381204840456) (lf 140752589619408) (lf 140752589619408)) (node (lf 3293467) (lf 1130534363923857512) (lf 3293467) (lf 3293467))) (node (node (lf 8338730055520019054755) (lf 1117018059967332376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 9150422830154240180278) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738633) (lf 138001058529300) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260743) (lf 1071957875511640072) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 128649974185995) (lf 972878684514615316) (lf 9463472261)) (node (lf 1958079) (lf 737332) (lf 1958079) (lf 1958079)) (node (lf 5436448841) (lf 1053947873035190336) (lf 5436448841) (lf 5436448841)) (node (lf 8121147495) (lf 1130534359360454692) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 125351037141003) (lf 972874282441244704) (lf 10134659219)) (node (lf 12685107357) (lf 15435874390) (lf 12685107357) (lf 12685107357)) (node (lf 6376087579) (lf 126450683035732) (lf 6376087579) (lf 6376087579)) (node (lf 17248821441) (lf 1103490773108179006) (lf 17248821441) (lf 17248821441))) (node (node (lf 12483518610) (lf 1026920777309929496) (lf 7969885249331675054128) (lf 12483518610)) (node (lf 55531042086981) (lf 1008900880974168108) (lf 55531042086981) (lf 55531042086981)) (node (lf 8634112179769926238370) (lf 1103489669972656136) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244331) (lf 6051207670890045292552) (lf 3244331) (lf 3244331))) (node (node (lf 1026915284114751620) (lf 136349911810076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 1035927976699134006) (lf 128107132035269) (lf 128107132035269)) (node (lf 1630361895557480490) (lf 1103472078725873686) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539285) (lf 5534689831825006821388) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760533807327459983364) (lf 12885426187) (lf 7969687076654419230742) (lf 79791760533807327459983364)) (node (lf 12282388627) (lf 126456051843126) (lf 12282388627) (lf 12282388627)) (node (lf 6107586627) (lf 918844281186779208) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 1103500667102363686) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 1144040757645852683) (lf 828753601907441700) (lf 46732801187861)) (node (lf 11732696719070832541726) (lf 128658162139236) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 630813) (lf 1144042956669141076) (lf 630813) (lf 630813)) (node (lf 3178761) (lf 1103512763743715396) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 1008916274136809496) (lf 972886383511928902) (lf 846763051944411276)) (node (lf 1026932878649892996) (lf 1008908577555300404) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041038983332) (lf 1130484879725854732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424565) (lf 891787497707929608) (lf 3424565) (lf 3424565))) (node (node (lf 10994736873683535806474) (lf 7527109337371195686940) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 58829979639883) (lf 8486529194683838267446) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 137999044313114) (lf 1957999) (lf 1957999)) (node (lf 3539301) (lf 8781316788803793485836) (lf 3539301) (lf 3539301)))) (node (node (node (lf 81000833945388945089052676) (lf 1026915279751708683) (lf 6494019608349008805910) (lf 81000833945388945089052676)) (node (lf 105015777091735) (lf 125357211287616) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641470535) (lf 1053952271081750600) (lf 52232641470535) (lf 52232641470535)) (node (lf 2089211) (lf 1130522265135022122) (lf 2089211) (lf 2089211))) (node (node (lf 84023517546408279781031942) (lf 13422362648) (lf 855785095410728998) (lf 84023517546408279781031942)) (node (lf 175926222913568) (lf 819749695819005996) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 1117015860944044122) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 1103512764146368586) (lf 3293455) (lf 3293455))) (node (node (lf 35736342700049) (lf 6040502296) (lf 7969885260326791331908) (lf 35736342700049)) (node (lf 15436669122) (lf 136347495596084) (lf 15436669122) (lf 15436669122)) (node (lf 131407143526599) (lf 1103509461450686476) (lf 131407143526599) (lf 131407143526599)) (node (lf 3350935) (lf 7231889363602151653384) (lf 3350935) (lf 3350935))) (node (node (lf 26941055082509) (lf 1026906483659014172) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996997) (lf 9371846811632964010042) (lf 5167996997) (lf 5167996997)) (node (lf 7449944113) (lf 137999849668640) (lf 7449944113) (lf 7449944113)) (node (lf 3539313) (lf 7453277316283856453644) (lf 3539313) (lf 3539313)))))))
set_option maxRecDepth 524288 in
private def p34752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49c603e824b0dda1d4e40d8752a4df0104032526d90121c32935c70d24d3202437d52678c0235323acc6d10eb14996003836ca4c716dc566400b8d02092c91987510016015402c86c51b8a374439d91e703be16dc6e9526180e601d46f2525d816602ac6a6470b90321c2a926c05d2463027c91886de8e3b1fc438e52398bce2bb2913c6830cfe076453985e914dd0706340867f145a28c42f48a2a824f049c1188ea6824f049c0e086890d0e090c911c23704451b0e02b86830cfe027c91986fb05ee1b2417a873304de071a093c23b1c3649740e082171d4e49846ad80ab04223a1c735819100ae49340a092511bee0124046807503ee1a0c33f923924460bd417b824b244e1d4478686c5082a102c361873b1dc23c040ee80310636049c00c5247a48e1cba929c16b01f1493670d924d24c2356a926d25d03820844743823b1cd6064410b8ea700ea1a0c33f922305ea0bdc9295223a4ba070410b8ea704223a1c0c8826f249a488a930d24f24b9497e40c872ea4bb07041189258a4b7206c38c52598d121a1c11b82268f3320643cc47af884e01640b7809f0dee1bec36286c90f5e1e7422384e506d53ae640d86f88383070475c52578e460612928c6830275493e02480648383070411b8e8700ea1a0c33f823b046239ac753819103f207ec71f8d830092022c0a0925105ea0bdc70d924f24a7494c08b81111b72377492ac0bf0201494e057923900ae060c39187270d8a1b2437b872f0dc6027c0e4806300ba15841b1843b00623bcc78691c11dc1494611b8e87038208c475381f91c7e07ec6c1823b1cd60644137827f24a23772926c057038e1cbc36286df015648e4926811100060172928c049036e00849148df702d602f470d924d249f01946ad524d80ae044407c81c724971c3c3f88734a49303e402e870b248f206436f52438e4a215e40d87028ff70fdc1f1476d90422002366c40b07e1076e368873683831a045168683143208dc74381db0ff61db4292885510ae289433f8a3103820b2436682f504de08ec1188e6b1d4e071c39986c90df6490c04f80a50156360c6ad9245807e0192921cf1507be1a8c2dc88230fd320743f446cd9d720bdc42a885703820c0c70d86cd1d4d490613f8100a47f1cdc04f86d10dfd48f63419234838348e470d41b9837200740e0523b878a01aa91cc68302c605946fb92351bb948de0c881c6a447488c6ee5235818e04fa919c24b013e1d44918c8190ded489e34080b304961d4436286f7013e10942138b1e8d9b1a0c33f80af04961d443ab86c50d9a1bdc394809f1e2a3c6c27c84ff030e05048f8813b1bed47c60a08143028a36e46c1804701153c563408433085e2c7e77991e71e011fee3fd867f0c521884164823b145e28c48d185910b0e165c51547fb8ff62c7c9158d5b1d7219cc78a8e1b023a23da58fc7fb0b523ae43398f151c3623dc035811d1ab51fee341867f0ff60bd434386850c52188430d85590aae3c7c33b8051060606dc75381951cd6161c51585670c063bcc8e08f0c8ff71a1c314861b244e1fec6ad922b00d60f3c1e285568ff72c7c34386850c52188430d87fb0ab2155c33b805104fe37740db802111ee04340778db88ff72c7c91386731d711b5e36b87fa963f2c7c8f88a2ea4571a1c314861b008601142ae51f18b22489c24482c9169e19fc5184b4f8c7a1a7c592d1a10cc12c7e9138a2f24623c7c30d86870c52155c3108597163e16141d591f0963f1a0458f8b4f16860d3c1a5922b164948c62d08f1ea45f007c01281b6a45b01148dd522b87e60f747805227a446489a914c683027d489e78a8ddd0cfe288c23c922589fa3c6a8d1c63d2345488e13f8eb88edb2d042678b2c8db71b6c3b65209a4121dba36ec6dd103d488631e86a0a40b48143b7521f84d24876406921b903a1d7236ac80f0daa48663c282fa8dbb1b744058664a42f090c17d52158caa18dc35e82930cf1484e0cd8026a4231b743c0520f8c921a82906c7810ecf20843b3475f8ebe0bf436a8784a417207c904c8210eb5481e07a8274900b201430b47178cfe194435746d98db21c5a902c8211015480e36a876b04e91f0641087c0a40320443af51ff8042008c29f51fd8c5218748d851fb849205fc17f51f988ae11841a080190f1a206436151f78d3a181440f88210fe947d635a8676a3e719241698272a3e3168450e51ef8036008c1ab51ed8332065c8f151eb856a08dc8f151e986520fb28f3c32907e919f635d867ca3cb20643a842b98d060af415c51e38d060ae28f0c67f0d72477e1608696a3bb1e7c2bcc7f10e1d15c62b885790c69066e0cc819b0c69476e34083f4a3b319d4329837ea3af0f2c03351d5818a119233dc6530cf5474e1e68068a3a312c433e51cf8c6e19f28e6c6370ca219e28e5c67f0d021a0c61251c98b6616bc32986790d0a18d28e3c3c700d1471632886570b55144e2898696a38735242648d52a3730c8c8dc51c1875246fe1908378a37b0ed41bc51bb8782019a8dcc40707d946de1da8376a36b0ed422951b3858a1a5a8d8c2c30d2d46be3318547235b20343ebc81d0fad46ae2ed8696a353013c0b051a7818a033c0ad51a58c7a162c2c785910bbe468e331869f2343202c8cfc821103d46763218664a337183c1335199848a182a8cbc25905960a9a8cac2450401) (ReplayFast.packedGroup 6 0x314c16a8bf297e313ac5f8534b86420d5a9a4c04d01d14d060299340a68f0a9416c534581524d0e0298062a68300bc02e533f822202a4924533d8b6e3bea96ec02b005a35a496e8d94a677014c01883a100bd4b2634092c8a493014c93a87d10e6e071c0098005249149d602986e70e2249d278ac4371e2949a693481caa67319fc3418bdb059e2e723bdc7f10ef54cde74682711b8d3ae600c809f1d721b1a3a1c7d10e854cd605f8102a66737dc1528e86a663036c06c8b5c8f2320243c8532f832e089a996c22d1c814cae05f9240a6530c4414f47a38efe1e8a993c0bf01dd4c968e59323a43a4b9a94ed29d013d4c860248211263f065c0db531d8df2027a98dce6f054a3a3298cd27b03054c5e13e8310a62b014c050807d00be4c4e37186eea6230a940ee530f80ea0772986d211013d1d7640e875ca6170b3c17d53098f12199c3c58816a60f342c2678cdea60b208c3b8c81d0ee14c0e02980a902ca060c07c926d0e4d4c068e58255243d4bfe3db877f0de94bf61908376a5f7013407746f38e861f4437952f9842e4aaa97bc80f0f094bd616792b6a5e7205c8e552f189fe13da96cc01b007e058409e52118fe21bf28f2c67f0d060c0c17a51cb8c7a198a3e5c81d0f953c661d9844e901f20444074ac19e32243a37fc6ff013d2a0e6f4923d1b9520a6340868314e219fc57686890d0a2b0416482cf05aa2a0c530830f05262bac523890f0c7a095441482690eca1e2c40b86651e33129c55948298d02243c06e8ab28f8f1f1c3e9882895831a043418a71159a19fc5768ac10c8e13ac3508823103a1dc496c4c23821609a260ec25504d1306e34086832396305c6118c1b183a307c27385951e311cee39d91e504951dbe17d92110edd4bbe0f1873f10121ccc976d28525d715842fd52e98c8e13a435052e784aa099a972cec308623b42971c6810d0607d4970c02124514b7e2ca91aea5bb1a0c060815102794b6e12c82d505514b661548255148d207e410881f24411c0e381881b0dc14b3e33f8681047e4b3c09352d79bca16dc6f751c3a386348a964c433085e4b32962c0c124514aee0ca81b69b1b363495d8d5f0286358a95dc14b028a36226c6cd8d1bbe05246b252b99c2205946e952b784aa4b126ded2bb1b76058c6de4f099c02058c0b28de5247a3712005c243001537ee0ef809f1d721cf2364c8190e75070640b86628017049c11d86290c42002c364858f1bf600fc0219259046e0704707d2c9257235aa6fdc06500151b26093806d07760ed478446c5803e01922f7c3b500d9002e6fd812700164adc2f786c5086210d46ff46c5824e002c95b8dfb0bde02bc11b8d3100ea1b0a2f7c237015e015c340867f1c1e1b242158431086a48e42f786c50dbe4b5c6e98111122617b448752d78d02479c6bb8dd10056044402e52398d0239ec8f38e789c1f01d441881111b891b2605780570d0219fc04f86f70df61b1436486df0e661b0c6e2811100ba244c48780050bd20722361c057013e1bec36487330d0219fc0c892850d86158491392389bf7002c093823b0d0219fc31486211bf64afc96b8e1123ce163c707856915ca178c57452d780ae01dc218809f0df61b2439992d7046e380296bc0570d0219fc2db923925094b560c8856903994b4e4048732a5a3043407c52cf9462178c51652c983fe07ec7114dfb80ca1a2400d803f0086010491492591aca05746fd8d8d1bbe05240ff89a4a56f09fc083527b8e4e1b8e40486e28bdf015c340867f0dee1cbc04f92850bd617bc5764dff8d0235248f38d44909f015c95b400b824e08ec341867f259249ec005827f05ea0bdc11b8e41020248f46f18dff02c64b3c34486810cfe008c05f83f51b2a056c72c81430b6e213c507809f09921bdc73186c509f21c8c27f8186a4f701d493d52c18b6e3962005c23b001649ee11b8e40801708ec6e192c100aa049c96786830cfe01d40eb8dff015e059404f86f70d8a1c8c968826f05ea0bdc93d800b1ad207dc0fc86010bfe387c72e8e67009249cc0458d2f028204440c152d180aa01d40b292cf013e1bec364870d01f204440858d2f24de3652967c681086210d4966ce5923ce3952965c055013e49ac07f52c98156029469792451ad14b0605a80bd25814b1e33f848109fa398a962c26724120aa2961c8210edd3c2630085ff1e11497605580a524ba4a0c68c52c1a452378a6bbc68123ce0fc46bb840b1dcd4afe05780ab1a4d4af690e8662a57705940b58ddea57307e46b352b7805a01723aec75d04cd4ad672c85691dc51bb640d86eca5671a046f18def0ad2479c6f652b1a33e1f523b6c6170eda1f52957c5e7255b178468552ab8092022a954c07500ae064494281df254f1cc4952c81b0e7949a69348732a547015c94252a182c6051494fc09f00fe4a7637b88190dd54a6e01f808aa5331a0c340867f1842178c60f529780ce4a56344803f0082057a932c431086a3b8a368c72f0e6e1b1436886df0f424992949c6c925231bec04f528f813e1bdc37d86c50d921b7c3ce9265a4ca0182946c09f06da1bec945c8090f394a2639b87d10f414a1e02b80591ca94a160c881c8a5071a0436652818cfe13f293fc681086210d493ece9923ce3a5293dc07503f602940055279a3ce3bb293bcded23ce37ba93ac05d000603e2939c04323a5)) (q (ReplayFast.packedGroup 6 0x5b416d80730cfe4ddc9ae869b09e23204280822d247239fc1f183ab07f239da956c6290c4219fc3408eed1de6163c34d92ad1a0d4ece029809f0dee206436f8061000a48fa9d8d371275f08b473a53ad8d363bea21ed35d0d3613c421e83e3275708b491c535d845a3a02279c69b09e54abe37b88190dbe3946029800700c10d9e16d86290c4219fc34083610466163c1b383e99c9a34147684367884e01cc029816d013e014c213838f06c208cc37d88090f3a4ea437c881b0f4e1c6437b88190dbe05b431086290b1e0b6c33f868119f60d9c1fa8317255e39421b3c4390d0a14741c7842706c20b6c03983671ca24ad42f083e899f710e4342851d05b61a0c78d8e1b26ee14149ae436785b601cc0298007002a0c7c1b3805f025e38440bd8cfaa7530d841b58371062e0c7c8ed92b51e014e9e2c78d058ad2341c2f18d04a74b05b416d8073002a0c7c09982a527254e8e11f8ed0a4d7027c93580faa73b19fc340868327394e863008e94a73f1804746539da532179c612539b845a38029ccc22d1cf94e5e1cd8446a7170be45fa538980a64e5a16dd28105b5279e34083f5064619fc27c83f107b20b2409286890d0a48e473b8435084e0e247438e7d250611246b5815d0466380418881451cde0be44f352efa5de39f29bbc22d1d0d4dce1389248a51f10b49c94edb847239e216dc68105b612fc9c491e71dda3b6c9478f051d924dcc78d9377086a01cc02981910ad248fa782d28f00e605b4782528f814202b49c54f059e361a048f38eed086a014c04f86f710321bac9478ea10c023c14941936d1af94a3e34091e71e363bb421a8053013e1bec4048733045e3c6c77680531cc606442b481cd04de09c40838dd89db70b6c25f8f1b0d024e248f38eed086a01cc74082351cc615a494782371d9205b476d528f897e3a04055822d1d413b6e76d868123ce4a3c7764edb8d02479c7768389071e3b6c8dc8f04a723398c78d86290c421a043418eed0b1e15a460f5389897e131477d53778476398a9b9c1631c2d4db60fd9377253d3b460938ed0a6bf014c7798ee100624dca977c6011cdd4a7e0158080a52709bc0834c219e0218a4310867f0d06163c95a8c2085b701cc0298681253e0b6c94991e704720fd47768e8106463b6c018838925de3c149418d7d014208cc11e8ea11cc607ec0c881dd00c21b8c39f52ef80e6014c0568427047e3b240b68ed6a5270b6c94f807300a619fc3408efb046608f411f82391d42398c7648e81015606440b68ee707be4bba773c0530cfe1a049ca47af884a014c18f87ae9ca3014c3d7c38f06d90b6e039867f0d0205bc2648233047a08fc11c87af05b639d49bd8ec31d1a0fc420383f501560c5c9758e5085b71ebc21c8239047a08cc264816f253e01cc340935f23ce0fc4941840707ea0c5c773936d00a619fc34085fb0ac2394472a82db1d2939460298433252639429b6c0ab014235ba728c0530f3a1ccc1b68389250a3942773c4c902de01cc0299389247239dc050802b08663b9a9afc239047a08cc0298e7b1d32396405582daa54302ac219856726d90b6e0c8867f0d0217ec2b081c9247e1ccc27688090e7e1de40ee824505b51ebe11e8233099205bc039867f0d024a849cc91e707e20fd41fb831706464bac3d74ee787123b5e9c8809e8f5f05bc03987af1d3a3b9c76b80ab08660e2494747af82de01cc02980ad08521ebc9af8e54a733014c33f86811dee3964056842903224e56975923ea54308e426492a0a6f307ec9b152a1a54248e29b2c1f9259d4a7e94f9365047e3b229b2c2a504723a0294fd379253e08fc9bd529fa6f21324094812b00e6014c3408433272a10e411f93651d86028401583f107ee4a7a9cac4c926f21a1c340939507e20fd41fb83170646108c03c823f0f5e4d929cac23f1d854de6152939504724de29cbc561247d4e5615292a18866132403980530d024e5421c82391cf638049c483f1015200ac1fb92a0a72b1324343868127260fc41fa83f7062e0c8c21180790f5e08e49c447af80e602b41c787aea72708e473d53918df61b8c030538f9e3612046ee538d8cfe39d46e28e811d0e120434d8ceaa71735f49418f04a6cb3b247638d7309924d929c4ce811ad639f426492831cf54e1e6ee8ed1017a0a94099538587c24dc29c1c6fd0fe21f3c37c881b0f4e39d473c92391c023a0474383e30d360fdc27884ff0a0a140c73e8e7f0762113299ec69b267947c670d8ed123e20a940fb8133002607729c0c67f1cea38047408e870d3613c40bd89948e031c0404f537f9e36132458f537d87020dda58fc681163d4dee3408ec11d92479c2648ec2a6f348e42648e80a6ef0fdc1f85375821a03ea9b9c38900c14b5e41492d71bed4dc62db83e8942319fc34d84c914214dbe37187b2a6d316dc9b443e1854a005400b813307c2078a9b6c395251f014c947536ba3ce3bea9b4c4c5182d4c0e0889302a4cb4994779842d1e014d9e37b809ea6cb4a0c761536385f20a945845361a4c237949afc191247d49de340842f086649da9aec2a518214d6e340842f08663b0c9acd1e71d8149e693c8efaa6af0be462953558cfe1a0c34d82a5097e30629a9c5b7182d48fe91f81c8900720744018616a6a30b3c526534f8762114a99cc67f0d064ce416582d318314d3633f8683174a) (ReplayFast.packedGroup 6 0x1f3c33f8d051cd64a042798e629a0b10f473b86210c520d842c782db0cfe1a0468282db00c635a41b0807300a6027c37c881b0f4e1bdc40c86df06ce4a049af8f1b23724a847808f1f063e0efc76d4d698c4218a41b0858f0cfe1a0472e8d051e1910f673b80730cfe1a0421e8d69255a39326b4c07300a6027c37c881b0e7a1c641b382db054a04cc0988013028207740fb81fb03f23b9c6b4443d887a39dc70f823924723904975838100e6014c04f86f910361e9c16d867f0d0217ec9c487fb889e005c3fd4e7782da058c7044e1f9cee0d9c16d807300a6027c37c881b0e321cf49348e4d054a04cc0988013028207740fb81fb03f235a66b492ab1c3d49a637d88090e66014c770c67f0d024bb273bc2db00e6014c21e82391cea05b404f92eb0df20e041c4881b1cee1c643d391b9274a4e4c76dc3e31b970fdc227443d80c608e473e436780f60b6c340843d1b963a9c1b383e1046e498c7374367847639141b38ea69b9710f416485df274510f6031807b1d3a0b6c03980531d1a05b49ac8ea7013e1be437e881b0fe21c6439e87a70f9e10f474a83e11b9608d49c28e6e9b973a34753816d05b64a047508cfb8d3613c427f867f0d02342c314862108a617841d985871a0d10f603d8e8d02da4d6416d8cfb046a10f267dd2811b9510f698d8e6e80c733ec03143e18d0249f2031cedb07c2049c300806300f63b6c1f08127087a4e82220d2811d4110f621e82371cdd10f634091e71d320b6c93143e1887a180476d8441046a01cc02982db00c610f49d5816d013e1be440d87a70e7a1c6437b88190dbe04941f044418cfe49a476d843d275610f43008edb00e6014c04f86f710321b7c031843d08822c7c735800700c20e041cd92fd1dc1001e0398053013e1be440d87a70e320b6c01480070006001401583e3025e4b346c183f7028207dc04952cd80e6014c04f86fb10121ccc16d9233038e09bc99c43e1963e3a1c99983e1274e10fc1f144418c023bca21ec07b1db6018c3408e8d1d2a3a9c8f38e9925023a840b6807300a6027c37e87f10f9e1be440d87a70dee206436f82db0d3613c4221844108793b6e11f823d0cfe49a4039867f0d023b6c7268239255a39d276dc07300a6018c04f86f910361e9c38c86f710321b7c16d867f0d0217ec76d82a5274e04cc00a8013087e4e241f192cc9db719fc03186810bf608e476d92eb0aea0e94742535980f601cc33f86811d1a05b411c823d1cde3914956c1911cff4e242fd406380f60b6c31486210cfe1a041b080631cfe08ec093858f0c0234147224e7f8cfe49a40318e7f046a0b6c03d92ac9cff01ec03182db00e6014c73f809f02da4e7c7684e7f871e19fc37b86fb1032202436f879d0e6639fc27e8dcb0c02014c735938f00c2001494981c69b970d8431086290b1e19fc7468e451d4e3a8434d85691a0d018e11f823d0cfe49a41c7807300a64eb404f86f70df21bec40c881b10121b7c38c879d0e664e9c1528e4d246e0184031826f000e0dac07a81071b954c6e039805300f6027c37c881b0e32075c16d931b026602d405e9358a75b0e3c11c92eb80e619fc3408e4125d64eca9bbc2391cdd4ab6956838f00e6014c04f86f70df2206440d86df0e324ddc9d382a52757180476853a785b601cc029813300060182956c67f0d021a0c98d92ad1d4d4dde73786011d0d4dae75084811b8d4bbe9778e86a6b3040c6e35353854a29aa03dc22f00f54cf633f8683054a1a6c60c526989fa49a2776c6810d063bb47408f1b23ce0a949a98efa9e0b13f416d80731e363a047828efb265b0c7c9b852ad982e178c60c40eb809e03aa934c16d02de3b2267dc427250233ea03dc23100f53986934809e80f70b6c340807b1cc208cc9728e5126b1398603d867f1cc247c627e8ec89cc301ec16d807300a61a040b782331da2027c37c881b0e321e9c7288ec123ce3b0c1168e750b6e4dc41f3801509be04ba728ced11c9a0d9e31486210cfe1a041b093a680f70b6c33f807b09fa1a041198f151e3610d4218936b255901ee94082db0cfe1a0c119807b1cc639ac34d8c19054a4cb203dc16d00e6014c1b38233013e1bf43f887cf0df2206c3d386f710321b7c16d867f0d021a0c730836123ce01ec72882a5182e4cf460c4e5186c24d749d5816d05b61a6c27884ff045a39f4728838108a5394627f82db00e639441f183f708a1399e0a28a1080f705b40398053013e1be440d87a70e7a1c6416d9377163e0a940c883e107c604c40ee83f700f605040fb80911b05398616d86290c4219fc340858f255a341437c881b0e7a1c640b682db00e64ddc15291f1026113ce34d84f31a0e11dc1b285631cc232041e48e66a7531e6c957c81b0f4d0d9e94083669cff014c1c793a8887b39441f1436785b601cc029868106ce33ec21e8ec91d8205bc8f38ec304663b4404f86f70df2206440d86df0f4e4ec418b937d1ca133ee3408429084a49e221ec36705b608cc956868123ce01cc0b68053013e1be440d87a705b619fc3418cfb1cfe10f41528c19275a05b403982db0df2206c38c82a5026602d40819386887b1bf43f887cf0df2206c3d3816d05b601cc21e93769cff0e0418b837699f71a048f386f910361e9c16d80730cfe1a0c9578e7f054a306467d93ada6e24eb273fc6fd0fe21f3c37c881b0f4e))) (q (q (ReplayFast.packedGroup 6 0x18841488e7306c249943a88d8725c607dc6e248c78c420d84314858f00ee3c046e98efb256a12044634dc586c21884314858f00a6387c919856925320b2c7304d879d324cdc6e3936b00ee4b2a3a8cdb1247a39cc1b0926500a6361c3a887fb00ea064495a923e9b630d8431086290b1e001c6fb8de30ad2001c33f92811be61a6c5744091847a3af433f84fd01211cde50d8a19059e28c2048c367012248f47398683027e030411c80530e6e390496e8dc31b2a398c03a810d2592493239bc3671c26024491e8e730d0604fc0608239004637146d3837f0e6e3b9a6d3cdd11db6369a39bc19100ea014c2b09389250a10bc39b8dd91b621f44138810d24e937166cb8edb1b890246003867f1bde378c27e8007047237940c880771bce02ac33f8681012237cc93b8e7e9c2708f4709923d1d7a0d9c7398683027e030411c8d871ddb3964773cdd31b523b6e138810d24913af60038e858cfe39f627e80909ce702a40558e049b0f0c7c21680770d0604fc06080b5247a014c04f86f70df21bec40c881b10121b7c363870d0e661c3c6c38e5d9b86365496393749b0f1a0c09f80c1016a48f40298191003200b46c38271246d1c3e341813f018248f46cb8dc50e1e3902709c0071bde08f41b380071bce19fc27e80071bc608e46f28191085a01dc05580530cfe1a0404893948e1f04344274367800e20a4340868304660d9c6f48ed1027e008c38785b71aef0fd4761470fa75e0d9e11780070d021a0c1b3870f23ce358e1fa8ded004604fa387c367046619fc6bb84fd045a1a0c09f80c1016a48f4003882900a602443fd88df247239646e98da9032209c408680f90e1e1fc439a85e10399237e341813f018202d491e80071052014c03b84310b6e39046cb8dc5021a09c407c870f0fe21bf404f80a91c011fee00380910d0604fc06080b5247a014c7438f1b19f601d478a870f0fe21bf4709809e86cf19fc27e8621046618a41b0858f000e014c33f868101221fec1ec83f500460c5c19192291bd637dc6f992b3071210d434d836d11be1e7440486fb013e02841b392831ac51fee31082330c520d842c78007105218b433f92651aee48f4148822d0ea201d470f85b7256a3bec6e9869b0ff5387e341813f016a48f400380911bba4e3c73582712596384e0548e1a9aef08b46b4c00725ad341e03a92ca8ff7120467b47518c4218a41b0858f1d021fec3a84cfb80a637746dc89e71cd530660b88ddd1ba62c7e2db8dc493cf09c496847fb9d0e15a472047518cfe3a1c7208dc50d3609c45f144f389024dd21b3c0a9015a384a16dc7990dbd02460b881751bb248f46f94007800e02a40558e05046213cc16d800701560284056809106ce1a043a88d731da24a0c9318ec28f4f1ffc3c5878905fd1d4634182db26a613ce00380ab0152381400380a927350fa631486210cfe0d842b4858f1a0e1a6c9ae43678c52188433f86810d063a747638f0d27320a9460b8c190b6e17a477b8c1523ce08bc2c740918466001c055868305b64ddc9a98e8c800f0b6c0038091047e001a031c2f917e5001e003867f00c64d6c8f8406380c60a9434182db14d501ee99c934c80c7001c03d82db00c63c540808131086a10c494081dd8d0249e2098c6890d0a3b441888e1b05f229ea080d27f1d4d018e00382391cea018c91c842f25023a02031c433251e279c740400785b6001c0318091824e19fc3408ad10bc62b32031c23f000f0d9c16d807300a61a0473b8007046a027c37c881b0e321cf43d3810107d2018c0988ed11d82479c76185b726e20f9c00a801707ee04bc0ef814103ee07ec0488d72826339dc03982a5026604c400980b9028207740fb81fb03f213cc99e92811dd9018e1f4810100c639dc039805306ce027c37c881b0f4e1bdc40c86eb05b61a043a88ec71da24cb4761928326da35ca3a8c3e9020239dc039805306ce001c11a809f0df2206c3d3873d0e320b6c33f82a5026604c400980b9028207740fb81fb03f213cc99e8f0489e736e46c18e3f009a022a1f4c10100c60d9c00382351d0e39f473983e91cf210f42ff8e84887b0ecc2be837c87d3001c11a8e75020201ec16d86890d0a0fa499c831126990fa611a867f050213f49c64101847a001e0318e7706ce0b6c03980530d0210f404f86f90df6206c40487190e7a1e9c39983e9000e04047638ec11c9a3b448f38ec3250a4dc42b0831b23823af2080c2db00c639dc03986810d060a9460b8133002607740fd8d7702024b0473541019cee01cc16d82a5026602d4341867f1832014c91b928504de179c0809386800f0fa40318e7700e6014c21e809f0dee206436f82db0d02001c7638ec11c9a479c76184f323823af40188d6889e7027c37c881b0f4e18a431085610b0e48fc1d987fa800f0fa40318e7700e6014c21e809f0dfa1fc43e782db000e39ac72a92811cba33ec731400787d239dc0398053087a0d9c16d867f0ea213cc2b080070bce2b42003c36700e6014c04f86f710321b7c58f8ef3000e35a60308d0587020df23a8c3e9087a0d9c03d82db0d1219fc3428e8725023bb434d831126ae3802279c09f0dee20643a886810d06398491f826f03164ce40fa81f704950fa6310843d0c520d842c782db0cfe1a041f482db00c610f46b486210c520d842c78e7700e6014c04f86fd0fe2) (ReplayFast.packedGroup 6 0x1a1434480910622018c0bf9245000e19fc6ad8d272386354c17c81818d36314a0bfc6850d120c4433f815d03020be40bf83e100ae229c34d8e6283031a240ae81811c36385c508926f1b1905fe17c83e1086205fc6be8441828a13144f543e19e36360c264814513d506060038d5b1a4e0f846a941018d0a1a241888e451c0a04047538057088205fe0b680730cfe132434d8c53132a06040bf84f1013e48443e74719800e1a043418d5b1a62349c2db82a52715018e11c80628d870ed403440638122018c73d82a51d321a2433f86850622384417c84fd0d062fcc33f8bf917e23bea031c67f09fa018a1efc16d00e61a047378d6b1c02051405282f9030e27b44f5872907be4c32279c6fd013d018e342868901220c4403192450d121a1c341822702ba13cc15286c30e32132470b93791af91c663418bf3161a0be40fd8d648d871a0c7028d6f1d42051426489e289e739bc6b58e011d02051417c84c913d5018e00386831a6234d469391c3054a018a1f4c22d1a610f867338d18812308b404841dda53a0202048c091046639dc96b4091812208cc96b83e925020d841f0868103ba3b0c704937b1da216dc27983b5252e04c450781451ae513ce7648e090d0a1a0428e8ec70a0a33f20eed28106c24b5c27986c326aa0772361c2a50d021a0c9b444f3854a4a041b086831c364dfc27983b5252e04c44f181451b0513ce78d86850d850fa631086290b1e0f84340868307d23b0c7268ec11da239442b485b7183e04a4509929500c90fa633f82a507d23c04610869b0ff50fa633f84fd054a19fc340868307d216dc612869b27210fa631086290b1e1a147798f1b099213cc1f486c38a3a1b0c786470f8b6e4e72361c683054a4cf460885051c3513ce34182a5267a305473585671e3d0fa61e685af245601a21f0c0070d021a0c69e8d491ab60a942db8c172502470a1b3c0071a4e02c46a640919cf608cc74384311c82015c0038d311bca49847008091013e028c9228d6a826300fc03440918cfe13f437e87f10f9e1be440d87191d0e10c47208e751d0213249c0812f07d200549c1406f808a01ba003c09104761a0434183e10e5e02440038131046e3792098c367000e378c34083e123ce37b41ec8131013a025c048882900a618a431086c3024e163c959922714564a1492c86d125060e3c6f843e1812208dc1f0923d01221b0c27981268e0f1fc438344f38262001c4148f090b6e4ae2098c09109e608ec09844f38e1e0242098c4f30d021a0c39784f306ce1a048f38091000e014c6f18ded0262049c21a8569046e4d82279c09104760244279870f846239ca279c4f30122001c41486c30bca049a361c23f012113ce048823709e601d403b8e7a89e7001c414836701220f8411b823f118e049c029809f0dee206436f870f0b6e1b0c72c43e1812208dc11f8d6886cf08c4048c0070d021a0c0488de9027e008c6bb8007012220a41b38e4d046a39d42db823d1da10d9e003809115060d9c0b28e0886cf0d9c0488007150637a4341813f018236840868e73109e1b7c40c86f700ee014c33f809f085e47c2048c367000e19fc04883e1046a08f473e868123ce001c3418d630d021a0c279872f000e014c33f8de71b7649846fb80ab086a027c37d88090f3a476c18b83231bd60e241b5848109fa37ca279d1db0046040a1f0c0070cfe39f41b386810122479c1ec80070d0613cc1f08ded1caa02ac91e813f0182369a279c36701221a0434184f30e5f04fc386c02307e913ce09883d9000e014c6fb8de71bc64acc21a80ab23b60c8c6f5838927661b4400781c882631a048f3800700a619fc11c91db00460c8c9148deb1bce37b46f18de500620e2405580610dbe206439792ec8123001c4148091026208d46b4923d1832024409882351ad21a0c09f80c100460d9c739923d09e6014c33f870d1dc6374c6d48e7b005a043403a8751013e3c543fdc4fd1df51d4602986f710321b7c3a8470d812204c411a8d690d0604fc060802306ce39cc91e84f300a619fc03b870d013e10bc21892248e1b001c4148235163e014c37b88190dbe1c342db8e791b2e00b40868751a6fa017a386c6f710321b7c0298db9005a3582098c0070cfe39f41b380910ea21a0c09f80c11ce648f4776809106ce1d4491e862d0c420a4400388290ff61c34080843107be04c2386d2e300ee1a0c09f80c1016a39cc91e8053013e1bdc37d881910121b7c3868cfb11be279c96e8dc31b2a3586086805c93cf01dc029809f0df6202439986f710321bac0fb8007105248cc2f09339247e072c1ee8005031a09c40408dc10422358246fc0531b8e366c4f38e448ff7237c94087fa8ea3001c6fb8de71bde378c03b84311d0a02ac003882900a6027c37b88190dbe1d446dd82710bc239823a8c0ab000e040c05f8d89109e045c6ef44f381220d9c00388290ea208d46b4923d1ce6306494084f29b0f0be40c144f39ad21a0c09f80c1016a48f41b09265000e20a40298d8700ee027c37d88090e1a2c7c27985b7271e4dd46dc44f380a6365c2798e80963f2c7c6ee4d8780a639ec6e98da91df601d4086848124d5231e74c8e6f0b6e3a9a3a8cebd0cfe13f404883671b6248f47398683027e02d4060836124ca014c463809f0df620243868e5d01220d9c6d8923d118e1a0c09f80b50c5a)) (q (ReplayFast.packedGroup 6 0x2c7e0888b1e982307dc37b4bf98ce616c2147c047264d0a1e1438627051d2fd6944836c90431d043bd82d8903b01c493841dd80e2077240dc057247d206602b8e609023117c8fc46d180b21b421efc05707bd202603a9310900f02b49cb480580b24b52400c07126291ff631b91d88fe71a0c8f547f182ca4cfa3f6c071253d001e00391c28fcf01340db47e58c6e4742030c05300c10176029805c80bf014c02f412d80e604b20e3c057038d0206038808083bf01d40ef412f80e604ba099c07302650dbe02c836e86db01641b6407d80e201f21f2c07707c90dae02c836a86e701641b9437180b20dc20e6c0570399072602b81c88397015c0e540ff80aa03fa07dc05501f503f602a80fc81f3015407c43e380ee0f8a1f3c07707cd01fe038807e83c701d40f141e180ea07823f1c81110091f6640887e28f8b20443e2476b90221daa3e9c8110fb11d2640e87488e572024395470590121c123d2c81926cd1e2e40c87a48f131e2c3c447778f161dda3b2c78b0ec91d3e3c5874e8f7b1f4c3de47e18ffa1fb23edc7fd0fc91f463fe87da8da7208436947cd90421f9a3dbc8210fc11dfe3bf87b68f2f1dfc3cb47b98fa21fca396c7d10e59118e3f884628e531fc439446c790361b1a3c7c81b0f1d185e40386168da7200430b44e18f9a1382231c7b908c5006636980188d9f1b3c00c46cb8d960062363c6c700311c6605480530e312fc602b9236963f02f402a92528e1f058c3874a838c6e47d233ec6370cf919ee31b867a942701448e345598c7215622e4c6810b911ace33f86b28d5f19fc35742b58d060ad2356c67f0d591ac633f86b08ceb18dc33a45cd8d0217322abc6390aad157e31c855e8ab718e42ad455d8c7215722e5c6810b95173e34085ce8b8f1a042e346778c6e19da33cc6370cf10ade34182b685671a0c15943dd87b20f72508c0071bfd283e194837693df001c6ad49ed800e354a4f3c0071aa127960038d4c9393001c6a448df800e3512463c0071a81229e0038d34909f001c69847fb800e34ba3e7c0071a551eb60038d268f3b001c690477d800e34723bcc0071a311d4e0038d228ea3001c69e474d800e355a39ec6b70d2d1cee39d81de8e67175c34b472f823a061238cd31900b91c3e03980b9028604b237ec53b004d1bee3fe874c8df3176c11146f7815e0be412546c38ea61cf230dc6bf058246aa262c5db083511063e8877c8627015c0b69347062648da1efc16d054a48dc16f83138e6620243bc430b86261a3c18543dd8462018a04fc77f0f59019e03880a503fe00d403e406380c6001c1ef8063000e1104033806307ba48f40038d35257e3484693817105f24b1468e810b000e48f4690805500ee19fc928814103061ca43f886fd013e10bc27e8d5288830f746a443e9800e34e21efc3dd1a79019e031806707bb01940c0c0410d121a0c96c4067824a20a40038d490466356c2db83e880c7019c0318235047a4b5a080c02506b9019e0318235000e1a243438681098a019c69e8ec31d1a39d411e8ed10b6e04040c080690082010c01f92950446383c6c689c883033b4474680071a7a0f343a8410180ce018c262823d0df5019e3428689098a0c4403182350cfe1a0434180671d32384473d82f9054a2fe45fa823d0bc63c02033c6850d12131418880630df21c643978067054a0f743618063098a1a1434483110df21c643978067054a0f740c086f9054a0f7411a86890c3618a4310867f0d0e46ec03483cd079616142ab81010376088c047844909ed06ee0ca81bc82031884342861b0cea0a94080851b1836231c2db82f91c35060634482350d0e089c152861b0c5218848dd8069079a16142ab81810e1e1a2434382270d063a9c70d8e0f26c506060ca81ba80cf1a143448311046a39bc7438e0105f2019c1da81311c021a240ae84411ad5019e11a8e6f1c020be40c08e81015e10c40b692610cfe39e402c809f0dee206439183df00ce13da1efce6f1c02016417c81811d021a2433f815d25e20f7a0c0c67f09920602397c063098a1a1434483110df208d438c92ef054a0f740324719847a018a1eec6870d021a0c020803f252a01146c6842113c627941ee89de8df308d40038d35047a1c62262c22f00c50246021806480c74a0404880631bd21a1434483111bc6379c6ef80af02ce37cc93b82f9000e348c26286f925ae37dc39785ff1be91be602b867f0d0217ec11c856126c113166f98ddf000e348c6f788290d0a1a1c6f8851d0a0a312c1ee8c35248a107a031c06301223b0c0398e0902c61314972879d1d1a38240578e4d00ae027c37c881b0e7a3b440038d3d0df61f3c3978e748f9f001c69e81910b6e077c0fc81fb1c56493c6b9479d9da23a343a8c5ff1d991cbe34486870d021a0c1e6927300d2007401f822b03e91bee7688e8d0c023b1a262ce4d25021312278c04300d11316704816300e63b2421782391d1a02bc02b809f0df620243998e7500ae3b821f0c00724cd05fe5ea859317a50406340868317e62fd426485b71e35018e342868901220c44031867f0202396474c8e1100ae0be405787fb000e35247088f0102da01cc33f86831e2a1a6c04f8c5317f21bdc094881913de1c8c94a81870a0a140c77b91d71df1040604880630cfe040427e817e80cf13fc01f818702820234224806682ff) (q (ReplayFast.packedGroup 6 0x1a0c75053778bce1a729bac2d3241e4dc617d878910553c561628f14a6db486c134500b8222045c805536b85ca4da615d8310a6cf14b42c55363879e01b2368c6d103914d8618c838506d54d7e0c681c89a5f111c69787b2a477011491d48098f221ea238ec40f0de70c8c1f6412d8cb21aba001c2a503f61c74096800300261bca38ec71f0e3a1d0c3788809000a01f29aec2bf0d2d04ce2648132a6b705ac05e80fea6b30cc431a5357809e0d72123c0770b6e0644123881aa6ab0b140ae8161018204fa9a9c5c106620fba4ffc7cd0eb5273608182908bdb0aec2f6492b9256273447780dd13fd273606c80df12e924ae49589cd01b62de29a6c80d0fae15129a3c68305761a5a99fc6570d594cf631f8660a3bf1afc8ef47bb86fe0f522a4c04100d50d7e19e835f08ea184430a8549253a09a21afc7bb0f7e1f443b2835ea6730cf499bc5250a894a0632c82e925014cce19d859f0a8948762cd93330fa2151c30686130cc6487413553338ec2204c135860f0cc54cb634a868d06214c6e31e8660a5ab14b496a53198a5e079c2e44eeda4021f4c7768268a62b178c77cc5251df216e2988c5e10a4e16e2986c2c50bb6022411352f786960d4401352f185a60bf2977c30d0486181a976cf7522020e2488152eba1f644142db910ea5cb1f4c3fc52dd8ca64b6635e8676a5af37a403052d58b4a155a968c2c90d5d3fde0ff8ff6a59b1d1c10052c98892147a963d19f0d3d4b062ef869ea573406480881451f994ade90d8c1ca56b09a4959c765102e1992956c6390bb21a5a950c59b0c8646ba94fc547253b1f443b0529784a60364134529584a609a2947c2d523454a262928546a40f193c90352858eca1efa940c6b90d611f863f087749cab10b472a5203a406209293fc02b00be4c4c3f6527d8fc6209293cc04b011d49de5578a9906762a2a93ac60d0c22120a938c0750dfd49ae04782c5011937461908dd0a4d310c418f856906e5499e03b842f0f4949960ba9290a4c7082c04752618c8a1a7a206c40d0d2d207e40f880aa4af166c2a59253a35a198a927c5250a91492673c85baa47f181c91cc6d7102548de7ec81151f7d48ae2e785d307d9489e14a8678a44b109c1c78e4d06e1484601583fd00fd483626483e28de707ec37951fd87460e6c84b46f380fa1bcc98751f98b6e0f928fad31300f9350601d8d40a3e3479c8f491eb8ba61722381c39f08e2017c38180e4a3b3015493551d780a215540de51d180a2009a8e6c537238f196c31a46c384961b0c98740938aba175c2ec8092a387063c0fc81dea37710d42b1836ca357031c084513b8b7644de16481d705653c7e10d808e9e3748043c245ed85c2096c15944ed89da17b434e4f1581120582786ca490b36290a784c23106293c16291854681e31af434b40ed81e2006c0764f018bc61a7a77dc32906f13be62a28ef78fa61faa1afc26b0c2615221aac355003e0d7a3f7c7ef0e9e4652779c04b081e0c8c1ab4eed8c261512773c4eb09953b8e12982d304e91d1e3e687469dc31dcc9008c1c9db707ac15c45bd8bc616f2768c52f0b8d3b3629980269d9318f43324ec78f1e1ec2761c80d0cc93b0631c87329d7b14cc29880269d4f01dc03a85bc9d430af434b4e99a5ee0bf2746c24504053a1e22c84ca9d0b07ac2e44e8183d60aca73fc255055539f603b80751ce939e640787ea9ceb14942df4e7384b20b5415647a180ae1e8494581db2522003c0e44e6f80ee10c43d24e6b803606da733c6950835360e19083ab06ed185e3ed86168307060c6c1807c9cc7012c0464e6187e20fd419184229cbb01340de4e598dda1e6a72ac31f072a39461b68e4d85b60182720c14b00f938ae31c81bc9c3f00c405583a100c1386e17c86ff08820b6270bc03107120db416d805e9c27384c89f839f226d384e1c483932275384601f808c826f031c09b4e0f8bb61082704c07d1b060612700c045238d1c6617c81670e3137fe0b8827101f137d60538037080a02026bbc5d11aed37ce02380ee9be30f2c0364bf987922fe237ec02f00c1160629e86fc8aff15fc2c086349bd71a6427e432d865a0cac31a4de9a48e07226efc32506ad37761e58452844b086c1124dd9831a4d0492381c69ba70ee40344dd1875a0de26e2c02b00b90c1e18386969b8700ac1cd840500be3706989807e9b77174c2e64db9a41a0bea6d8d2411b53006c0324da78e16495a6d0c52f0aad1cae0c781df0e5606c26cdc50d088d365e18c836a9b2b040c01183769b13061403f8d838dda1c926bec32506b535de29785cc9ae71c143774d6fa4f606126b5c02101dd35a612a82a69acb101403f4d6388aa34aa6b0c0250379356e133921b1aaf1e0c17d4d538a1a0612690c5551a41354610f821d0d2d3536182869681c74adc0714d49890203fa6a2c7a524ad350623880e49a7b1c1c3654d3986420dfa69ac56106fd34c6030924717e134be37180609a571b4c3ad4d278ace348e18c836c848f091c9544225882e023a110c2250d2a0882690c321075a0d6a68ec5d30d2d346601081be99f70d3c2eb91fd0aad30d63719342984b1b8c02e4c21882a023a60fc32106b5306e3a181de98331754113473b80ea07e40c7873a864f1e2417e4325864e0c9431a4c178d6a4732395c72b0e7d2076052803503fe207260ac3bb09e1) (ReplayFast.packedGroup 6 0x4e5e12993970cc9528e332880d0fae486c927847304d950b611a942ca94344dc34f549f85920aca2cac63f0b2952760d5935984a6099a197c32f26b1526e15d825b05c20ad2a4cc0490119525e94e826aa92b10e428b549385920bea2cac5950cc5524617786590d61523e19483eea2f745ec8bc838322e90c9e193882aa91b2ee41698cc4a917115c22a8ce4a913509411142b982720ae2a43c253272d3bde2ce8ef6a8b7516c3325485858203c2a41c7eb0fa64cda1b1c0a506c5520635a9400a8970b4ca254e7f824a39faa3fc023003e03baa3ec0dd04d151ee31b86bb0d2d51e614f8e268f9b1f343fa54778c920b4c34f547581a604940af53fd8a4e18fc9fe5209a41235a2a39c2cf239648146b454718cae163a0cec19d032e1562a37c59726ee5116a228824a67b165c99e520ba4161a7aa36c34f25a951ae0638138a8d34e5c33354678b36181aa30c5a30a5a51829e9c5a327a551963f494638fee18129bbc64526ed51863298584a8bf179c66b545da40209b247ac0df01ba23d2984d30905fd516e2c6880ca67313ac9ba4ef78a4a3bdc99c5459803e06f2a2bc59b235d03c631b80f09def3bdc2df4cdb8bc2336aa2ac5e30b362c92a29c4490962145aa28c34f0ab9513e2f18b4ea75f4ebc8ce544d8eca4a52a25ce99233951261a981b50ab9511e81a90450d364102a22c80f2395510e2f39260a8830d4c2114e799cf216f2942d28504d950fe2ce9338a8730f241d88588a8031944358449d893a127c2458c78a7bb343c4bd93db892625ba982c2d525b64c1434f4b5ba63646745ad53878b264e1a697c0ad1a5d38260518e0881cf00ec0734b1f81522c7a9a6c595269936260518d88a79b19149e6526580ae4992397c0a90e5d48960569224991b10e464653d58baa50029dec03527a94e9e02b93dca6330e549d35187a30e4ef2099c16f026535960538d649c8300cc7204ee788b23b9a6e1c0a71b8520060158800a41f00cc9ed4df78baa4c626f7c0c7020537b62c98f049bcb0b4c90747ed81421fb23f2c6bb0fc9378e039868100ee37bc8f38ded00ea379411a8de3047237dc31486212871509e35c94269da3174476853b78d6a4eda38bc6b50e2d50f62b486d0a87701cc03a8e7ea87315a42c78866a86f090c188543583560812a19d43310fe174444054338bb2175446d5431901e198aa17c23b0b0d50b612d8288a857191c34e542985ca1abaa13c2e90259039e23880e6a84b008400d81bca84706540ea54218a5e17442ac522ba4561722a0fc60b2472199aa0ec0ab0da1506e18c836ea72307e437b46d1a7221b42a0cc1910399505e35b86b093ef133c4fb5415a2c645bc2db911c93ef137426d89f691d323b447484a311e5504e9bd8f989e87192c32086471a25343e9bd8f4326f6044c7ac4c8b8b3a322a647c59d0b3216846874c8d871e4602644cc89191a17846474c898bce178c64454118cb614b42c2540f8b2e2a4aa06ca91191716845704a89867e0cf45444c878b2616742cd8c8a990b321c2cb8c849b4f00ac6d3540b807e474aa04c3cb0261501e31a83250a72009a592c63d164a1a72a02c57506f1369e05091f500b92c7e0b581111b4e2c7aa01c9a5137206ac4d3540183d6088a763c04b01151e6e1cb8405006e029c21383191d8e4d843cd928b0f1e1ecc1a084a1088d3b1e1cb8405006e029c248849506823b1c22353ff8922125424d8ccaa69b18fc291934d0cc54ff69d68662a7f715a40e446dd8dba1a726c4c0331b114fe60c6881aa7ef05340c253f58daa199a9f9c50f09e94fc60db855ca7df114c9f6c5150d2d4fae987874324e1060e0a580a303054fa62328634a7cf101c22753e582e6120407d44bf897e04ba9f1c40706ad4f8612282fea30346041cd83a1231546068be83a523014f7e1d08ed29adf05940548d6ea7b7052c9ed53dd80ea064436353db814601fa9ecc7050e3536260a58d889ae700cc0518d72a74f0e349d353d784e21fc26b7c1111ade01729eac1ff01014f4e29685568613204c333430786120c1a9e8c18d038d4f3e0ec9196a79b179c2b553cb8bce0b4c93053c9899240429e3cf3120720e3c81e53c5a78a3e541cf9152a78b0e4c1c28f92a7871904332521fa43e198a9e0c38f22c94efe1d1915ca77b4ef48bf83a723014ef61cf83a12319461e1c483950726461a9ddc19110354ee60d5826d253a152a40fc81f23953e2e1c28f8a86c706340ff81dd01020d8c37792d303914ede3288674a76b00dc0fd81dca6cb4d9442753b187ba272293ad2750ad54ace9598c1ca75f203490d9294a75b1b4c40553ab8f3e4a2c2bc9291001a03ea9d3c3871f514e962968558a747148c2a2458da43609b22c4c58d0c461622861d0890222430a9d0c38922a9309661286ee9ae7052c6b9539f8c2a183c241539d8c7a1a729cdc5db0112108a910c2cf24414e6618f83e2a72f1d7440653958356152a6b9c07f1ae603929c9d38b1f291d7e3af8c1ca723005c0028e5095071944541538f86861e3c370538d86ca40e29c5c38f0736454a72cce5900fd4e2632a829325b1356e1298d5a9c2f0c6470b53879e0a4e1694e8266a70741e47b8811121654e067cc81131e854dfe0858f42a6f74dec088811720114dee80c810d20cd4de60e6924b01fd3d2e7a5810b1e6d432608890c89d43))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc466f8cd7048a179c89a430586a2156a0cec19d033e1ad418250dd85de53f20cec19f033a1af4182d509155a136c54f419d8a56067c0ce94f921ba0c128a2ca27048a29f286ec4cf2a121a94a5e90dd0bc64f720cec19f033a31f635e95090a550676295819f057e175c3529509155a133c67e94bd167e312c2f1824523264f742ab8559069a06840ce8c7d2a520acc5e882c91ab531f635291930bae54249ee8557069e31f48a284a513194f7659f8c4b048a168c338824f0bf644d28a2c6a523262cfc62582452a1245142eb813529ae155c1a68464a28b168c337824f0bf6451289dc7f70fea1fa48cf869d0d46183489d53ad8fee1fd43f4919f0b7a44dca81533d8bc6192434e419f833e14aa924c8130fb615b2650c52d0ab5324615f8c908a5732842954c91aa0204d464851ed8bc618128e3c01d004a0d5a648c5ed046a1964a89452b8a56135c2668c90a34f18e429691c698cf317426b8c66a32714cc298952ca323091436a50dd857e52ac2eb85570ab20d348f6952c99ff0d342ae4c83a492198a4afc63f0a4e4eb499e49118aae157c29981b691ff175c04294408d4b175c00f808506a6549a130d31f036e0984159465d84a6190c139457b89aa1972182caab099a2ab20cfc19f12be0afc1a683532a1254a4a96857b0d4a07b4159419f92be0c140cf465d899e33fa182c353057e0c143f9813501dd0c1613180ee833f175c4af834d06a60afc0cf819d29364fc4a84865d060a0acc3188261036e156232ec2bf02b646ac27b834f0966127432e419d833a54b232ec2bf069e058420a81312826197464189110b4223fa641d19121ba14148c9465da82624220cfc95f2936067a2bdc02108ca546a254d5290565067e2aa854d057e0d4c1a6815b234e04d4254865d0c4e15eca9681ed033d197631c9406895319749ee449d99061274254897b27fe32da641d4e32952320aa9ac4cd1985526e2eb93f112be0d3c1a9834d293617b409a82352a26196ca9685b10339538e6578ccb092e319a9f8c6c12a11257e2eb895f27e2538a641cc83091a33baa71d5090bae0afca9394e3010a189c35295350565257ea8485d712be51b436093f12a4e0214a9a85ed0cba538e2eb952729c602149eed51b2a59257e4af85d727e12f8e31e86430c7e2f8a4afc95f2a121b042eb82bf2a4e021409895350bda54b4a948021056603bc08283052a6e12749ee55378bae549c042952d2a6a0afca9495090d820acc18285ed00420414077813112be12cca0984d5099a25c24afc5d727e2257a4cbc103050d257ea8486c10966175c15f9527010a04c4a9a85ed2a5a54a4010899705660414077895f060a343c4cc49978d8217b401082610a66041407782b30aae0b24182859128262b6c4cc944f132d54d60f6952ca9c70afc31994e308c94fc6012801f0a624fc28d3d1a708c91ac632884f50d6154ce29385e10b752d56321864116a954c6a98892909362e12a98c4ab0926249aa97d529056912a6255849309522572a96c2bf2a5254ae01394e3826a1fca63ac2bf2a0204d4a71495f92be126c2568c7492bf257c24b8980a9c70afc08194e2aa53098413180268887110c8cc552787ea1082a92c24505f5548e35a9226aa4308e435754e384b60bbc32c94e30521547e34686aeaa3b039492181848d631ae417286b0aa3718e434182610a6618d2a8cc5e3273917a629385e922764982622c2451889545ea7e82c92a2b4dc434f551385c2096c4e6542b89d650aaa88c5e3101a202c3f4919f0b7a12f49ce550fa47e472aa86c5e70b2e1812a85c3770b1552365dc8245291a52b2a36c5d728d9542631c85d726b9324ea3b82d326e114ae65d84d1192513b62f186492396468c406881310160b5c3f486d7233e16f42dc86070c0a13b429580b327d5541e275869ca9fb195412d82bf29f954162f186470d3d080e15f874b0f0a0bec16482b302c2075c03c8202a8bb51743a555038bc616e4306869eaa03096c17782b4a4af096c17782b2a43b06ac92b8473243953fe2ef8606a9fb0ad41598135046a2732a7dc4d5099a3302a7cccfd1991501e341802704c2501aa16c5ed05c250b2a76c63d29d953de90d87c2a9eb0c8c1f94be78c7a190c5f354f3989e2d146818bd729e30914a77c1ab1ab553b68e5875da35e2034309875ca4af06ac2cd9257272a53ae3079384a9d306ac51354e7968e52745ec54e5835628baa71c235056553860d58a24a9bf46b433054dda95e493a94fd29f04d9536e12d82ed0565536666284d11939535e31b868304b6195431a54d5977213345dd54d39652133459554d188b22c9aa67c1ab155d1b5636a8662a99b06ac1698d5aa4a7494c99b54cb88b232daa64c45519d1531e0d58a1a9947133c26d8ca2a98b133c26d8b6ea9870374a2d4cfd899e135467e535d8d064d72654c4cf09b632a2a60c25310063b0aa5fc4cf09aa2e22650c4cf09b6135465054bd899e135468054bb891e33c2498c0db126152e630c861d0b0927fe4ff8266a96f075c2f654b584b617b41708655052608d41444d6384a6358aa59c7b710154b7e291863f25bd3b362af855906a63b3290bc2c9242d52c69ac8bc0a95f4a7413654ada6e251daa55c6310fe552a624784a318e9529e29282530c924d643b0875b0fa21b4c234924ea94b06aca43d4872339) (ReplayFast.packedGroup 6 0x116407a87c72679120ea6e848329ba1aec15f85e309c20cf4a1f859d17a21f543eb81d7233e1fdc1598605059210e435184e30a3913865d68c73163a19245b581ab1975120e5948bb918ca1674aa38b74866f120c2678b3519722f146388459066d120e5ed8c8119d62d24662864f0b3a115486e8b928407080c2678ab3099e067455b8525099e0afc2f184e10b3a1e2c3038605090650ac593864709d61a7441188250fae200c3e2933707064e7a241c483048a30ea3c5c5e3227612f49d644838b3a178c32384eb08b21a7489d88230906181c3f48cc889c3178c26782bf29ba30a46318b1909d6091489d95410c0d0cde2ce864f21ba2e02101cacd0406067419b819d057e53742f184e1067a50fc2ce8bd10faa1f5c0eb919f0fee0acc30382c90d3e191c6228b3689c330b46398b1d0c8e0914649951717590cde15f83f709fe05042708cad187a1e2c1a885e329ba31942ce86070fee44ec9d687d709de4cdc19b83e2840706746758d0b169233146298455048a5374640833d287e1f743e987bd08ea034c10154eb8ca653aa86ec5250356094c86e54eb8d7612c4a73c5a70ce9537635d84b12591329ea4b8c9b994e133c2688c9a994f330c26d8ca6a97b5344a6e84cf267252f45bf54dd998633a422a8d090a4a31d4a568b90a9a30afc0ce86b70ca24bfaa65c52515f153063b68deca11342243399098a97b32dc5998cdd18ea149457c8bc2a95b2f64aae94e6a94712c4a715497857e067434185dd28f550ae22b94d0a6e31adc28e533988ae532a97fc2f12a420aca963d13705f513b629286b10b36515426384ec988f18f4623524f97ae52945a251ad8356525c927457b8af62cd275cd4eb0a8d120e41188250fae1f149448483249d358e2f1824519e21a72695caad099e2b1a3e3c7c7090934062cd94452a312d660eb87e92aa10c26184854695f306ac1298d2a89070e1c241457b9692115c57c86b1160d06762bd819d1a022d646634d018af60674aa64cfd884a3ae267cd2ff088d338e05986c299971e2c37543098fa20c22664c1f92aa12f46a419550974f2e9c3334b7783224faa488c4cf17a11ac632194c08af724443588b770af63324a748cfd099e332c3208ce29997528c236846f29b9332648886b1297e2dda2bdc6b10af532ee129826a96ef33246658b2b16ee32ec657491189aa1ac4a9a84cd122253eca698cad197706ac292859b18ab19048d74c4b857e37ca623c59b179319845d3d1ad25112e26253848f13012e16129852508aa34aa358c6b12aae067466386b12aae06745acc4cf19f12cfe96387f496730b4c2f194ac95ef09a4a7b84848d63555c35894f895771f7c3eb87890fee27fe17d949b0c0d1ac6aab8abb2aae27fca5a85250d622bdc59c864708b213ac13085e30d3a20943f18a5a96732e2459f8ce317a206ac3238253197609ae29284550da61f543ad924f08e609aa57bcd0118962d32513d4bd199927fe29595571ac62ce4a7e82c914fa2d6456d8af7144e06ac12285e319e21a8c34f84bd0c1e27fca814af795ee2e141229370970b2e54a828b8496b32e2459f8d012ac606ac12285e319e12ce62928ba716b22bdc5a68b3f16722c142f1845928ee1f8c4124b59848a311c62a85e316b206ac678947728562f22678c5251046209c3eb87490fd21b5c92782070b7254fc3044b5996b24ce45c24c558a4a312e5ee8cf12ab62e52623cb8917a25584a774ba798aa312c6238b65174e49f6323845909d649f2ab1cce32a0a3402ab0cbd105a63402aadc1ab04a61164695c64f1a564d6286ec6d30faa4a226b1d5570a4a4374aad8d632abf133c59f4d63aaae149486e955b297e133c0d58ce317a24d643278d62aab732ec5bb8caf1776556c22c955d8c9e094c695555b965652745dd547d84a651f2aacc1ab1461555e26684d515551f8e129864f0fc55556092815aa4fb094c93e933c9a33013468c553f80f20cd41ec953e9797191c3248bcaaaa7139c274897eaaa314942dd545d8bc616ea102c1ab28ba0812aa7c4d51441553626a84cd1979552e9ac9549a53a4a22aa3c253270b06ac9c292888f4f1e9c3055545848a4664aa1c78705f553fea7f8716aa831674545553f88721072a9ec2390e2d54ee78d8268aa73486c38a5537865e0fd2a96cb31296306aca585523a93a2c82a8dcc7f13222d14a89c0dd03560d7aa71c6512a4537ce0ad8df302b9535e2ab8051036d52ae2d493b68f0f1b5c3c3518d86ca4632a54c6570d5d526e2ef82c90e2d52361228a76a883091453d4d6b8bc6543a63ec3d9066a106a0cec19d04c30984488c4d5099a2dd2130cb77099e2e220cfc01d1ad506760cf8c7d033a067c13086b52a12135c26a8a9886a30914594426186a22444130852aa80f2ca461e85e329192446488852aa7bb4bdc2ab51478bc651da488c6a50bae4f741a8819d228e0d3c4885147a28e4fc626684d51989451e2fd84cd09aa534c2f18c65197e30f42cc8245049e451a9eed4fb033909860cf86530a5a0afc2eb86a50ab2155c1a6952d04c2065411f8586a26b08d413e82b286a314ac0cf95090ce20d442d1819d0bf6135489a5193848a181a89ac24f099a534c61e8cc5048a178c89a4351833a0d4426b84d519310d460ce819f0b46542433884d506a1335e010802508c90d462fd824f187e)) (q (ReplayFast.packedGroup 6 0x118623084a3091e2c6a230cb27092e2c6219bc3370946123c6394337995a125c632426b90ee09ac625846084d709ac0d28877066e31b459843378a4a222448b8af3166a2c9c57f927d165109ae43b81a504d631b41358889066e133c58e848d094a25fa19bc4cf16d612345c1426b833a1aec2448c5104d6094431386750b224e1419b426b9112314415f826b12c22e045b384e116c125862928bab1692116424c8af9126d2226a6e819c90ef069443b888910ee06740d294a3122e288243bc1a512c227fc267887693ff31145bf4961833a0694a5189ff17a22d444c3848d12c127fe0d28489033a4edc2c894a313fe53441289385185927fe29281a509124edc2c894d104a24e144ff8b74922f2d5c48d848d122d2d5e252849116352d46252849118ed2d2661d84e11971264e65b897b093231ba4b1c963091a2622444cb33167612444904877998633a424889928f8b1494999457b87120482276cb7109a22e4a241c1d7090512f60ff8da688c32f9462c8d1505a61182241c3d90b7d0a1e14f828688c32d445cb8be529e23162157c5250b71080e2418d0c834b069458982af08c2080a184c19d0d7e0afc1728810855f06940ce86bf04060afc150888916260abc18484cf0f890c261508b13055e067435f82bf099e12f4a52830917250abe29282af165221dc5798aff09da15ea157c2af16912c4e0ce86bf057e17b4170822d06210abe1578b5316262f12157c643294a2e042cd82af16b52d265ba8cc5162706ac6234889833a069435f82030cbe0afc1728c9110230a6c18747c586122d2225ecbdb0613166ca278b85059250da157cb85055e2f220d2c2030612096c0d28461971e118426787c488c3133c5be445f899e136c5d941a5834a0c2412d825104061184267845e88c3118426785251606166c32186b108d2494a230c59b2709117e2928b570b36190c8ce9253101a11a440141a584060c240d2825b1626187c0ce82bf0d06177434b86b709790696128825b07ee2c4c29281a516522bcc57f942b0d6106965d381a5035606b6a438a54834b1494445888916a6166c1228643233a2f24929941f101a205c0d681a510061e2422f846110220bec363843b088a0b4498e4c53899e136c6524ba796ea52945dc4b1396c22c4ca528ba2971f493c5c747c5966252945e043098612080c15f87c5174e31d42cd82bf18a6199c267880d16921fa42f1944f226e5542629c5250b3632042cd8245170a30fe2678b92974f166c25e8b7d1662337c5a7c1ab29d912f65a784bd16692d3e292859b097a32045c047c5969e133c61f87c516250c261018ba70612314c63ac4cf171e48745a24c538b3614942678c5315ea199c40687d7266e11a43588c751605314e292859b048a3204267859b033a1adc5c186410cc2204c40b86d70f12181c2ef85e118a62e32184c59b18fe2df459881ab28d2184c1844c7f8a4a31fc5948af328561ac463a8afe98ff14942cd824518fe32060d5830898ff067435b8b730c82198440988170dae1e2430385df0bc22dec629c65729261aba5d3c2030b36314c2678b63189e2e9c58a4c538b362d8461f8b13174f06ac5d34b598cb6161a25ec59b2636204c36b880d0fd21494a2a85e30c0e16e425e8350969f314c62785e30b362d3c98d82c9101a2d641594b858bc648fc98d47c5987a310c3c5859b0c7a178c98d8bc90c0e0abe0fc95108407080c157825b170a31143e28c4b970a311429284cf19d21154a564c45996e2ccc66e8bc319861164a654b859722133c5bf42af855e525a49dc1ab14410cde5b08b5317020cdc57942af833a1aec15f825b04c624ec5c28c4b29ba0abc8d5830f037231fc62284cf2a3531fe65a8b3116fa2f044bc9541035603d483c867320f52e1649d8b8504b63144636cc45099e313c6858bd705a653ca628cc3f19be2cc45be8bc1048a53325c2c19d0d760afc12d8627170a0b945d68310970b2e145e88c45099e313c5a28c7f0356091419e859d1576152a622c4cf171d2f4661f8c6d16622df45e082450b3a06aca588d5b0ec20b2436b94fe9277067412d825129ba24ec5e84c2d899e30b25e8ca3b144206ac13395412a912eb61198716970b1aec2589226963b06ac64094a7175924ee267852512762cdc5818bd1163924ee61681ab170a2eb449d833d01ba46b25c2cb852a9616746394c2d8a4a2e0c5ab8b6b17a31154327876d287d27fe5b98b6116a6091422c864f0da61e043fa89fe97571494631955b17551f8e3eb946289c3167412285e30f16181a19bc24505a64dd4aa284e3292909aea038cc48407329ca5e82030fba138419b826b26721f8c2678cb68fc713ac26786470a4a2dfc2f1869d104620943f487e32aa252dc5e14b478bc603d43f7426b833a1afc15f8cc3168e33a432385e3172206ac135825317b217b417081d70622554412192cc9323112425c47ef8c8e1f1c34e44e189c21f7666e87c5899e3422270c337156a133c241c2bf18a22d1c67482450c8e178c5c881ab19e21a7c16482b303ae1fbcaa8433799c2133c6864203833a080ca5a94dd066e4c1c24184cf196a2f044bc864709d6116407a84850f86486ca968b7c890731fc4c88b451982544c5c74337a9ba0cdc24184cf0d760afc2f1878b09c2167430284390d4713f428e44e19756318c4ad864909d6) (q (ReplayFast.packedGroup 6 0x30b62f18c2d0622090ca87521da8ca16e2905c05117ed480e35d84b10ce946b60f881e50339461e2ed824e9daf014c76b412f805a02e40a180a9025e31fc02f518588664d828a6c42708fa4d8289dc42d063e0daa88dc3a925f9446605c8163025d1c0e01687029a9305cc6a4511786320e14870c47106814376205808d2193007c1f6508f8a5e1722800c11120f13fee05580609fef14d470d4ff38c8e480c9744f9ba11e43247cd4f63857e0ad27a1c435031a2fd279cc5c307dd3b8e06f92949d8709541544e9987124612742d2390cc53a06086810b1ec939ae12a86d29cc3096416582729c830af47404e1b8baa3a1207dc10b01f5369e0448e0e9acb1afc28e4d638bb651226adc2bd27a9343605293bc9a17028c72046ad8d6a1ab263ac5d918e90d8e02c836299ef059c70d4cf180aa4eaa5fac56917ea4fea07dc16501f533ae1cd803100bd14de29b83768d5b1944356823f280133868f78b1299bb195c2fc86ae99931adc28d4cc5809e0d5a65dc6411d8532d6357823925fe0adc066813899532f5c2678bc0994f3a643314ca58d6e0bac357823326592e8ea9d8ba299270b3ca8a4b9fa30e3eac5cf8fbc9923189431380d0986330c461984db1879000e05280029903157c2ac853106ad31fe92d86e098cf0b0c0b04933859e24ca630cc6709aa136c6304c798cb6162a63bc3f300c531d629981b30ab131ce0b0815d01824bea62dc25f027d2e9e5d38c5a98db009c09a952e92af3d0c4ab4c59859e482c9734283850618d262ac4e30a3530c626784d1186131469bd8f5926fe3cc2614c8a718521de2625c1f905f531260fc8d68988f1a3c0b04c45a22e3fdc8704bd197a2446480081fd21cd2f465e881f903fe3fea5e8cff303f6438a57dc2d3059e2bea3e7c8a700c62f443e74a6794ce136c5344c41845a08cc2e44c3b83b20a9a616c2c9234530ae0288556985308dc96781fb109d309e01b8d64833318c40cc94d6984300847354bfd82ba4b140b04bf78646009a5f4cbe5203e3ce4088900c81f702dc07d4be597b63d3408b907097b7042c0868f6297a308dc9b24bad8b6e077a5d5d1db00c52ea63248ee2974f309c1658be897470b3c17e4b9f870e3ec25ccd3392992330a4ffc65b16d618d248dc9ff12352e5e1678b989727298c53982cb150d2d865b09351149d289e9f88a26971f0a345c2c0cb0c692e0e55b84cf15a12dae12e8b6a96fb012c6104b6b84be009a5b0c2d305aa299236ec63d0db9246e5fb82d51751245e48b891a96b7432c7ce9091229e4f5c8864b578112107a5a8c4a317f92d2616782a692970b2c4a54b1d822e3e1a4c6d553131a13ac4c04995932a2c6e272898a963309941924b13809e03ba57cca3b091e28f2562cbef05aa2e8a4ffc2d3059e2e7a4c9c76b1049261e06180c50c6925fe14a867692f3097c14449618c822b124abc63f19ed253e1658d5a8f1728e426d8a3a8e83117c52a45198a321d0429545198e8214642ea82c50d0251ec64d47418a5e17540f585c904664c3228cc52f0baa07ac2e482330a311b06a22939c8a3307ac29785d50b92253c31c85cd07da0c8c2ab89790d020b14360869712ae094435b855d0cbe0a5c0d0802307b207dc113851903d60b143c5874092af0b144b0478b8b2212242ef8957056e0b248d184cf0f15255e2c884890cce20343e58125099e17d45f1878b1dce2dcc9cb8bb68f1751a45c0474183d60b142c884890cce203490d823f056609444ab84db04ce2dd228cc6b709fe16442ef85b50e8208fc15b81510bea2f8c331880b233e133c3c5897f24e61464271939d129925fe0848d0f122e2be4a3b89368f170a84898911b12fe078436487228e8313fc2da878b054244c488d81e10e821ca411f897f8282453486382f9015e059c0c3497983d60b1412d8961847e0aca4abd46916dd1b0632f894f0a5e17540f585c90c7217dc3608ea0929f255c0f5852f0baa17344a7944907d654a24abc6390a5625462ea868123bd253e16282e305650c264a78309094a12344c5494f997225f424c8c708d3b253c34e84a5091a25424a7cc3b185212644a7494d9952536248dc9571881245e4ff87dd891e27fc25389508f17264c24784a712fd1a764a6849118550c2663d849112c9080e1018b13034a080c0ce84890d7e146c27e819d0d7e0afc1728311175a0c221a8c2330d5d09ae0d5929e84070694101897915821f72101c1a504d6258412d820310ee0d44267848f123633aa1a8c2bf06a21a74292859b0f162e0465c81ab18a91a762928b61188630ec0d5863d0b36178c275854725621a721a8cc3d198a0d442cd8d6a84070694135896104b6261c48b8203099e2cca48bc19d1442537448b498784d625e44b0825b130e133c101478b848a178c3c5946695f325f424d8cb893ff30ec24d894e932725c424d8cac930f080c6708b7f188232dc0d5864709d6358a4bcc26b05da53f24b7c4cf14f5258e4c98963094a124463c4957989212444ab4961857e067435b925705de08e409644e19cc2107a135c26b09c20692493c59b05a6468a48dc63d0b3611b49294889894612b44b744e189c221de43b848f094e246a43bcb2709362462270c87709c2149465a849b12f113862708b73176e06ac9504877891e129c4c389271272166caa344e18c82126c49281ab28ad) (ReplayFast.packedGroup 6 0x1a6e2b081cd1fae08d47e48075045e3f2c11e8fdf00aa49c4aa587a50f724a2c391869b0be217fc2db8fdd1faa15f47e9837106e60e0418c9067089d1a6e34c869b1fb613ec27f850f1f863f6417c8113031107361178fcb047a5482007c17100aa09c4007929125964b4c00981cc801f00340079378aac708bc1188fc71f9e0644138935b839a492c9ad42478862091a50ec22103f228725c2c0c9170955860c781c8a48f491c030555d88563f5aaadd1b71fad554e0b387a4aa9701d49485549a48e072aaa3c329236d474619291d0aa8b05c47e682811f7d55060818fbeaa7f4d8c7ec553b808a0e04035553582123efaa97c42b1fbd54b61e6806caa4318047ef551d8c023f5aa8dc0ad00c1545e0b38fc2a777283c7e95373875e01ba96bc07527754ae60b493f31fb5460e2ff8fdca0ef02cc1c7937ea0cf101c7e840018002003c96b5007941e3f527f4c6031fad3eae7df923726e53d6615f8160998f17fc1188fca962f15a418c843506e51d5e37b82f902ce1d5a588c21716f92c261d69404960f2c1c7d5838f23052c1e1c183891f6d2bf625384ab198d2bee7f492b892b32adc1678a689297252c57e8b0905aa2c5a4a5cafb160e0b2c58849439262252c4ac49319262250a5d3d0c71eb20454833491b92362e9a7f2d19d17c13f8608a811b023a401a599cb3303fa07e47f24b339fc207ec83b491d9a660be469d4919923a2cca48ac8f512f923964728915138a03744e1491581b2036c57948e59232239406f8914a187430c7c95051aa2e41442008fd6aa2f10141fc8fd490130fe440451bb863246eaa89cd3f28ae351a0ddc6390375544678e8eef0ad23992a82c47d294d49fe050927ea8f318dca3c5457809618e41919456aa0718dc14f8d9ca9ff23e448180df11c553f6a538ad98c6e53f4556848f15b153f631b848b09262ad26e7caaf15c2123c55e44799b9e3ba46d28479294d53eea7d85650ace3bc2a7dce690ac6394aa7cc637052e34daa7bc637052e3aca66cc04b19b153ce191835a939f47646788935802a0daa499c8f1140203744e74931926624d247ac8f51262274aa78c199037153be26a84d9136127cea7789fd094a27caa77c499092227c2634c54318d12e5e1698b96a9db2f1460682cb1885531e51b94c714fd53a616180eca9cb0e3c1c18faca64f013c9935205a33a48148cb54df853e0a2a8d9c5db2365460631386310b0940d68608111210d3df60869034974709545d14f698b220e548c04f298c7217648ef4f2783b23df2792cf271ed23c940fc8f289ed307ec0fe8f68a9af05140c24f67a5160db2793cf271ece07fc7be4ecd8bae3b32132c02500460992a68c5d70aad533ea6f9336a99b532c26984cf13c1532e4f184dd180d1cf633f873ca62b108c20f833507b24c52410c02303d60fb46bb42578b3a208206bc25701ae09a2a52c639294953266aa94c91e0d1fb698987eca8d30e3c1cd94691ddd53261c78eeea97b02b470b54b7815a02ac74d54b1845e161a95ec643257a4d626b0c0511ac20d6aa56d4e915a5529e2378aa8a94b085c0dc54a38c26099aa4bca210c72533aa4ac6390c6e16ca3e4c7990f91524e205844e8edb1db42a254699dba014466c54678dda483aa32c427088d518e3cc878ca8af103c1ae5455882a398a88bc3a907663b7272cc0a722760ff472c4ceb815a33aa60fc045183d336631c8c1e93a3281406e89d099a7334c2c98cd8999f165c2cd8cce9307129c4c14eeb81be26da4cac03b222d11e623e84791dd526364c68995133551260ec82aaa88b1754a1fc5350b91320e29385e10b2e320aa1ec28d171e040a968c2fb0bbe4b42a1bc1ab037d50ae2f99426a80f17642ac54018cae17cc2c353f18d121a1c11187cea7ab014c05584f2903b0be440e53bd8d2a05729d6c025003a0afc2544e5d832a39723e3c6470f8e1a829d5c0b702ca5472404c31b07ca20241a1539f807e023a9c0c049011d429616a8259054d3fa69c090a51fd14e5e26f8d0ca71f175c2af538182963fa29bfc43528794dee018831b08024e3c9bac0a100c14db60b380b10e011dbe8cb82cb0edd4d9619d85449fd7007c0344fe99fd6050c7f4536187de008c08450a5829242929a8d33315c2164c573533995c253945244e859d0a182a999c59b0b2e2b72842c02f00bd1d5e0c387290ead40069c0811d022242327a0cf41023a04448424f41a6663d0279fcf3f023a4002999c1131f1d3cfe7b881131e7d4cb6015807c83df17d40f785c8a6370b0c0ae5053a0a60e3c8275059a0b21204827505d82ce4172983d2510ea54bbe18f842d06d94ba6015805e8553096415452e5831e07e4361473b9f963f1439d8fc8963300940118b18a59f051401a807ea59b01149168069078a147a950c5d90aad4a7e16285d528f549f635d851e9aa702c46a952578a5a168c2ac524f808203ba91cc32906fd005e00880171035366e1c58d9aa11f17448474eb980aa015c13b4b4b81ba4db20dfc1bf0ebb183475c41bf8eba198a080c051020206fa595c1d1036d2476595891d093e2462599cb33169612844904b2b8956129c59552338bce165c9474f058d02174c07842a38bce3c1415187d705921fdc9774821887e0cec30292e50a89185e30b856a8547510c9588dec83270a8c0c98821261d489e05984292465)))) (q (q (ReplayFast.packedGroup 6 0x219a0e5c2dd1f8e4a4c7df805525224b4c0e58fdf04722fc47e441cb800a3f4c2b481ca85bb3f0c38081d51fb608d47e48075045e3f2cabb92931f7e015411d8fcf02e21e9439186ff08820be416e869a8e0307547ed82351f9201d41178fcb2aee4a4c7df805504763f3c0b887a50e461bfc22080b500423f0c17c92cb05bb05c427a84fd09fe1a640c480f505b918be7ea91b91fa107563808fc704761c047e3862f1f9e00147e980b525263efc0ea8d4924da1c047e3817300aa552cab641d58e023f1c1178fcb2aee09bc9498fbf02e600147e9848100421a6c0ea47018e023f2c0028fd30f423f7c2b480051fa64a4c7df80b5045a08c47e48fcf04e2492c6a447a18e0208cc7e54701a5263efc0b980051fa6120402a80b5003655dc3d08f211f8637ac7ef918123b21c0408987a31fb2349c035518180ea453611c8fc89bd755dc9498fbf02e600147e98481192315a400b47a1aaee4a4c7df8173000a3f4c2408023002e15a47ef87a100ea01dc7e4957b1fa91e869498fbf02e600147e98481016a55c48ec40178f42005c1b940998132324469ac2331fbd026604c8fca82670be47e14099aaee32447ef80991f8e4a4c7df80051fa6008c11f82391f9e3f241388133086610b47ed8fd507ea17dc27e4c9181323f1c9498fbf02d600147e98569086a37ac7e59577192209c469a8fce9bd700147e980991f8e15a49498fbf045a08c47e48fcf0322558c138935b08fa32447ed8fd919ef560c9f98fd6992300147e9843525263efc0b5807301323f1c2b4881881330264317d577039b08bc7e54099813207340108235047608bc7e48fcf1f964fec09941cd800a3f4c21a80d1847a3f7a04cc23b0ac23f3c04c8fdd0ae615dc0684133a5263efc0398055054a33dc7e140d1800a3f4c7ef843525263efc0b5807300aa02d4011822f1f9655dc11a931d0dfe3f2492d87b9054a48ac1fa8fd50b6e04cc2f88deb1fb5026609280052526164411e8c912302161431780d0800b4a4c7df8dff039a3f1c9498fbf000a09c47e795a70ac2026469ac231046e3f2c7e4957725ad0736ad385830afa08bcac64099813234d47e7409981323c8400292931f7e008c1388fc7039a556a69ac0991e42008c11f8fdf236e557204cd2931f7e55c469a809900464df269ac6df24be4ecc7eb8d35229a3f1a9d9c02306ee00141d98fdd01f23f2c36f925f2b4e45347e385832b154536ad38561000a4a4c7df827125461c4e7e782371f9103e69498fbf04623f3c11782711f8d0016011837725260e0407c85790dca1c4c79080051f8e08bc7e5914d246e0eac1db93b31fa14536abb9342a0a30ec41d983a9246e3f7499d8fd09a6b10acab48fde800b1c4c79080f90af21b9438881db070247740028fcb013234d2389c0f90e261dfc1c083b5075e0ee47e18fd71fa23f642869051229a3f2c69a82332a5d00161c0800500c147767fd8005800a071a07cd2931f7e03e46ffc1651f8503e69498fbf016a03e46ff91dcab0b000440c4dff877256147e14d35a5263efc02a80b5004608cc1178231045a3f7c7e38fcf1f9205c403a8d352522560c7eb837707620ecc7ee85652832076c1da87111e4248dc6ff524ba496506269ad2d31a6a5062965d2cb27f709bc0ea53b39c3e3f72949c02327f656649d98fdf047a3f1cacd82391f924a4c5f8559ba7663f7c11e8fc700ae031c7e0823f1f9e08e47e482a5032208cc7e595772b3e01cc011873125a64a9494881e3085a16d4ad153fba7663f7c11e8fc704723f241198fcb2aee08fc7e780c71f82032c0648d5f1aba15842bf959b1fa54ece9d98fcb045a08bc7e48fc72b4a1cc49fd856125454feead2873127663f2c1178fc7045a3f240c895a727f63f4aad3c02306fd56960638fc127663f2c1188fcf045a3f24152822f1f8e064401192a503c616d42db95a387ea3f529d9d3b31f8e3f341408106a6fb4df49a153b380464ecc21584351fae3f4cacb9182a76755dc00d93b31e4217fc3008fdd23a63f5a9d9d59f018e3f04039802327663f4c2b4929310314ece1bf83770ac20e049d9559f818e567c7e055a19faa158491c559f82c63f0aaced57f1e41566e0b6802303220a9496b92a3085a1cc47ea92a507ea16d40f1559986fe3f4aab4c0232ad1565e1d98376a6b712042b4935aab2b10ac948559380ae3f2403a86df0f4a5646a8b8fce9ecf3f447e98319084e01641c0958304663f7c7e1822f045a08c47e38fc91f9e15a40b38f672a954d4e1178fc6a29b1e8c7e895831abe3574ac88fd3084e45346cd86011f7e0fdc7ef93530206041c7e6828384be032c14155918c0618047ee8fdf0aea48e2828d58308723f548288425088d563e054811d00bd56367e58fdd2b1717fc7ef4cf199e20daaac4c1db2831561e1dc8a0eab0b044c7ec558381623f0a6cbc3831b2d349e1c083cf078a3f746938fd0ab0310cc7e98437085e3f7c7ea8329280955fe0548fc2aafb14d42e18586aaf7170c1fa557987620df2abbc0af1f854d060559340a3bb55c479040fda3ba03f2abac435085610c47e98fd71faa55ce1d88a0eaae304447e1556f89020dc2ab6c2351f9155ae0568ed6aad3160c1bf51bd876a3fac8de55678bfa3f5aab2c5ff1f954de61388bf10e721e8c23e941aa4e30ed47eb506787020e841bc83211fa1) (ReplayFast.packedGroup 6 0x3a0e3c1331f8e071c7eb83e500223c8406884092aee1b441c98fd925723f0a204c005001f040c00743e58ad2159c00b8fde801f00447df83e5001e3f7a1f2c0111e4203440998fc71f7e071c7eb957726fe10d46488381072612047ec8fdb0627143c22942159f7e004400741c781a204cc7e380111e4241dc7ef914d02663f1c0088f2101a241dc7ef81c7039f08fc7e741c782663f1c0c88075084e004479080d12aee014c002951725224b4c13881c68267034411e8fdf2a3a03440998381046a3f2403a823b1f9e08f47ef957700223c842ff8fdd07660efc7e98fd1086a00c4a8b8ed6826708f47ef80d1230604cc21e8fd28267073c09991b91fa904ce11a8fc9047a3f7c2db81cf04763f3c068957704860854099873a842b06548eb41cf80223c847e88389039e08d47e480d104860854a118a1d1f8908560088f211fa20e24018823d1fbe10d411a8fc900ea08ec7e780d12aee004479095451dad073e11e8fdf086a08d4068957700223c842b08573039e08547ea87111fa200c418c83891ca108567ef8fc90486004479083d90b6e173c54a83891fa2475c7e2822103f228b2068cfcb26a63f2c11680d11fae3f2c2208fc925464b4c7e480752b0600447908053046608c47ef95912b2903467e580d11fba0c4c1178fc707ca08b47e481910766114c00b8fdf1e321104127918703ee085439892a5175a401a10ac24f1abe5584a0c8fc504de08547e6947b052d0f960688fdd0626005c7ef822d1f923c641fb8441032208c42e08fcf0812104c7ea8fd1086216dc18d83e50f521eac96987430f7250640f182d50be10c4e22080d11fba3f4c34d80171fbe1bfc189844f0e020fdc21a80111e4208b47e485c10812104c7ea8fd10b6e0e241f293a906d91c0618f83191faa1c447e84313877e3f4418c80111e420efc7e8803107923f641c0843506da1e8c37483128dff4d4c0688fdd0d363f4c0088f210dfe3f543888fd107123f4c0688fdd0d361bfc7ea87111fa20c6400b87011fbd1c461df93e68dff0044790957f0dfd1c0621a8bf503221c0237fc07701a21a6c00b8fdf1fa610d40088f2100a608c4127822d03ee56447e486ff0b6e064460d4701845a3f2234dcfd31fae109c0088f212b06014c002822f1f8e08b47e4823304623f7c7e795912a964b4c402827184de09c4a9a45c19abe35741838fcc888308bc7e3856101a23f740088f2104663f7c118822d0ad23f4c6e88fd1006211042d885af1df61c5c6bb85c11fae3c642eb84208b830044790839b191111060688fdd00223c841c083b3076e3f5c7ec95830856564c189d58f1f8506c60c6802f2a3606c439686e685bf178457640d1a6a603442b28d3485b300bc92340d184663f7c2c880111e4203441178fc70b1208b47e4959d04624a8c7e7925f0dbe0b649a180ff1f7e48dc0b882712aea561216cc0111e420e841d38fd11b063f620e6c7a30dd2546a068d35304663f7c0088f21045a3f24ace92a324be1b7c0e68fd3086a03420e6c0111e42419c0088f212686018401880ff1fa248dc19083ab06f103461ca86d080230b647e980111fba03447e38567039a3f7c00282df1f96180c7eb922d1fa208e411f83871f923f3c6f88fd926f2550216fc1cd1a6903460e680d085b307347ef82331f9600447ee8fc3047a08e411f8fc71f923f3c0c882d90ac20724969875527223f14301927109e10b660e68fdf04663f2c0088fdd237a3fa20e6c0111fba07342b085631fa646f4ab341cd85b23f1c0e6801123050b660088fdd1f860b640b38cc71f9d0b660088fdd2aca08b47e482311f9e0b6413885c085b34a8c39a877b000a0b6418983df0d360b7a189c2f725461cc49528191059e110216cc00506260b6434dcfc1054204fa008c7011fbe00447e983bb1fd65012008d52d1fae560c7e180ff1f7e54fc213816502260e2c23e869b0022273a380c7011f9654b4a8e469b82260e2c34d470180da3804a968fd707763d9a34dc16508fa33c2317c4270706348a2e0c0ff1f7d0b76abb80050dc64b4c9a191dd246e09bc08441d59f7e05c47d540978a5e157200bc2dd04663f2c7ee8fcd1f8655dc00281d51fb20f2433984530b62143c2b085751fb63f4c04b8169002e1204aa041d59fba08cc7e5952d1e423f0cabb811d03aa4d0c37287292aee08fc7e7816705f214240c442dd847a3f1a0eac39f07263f447e981cb86422c2207fc005020503e609f8fc0813305a4933409788663f4c1d99580801f3f0c790823d047e3f1c9eb8fce800b357c6ae802325263efc0028fd301323f0406680cf001e10d4219842d084e3f7c7ed8fd51fae0fd41f685c10c6a1a9c27c8fc3089208f411f8fc71f9e01b49eb8f20801f072c16e8fc7000a3f4c9498fbf012e07547ef8569001e3f3c11882371f963f2430092a31fae1ce43d19269162e18ba04bc1cb05ba3f1c0028fd325263efc05a80972aee3f2c07c8233045a03fc7ef8fc90e2215a4ac441d583960b747e392931f7e02d411f82391f9e3f240b882711a0d072e0ea8fdb000a3f4c9498fbf08fa3f6467b92931f7e37fc16e8fc7000a3f4c0e58fcf046e08fc7e48fdf00ea06442b4881a88834c3c0fb824e83974a4c7df82dd1f8e09c416e8fc703aa3f6c0028fd30046072c03a80771f923f5411c83f51fbe13f42e2856928e2)) (q (ReplayFast.packedGroup 6 0x3712473d33111ce248a479c8f313a2036c06c8b7e91e725ec47980df125d3f1611b822085530b2c1544fc38b3606fa7e0d0211d0241ca7dfd14b225218048a84fb189ba26ea5d1c1791745097e318825f27b93eae05281dc9f5337c421148e79f52278406e88e69f53037c06c89469ecf068497a4bcf8c8618f45e74d3582c634d2687cadd1a1d04be0b1812e9e5710ccab74f21871a5392784c07527a912fe05192ce82df05bc25f42038a82080a0d2c5410349000e0b680029df710b49cc4ecd8d7e146a6cbc4271b2d30a692c8c288a7314d4a0041ef8a7207ba728c681253d37fe05092e89bf700ac9ba4deb88ee46126e9c1432231255e32f89569b431aeca294d77879615226afc5d11b413576340867f0c4218a42fd858b23ce08fc0314cb5a452008c1188baa98db0bc465a4bfd857e31b25c7c25f171d2f6e3448bfc821f043c5ed49578c7a255a4b1c88912c5352602692129a6b028ca6b4d2780ae4932691c1fb26592c1e1c391ba87cf0f9c583839307160e147d443e787ce348c1cf83971f5d348e8be83a31f4d0f9e1f3917e9a2b4e4c8ae4d138bae11241a7841a9a230b2c6634d0f9a1e0672139c76b04e5343e2ed935c8e2703d43894d078a8216b267bc65328c208f49b34cf18b4e4b72677c52d26ce08f42c24cc784b2481a65bc6bf05863c242044caf8892106a648d23f0cc5323e0699554990f179c8d14c858bce2572631c5db1d4104b6179812c87cf0f9c8c44c5b83564e1a617c5e30bce344260dcd130bc234525fad0351f212e9e866909302223e7a033d39700cd2cfe65c84a713151f8e2f187e3266d171e2e682390b8d257659f86049113257424b888892bb257424d84a718c525764ad848f12b92e2603a8dfa9667013c1ad496b92d62ccc7f14b5781ea047a592c6370d7a4d1a58bd4af1bd92c2685b907d02223dd2576d0fb054a43fa2a9c5530b5d2b762e9935c812f174404b4a9583561f5c90d94a30a8d2a4e290860d25821722548d3231d912a2608881131e5528760b2818493eb04646a0412f822e04ba4e7c34f271d266632587c10f6e49d24a1c6b9061d00462188010926724cc4a18aa09313013ca3f835a92d701e4599907503fe41fa4b4c07903f631124b3c32d06ed25160108025238e3b341ad4943a4ee24cc19c8a9092672a2493b492d9266250c06d80df1259250e4bb80d916f524c635f93468f93178caa844af8866140c23b836b0f9212ba410c2cb05aa30ba40ec0af05f20a9497248198232354c9218d40900b10bc90647e182ba011c0ad42b983d6208428c82b88f7316ec3f082a68f57011c046411f81b2047ca9c92948f53163c2c585df0b222c923d0c5cd0e3a08a23bdc77b0b261664548477b9526167456e400f991e003a30dc6190c42186a2adcebd0ab51cee2ea81eb057a08a239acacd0a4a2b22182c52d0b4a0c12396c2c502b51c4e333811f0db22052388d5430c0d1c0619183f48dff190431f8ce68da3190455c44ab89ba27d2250d3ff0942129c2558cae89434ffc2508cee8d37112421144a1a7fe128465b45c18b8226644bd848b131117c612d8c5a8b9f343ca0945c18b822e244b945c1893e4f6a2b9c96712d2127c4b544418c4a18cc145443d847a1722204c6bf05860c3a1f3cb0707363ec21f2c5db089d0b7611f8126854340045d342718bbe423a10ac33507b2369a0f1c5db16ad073e0768c50838f103ca7a4133815e4a42095c93112860b4c16a894481ff052c40e40f985860c42068c0411ba5004618d91f8801f321c6424005857e02146364001800200147eb80d101fe3efc0b88fcf047e5482000c0051fae071c0078fd301a204cc7e380111e4255dc07c8fd100620e6c76b800100ee568207cc12b1f92071c0078fd301a204cc7e380111e4255dc029832101f24a4403b8fd504723f7c0e78561000207561c08a0e839f003c7e981331f8e374443385651fb903e60078fd301f20dda095c0051fae071c0078fd301a204cc7e380111e4255dc029807525ae4a442b086e3002e3f44190837901f3004479080d102663f1c0028fd70dc6005c7e8800f1fa60e041d582dc802f00c41cd951a800b071c0078fd301a204cc7e380111e4255dc0298005002e08e47e4807501f24a4496b86e30ac2387c8e08fd081f3001411f9590800b07540078fd304e2073c7ea8fdf03aa0854ac882371f9216dc0998fc70322071c00292a30e624a9495781e30542113c1fb83e7025603e210ac1cf1faa01dc0e380d102663f1cabb83e525ae085438943e5801e3f4c0ea82718ac20df210ac1c701a204cc7e39577000a09c440c41d59fbe003c7e980d10766460a0e7c00f1fa648e4099800f1fa603441218fdf039e09047e78fc700223c84abb8005042a50e41d981d50212196cabe91e6842b003c9dd41cf801e3f4c1948cc72b2e3f720e3c00f1fa603440998fc700223c84abb80ff038e075491b8fcf046e3f2410a8fd7039e0f947ef91c108623f447ea80311df601741d986df1fba497c2b292a2842b03440998fc72aee004479080ff038e07547e7842b04290f960078fd3039e3f7c2188fd501a204cc7e3957700223c8407f81c703aa3f3c11b8fc90ac24a8c507925f0dbe41420e7c0d102663f1cabb80111e4203fc0e381d5039d085611f8fde838f55d47ef80ff0429003e00281c7013a) (q (ReplayFast.packedGroup 6 0x96c67790db28da06843c58a6715222532146c28d096712cc554849b120512ce24784a712090a3632d8cef2312436c96a80510c720d2c5b585910966197c146829f0afe0244a3691df0d02279c1f983ab00c609f49b3457fa5aa0d2c028852d0cb618e461081b7206a2d649b38d5d08ca15fa146d0db23124b541a58cef00a2196c048852d0c720a3497b8d4d09120fa44ff89870196173c481848f12093536677918921b64b54028828d25ee02448c492d523120d2c32d859123ae35344f351d7a31214b432d863913fe261c065918f98a2461e48184cf120d0a3696a834b00a22dac296865b0c72164481a8b59051a35745c2516989ba26ca86dc5a1151533be8c4865b0966164462e8ca119de0ef49d2868d1942353428f49f793ee2a6426f89b099df4e943468ca10a3e0ea46774c5da31216449d285d70b423172259c4b309994156012905492f717644bd50b18b2e2912486c597121942862cb8ab0a0ab008c00f922f0bb245a2266c597099a2b527ddc5a1281d12ce8c484b3131b51b429544b3a312164429691d70bb2155c259834d18c112ce32f84b3093a16448c491d70bb2461c4f3852d280e06d463a865b0c7209bc01389ff016a261c06580cf131a0a7c17b84f7231e436c858905521423eec0a193029a9b360c6774301860235328ebd1d72312175c630c5a118c1475e8c48591274a14b42ab80510cb606dc91791d6a41b2adc8fcc4dd1381475e81a950a9e6f0e541c68f36887b08d421e51698b224bdc75e8556931b13dc2e7898d22d1302660284931811333666684931971471ea4c8226a30f13c4037855e989332c42678ce4930b3b2440b8789101a1dc41678a9118924c2a4c1d187130632c24bbc9851966126c4bb4985894e123c4c244cd899a135465f51bd8036023a8ddc7e1011e4c6a57ecafd12153bae7758aaca36f133c26d8a9ca343538451f4c29a76230a28c7d1d517d226322c4d08b02223e5a29bc5890a6e161a8c5c2231faa089a59fcb3f12fb123c24d897ca313166c86751878936123c4ba4f1ba5ce3c6c98550cf955e133c56450b397d642562678c12a0c355345694ff39bde0a4236ec4e909261b727abcaaf1ea713744dc4d6f83c64e6c02894f298cb042c9d54bff858a45325f5c4a71ead2e8607a8ff2972f1afc07c44ab895627c426e84d318c920865cb882117412ebe0178d6e90432e5c4108bea972f2ffc1658b97175d2d5e84a8fa50222433a0bdc17b092a2d5a79fcf3f1ea642cc08a90609ea73cfc7a9518584620c3a8c1c2330621460609f931aa2ff4a548bec0d31e292c6612d82ef2a0237bca6f47cd83b21784a9987cd23250d6658c8358a2bb0bcc7ec4af78c9e2bda8a8c24320e531ee1628c7a92cf09944b3514d81120572101cc6315ba080a3afc17901b21d7a325c5230c9653028a5ca950fed416682c900ea253176c8f04f0585863c126abc5db29092a3e90d82451aad12ae26784aa95172a2c2678a8e98f7176c044822898bf03249204c5d98f6317c2678c5c98f7134426d8c6498e331ec2478c70a2331fdc8c950cd8b6215625b4c5ff05f52d9e5b4848f16cd42fe2f98ff6a1730bc42fb86ae8f0f4f843c3919284e3075c13850ab8baa1a5a5acc1d116b12e165c281028547164c1514f4386323d0a389c49b0e2542a62cd9436a0cb1afc16183149eaf03749594f2581b2487a57bc0f504a62bda5e8cf5720ca045485f496b9e4a2f4408a896aa14f17848c95093a4be1b7c7fd507f884e0daa83ac59720e93be63eb933687f70fec77c4c4b8596312c8cb50778cbe0a7a83ac63f0bc232426e2c2531b8941ce16280890bb608aa833c2c50bb251ea7dcc6b729513e3e25c91569f17194c33c4f899f123e2c7c74fb38a464922790c5e10c093a662f99470991b148c2c98544941732347dc8e99231504a627584e70252282a646cc8d1e423eca82ed49b05f5416e1a794d0a0a317842dcc5b90c0940d629981950ab14086a568a40828b131494d4003828a000a803ceb3152f2a5c2cd940c952f322c54b50018476018a7fcc42b086e10c48c74ff183f23fc27f5c35b06ae175c9d24fe987063f6a795c405006e0e0c18c862f28c60d0a07ec173090203f47954371886a0dc27f1c2bd05652f3e3208bce9fbf01d403880771ff13f6e18c8fda8b8312842e04fdd8bce0b7a7edc059086a4a32542ca8509e90d16238803b06893f6635b8cdc9faf176c34d4a8589fa1adc3574a2f945e091454242dd85ba018a075d34901d615722ddc663101a1fa464881f90b75320e31f8c829fab01240de41df8322077a63fcdd318fe30ba7e9c115217105ae7e9816b02ca05c48534fd39fa6058c0b690689fa7417482d4f7d9efa3e426fdc0611bf600b40004fd1857a07ac60c4fcf8b4a50427e6c38f283916e61fc85b89f970aec1594bcda33a4684a3b4bc3aab2292a5c3c04506b925065c3848f170124de49b8bc31282123c49c4bc38922129c5e64937926e2edc24d8bc28fe70bd4a9487f2985f00b4054811700b9306e6178c1a9f9307ac8474327864e510a7e3d2290046476a7e2c2f319b93d46a10834f0b613cb68548f51072642aa6e2c643243d2ffe5cb8bfe9a4316949d24b7f869e025a503c1131e5924561188fc491eb23d448a8a0701b22e024e8d2b70f0525ee63a93dc925f014469049238142) (ReplayFast.packedGroup 6 0x205c3c488130dae20c43f9882f11ee06749f082452326466427f82fb016217941688d448347176416283050c72190c330880d2436244c39e890909ae24048bf88f882ef23f4091c4c30966048c06a81ad0c86198440b878910161d9c40986d7101a1dc490d8177060a28ec52588150d6e542478f417784a64d64a3e91fb10c2484c51081771846464c0d190a704ee179440d44c389660c1409180d50c7206b43218661101a486c16285d90e7a2adca3e8a4a896706b43218661101a486c39f412384c206b43218661101a1dc490d81230af645fc2954123835a190c330880d24361b3c53b40d581aa130c09184b2898706b406a86430cc2203490d86d9034b269c26e8a3a81ab03540d2890a88b70f242d941a581aa048e0d686430cc2203490d8aaf28fa290a06ac45b035a190c330880d0ee2486c35880d50246069447d40d58c86198440687e91cfa1f5c99b928910161d9c3b8921b0f1624cc2f584c30702035253ac1310a920582358c90b11f217ac481457b833a23ea091c6430cc220343f4921b22fe15ec52140d58246035222dc1ad0c86198440687d70d62204c36b87e9101623f442f8a7f146e149494493370af606bc53a905108b5238e90d895311c62d96771890292a74a5ca3e89b091f71fcc40a947d14424f3c5344815942a4f3c51a47f391f631d447b473f94ee23f4a3e8a368e2704d43f946d98bd6240c94b89b08d6329fca63928888b714943b3864304a61ac475c845b14f11b3e26a8b6528fa254a2f5d19d1016190c1298cc68987527401e8e7d0a4a190c1299295034e1ac475c831d01761b3c365874308c613042618e7505524c3a2b5c56b090d15ee5e48525299e0da60d08335090507160588c64824703d48ce880b0ece344440a86d910261b5c3ed86430a4e0da48538c830bc241d4790856d0492015c0e293eb261e05dc39f871302461b8c016951a8ad715ec23a43698a4e17ac1b4856a81ab203490d880b26b2035494a4d238142348a81ac3812069366e0588d9a9bcf1afc28f41d18a6207426e3c1631bce059491e8dc6a47f1a243439189845608b411450db8d1200fc02081609a4f10cc69350a380a649324bfc6bb12fd0d8e01a836299ef168c67b4969848625a24a2c01d1289428605795528eaf02bc3ab5035874a51a26cdc4271b351c0e08d870281ab00e43b382531d720352241cc7b0906369a5e7c6b7131925262eb8558928f251c24784a71291251e4a3849b18092cfe00f8087009e549a48bcbcf0cbe2cfc49b8ac1206a245a663c52524a611a43694c71821a428a4edcc71092e128c65c49d993ae137426789d893af2ee426989d688bb2634331445b88ba116a4c6c8170f12204c36b824525a2464a49ec4890a3e1702488c24526152436167944e91df535426a89108d8f13744ed452985aa331a266cc6701824c6a0d6c0cb0b2e06b452f80cb035a436c8c4946d0e81035606a845a835b06b42cd84cc88b71d9c07a8277031a072439886c70a52116c36944cd8cbe2abc7868c61121512ce4ba84dd11dd0c162f18bcc835b436c0d6898d099a06b686d890d28da14b449e86430196164432f829b09660c1433288170f1206b40d08ca1280e093c78f8a3b144252344819213275e44c408b83c51f0d3c7e26d890118c228e20d6d487298a06b2486d0a1216231844864305a8da0b0c832923f274a0c1478f816126360304077523f98e6273c10bc217011d48dea468a20927b24f485085971f6124f686d893d28da27da909ca2127c229da49ec59b1ead124e49e849f09262eda8ebc2db25dd471e2cd8982999b333424f94ba9f5f0af4011801b03ca12a264acca3177732542688cbc96b32d645de493d927a129c5dd4c39867e30e24eac9d51762137c4eb49d589ba136c4ea4fa7a38e088a204c29b08113da67b493191f4e0e647d751d18c7a1a7a8d8c6390bae1cf219bc4cf066d40d61698f009faf10545ed89569a9b1d6c3b391f299df2ee42688bb0835b06b451d4c7583b24812630c64304a6037425392b498bb4a545d4810b289512b625684a312e92d662678bd2939b37bc2f882908883136c2688b28851b0b14956421daa9e557ca6941d1869a5342067c5d90c720d3c39e821d1fad032e14682f3019e0a3432c867f231218e432f859101963eec0e884410d6e1abc3dd85d918ea097c11e828923c20a7a3ddcc21245e06dc232819a8883032c266428b8cb227320e8cfbb051a19642c8801f00a2010c3dd84cd282e0dfc28783d281970a348ae80ca8333093416083108197462429680cf051a196433f86390cbe16445ac844118ba155c677829f033231d40e891a723a2032c14541d1a312164412f8c60833306dc0cc81d1051133be27a928098bb19642ec8c21245e06dc5b581d11399110629686590cfe18e42c8946d29a22a8c1a681d113fe06dc01380cb088244a414f4b59a31214b4146859100a2155c3468cdc939f01240268160819f033c8c48fbb0b22273a067d1890c7214b462e8305051a19fc2c88ca1069627fc9d285d70d2a11948ea80cf02b627da551c52d26ce0c84a854a918cb21abc11e829092af1afc8d8428da31216441468fbb2162428448684a701ba255ca2d81a1139f273c2cb857f9562136c551428d89664624677828d0bb2308491786870afe11948d3490592061374471457fa312)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x359e72092171ab5349e16482430da92f7e29a89fe9693075c5a44b4d8bee386a544c98d15e927e60578c6493bf032c5ef4877a86e2d320c0c877130650dc57c41498a762a22021c06521b64914021801d247e01040228d9111ca1a0434181f51c4638bc00f86872a4e0fcc71a8d67080206046f0814913f207644ef417382e6349a145c2e905153ef62138fcc91cf0504473425f84ba097a494c92926993eb632f82c30d723eb210dc4cd0436255a7d6c29b0629204635c88109f53094c12a8a4c9f4b17cc7dc4fa389ba2ada54fc4d5153d3e8626d8c0e9f17190c5e245b98bc616e27bec5b31d6533466168cd09ef7166c5144f79a86e2e025a8ca3115c650dc525426584ca0cba13ac275091e2d4215ac25b1fe60ad27bbc5e70c093dce14f916a9ed3291ca278a4a9eb746f42664f518972147a7a5c2c3237503ae4c380ea92f325e44cb44cd899a46020ccc6bf05d206624a1c2e912852d9e1e18b669d3314bc7a58e989e9f28dc50a8a351222292a491c3bf0786145a3d0c2bd03d61e823f6c7ed12453d2e2ba8f47a3d23b427a2c95914ed3cee4178f2587a62a2a790d23b1e411ace35981f49e431a549228fa884830bcc1204bf1878e108a0efcbf1254e077a78fd1b71a29172e2fb85ca9dc70964a244edb94d2133c53542178092085a68aca99181f13445554a098d720bac66e49018b4a24024fec6570be63ee429a8d15181e16cc2c7823706ea27f222bc45708aa2822740cf51012d39d685a907b02223dca2bdc57b09a613745554dbb848a286269ec6b905d60c4268ec5f303ce511268ac657285e3ee266fcc0f0a71336e1a9855c998f08c438b4cc3a0163d2a657c239046e1aba642c68f190a1472359c2370bee2a143594c858792146a63ec5c90b9614ec1f64c759db6054439d4c7182163d1a192c32527d1271e2f391928987181421c84c291e323c44e340d581aa106a607c5350be6195c11a85c90476547a5efc59717bd3026604848f093e303a4e3c9c5099e271a61ec5d30e79308e8298f3a973f0d34013497592ea04740898f4492eb3d6c08a9068926f25d449b8f3a96cf0efc28f4b3b973e2d9c59d4bc997ee107a5cfd1711f420e4c8ba4b67873e0e147d14a05a2f628148b9838b22e128161c2839722ed0d261a485d307d632ba319ca050bc6517a199c633066509ce324869f04e62092502ccdb19bd15ce66184d31409035e06b8572958b53b456282cf05a62e6a5b2c4490ba6108a5afc6bb0cf12cf63408d1c96773e941c49178964315dc2e44b058c8a3212544c3eb1b75282e7ce90cb022242424fec535245512ee2d98a97097527ae7be908692530cec19e8b20897712ec494400b8f5a27a45cb88a7047e002a4f4c16302ca1d4c91e879c93bb415c6388fbc93a743641c790d692eb3f0408b8111201d206e230881a86b7008c1ad4973a1a23eb4088909892bb427c8fe8f4c92a73f9c5448fee926f3a047a7490f86ee2e7a3f9c7f3121d24a624e916a924b08d411e908e921324247ba49218d7a3e2a367d3c50d9d245e7bc83851eed244e48985650ace4582489d1030ac6443a487d15f27823e62484d103071e441a480ca0f0aea3b4247dc22f04760c42478c4dd144123b6876838f21dd23a686f8ff503fa43ea471cf7b22260e2488a4831805a00ac000482f9ed2282a40dc92109322cea40ac9e5118e0e0c46f48038bc6257236ccd150db24e847cb47f38fe63e5c1c58f948fe70e4c9df43338c620cca367c6cf22ad1cfe52a80f515511c4e2d192dc8db34e2c1c18f928d9f3e641c4915e8d97461418a46b1a966198a2f5cb0d099e2c2a2f2c9d309ba2e022bdc9b5099e26c22b9c9e909a630f2261c7d70fd24cdc63e82ae896741cc986939b03c6065c386920a894f2f1426e89dc892f2bfc26a8b0488df059c6a24467a5ce2e72231c1311ee911060d092bc81af137406b43698a4a494c1b49288863b2cd42478b3c85a32ff4389802684ef2d9c251849716e509d65fd84971809068e4c68af282ef2d7426a8b5e81ef0b4407b827481af133c4f540d5a4720f4205dc2d5289d006600c8ac101a9006606a865f126e190c0d68663101a486c06a801908de4a5457c40199206006406a81ad01ae129c24d8b270c86198c40b8789101a486c05d8af88247110459040d781aa129c53b40bba52a04649f04019824603540d6817715f2190c331880d2436094c95e92950342006449585d916ca197c47488ed1a42119c9fe88f08033190c331880d24364a5495e803910161d9c1298eb90fd2149473e9253034e02ec26e880301ae137c269831d0d9600642318797092e0d020bbc12301aa06b424d84a70c862dcc4fe82531e49048e06a8af9035a035409186430cc6203490d92950282094c9ac880b0ece3ae405d82770c72068c16285d902ed09de2378974817700e4331880d0fd2149473e9253034e200c05d831d1a7a35020d1c1a3124a127c49441a38c86198c406921b0cbe4a548bf857308de135c4b941778e7a467c48b412381aa129c24d8aa881ab035453080d5121e035452381ad0c861984406921b28fa2acc06ac0d514aa133c52c40d5824603540d686430cc2203447188f8824703540d686430cc2203490d89530349035606a81ad024605dc0d18276860b0f3c1db83c31f0e44b4a5e912a84ef05040d686430cc2) (ReplayFast.packedGroup 6 0x7c03486810046009411a822f0476213c453875100c608f492e83d923ce2fdc91483f113de284440a88c70ea60fdc02c8435292605b49da8778848f007c03486890cfe1a14341824704761d4447d8820848f1a2433f86850d06091c11f875123062082123c7fb0c52188433f86810d06008c4f78c890ac2163c1b083291422018c9d88237027e0424453884f1b7a091a399c2c30c7219fc35c87328d4b0d4c04b86a499ff175c75e8cff17f93eb62ef8b7a9f33482460e4b5b8ca62d6a3d0c5d90a5e1e8404b4f798a5a168c329950b047a0ddca304f658c723a827b1c25b056b44d415a4f5b81962d3a79eca9522313cbe2ec863923c12cae32d852d03a253441a9950b16563faa4a4c9491e3d23f60d68d6a836b23f453f41b3836a06cc0134e67852a195414f49d393a63d9271ac05900ee10b49484e07880a341e1c186ef0f224a2c18c862f068615846834da78c5e164c1a14d2b82c20574060924e9a1b1af407c4cd78b46501a5a4c005003117d62fa93769527184c5a48a929813175ca284be9857a14bc7e481eb1ac6052411f84a896af1afc760496792ce0dda503c1ad0cc5087e024926b2702087c28944c5883a399c262815b011524d62ba837c900f10941fc88068e171c2c3cc8481086624d49f2419b99ae066a087cbe91fc2281c08781191e79281e7f08a071e5d2ab6196837e892b124424a8aac92eb25d45ab4b938bee1c5a5b0cb6117252fc6511824514f12f9e7c291250712448a5efc3e5049d27ce0bc89f296bf54b493e435b80360d6a197c32f07d9268e80e8f61021a41ba4c5c65516bd25964b289a306ca262a5d7d1030866442a5bdc0cb23452c8602b8b2096b7168c33b48fd848a28a247bc8f7048a23f25a8c2c900c52c860c88b88961f08ec11e871695e3179c32284e323ed289e31b8a26843b08749cd4a278cfe1ad48d949998bbe26624fec6550d7619da30bc6810ba2255a293c5270c2d264629a82351641252e26989b09287555c69547e38a4a178c12b42158fc6085490e491f98f608b483949198582250a477c6450c8e2afa43bca47035628b22ddc5bb11ed207e5c291ff02052046346869506291ed619e8b6c87d70fac6d347b184b639023aec25b057a4bfa2fad2b11919171612d82ef1c8116ee0d588f8898717d48f544bb8d022f7a1a4c62d0c3e46ca168c681215506062f184c28257001400c857b0b7604ac2a091c7025615040c0421d81120b1478a84bb02b907be2cf9436825715ec00280190b7604ac32f8005053a087427f80190ba615ec2a0859b22d616cc22481ef248a2fc20f7c1b921e2431c0a08f99175e041c846412b8256197c4c8821c8257197c25c865f000a0a7410e84ff0af600640a085410372166c0f78f21020e04ac86590f31f3a2ebc848412b9e420afc14e84ff0ba605042d683c313fa1a6c17a8157025507be2a081b90702197c002829d049e087400c85d30af60fdc34082d1078607bc042869a85a313fc0a091331d66432c8b390f3015e1a5c28887b083df17142a081b9043a15ec00280190692197c14e85d302820f3c3da875d26e207bc168412b98a204ac86090eb210e2ebc7c8475d8eba198440b8789000a197c2a08019043a27f417a829d049e17d47df894b286e3d3a3dac4ff020e144459e947929f2381c5d78dc88b8b15040dc83810cbe001414e824f043a13fc2bd83f7028216b42e291332196459c879851101661ec68b6842902d2111c3d887b50dda1ca46868185200649140838a0a8b8b0874224857b000a00641a4865f053213fc2e983f70d02050434b810706fe0e047578e071d563724058842702ca111c3da8729030a044469b859b079e3aca10ec59b000a00642bd821d0b7702ec0448261858a31ca10ec21d286e0982002c59b0009125e2098fd6800b15ec00284971f5914f60b084bb81822c4a24bc2310af60b0c32f88110009124e2d68eb282ef323c6a440058af63c7c0bb800485c709347e841778112176c78a931b018205dc131d47f1626549a12cc3c307924e6a0bbc089058631cc05dc1e718f500160028f5b0af6067417b826304b205dc2dd8af10176125a12cc65f18122464249953104b24e12131c57b033a291c5f39437123e2cc45f58b0e82ef21dc26a8f79166900160bb854103723c7c2e986811eb615ec32f82630c3a14d400283010b5a0b248798b512042207c27391a084c705dc32f8f5b1e3e15ec2a0829b144e12ec13185ad0bea23ba131c1b921e645ac81090cb09f245b42829167079623bc171823d04c62d6a002c2c30a7a14ec0028bfd235214f429d86310ba63f2c00285c50841289e32f8919286e54c2477d1ad23d505de78f8f5b02ee3d6c29a8b7a82ef3d8c0bb8a271c6a23ba5bdcb7b1ec750dc10e4b7b944e52fc5bd88ee9be702fc6f94f5b8af63d2e32f86bf05860a6c3654c3f987e2e02647c02528b12e5660e8c8f1d8521de43b8b9484c746ac08482631ec5338e7a58f5b027d2d5615e81eb1ab61cec0a48087046212a2580c14d25e11d765aa86410c862c040d5875c95e3472c40687d72512149440986d70fd22bc42f18d6b28ba069c67186048b77472c40687d7169e291c29292890c7a178c2dd4e35a39620343b8928f214a177c0eb91ea96f72dec9198b5c9c5f06840df4e23931a2d026f0c25b1acd364635b85f70259)) (q (ReplayFast.packedGroup 6 0x5040158ff5008e054485b90ad02c6009c88081cb220e02c40c287270dc633ac0328f748397009c880802b1fea42dc0a890ad02c6055c4a1814109fe27a47238e4924de3dd401880a9030a1c9c371805f07020e7c884844f082e4fb2013c02b1fea42dc0a890ad02c6055c02381411286009c88d81cb043f48b47ba41cba20613fc4f48e471c9202a40c287270e521b8c0e590df210a4d041c990fd221208949f641cb96fa10547238e491622084410f90fd21f62ebc784402780563fd485b8151215a058c0a0894309fe27a488380b1030a1c9c371802724de3dd44849344804f009c9b98f74804f00ac7fa90b702a242b40b1894309fe27a40a091070162061439386e3004e4d1201bc3f7081e2fe4223402780b60c840158ff5216e05448568163128613fc4f48141220e02c40c28729008e0e041b583a5074644348848511198a24bc20e81cb004d00ae0a08037220249bc7ba90b70056441c379815387024bf4484402b805642b40a990b724de3dd401b91011286391c72486f122120ef49f68413089d1bc6050814109fe27a488d9103072637fc37086e50dda1ca40c2816721fe08dc11890fb1a4643f2015d0b724de3dd401580a1006e44044a1814109fe27a469a87270e4a1b8c3768dff00fe0e041fb8ce086d7147c6c1890881a348b48804037806e028c85b40378282250c27f836b22124cd483e80371aee03442a4910722060e042138c28806f00dc19a814109fe27a47ba8dc3220e42dc50e87270e4a1b8c3768dff267601fc976910d07ee3c621b5c36b266a41f21b5c0370282250c27f89e906d611f488190b7143a1c943768b7700fd0dae4a18037028235343cf86f106d601fc8818b7787ee10045bb4d4d8282250c27f89e90e52287485b436b86320e1401b84ff13d20dac04e8435221e42dc704823321fa07ec67fc23921f533e66ff80a11b811bce05889e9005637fc37086ed00fe48441fb86f2986b02c44f48945986a1eca279cf7513d230d225fc2531a9a4a5220ec0c501860c847238e4919f1072e37880a900a601cc1fb90df128a12fc0e58ff5221e10547798ff909e505160a2841c933f164c2cb899e8fdb07fc3f649e993d242da67dd11b22050dc6945837099f315c41bd49e993d23dd467c907d021649bc8144cf993d23dd4663cda9020527a602d89e899134c4c6fa4c29880a33e46134bf9884a4412379c6f322092fde30190fc973f111c1fb86f296ef47a48824b218c0243f2584c5551ac12a161cf83a70726440488681cb220527a65848117266a40a248fd0ad114f37bc83e481d9b6a36cc34b42158a4a022498a843904291ee60d094208df3164c79e4465a45e3084232464d8c9a0b4c2f39514854f07642f182a70f721ddc30686f88f4f1af42d48cfa8df320ac780450982be075c73f4507837e1be4284850b0a0e4c22284d41f0a121e9a3fdc233198d1de6339913e8a8f151c0d0891e8df306848a84569822e37621f5c1b9049e43a21f0c65309710d9e3298674854b26c4114ca3b01b2240a105c1e90af5082611b82391509049e8239013204a407c818881d2059024e3148d6303d2176404981d1280e155c1a7812725f2105409888a713ca180c3a6412780d21a041fa8c2900c5024e34081e907ee17640fb8093046a049c1048555042208dc11c8e0f08460f648f3927314224a1c4639307114e1de44f78435006e39dc7d5412781261a2431686290c4218ac2ec8635069a3804093822b23b64ec2093c681038e1054105806313ca229c300823f13dd024e3148d630d121a040f485d9024e08a404986f9038e38049d841278d1218a4310868103d217642aa8127044e383c211823323ce49cc4f788df045e4c1c42782310ff6163c3a88569054a4a62093c6291ac6049c03289e8824f07a42ec86291ac607dc1f581270d02155420d91e707b20f84590928700ca4c1c427875113ca0d9c50887fb054a109c5bb4b21847a02444f743e1a5f20f8404888a6824f1a042aa841b23ce4be49288de3047e049c11d8b211d2a3a747028dc71d2239142b480b11fd12c861f0812693d327a43d643e180ca0f821f5d2f9250649cc0319307109e229c3d689c9047e058c05789ef047616dc2188b210ff507a60f48f15058a453406080890bb2098a0f4c089058a14bc5fb852f1ac60b1478a914d01820fac63d809703d22e7a1f5c55507d606ca5fbcc73280d2e266208fa693a70b3c04489d30f06486c3b88c1d28ea3b0a4e9d30b0486453483981251ecd185e31c8616939f191c2f19506904302a46a246358c721574343863486bf03741af4815925604ac47947538b66401a2cac63f1f66165214cc65f0196001414c46a593a61a941ca838d1ec11a9686983a51ebd1a1605480ad20dd0f760dc93391c75091e4e781b683e31a9467f416d83e217b2001c01f00d20fa4123801f00d219fc3408023004a05b41ee85fb1aba08fc11c85750ea2018c427922917ee1d4c1198815114e524c3bc80030f590f760b68247003e01a431486210d02008c012882127620f748f38bf71422163c40a88c7070e1a12410c01f00d205b43fd89ef00ae091c453882100c6272411b8431109e4fc43d692bf032216dc91789e903ee2e22410c9ef0c521884340801f004600941ec91e717ee28442c78815118e17fc342c3850e9a2fe44f3416d848e) (q (ReplayFast.packedGroup 6 0x33e2073c0e70816441c85b8153221614142148101220602c41fb805d038a283c22383b9186a3dd20a9c10102a6440a080d0b701ce102c8838027205227a408090ad00e6058c0a1842700b202c42858d4482030404073841100ba391c72481e502aa1a5c28884f483cb040409c813b0036022c7d782f109f90406073840b220e03348808383084e42dc05883f7004e40a44f4910b03ca05a42828185088e050c3d990ad2516229c6cb40e782020ca402e8e4701ce3dd4708939f058a0cc428882d107e10cc627a832881cf039c88390b70a1627a40739107084e016419490b7004e40a41a390ad07da13f41f88023003e0cc42fb813f1c36023a1a3c07302c6050c4104329a16e039c88380b1004e40a44f4910b02d214149fb81e5819a440402e89e90e4e1b8c6758f7503ca561c88141e58e4607144f480cd22021c9c3718ceb1eea442c38581d5998e41f20e2c0cd22020e041c18a0f2205039e85b8aed00b9033601390290e3a3fd406681d5002903365fb805d804e40a406690ad017201747fa9109038a102c20791072202039c7ba80ad06521c0a073c1c500ba3fd420791010816441c1fb9109004e40a40739103132a1e443d9848a81cf071402e8ff501ce022401390292212103c88084710076102c883839707ee033485680b913d2079486f83571a8227c438483bb0f2e44342a1834686af009c8148329828642da0f2c1c500ba3fd407380890816441c97c8c1506d5039e013805d1fea071420791012052033485680b907ee102c88380e703ca022a073c02720524424238803b072e27a401f80491eea437c67586e10f1e215c1a3893b01cd071686481c5220201747fa808d03cb050485b80272052442406690ad017227a46a0870502c620641949106838b033402e8ff5004e49e43968e62819b01747fa81c5028204e409d80210036008c066808d01160fd4720841103ca0af411f82311bee462a0e2c357220e442402e8ff50e3a4404013902908e200ec1d1907d216e14340e243a3818e48d408482ed132d0d5e7248e4700ba3fd41ab910b08164424013902913d21c748f483ed2202440c18b90b708e20e14257435788160fb436690dd0046007c29d8155027e023c2ea8e1b0a2617dc27c405da212009c8148079006642dc051814b00ba00548858357215a46e48808471074641f46138c6487472ebca354357a16e009c814814b002a442405c83290e0a27d450e43298e4e1c3a02ec3d900ba009c814910913d2028c0b4814b0a0600540c28b110e4e44049458deb128901767ba80a100b9054e19483f523d20dfc29a84f509fa130c11b8fd880bb4424882802720523dd401689e900ba441c1d185010852017c36f86e90f321dfc22383f702a6442402e91070a023dd41d1842913d2009c814802d00be1ba43bf8b9e80bb44247ba805d08a2009c814802d13d20fdc20584071fea44041cf8cf903ab052c85b405da212009c8148f7513d20174224840722020e7c238895a80bb442401390291eea00b44f4805d0dbe1e648dc8153a20237ac080d1e92205029e86f81ff21fa01e45c34015802a11cc0a980150de63dd200ac473002a441c5098806808b08cc87e401580f2437c00a88e903fe08b487e4015a20e029c0139029006601f4377928b06ae443423981d5008a040400a89e900d20e041e283af216e4424881850d1c12109c1b68167122608fc87f435783aa380423941d5897a3dd423989e902a62002080c473220e009c814803313d2247c88483fd0646075437a8f7519f220041fb81f70aa212f4028810106ae15541eb4551804e40a401989e9220e11cc48f910907fa075437a8f75100207dc67c83f7291e12f402881010aa22fe487e81fb263e43ea5fcc5d1188112f603c84bd170f08b447446f588e64dcc1fe847306461bd41fb804506ae0f1c5c383ef0122508237ad1072206247c88480a7004e40a4019807f0dea1dfc245cd9b216d07561c581d522050ff648f910908e6441c0538027205200cc4f4910507fa01fc377870501ca2fe47ba953b08e627a401390290066441c884910507fa2fe47ba80a700fe1bd43bf8425088e122c72c937322052fe61d18cf8923f441c0538027205200cc4f4891f1eea2fe48828c2524212fe648f8f7508e62fe448486f3a16e441c3798472984f13fc27a491fa47611ce8838027205200cc4f49101184e1bbc382891f08e6039248fc027205202dc05c891e97f30eac50744bd9eea437c4f484bd21f92fde2038aed216d2ebe7ac92348e37102c38d8ff50dda01c4051954727e6440c02c910b175e05a498e4aed95da3dd41e5844e95db009c81480a915da1b943948bf70282052c86e8ff497ef11444f484ff0a1e06140b4910a95db02a40139029005a27a402f8381089d1c6e013902907ee102c9078ff48e1f009c814871b0e1e2fdc87e822d04622bb25fbc16316ee443c4f480af125e061487f823717ee44245fc910306520ec48f391f10a6a0de25fcc16300e6016421a813297ef13fc28184f522152dde4f48233047e43f449790fe96230c8c02283c127c528768dc9100928b551c881492f815e361a453c481114d201e88686030bfa43f4119910e8de304c47fa441d87723652209cceb26de201a1b5cbf72219072e018958e805727a41c083af1eea02b44a28036804f03b44a184ff13d2) (ReplayFast.packedGroup 6 0x31940e591d902823fd4240910306ee008c00f813d011a318c04540a782aa4a6a009d1090022440402e9105004e40a400480a7215a034403b842f02d2031c7ba8013019a51ac91a8a8d073a443415f940b02c1034602e910500ee00448808009085e05a40638f75004e40a4238831b13d20e041da84af220503367238e4908ee46ac881837706fa0cac2f891cc814f02e40a184c913ea02769ec8dd2808b002424081d4802300240139029002241f402280fb0af21b949168c2f1ee901162408cfa802301141c0801100ba4414004842f02d201dc4f48e47245a3dd402980a9013a42b4053910d01a2442488d80cd22060c7ca359235104238d427f84e525160dcc2b085b10cde343c22540d180a601748828009085e05a403b89e90a062082066d11b220601748828045245a3dd4054805307020044004842f02d201dc4f48821263a13fc9578efb07ee112a053c39519f502767ba8027205201748828009099231fa022c21f00ba44140048027205227a4029802d0152017c04c86de806700b4ac7927b0e5d004601390290282052ca2a8ff4801301748828009085a109488191070022446c8804011819a01748828009085a440c218910f00224424013902900663dd4016958f0dca1ca4370878f0dbe1b2404e847106360d041fb840107b63fd411c823321f62ddc87e81412386526486f4033819a01748828009085a440c21291070862443c0089109004e40a41da92fd220211c4009837d06ee24d433d8023221a31bc06581088027009c814910908e2017488289e920fa02dc09881cb1fe90046884838125fa44041ce80108013033400480130202441a009c013221e03348848009150a3dd40688013221e0334884800907020e141ce9103002324d48864009802243fc0b380cd221201748828077004e40a41768013221e011401980cd22120174882802720520154004805920fa440c053910726e6440423883f903c1029e02c91032212009c814911b076a440423888aa808b02bc02240338026443c00890ff02ce0334884805d220a01dc013902913d24a443d287910e4600cc7fa803f014e050404683f7046643f417c818909fe14340349107236a0f0488189952201029e0b3805d220a01dc3d2872300663fd4948879113d235144978d5309fe43f4883845328160f0488680e3220100ce0b38027205227a40a5892f0089004e00890ff02ce0334884805d220a01dc0139029002644040e28ff50066028c00a80a7043e014c10b40a78026440406691090702029c7ba839301cd029e0e28ff5002a009c81480a30026440400890ff02ce0334884805d220a01dc88d910300b20e4498e910d0dda49cc0538d0a838b004c88080cd2216391c72481c5070204048838b7d28aa10540f241c5802243fc0b380cd221201748828077004e40a40e282ed9eea014c01680a9042f48c4ac741c58026440400890ff019a44248858e471c924dcc8818059038a441c5be9455082a0f040f2c2c507ca144c22641c582ce0174882807713d202c4286936d1a8a1dfc01bc141006e398a009c01121fe059c066910900ba441403b8027205227a423880c71eea004c02a800900b241f488181cb1fea07140f083f9220e0ed445541e180ba441418d8027205200ec4f483410f261c1c0728141028651ac85641cb880235ca009c05d220a01dc0669109002243fc0b380c71eea009c8148013038a3fd4051840128ce4c720e2c3810261004e02e910500ee0334884801121fe059c0638f75004e40a42388335002602c405180af220e3fd487e803f2816089488680e30f1a1e645839103076a13c486f855f18d1038e02e91050636009c814847100760d141a0854307ee085c86f401380ba441403b8167018e3dd418d8027205211c401d89e925224c7473787050f224a94391834107ee10047fa803f1c224e7c0a081f7125e350487e801324c62eb487d40c780a60e7c0549231039500460669109046e43ec071910100223dd4029839f0152072c371954b02c60594856907d246a031c17681088023004411f910e8023038c0e282370462017488290fb0b6e440487e81e1079a49cc86f91c30e8a027c6e5801083c343f42ff910c81c7071410f81c5019a4424071839319f5038e0139029005a071411b90fb019a4424ac786e10dda038c7fa814b1a4608c487e40e38dc2215c36f86c90dc602a40139029005a014c11b90fb0592017488289e916fa515411f823103ee050488792eb21fa2eb4aa581e12386004c0b180e2838b441c11f910f04622c82080d10907020e5c1c5910101cf4bf488140cda21603340738101038a00543788908838b442c0738312820304048854015804e40a40a5801482a7028c05484631fe9040654580e789ea009c81480e7220200ec1c0805d220a0334881831f085a27a427f850f220e02c41fc8413088e3dd43d983cf25161e446d3910c81cf0e0402e9105019a440c18f842d00b2009c81489e9077a0f141e191071eea4434058802d00be13cc36f879906da244c11f90ff02ce552c67f40cd80ba44144f48d832202033488380e707723dd4613841281cf0ddc00f80cd220e360c8808a8b00d20e6c7ba40cd8a1e4d3a02ec0272052017485b80e71fea052c00a957301ce3fd485b80272052052c00a80cd220200ec02e89e915da0fdc38d8f7525da)))) (q (q (ReplayFast.packedGroup 6 0x4d442d684e5097a13cc19a84f520860a7ca1385f7099113d6479892d269a24aa279c4490d36491479d44e58d261a5433f82c512ae00aa264c5ad26a2112425786930cfe207c264829b2086130c10e881489931adc1ed44af8d6e19fca6e84af0e7a30f49a885ad0bb6207c01584c305360ba454844c38372424486590f32086042c07444bd8536205482144afa9ba1adc9a885ad1d660a7c14d84a985d2460ca134425aa5a043a0b1c2f11fc502f649b9186807700ec831405582c601cc02a909f1e9a4274212956a80ab058c0398055022202f47db8fb5063633f2245c3e7151511de66183a5073231c47994473a0d63d74086901a88c70d548c389332185114e2978b8888a3291c0d69288889b384c7c4444b83a2323a0a4c135029216042e984a9047e1722223c65329cd10c625886bb0b5219d473391ce885f0b14168441d8c1e104e06586628817190c1fec80f140d0dce14983e8811b02341b940db854a036c06e89a687c70a848c343db85e62a421d1c4b129550e764dd84dd15610e5e0488d2087230e043bd438b8b3618120a6d055191d0326064814c86e714b466b400b801641921b5ce990a710d9e1c0881a81ef193c07b43578b4632821a8c2f50d02000c63b434b859e2a4a15cc25b05710cc632182d3066102362d18f7903a202349174347857e54aa1a2c02f21264f42198c1ad0da90cae06591ca86530a4c48c43138d6a19443ae430591da3daa051c6730ba2028a17fc59705db198c40688130e921b5c138d19504e2464a16fc34b25a90a3e1219368843f004c16f42198bce165ca8742179aaa085677783891db9028605091f51bf507b6942847483cb196415e8b1883c30a7c4bc41d58d724daa0e6c5a306cd072e2588942838b05b400240d58892108c92280d482ab14b49d281430f75054e32884b8829b09ec082414b82163d220a1cc2b0ab104be298855c821307b4a6d41019466285c0d58a5c81f72f0c57140e98b76242a073c6970c3e0aca072c5e30bb60852053c15d0fc2029a071d39f1a55034632f8e811e3d03365bf8f1e818f06b49294047808e03040a880e8816f138c6d040a38a5a155c6c18cf6813f0b14044850918f5027631f86b10ad902362ec93d324ae33dc028934a80bb0b3c5bd403b9fa63d5201bc2d32a2900ae12781b90076017401b805f011a50dc0158099848a28da046c05f006e017401d81bf1429017e01b91a1298e017c122808b899e288202fc05f006e00ec02e8a3d286e288a02fc0370076093c045805f070200ec02e86411d0a3244215824f053e44cc2d683cf07860edc2b08f87225644b40178319039a0db202fc05d049e16cc02f408b853e16ec24d9130806f093c0da8037053e42f201bc037036a093c14f890b0232044c8179335210500de0da805d049e00dc2d6805f853e44ca01bc1b50076017433388170f1200dca6382ff049e158414f9133226216cc1e183b707920f3c895912d225e3e1c79584271ffa0c1408b8111205e0a3c8414037836a06e401b405d80763c34065859b008b29744858c61155d00ee51781b9267200de127802b853e4392013c6b905d60d4200ac6950d1a461440840138bce178c5724011846652c2004d0b7002200547fa80130012014c231400980120044883850501620174882842f02d201dc013902913d205346a2401380120044883850501620174882842f004e40a44f48381006e440c009910100760c6c1fc8413088e3dd43d983b90f2243848844013806e440c1c08011002a3fd400491070a0a05a4013902907560ebc8848f75006600ac00940378702004400a8ff50012441c28280b102d2017488289e9063e0114880805f221211dc83f879f25161ca43d980371aa5011602e9105063e002400891070a0a02c421789e907f2104c2238f750f660114945907e80bf0e0400880151fea00248838505016205a44f483c509e61c9c3d980370309004e0a08e62802300240b4805d220a009c81489e90022440401d801301160e041e583b11eea440c054805f0dc638d2045c01300224404004816900ba4414013902913d202340458ff50146100490780c70dde1bac37684e524da026404f80fb00a6440c83e841d1ee9022e00980110116440c05b940925d9022e04e808b002502de01390290022440401d800902d2017488289e902a638d494586e30199023604e808d00260174882801122020c6c013902900760024217816913d202dc7fa808b2206054c71a809f25161b8c95783e30672033602f913b008a3dd2045ce471c92022a05bc31b0802483c66583e281170ddc00f8023014e4fbc3478155027a3a8404540a7882e0f94047409f80ba4414004842f02d201dc02c815326390276046805d220a0044880831b0012009c81490ad0992374c390809f100a100419c8ff5025e118a046c02720520044880803b0012017488289e9011a42b405c814309920274072408d80260044880800902d201748828027205227a47238e4908a613fc0638ff5011a02a40578f7521fa00fc11293ed0432029a046c9e9004e40a402e9105001205a4008910108a613fc0638ff50026023483e9409016d031e2008d88816f13fc02e9105001210bc0b4807713d23dd40298821028251aa046c01308a6145427f802720520044880803b00ba4414004842f02d201dc4f48e47016e) (ReplayFast.packedGroup 6 0x816038807501ba081423f88a2894f51ec35d863710b213d443c84a71162134445e44f589b6133c45a8ec104062332279c9430d7e21ac31b8021096213cc27c82c314ea144443c887110660374267847f10e6136c43a820309e9144603b8e510a06378c4e4850d8e1a48a2281ce510c6e419c8d98503115a230445f88b11cfa0cec2ce94828a0701dc03a84db115222dc77b88b889f3250c43584f90a0a13cc2848d5709b6140a284c4dd108514169288de28a07137442344f9928621ac279888b107621e442480d908fe227c34184df1aae22c2279c4f310c1129e2e98ec11182129c45f44f390b2008425884dd03ee1afc27c882d058629d4279947b09b620e42e98ec10a0320fc253883c89f313740fb807100ea037410280dd099e11fc26d84f5108a2134423868305762d5a27ac02109620b0c53a84f3119a0b0c35f8ec1116913ce03a8de325c6213a253c07100ea39f43a39434892b254430f8e408917234426788c288ff3b84a1d44118a820fb632f802a8667465c9548e60863b36ac6cc86011b6d08a68d5831c82fb27ec61b817d1955087e66189a283eb4cbc11541d987da17320c7c33316d503a606d80e882034c5c18a40c59b3a367c34b40c380420a6a05bce071be9024e0ca8fd480ab0ddc1bf85a70ff9013e27280ec808f03b497d8c21284a024c8d940218af6461c23f802109321244545849529ba3452010c047181e0082023c4db004300848c3847f242a28e45298a9904a6193c07a845516961f0c24284e31d9a2a7a010c6370d7a08a425391b3004206e416180f1242a11fc0838f05230e013c06180b7018a040407a9079210228840c79071230e07f47f3926f082e011c20c84111e9a257482f90970d0a00bc02a4101837229845268a170202076487140c5846e08b468640b78d7a18dc1018aae8043250c05b921508fe461c161810704521af431b84a72366013c061947f004219aca6e8de7092e49bc4878a8a809f034c5f2924502c1008623f8455094e08a427981f5009e0082061c1b9201a4094060c0f50201008690a86bd0cea13cc16180f1020e3c148c38637021e51fc0778021018a030c4c380c10a7e4c6c2d38571082e106424541f58d7a18dc114921508fe041c8c382031a1e290c52e8ecd17ca138c57b404f8d7a19d48c3804f043e250a027c6bd045219d427a85af0ac2021400f801d09e6013c5048f050d7a18dc25391b303ea2a2c23f8455045206e490a82c3020e461c4a18ecd06ee23ec9c1895309c62f9c264810101f607f45a392a889eb53744a144f3858613969228d2a894f279c86d806484530b0c35e8ec10f4e08a223fcaa9099e2ae21a4d29d27450c7615d91e318be0ada186c95712850c269228091045508a653a89e6843f0b0c90a8de702b654b48d5810e816f087c90a8a33043e23e490a892104520c7410f8309043e28f418e821f182e03d452585e71476115424884db09aa29043f780b714710c265458a3d01ea0d9424c8d052136495482642a3a84a4bea10fc31d0452087c19a830d06120d2427182a3043e1af48e7847f0b522af4274892315a511fe35e91cf1242087c8df8e01061a0a8c18e82290b224a543b086d71eee10e43f98a8a86930c7415193771046486c186822925290c3635e91cf242a0d242d48a5d242a1af418e82a3239e295c10f85e7066a164433c863b0a4632342fa87d50fae467c3db87f728864f3430382c908fe090c3b6830d05763ea21a4d21504520c7410f8921237e250c5288cb701da4e3452b4309991a51343ef42a3863a1af48e783090b52305c33c822905462b8c10f83350b22188431b8349277228c48d9894c8693461c4e08ae3252e4a746464309928608a465b830901da40fa184cc1706110a8e60b921514c5087e60b92150692087caab8bdd196e129a10fc6bd239e0a8c2d4821e85470d2490a8a5d06920c7411486bd242a13cc15184e5020113ce1608101162d139635e86790c4248546ab8943196e27521a4c31d0d7a473c33c83490b52250c65b8f5704a6139462d8a210c3627da272c4dd1366115426d864b135e186ca0144c991c6245c1cf839322210d2635e86790c46189c31291cf0c6e472410fc31d0452248460b84c9069213c404b80690466087c020904486931af449084c90cf2188c278834889932a2c1be86ce869320442ae431d928632dc4908fb1196e248450084d3197d08a61a4831d04510d260b189b1063b250c18e8cb709ba269a18ec0dd230d058e65b894281ab000c5d540c79e3e031c4a184890cbe260c4b185d7069e51b406a40c7958206b4063846d099e1b4492940c79a2a149426481ad02c60c741a486410cc6031c8d7880d066a06843f484828693039465c431d9552058c0d686410cc6202c8cf831d286e2dd44e78940863b0c744e78b2882c706b40b183490936461a1a4cb73286e2c9a0b1cb490cb2250c26484890d6e0d240448cc90412058c9aa44c98992126c48244c99366137455444c38b36165c4ef80f519e512f66678cd2895f267c4ce859b15cd009e35b867f004e186432c86510536041c2579351097a46cc26144af804e19442d6402788921adc28f84af09621adc30f867f0c622e149a885ad004e13948214027853e132401380bd1e420c42272d0912196042c8c344c984f20a6a257d4dd0cfe12bc3498aad0d2a)) (q (ReplayFast.packedGroup 6 0x72c010432b8ca22c3c4bc430fa8822892186d20312850b9615f947a85c70034122844323324f849fa80b1087611ba0fecb4b0ec61c543e187bd0ad507ee0fd81fd03fe39b20fdce2103f638920c1cc4512d207f487241659a324bea020c2c115061af496c92dd00424e24311848900820c3c164818305c61f940489407230e41842c9816485c713c4a03877a83074e2496c86210042041c0c184b11aae461c2319067039d060e16086bd2712041c18782c9062a0104010848925ba2a0c0c18165230d060e11780090aca461c11f8ba682cb297c5748abf15aa03d45d084e90c2a1f1a020d389020e42440fb82f721960594171924500ca400c01480412086042c0c142e3a712041c5059186855b178457542ab83420342109cc091e3d039e4c18cf48137192498240779b5a346c08a8d8480eb0224633407381a6027a01bc695083214f49de400d801a00dc4068073082619044314073806e2034006885b0c86281a038c5ff239500de038809b00ee003410980370b8a0b8a01bc07700e6068403882131ab61e84156809b001a197c03a82e50cc600dc85f84bc806f039c121830d0bbe225401b88c480eb2d5403b407381360034039847f243601d44459359112901d6038809b243601dc00685c50656104c8cd889080e701d43b8921b01ce01cc15582a92876221223fc47f099e01c490d8077042613cc2e29359113101d603a841288ff133c04d921b001a13cc469935906562262156c07100ee0ab45aa8212855b133c26d88b48557221c9ac889280eb1dc490d807300ea183c1558267110d026e3b8807708fe01c404d88b1055a227c2458be9117d122e006809b08fe22c409580cb00e2205c3c4888b001a38bc245409b88fe01c440b87892436133c04d84950342129c27984dd04da45f442544a7899e22d224ac4cf116a133c466848b80ee003407382131bc204aa04dc4cf00e222d403b8be9042501c6430850d00e2026c073447f89b62182186c0770baa07ac63e407780ee0c3445c84db11810c36186800d035a11fa03bc30d001a06b403b847f892a39f203bc00d01ce0bdc00c807300ee122c47084a711ae1adc27c88cf101a1dc43e58505119211fca4844a7801a06b41868a47286e220425384d910a1129e00681ad061a141c073448b801a039c17b801900e60cac40687cb00ee122a186c30d10d112563f5880f09e90c36186800d01ce0bdc00c850110dd0c36186886709f220343b8800d00ea12546418504892b125431c830d10ce13e44068749001a039c03880751d1a320c4409433057a1cf446b84d909ae21440f488b8892b0c34433800d00ea320c46d430d89f22034186800d01ce0bdc00c82ef04250c3627c880d0a221fa475385df1f72250a073c00d01ce281c006863f10ce18f432080e710be0b940658667018e50ac46542e5801a190c320889685c70cac43742ada876222a109c77109e60ab4a1d8212855b1dc444f943b09e5084e26788a081cf20343b8885f001a140c0028213055a0b8c79786b903ee50cc25382c111b6223ca1d88a305ca07ac07342e3901a084c156800d000a202c8cf8771061a226c46d88dd0c86144c45181eb0a12132c16482e3092a022446a84d7116d132e34f94430995144e03980751ce5142642684dd117d132e2ef944510cd114e0f58be908a50c3610984a71e52250a156c2c1001a00143f4807700ea16f42df95331d4e184430988670bbe0ab446e830d0d7e236426b88bb03d21364429430d894e4ab2156c7cb0ee201cc03b80750d72195c99f86af09c60b2417284cb055a2282109c00d000a20343f4877100e601dc03a830d0b7a54cc75388670bbe084c44d887f11ba3b8c35c86572852228a109c7e91d4e177c03a953310ce01dc2df86130b7a3c7c284886f0ee21ae439986570d5e0b241728c3b0425142644188790e661422186c30d0a23230426788ce861b01cc414830c8a1b133c43e430d90b20034002880d0ee250ec18688cd11423c7c15d8b5712850c3626784d31e3e174c45f8639061a2122281c50310bd1416523943b1149129e34084a70a09140e406850310b220343b8943b10ba05b443445038fd2140475385df284e231426788d28a03003403b80751cf20caa27cc00d035a13d6063866689e72234267888a88ff138c743400d801a11fc26984dd1179122e4678ee7119111fe42584cf1091084e42284dd113d0036245800d12850836122864c840b19547b1409b80ea1d2474640958bb24f4a019c083026a356c2c08c40801b18dc0a08095001a026c039807700ea13fc35d82051ca20b1425391b328f6083410984f5215e054481590bb09e611fc893851f0702046401981851f061c9c1e0870513ea4482106c6370d76394425391b3041a0fc47ef420d80e201dc27a82c51ca2129ca3d820d1ffe07dc27f8141046e40143ab8fec89e71aec72884a709e513d672884a70c6e1aec8d983f089e712c428144a780ee01c46f184a70a1a35e2253c089094e08dc1f88062894f378c03b8075094d081603b8075040a378c97184a79f8e39ea102c4f3040911fe227927c840b081415f886108fe133c446447f894e0374267847f1141129e0388075106e20cc41a943b0eea1bec74642058d7618dc42c84a710c2136c102883310723b0459e84f4840b037423f8873113a3b0410244f58a02) (q (ReplayFast.packedGroup 6 0xb7c19281550c7227fc4bd91d50506032c3a6865f053e0dac8c342b98b4a032c2ec83970e9a14b416f8213064a0cbc0a180e7101a486c0d092e702aa51b431c865f057212ec4bd91d5050630c48c3894706d7277479484b6865f055417b9076850b13c4037855c8287250c78f915d065e0b240a185a504ee0a14296865b01963da448091a514950a1619785d722ba050c2d282770592032c4c88f6882870cbc296865b0196197c4a4836b04ee050c225950b04fa12e48b54143a2ba0cbc1b582770592032c0a18a47289e13b20a1c52d0c72196c34085d11abe050c55182851bbd0dae8ae832f059214b432d80cb28da055413e85870bbe468c276432f8f1651b413b85d722ba14b432d80e71016467c06581a503d22cac61f832f148e24041b589910f510dae51f84eb099e2dca197cd6b2a32090c5cb830f09d62fc2073c4910196199c21e84130c82197c197896328da039a197c491083a032c33380c709163e94209843d0c8218ec62485f30d0218e4768836b050a0cba248c4130196199c31f89768917104c06586670c7e19042458ced093e32ca245c43d0196199c57e80cb0cce031c20e85f30cbe12747e7946d099510f621e80cb0cce031c20e8d912a6110f6065866708261904307860d087a529c134443d8ec21f442a2846d1551107606591cb12c2104a192cd631e3d091e9ac81e5099e2e6a100c1f7061e133ca4641d98586255c0ad92e1048d01260d0841d0ff21d2c065865f03ee1744297827103b20124aab931f0402050c2d88a090be629f411b8fb883b3032c0d0841d0e961fe413881a10ba21a0431c841d104a250c192908f0bbe15ec4ab8a8703b2474412d82bf293d0c960fb81a1128617443408639263e4c84026857b12ae3d640ecc0cb150e4c9453240498196068420e87f9211e177c30284390c0e14bc2e886810c7207dc32c8c212aae01242aa94f10649012629785d1087a48bc61081d9084601245b5828b1b224512100c1a103ee075c98f932100a2080411c9426883b4804407841d04cd08060fb8201232a45145b28c3088cf133c5b140eb8c7203aa1fcc2810d9d0036006882087df00346a243ab801a3f6a0b9c00d02e50dd600690a0826700340994343801a428a18dc00d2ad50c360068ed684bf003491341db801a4fe20d9c00d24c905562d2865b061a0554065848a82ab097c18d85a51d6a14b431c865b06ea160c5c781db0ba250840d9815483b716940ed946d291e458c1a191670a5a0fbc1d5855722b21a341fc8b5b154d0fbe2d281db22d619ec5618ab50922461a1a1c5a528da0e042968541076a0ea47ce8ca1254245649c0937b20050c6e2d2852d0cb6074c2c341db83b6097e2d2852d08cd076e2d284d70bbe14b475a946d0c72196c1ba8583093200248b381db018e174412f943c83b70e042a0826f22d60eac1dc8d5f22b23e741f7803122c60c6c1fc86670686204c3ca87970dae076c37491dd0c0d135e29682130b4a51b41c085410cb645bc2c3941101220dd424c8f9d22ce10ac265916b0756357c8ac823507de00c4a0a880922c5132e7a380c689330ec41d4916b1abe031a237c65b0a5a096c34186392879119e0e98c78888717ec9f385c688333d045e8430b847608bc185435f98ae30e4621433b86761ed2194c6730db10c4e1948ac905d22b4420c915d120e2b2c1af819907022b441be82e90832166453d8ab909320d94189824f061e110a189ca3f0d6a19fc1468313136a29ac06c875f183a0b243ad94810e2e138c4cc44438ef245021afcad105d2106419582c905de241c51f8ad114f62aac535825516960d7c3c1830f05f51066568865129c625fc2d18907157206642448a3f08322962174ca3f120e2b440108a0908860ba452c44438332122455c841984a6193c07a8aab08aa2d2c3e1848706ca2b2a174c29305d20caa194c32915550d7e8db8a270af50ca6194835f08322b421afc19915a216741af82f7061e066419e859d15a22aec8d0854a86bf2dd42218b2886530ca453d8aab230e28fc0108489033246841af432994f62aac5688329230e29640cc833d0b3a1504568802103320e0433f81071aae0d5484480f51571118e252835e8887091454a8f3d0f0641720eac02129c50666568846f099606640ea894283cb4d6423341d5947e19fc35b81d515160a340f080cf03421b440f2421d8cc6203490d92e7299507960d68663101a486c97389e309be300a0f0c0cd04263c7c29883f51a25075635b85d91ec90666568844308de132c0cc8a3f1516250c0ea86b70af6079400c842f0c3a2d320eac6d103aa166c331880d0ee2486c7e181a103c229ac60e80d3013e15ea0f0cad103aa27dc2cd821d15a2196435b82f3025a08f40f0421d8d6e0064231829d092610ba0eacc95089232f426e821d141906664a181d5147e3cbc0cc86d1000a2aac859898e83ab09340ea44cb95a2110c567446f95a2110c2378ace894f0afc39e448ba8da326a237cad108de122c51244959b721972245c443151600ac0d6830f1e3e51b424a81a1019a122a24ad46d0dfe29ec176848b959a41d4565446f95a228fc2218ad108de15ec3998f1e88ff4b9c95e8b9c88df2b3c56491a11f85118e68e8018888728fc54591871556037426a8ac729d60e8c5658ac9162e468420cc4db09ba2a7451389b48397) (ReplayFast.packedGroup 6 0x91422e865f0b2212f429c8fa503860b2424a4123811604ac2cd8663024620320d1cb2716e642a465841538c721744253408b801e054c35b82ef0d5e177c07388130dae032c15486070346022c18741a3834615ec0a982bf01ce032c35b82a9001e19fca1b898d14ee30c42678ec103dd054e0a98d910346039c406921b01960aa434c820f183a095410e827503322d1459484a308d6257c0638b4284eb0aa406580e702a6068c6c8820f043a09542678b3104ea031c597427581ce20343f480cb27fa1304988421d8d6e003c4c6896f14ed083e35b800f0bd6263453b84cf17e507be07380cb0552388c62641a381ce032c35b82a9001e068c26781e595122d8a0d1c00f034629da0a9c2a907d9048e3c58c95152a048a068c00f14ee263459440cf89723dca007c00f0f16003c06780d10ca2083a068c00f019e1964068812b099e2e2a068c63b0ca2195c15489430d6e033c0f7800f0cfe3a04068828d0349034623381a1099e2e3417f8af4801f07bc06789430d6e196432b86510c7618640078f1f02a6034456e821d03ca068474041e584ea165c55f81e5197509d6330880d03cb486c26781e4843b1224964833681a303440a981ef1e3e250c00780cf0c46087419b834f18124aac5b2421d8cb2250c067800f0552054c068863b13b2094c1fe8c61290e4ebc33287850ff2068406f880b03c206b43b38eb911e212ac17180d681a3250c0a981ef1e3e003c06786b70cae18ec311867f051a2fa406882cb0342133c10e41539e3e003c32c812b1892003c32c8f1f02562d6400780cf091e186432c894303de3c7c35b812b02a64f0c40b8789101a1dc42da9487050609d456e909504ef4814625872a84eb033c0078f1f0cb204ac7a941538552133c6264047992a136c26781ab1645003e3288c9b001e07bc4a186232362011c82d834f18122d949908c850d4e47aa023c943001e07bc32886b70cb2195c3118619230e054c08385d11d020a1414d80470b9d003e15586510cae2b9c13a8a8b001e4714067837d097209da13ac0cf0d3209d2155c651158509d61c0827484ef12348c641ef8cb2091c0f74275899e0662123c2a9003107be32880cf03de083e2678b9083df1944067865903de133c5ec41ef8ca2033c0f784cf19d107be328865715ce0ab412986510cae2b9c5cc80cf0c761a6426781991a1216641b28526819f194455a80cf1e3d0616331880d10261d2490d86d70309033e06782a9128607bc32c8a7700321adc32b863b0c4618641928663101a204c3a4921b0dae083c56e82ab030b061497382468353198c406921b03522bcc2308b0b252a481401c872a8353198c40b878910161f0440986d7101a1dc462593e1233209d45ae8c07180a2fec22293af035211641b28c65090d083e4a181ef0552194431d86230cae0c94067865914ee006435b820f0342078433188130dae23c48cc84391ea1083e331880d10261d2436b8185257a27620c2c27115e5033e4a181ef0d6e196432b86510c7619fc0fb828d04ee0aa400c85b505c224940688297001206840c28663101a486c4fb91b1019e083c2d8911d03be4d6451d4185803203448588597030909de4a1867f0d6e07bc14686510ae507be3288ab506522eec32c82a90c7607bc332880d065200644a186b70cae18642bd832f085e2a2c2cf8277152a1e2a13bc929165d07be32c82a90032250c35b861906d615ec217832f08c22a2c0f78276865f0ca44a186b70cb20aa400c857b0c3210bc31d869907020cbc0cc8663101a486c268878b2a461d021b5c32919290cbe32b865109790ca632c812b155d0c962c885970b42416c63542e18c46189c72086a91c350b36194882e830731140c18ff11ff90b2e2c8905b1f750aa615489428573304c2678c0a85530bac32f857b081215ec16186b90951099633f826507e90a0e07093ae843f461c0a18a8a8403412c79a83a5209d061652f8a81157e29bc4a181a1129e4d6490d878305960bf405782530eb61d9c3278e612586465c68880f709fe08040c2872725a64a8a100d3590eb64b0c0a382a883a751dc6f2843705a6094c3c487650db60bec17e935923e602bc0b481da836716a49014155a4a614942dc414b8c8a179c2c985230fa21f6c6f693d10ad902762f386990b26148c137841d013a51bc10c92df16f6204c9e887db0dae4b4c9e6950d084e02cc0d94143843e24dc35283a5071a052c79a40e399b63c7a063c65b018e038c32f829f03a611ba071c1552859031e063888901c6050406381430a5a196c07388170f12204c36b880d2436032c78f85d71db64b9c60e81a10aba250c15c82831516080453d84ff130a4f84122919923260bec058843b0bbe0b241668fb9156e21b416fc0dd07dd08064a188170f12133c1008a7726162f3c5c1428381c63c7c0f4808b05050ae690d8c1d01a61dc41618b5718ce103c5a88b948507038c78f81e91449038e0a180e314d226c426980e7101a486c60e80d912e1038e26e84cf1369031e063832f0a5a084c2d2946d0286038c341825b08ca469a0aac25b05c20aec15a40e381ce203490d81a125ce05544a380e282ab4b9c5f784db17d9038e073880d243606840658c2104ce4bec8c3860f29860684973918704da239c4f082c301c6056c6f78936818f0ae406385a5019617641cb874d0a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x34b207cc01101fe3a8c6aa80651c7602ac76580f9007a18e4349868b0c6e3864188810102361b9c3ac86f703ee00aa08dcd0500c104360088ea31d964e4411a8e828203059c0088ea301563bbc02d8061061a1b9c21a87591e3a4e4411c8e8281ff18e431b85ac81fb0474055863702ce0be438c818914ee050427f849f09b605f201ec2831a7e00f469440f98c7218dc8e080f9077e16aa07cc0651c763b2c77780c59aaa00bc0088ea30c721a4c34586911c32059c062842d1dfa515c19184071afe4d5c07f881c818b35540088ea301560ab41a14065818a019205ad4fb2a2101de55a84dd050d01960328077016a164400886390c3a1864345863726a215ec2c5823b01f20a7a05fc639041d02d605a8077042e019400886390c6e0ec46a78e9f1db202ac70f86e70eb203f46d68e5d25f6059472f80bf03ee375c12582f7053a09bc3f88e1481fb00c41c086390c6e4d442b080fd1bae04348c340fd80223a7c07e81071cbe09bc13b40b5a30e02d41598d1b0232349205ac6390546461c08e811b1b1501f614c898280ef085c349868b0d2201dc1d983b11aaa3c4403e881d25f602fc6ed8115230d01f610b807707660ec47888d550236461a03bc21707021a4c345869104b201dc76e8eef00620c6403e80b5103903f600886390d261a440ca823501e7462c0dc40b59c32045c8c3407d80223a8c05586391cba05940768e6525f607dc0a08ffb016a1b849d386ed1d0601f41088d7e80ef085c1c08065002218e430f86930d1618dc1e494250b5a1584165829b053e4bec137807702020a2c27e407781e611e4170807701fa36ba170c10d01fa541478742cb8c720a8c31b863900ca16b42b0821707020b2c6d18d8500620a6c0088d9904de0a0413b8d92859718dc31c8065284a085c1e480110d261a2c14f82cb24820c42165cdd71b9a11c408d890284b3085c31c8d431aaa0f24a128d4f04b2040c68f42b38c720a8a12cc63908fa529c1518d1a842f2a2ca4a82170c7207d6647837680cb019475480c580a2004431c86930d2206e46478e2b06ba10540fa4065802218e430e86190c6e323c7448d370062019475985b30b5a0ecc1e483810ac23aac75880c50012163c7fd941d0dbe10b492f8ead254639c42e084491e7103160088e8901561a4c3458691047a096475b80c5086a046c70b4277aa923fea032c6370c722a5c4a18449035a2b8455a833f154d00460328010842b16cc783405b80b609dc10a42b1874e0e7c76e4283806200bc7164217842e09de13b93df1a8509de1c383951a7d0196032949484eb18e431b8a9684b301340dd422f8c6e1702032c6930af613942bd822f00ca34a48c382771bf10196008857b230e3c7c141806504b209d2141c68b0c6e122496484a084eb18e48674259849a525c26794e0849b28ec2678a3e80cb096478a8e151a9e01940888dd6845f1a4ca528c7280cb1a4c6f78df28023004403281ad1d65019600886370536032c70c822f0c6e0a6c13786390d261a2c348828102064cd4732801b284a20740328e3b1aaa02a42b4422f9bb609d48c3422d88923c7a008c2830c3a186431b822f049a004414f822c84ef09dc08b93351b1d0ab6349868b0d22355470c8117022220749938dda8557032c14d42898b164d42143c637137d0a0e31c861d0c3218dc10e801126a109de31c8117022236141518dbe84eb1a4c34586910222042c6aa926f103908b630e86190c3e1a4c34586370d2208c41168c4104660a2415986af1236306c767421d8c7218dc1ee420f8c6e4d42103d3391b1d07ce7838d5503e62a2a100c639148507cea6491bf07363b720f3c1e71882306207bcb3b23a62812057c2d304a609a490d878305fa137416987690f06208c90380f705f6379405784ef07dd07c615e845283df1a0c172414b8a46179c93083270e222c144118825104e02bc0a5850b0fae1f6439c93a3279a1dfc201946483cb091464941e18bce3cf20d4c0f5228e264c5d441a38bc604b20c2c2cf172905869e581d282a7185c4a14149857e05840ad8079026a3a3410381d703424eb40f8412d8fd62094a5087c882470b144e940e1814a07fc12540d198463cdc100408b826a160415f85d11e3e15740a4834d03e60ac45fe4047928615ec023808b01a21a4430f82f3058a19fc35b828d001e1abc54882390466522408140d1808e19fc2bd86b7011645746c8828d001e207c04586b70552197c09682f3047a0a1a045c57b008e022c35b8247085e0aa468e867f051a197c14e849281171adc123842f0552347433f828d0cbe0a74257810709863722023c57b0552003c04581230da20614331880d2436054c06881a301c206a45a093590256011a0d4c2a90da2198c35b90a9131a31320d1c6b703c903461548123030a1b4433186b701a1054e35b8ba5131a2c0a070c6990332128c123815305521b44331880d243611fc2a088170f121dc42da8dc501c2068c58682771629068e35b898d14f5061634c85a10331048e0d1808b048e07bc26781230a5e06142c8859719be0c942bf41858a82022c1548a77048e16d42bd81410d6e13fc0078663030a2034405898d041e06843b8876715fe07840d4833283df022c3208643099e2eda0d1c08b048e15ec0a984cf0247022c12386b70552003c53b81a30c82048c5de8b2d16f2) (ReplayFast.packedGroup 6 0x1e643ac92ef01c23bd4a2b8d7a807b18dc31c8077006206e402d80590ac200d403c85770b6600f41c080811dc901e6a648f24807b00f42b086390c3a186431b85850b660e043008ef1014a3b7a03bc05b00b200d42be85831e0e180478e403180b6016401a803100cb35546a585770c023562018c05b00b200d40188ee51dde15dc3008ef08063016c02c8561006a00443498691006215dc78394c915160f4c032822b1c76515c0178ffb00ee3bf2018c05b0ac200d431c861d0c3218dc2c285b3070201e404080931dbe00c4052c62f0f461ba47fd40938c02016a040c011296e18dc7858ed507563abc14d827d05023b140b88dd480f30044349869100ca08aca2b80791c6e3bd401791d71ff501e63008e3d1dfe00bc7fd807785b61eba02dc011006a158402c8d331d4615f474985771d4a3a6c03b8d6d00b638940088d33005e00d474d8e93071e2a2c056856100f20f0c7478e4d0c5d01e601a80111d3634cc749838f15160f4474f94571d2e0c7c0c4407780223a8c74d80ad00b63894017838f151618e434986370d2201e411593391e3e0fdc21183c31d3e01dc11a81fa80ef020493f86ef09360dc202dc0110c7218dc03281bb012606e474780291ada07dc05b40598022016469980351d360e9454585910bfa3a942c183d700b618dc008829b053e12dc065827d172e01da02dc0111d1201662c88561006a01642ff86031e16160c772839515160f4c02d806580a206ea02dc011296e18e434986370d2238dc0178e551dea515c6bd822b03fe3dec99c4059806a180c6a5403580ca00d402d80590156353c05280b48157016c01a805900ca00440558e9f1c4a3a3c05fc543016b18e431b8dce815702d431b80ab045a1702055c0b50702019402c803d015600d403086df24be016c05f85ff047a3c4a05fc06500b638e401a86390c6e397c9a8856126bd016601a80b5075201642c8861d0c3208f42c280be816b09d401a405b806a18e431b805b152d029669485431a7d017e31c861d0c3218dc02f405b876200d42c886390c3a186431b805b00bf16149a8405b876208f402cc0350b2218e430e86190c6e0a2201ac0590702016c1e48d5500ca0ef401e80111d463fec36f8799006a18dc02f850f096d017e1d883c91dde0ef476e831907023c5c21980b506d9016e02c80650c7218dc02d8f111c720ecc05285ac80b7016c02c803500ca031407e80f9077e00f4086838102021b7c3cc925f01fe0e049af805f1c9e0c641b68435047e39a2086c23b00690406ac780111ff6380a07fc3811c6238b418c836d086a08fc71e40f9870200447518e3b015600bc07c40fd818a016c02c8381006a019400883b307523a8c71d803d015603e607c8060818b016c02c8381006a019400886930d161a442b080c507660ea488b8ea3007a02ac03086e10f1e48e41bf8efd003e0c5ca3f881d08e20d041fb84011afe488c04740679c76004475180671afd03160628035016b08ec11f80b4818b158407f405b80b208b41178d4e80b3019431c863700b216cc6aa8e3b1e22046c0b24059951600d403280110c721a4c34586370d2201642d98ea31c763864062805b2af203f49a08c2f02222074759932b1bb503f62b080f98dbe497c9af823b1cc903160088ea30c720d5420a82ad07ee1fb46bf40598c7218dc2d98d54806b00d402c8d550792525202cc03501f2004430e861900b203141c083b10792162c75180ab0dfa1b9c3ac810d1c310316a4a8eb300221a4c34586372651017e9af8e5280b300d403286390c6e116c71d403581f2158403280110c6e03f401a838100b238946948e3b1c6238e41df803d1c5a0c6402f86df0f32497c977941b06da38cc23e84351b7e38f42bb8e1d04ee4a8c2e0826f1c4211242e1936080bf00447fd8e2480b3017c01a8d55077e34fc07c80fd1a86004405283810ac2019421c86390c3a1864349868b00b2163c696810126be1ce43d18deb283611ec56c8449062234942fc91f7123a0d7a02ccd43077e34fc18c80591a760e042b085771ab210d41b6928b002234cc0be81331a49017e01a838101fa004431c86930d1618dc01780c51d263afc05580610dce1d641888e0d1822017a062c035023a0efc0628eca823b00bc02980f901fa00d405283810ac200441ea811d1d763a3c05580610dbe497c9af8e4f0aee3b7c21a83751c15047618c811d031300bc1c085610022062436f879924be0db49af84351c8615dc752418987020044ac78e02823b0c6401783810ac210e430c868b0c6e02ac03086df0f32497c6f5836d06de10d423d91f726be04742bb86af12fa2bba08ec0110c3a1864349868b0b1e392c2fc83111bfa0be454340a5870215840088f111a9e3a7c77483bf005e02ac76c806106321b7c3cc925f06da10d4789857726be397a01ac0fd00ca18e431b8a8b023a00d42d98f10806b2a2c03280110c7205946998d3b1a8601641c28d3f06aa101c20a83f71a8e345c2168035014a07fc0ee817d82ce34920b2ca8b002218e434986370d220e7c1c98ed31d260d5420a822b1aea07fc1b3411d9a5238c41c98e3881fb019407e86390c6e0ecc2d940fd9aaa3c4408d822f1c7600bc0088ea301560e0403086e50e52112471d802f00223a8c76586930d160c4407e8e1882372a2c97e82b0820334fc6a18d291e86)) (q (ReplayFast.packedGroup 6 0x376ca82881c8023005c01880110d220f34017924508463c7a008c0310052007400b80110c721a4c34586370d22013c01683b501220c24a5c802b26a23acc40e8e3b1b6203a45cb94fc805b007400886390c6e00b43498017009e491400e80110d2218e430e86190b0e37bc083809102be0c741408e27045603a2017c031003a005c00886390c6e0f1c1d783c1297200b69a8804c805318e431b802d0b6600b4014801d002e18e430e86190c6e0f3c1dd85ad0b1e0204758402d803a00440168035005e3c4a01ac0170796007402c801d002e0ee402f402d8c6e12e431c8637007900a631c8637005a00a401a803d952e3c4201ad495005300740168f1300223a7c00b8035079a00a201ac02d003a3c4c008802f9d3e17fc788402d805a007400b86390c6e00bc01a94b9007a4d4400e80598022013678e8ea30c023c1a01ec50f1bb900d600b83cf292900be00b8637077212e2016c017005a37c40178017005a375c78785ef1e2200747898ee929720162017c017005a0f34018402d802e18e431b8035005a00bc01e801d002e18e431b83b91dde52e49a84035803a0d8401a94b9009a3c4c6eb8f0f1e2201662408563157d013631b84b70d16147201ec637097100d600b86390c6e00b4017c3cf0b6500b600e80111e263a7c014c6011e05007600b8091005a034c014801d0c6e23cc00b8637248a319c14f402d802e1a4c027869100221a4c016822b005218e431b8206805b491400b4029808e177c01484e3005e00d4360802d11e900d600e8637055500be017803180da005a017c02f003a00b40768dad0c7201f4017802d01da36b401484e3008e177c00b86930d161a4440e86c1079a147c666402f802e0f2c1e7802f005a03b2017c0110d161a443498d991b56180c40e402d802e1a4c27240299286005c345851d1be2146a00ec0170c7200747578029151600b41cc838d1d52307c755402d805218e431b8f7c80530074757801700523acc1dd83cf078e3aac7588ea9230e1e6c9228d7080530044744801d0c063aba00ec017003a0f3475983c11d520f2c7588091017e389a00ec6390c6e1d4a00bc031006a004431c8637007a158400b801d1a6639b472194b72546497c36f80290702322c2d98ea28053004431c86fd00c23894014802d284a03bc6cc401d8c6e005c01e8561006200d400886390d261a4401781b9284a07dc8c5801d03160134a5b805b1cb60724969925f0eaa1b7c12582f700b20e04645821480b70044a5b86910d2618e40dc918b003a07dca1285610d16180c02d806505ee019c030802d01de364c40e831d1f7a15d46d240678dce1d64125406580b618dc34880110d2618e40dc918b03160074a12856100b21b7c92f81c9053e002202dc6390c6e0e042d9903480b3018401680ef2a05013600b869100221a4c31c802f0372462c0c582270c6e00f42b08031006a352c69686030c0207246aa8d590e7216cc2ba87a30702019a00bc059264200d40cb8e2b00a201340148639037207dc01e80310c6e016c00b8d4b1a2e34fc30186011bea10146aa8d591a0e15d46a140178d22108c31c80171af63b546d589330702053c05040178ac2180c30080171dba393c76f8fbd0aea3b4a00bc561002e1b7c37087990dda18bc6fa8d7f1b0215d46ba405b80223a6c6998d6d1d1e322400b405980ca00440178e250062390c0c68d33006a52dc31b803d0ac218e42d983811bd21bf2017c637006200f42b08035002218e4349869100b600bc6a58d2d0c0618049af8d551ab21ce42d980590aea1e8c1c0822b00cf350c977862f2a2500be01e86370062016c2b08035002218e43498691296e00bc72d86030c02399473485b300b215d41c0822b1ca61bf436f87990f5e18bc72b94571c9d00be01e863700b600bc2b080350c724d7c398925f0dda1b7c7fd83811916024c2d98f0700ce005c66c8edc80b7158401880351a52387471b8fbd0c0618047188e3b0aea38f202cc03d0ac218e431b85b30702016c0188035002201dc6998e2500b2390a03bc5910ac2180403b8d291c3a38f47de85751c6101de05986390c6e4ce402380fb23461b04214817503b634b4017831a80b700c401a801100b5019601e80310c3a186411c858680b7352c72d8e3700b352dc16c935e807b00c401a80110c7218dc2d693511aaa3a8c7838e650c023c740f98381047218dc31c93510b5a3c1c0088ea30c023c74a5b86930d161a44741803d032201640d0805b15ce2b846f687df0eca01941378d31005a0a8c40e40658c6e29240088ea329ee0bdc97386c280b718dc31c85ad26a23a0c01e80470bf616d495481df25be4af41004059807a004475186390d2618dc3488e3b044606c499c8345005609bc0024031806a004431c86930c6e1a440e180310b5a4d4411a8ea31e0e00f402c8e3b04464ce45158a290c02165202cc0110c721a4c348819501e500f631c81f7037200447518e3b03f23a0a018c05b00b200d4032805900ee024c018805b006a01e401e4093806a18e431b83810b66532203cc6390372158403c85df0aee3c1c777821d1c76109c0238f1f005e03ec1fb92250dba34ba03cca8b0c6e18e401582f70372158430e86190b0a0f0c03c86011c7a3c4c017933901263bc424792248127525c51d408185020a6a03ccee51c6e00bc7fd86df0dce) (q (ReplayFast.packedGroup 6 0x2a2c03580050552015c049cbe11342318466a4057800a12b41548085101a486c02b800b099e2ef49d780d3128600440028bbd05860aa4042880d0ee21afc0ad812525b60ae49a38c950ba606b466840579256015c94a86c6810b3b247f2407b802200dc4ab4079899e002a03acf1f0022254435f82c10bb601d48d9808917fe2cfc97081bd231101ae0028a4280af2de494a8bbc802f174411e80168017015c0058a7a809b10fc8aa400b9556136c4a18a9d00220134010857b091201ec35e806b15160ba434c800b040654245c58bd3197a33944c78bcb04a6522c06e80f503fa4a52005c2c314ea1af4365807900220c0c266800b0602105c351407980222e5c26680d509fa021418382251ac901ae2bd804d00f601e40358093296a250c16186bd1d82419c6714093959200442bd804d00f601e403582930d7a52d41618093062a086c4a1406b86e6436c0354093837246840268079052638a42bd82c3002a03c2048c091050901f61628a7480f701344a184b1004201e653d8057947e555c02b405b8b322a2a02bc04d12861aec02d807900ae53ac545807b00fa168c0e68b5b0146027a03dc0571286461c02d807b01260b4c0528a8f28f9029602686bb197a07345ad82451672028c660405780b601e403d809300ae32fc1068bb880af016c03c805714b1027e03d809f1951015e8c380dd012651f425f875b00ae467c05794770bce339a02dc07b03ee024c8c382f7009a15040d589430d7602ac05680dd08c609b4545876109621f4402d80a50caa480c0dc830f049e1644873846d272902b603d8093197e179c37c40ab809a01ec0d5918729d62a2c2318aaa80b7016ca4e40a58a8201ec049817f03c22f5203ec07917a501ee4a18a25014a01f4545801100f601e402686bb0af610bc049857b159a1cd42ce85e301ca095c54e407d809a029403d84b1131615ec162809300fa0b24167820514d501f6052807b009a1954901859129d60e0403c826f0126052c565407b80f6013417b81070962461c14a87e500fa0f34150407da4fa013203dc011009a1aec2bd82c501261a6417b80ab00fa46cc101807b05ea29d43a8407d802202ac02686bb0af610bc545809300fa0b4c5d987e317ad01f6545809300fa2ecc5eb8bc70b3a10fc323880280fb024c8c380ad035201f2056ccad09b6327a055c011009a1aec2bd842f0126461c6818bd303523392052c01101261a6417b804d0af6150403c89430d76029414681e90bb210c47508350814b250c27f91870a8201e4049887b16062ca406e80af166d027e1c0804d0af61d04a8481d1173a3de45ea85990f99024e0498ad081231a5453a4079813e28942bd807903d2024203cc943013e2d0403c8c950af60b1402686bb13a600f4609409f9286013435d857b01262b44564809f0b22168c56586450bce271c0f287f70fea29ac3f4919f057e096c0f795090bd2174403e409f809a1aec32a81b303ee15ec55c8aab0c8e46dca848b2b14d62b2c2f381e48127250c34c80798626013203bc2c91f59013604980a515922b3c03c8ad10c7a01dc04f804d0032039c40986d7101a1fa40d680ab015a05545b740ad813e013452340ab959e01e4568863d00ee027c049804d0032039c40687e90fae06b42bd8369148d01e604f8093159e01dc026801901ce20343f487d7035a15ec34c8199148e01e45c581a10a4a4cdc3e2833509062dba04fcacf008e01345668077009a2b3c00c80e7101e15ec04982c515a218f404f80ab035a35ac1248ac9012615ec567804d035a2b446b582430c7a01dc00c80e71016467c78088130dae47b421c9519096605d421481f7101a1fa40df81a702aa1f2445993ea815731346278bf30bc6096c096409f959e2b4431e80770af6024c162804d0032039c40986d7101a1fa43b8921b035a4b9c60e81850342034c6268c4f013e05546194093809a01dc1878acf008e2b4447e8acc80f311445c540339ab6349c019402d859e00b4a39404d80ee2b3c03c8a5914f6190c51f840b104a013419893cb28ee074c2ff81c080f301e45648093014b15ec050c1e91e3d024e5128f1f159e01dc01c807714f500e601580e710261b5c4068749019609c40d0803880f301dc2a0802b00f206842bd80bb01232a7426d8aaa80f328fc7e18ace80ef2b3c03c800505522b4403b8a251eb628fa03bc011159e01e41548ad10af6020456681c512a229ac5678079000a039c406877101960aa4568857b147e01dc98081a101a6027c2954081800a032c0728f1e80f315ec564815300f101f66298cc080f32b3c1548ad1035a15ec16189430d7e30b45664077959e0aa45688a3f264a29aa033c243087212ca032d1cb1016467c40986d70c7a3c0447e91ed267a0b5c12f40618586291c0d6819d0d7e30b202fc43f1515016e3ad919f18aa379202cc33d1515013e2d48655240501360238ad0807b00446314039818e3a0201ac5e325121f4c0964033803207ac2ea82bd056e2d5439d803313ed00c6134802f8eb6486c8cf878316d21a7a016c63d26024c9436a803903f21caa014c597190d00762cb801d25521974139876b0bfe486200ecd690ede1ddc2ff882b23a1005e11a943e8023005c349804f00221a2c01486371279004600880310052007400b86390d261a2c31b8691079a0ed4a5c93511dde) (ReplayFast.packedGroup 6 0x8f44e6829102d6097412d80ed0d66050428f8b6716fa08cc545811509a200ea043c4d32805015604993b7182e008404a808702aa043402a80a3052a008c00f827901de1c5c49a8575004d021e04a8c170042112404c808706f902660108011012602543fd84491516113400584cf246d0256049804b0042004400586510d7602640e683a315160df41278caf089a02bc04a40a38ca219fc051805481331aec28f93b7230e02641d995971b2a51fc2124099801600440108095182e093c14a86510cfe1aec06a8a8b088e364407f80110126012c010800b230e093c04a84191e7e03ac0d5809881d7134455040d581261134025865119920824057c0af01aa03ac0fc90f5072643da075d11f07262f9a06ac0af073e0e245f381f921f102be06a80af03f23e141c28f8081ab3db40fc8f7e815f3dbc1c28f70812b134450f409396be4eda028c13f1eb204e2025d27d276e49cc00880210372093c1d18a8b0aaa48bc35d81cd06f2113461086510cfe040c02591d501a9012e08788f6802319fc35d804b0126025460b80110e2e08ec1188021046e090414a401180a2054c0258095276e19fc35d815d0d5603dc1d185d9051a153c2aa80ad1726305c328867f089e108400880af01d609ec09940f7812a4edc07b85f90b5d03de0259425191e194433f80f723aa03f207bc0510096025422494250206054c005810f04c2134c07b415d812a1aec28d405180a20254025810d191e015206dc0db29fd015635d8054821b1aec0e683a306f9014604a815302aa012c0288095276e15540de86510cfe04320aac3e707a22a2a0a9c04b012a4edc939927c812b012c25884f1012a053e28786ac8293041c14a918e812b12c40a4837d25fa025402584b103ea0526025867f0ca204342588a8b00161aec049814f058a03b416681490aaa034426782a4829f19fc02586bb0126194408684b115164ab4166814986aa01441ad85db1791049e10f8a8b0ce64f1c0e794fe80971fec02540e18ce6463a025c04b01c2088207bc4d111d5038611b953c81070ddc166404b810612c454581310ca219fc09380ed0096038407b820b12fe45746c8839101fe02f207bc67301ee0bcc19540f7820e052a025c083024e12c409886bb029203dc025835523de176464081030ce6052e0e7918681ef2a2c328867f059a0df47e280f702010526258844e824f12c4098867f0d760a345138355089e046e2588a8b0ca219fc08d915d0bf21c5c50482f1052a040436c411b951616bc1be882e8107008460b8083010f457414a40838d7633240438651041231ec33f811b02220fc4041828d276e305c01085af24fa0ecc33f80ff02960a5208dc087058a19446648209182e008408d94db0529046e35d8087010619fc14686511992082463d93b702362d9c2d7411b8ca219fca75915d023503de15e8c6c810f332401086510d76491428f945521ba08240a4838107ca02b4227808701da03dc8ae94e281ef04ec1c093b7182e00841be814f020e0fe413f826f099203dc0a9918701b6049c4f9869c82a71a64796918707be036c80a414f870200841be86bb29c6052e0c783da82931aec010851f0ca24edc9228c170cfe2a2c2d48295088e11246c887ab01fe04ce0879186825b05641ad813e807725d479f841912d61d5c01d836312a60e4c791411592ea10644b5875721aa41b408a8f5e824b1c5c11b908e80e74b9c60e81a100e500460088264823b00440ec411b80220d62088c011085d0436008819a820300444b340ff8022207a07ec01102ed03ee00882d081f3004459e40f38022255a078c0111709038e008820281c3004489440d580223522062c011126102fe008873c816f00448d940b5802235f2059c011130d02be0089536815b004475040ab80224fb2052c01123bd028e008832c813f0044206409380223542045c0110d2d021647389e101ba272a02bcfc9146900ce02b80330af6250c0088019048e3c7c2eb89570c561884314862d001618d45ed8497099e071c6f3806305ba360c11f86332002163a02bc00b099e295402b8033035a002c26780931016467c4068771243615ec4a18f1f0bae14bc07180970c2e29dca3b8de50bbe138c8478ed103ae101c207851d214a311c34780d302ba4a540458b5c80af00cc0d68a8b0016133c04988170f1220343b8921b0e923c7c2bd81e9008e015c59a8b81178a3714321894301a6185c53b8c4b010a091460682c90291024e02391cb1f16198a035c0472419015e0238b8126b22f12026ca4f05da285a019c06b1516015c32f812b06aa00cc251833d012500ce545806b0b3e02948e5880b233e20343b887d70c7a04ac02b809f003201340518b53176217549b281bf069606840198b9a809b197c545806b0b3e02948e5880b0ece203490d812b06aa015c14e809f128613fc2bd814101560cec5b6844f009902ae169863d26b24a540d78ba90daa27e465340a580d604ac0238a8b0b3e276c333880d29b2486c26d8bb512da51f45b840a3808e2d4c5e28b4f15fd027e545806b00ae29dc19e84a30cbe04ac1aa8093853a3e3a042c5a1232101ae02b8a8b095a01ac00584cf16f101ae023808510161d9c406921b00d6027c0498bbd18ba29da04fc085102e202c8cf893f02c22552049c047010a203490d947d16b101ae023809280af)))) (q (q (ReplayFast.packedGroup 6 0x4c0453b846b1cd614840638213219900664a1801701ce205c3c4880b233e20343b8921b0196197c00c824511fa00e4538401d81ce205c3c4880b233e20343b8921b0196286c5188a19003302649734017802e00647a589428033005c00c81a5003a0aa47d4802d005227da016ca8b006616840d08267257a1d949798a6280530aa4a368be3035a036c90f401d800a00b200cc017000a00740fb8029028201a400c8ad28053007400b89430d0600944fb401d802e001400e8943005200b60228a4280530aec3418b5713ed007600b8943000a007402286bf2a123c7a00ec2a9000a290c525861700c1006600b82a905ee0064034851910ca296c56d81ad00ca2b5a00cc01705520bdc4e08841135200640d68065137900662ec81f0802f007402e804d003a028400b89a71352102c412804713820cc40b09477102e01c200bc04d003a006432f8297008e3e8c2da8005002e28cc0148a4d035a00b2014cbe913a9005e0fb85b505a600a40188a45002e0024954805715f22f3202bc5df012a015a018c2d304a6102c018878516010136035804d13b206940238077246e0cc455b407784a601dc51889a505a6037c0184077848a0cc48fc406b81ae013600e804d00bb28dc5278a7700ba2a2c01985a10881017600c80cd03421f74a43404d803a006402e8a17048a011c52a8a630c7a086452f806b151600cc2d081a1009901aea36845e80bb09340a080471706102c412878504a60b4c1988de528ee00c4a9282fd049248dc21b816910aa0b7a00ec019000a197c5218ad314ba00ac129800514fe15ec32185b503ee0b1408886b715c6024c1699333005e007429a826714da06840f585d51882088a002c0791f4201740438b490b6a0014023806b03ee29dc5d88c9d0c86166c8e589270bce203440585df192e1dc43b38ff70666300202ec079008e01ac0438fa1193a01dc600809d1932178c02e89f7010229da04ec09d0bbe029204ecfa100d6011c64e809d192e021c03b8c0101ce20343b8944503ae029c6b48b6c814f021c7d0806b00ee30040238c9d059e29dc03a89f6814b021c7d0806b00ee30040238c9d115e039c405919f10261b5c06581f700ba2dec9ce838b2a1e05d412f4077808e327404e8c970c7a039c4078087057a096c0d18c990f6201dc7fb40a3983a26aa035c0a30256039c40680870bb601ac04480a504b63c54069858d034231d45ff813504c5029609580e7101a021c03580a30ee2486c0398eda80d7036c09580e7101a486c0518c1d010e176c4a1806b299a029406280d6814b021c2ed812b01ce203490d80a304d2032c128858d0342307440b878910261b5ca668d670016134c26781811405028e0d280a30256039c40687d70196021c2ed82c50112151c29081e6814704ac06580e7101a1f5c5239337066a11440d087e9010e149424188130dae176c02381810bc9027e16180f8810f104400280e71016467c40687e90fae032c13782a905ee021c04f852525122f0c31e85e31a021f2478082af02ea064c36984c70015027e0438a2d001610440028f1f0ba61a04065809f010e250c07981bf09a6270a04fc877010e104400282a9178618f42dd816d143228545f58a20810f027c2088943000a032c073880d152a1f5c78f808708a21a042e980f30349021e2a08411000a3c7c06580e7101a2a544a182a91786178c52386810ba6002c0798086813f027c208800501ce032c4068a950552292a04fc411000a039c405919f10261b5c9ce84e3071610e42088d65128502660a082cf260251cc761818524424c2c05c816f0d1e138c38f851b0e86122448691c2812b190c8cb876f0ee617fca1840318c7a00c490f4093a396202c8cf8161102d020e19c8a8a80eb250c034c0a100e90146173829a8077133c55a403789620082013c2bd29b500962ed80a48023009c2588a8b0076014403482cd00d2014401b8027007612c4008837d06ee3654012801f28fe020c0db8357151602f48c3893308ee11ca041c02709620ddca3f8d9501c201a60138055896201b2028c011006e49e402a8037004e12c467091ef00a2056202ac027096200dc8f7810319c2360c01d923b024d00de013803b0962004435d87fb006e01546c18ec7259a01a420f86950bae34f41ad81030106337454585530125020e54582f3052a0252034c055006e0044328867f0d761c0404f90b917260bac1634055806e009c01d84b11516004435d80550846106c94d809880ab2a2c32886950ba631b409d8055141e0fd400f8069059901560768a8b028a131400f8082806f009c01d84b1006e015434a85d714ea046a04cca0f0599015601b8027007612c4545841b0846283c09882cc806f194402a82090cfe01ec01b80bf03de02640ab871d0b961aec013803b096201543288011259a360c10487fb1516002c0a482f3065619cc06886a5230e045c2678a21291a2acc7938a688133009c01b81ef0cfe00ec2588651083e138419185f701320494096409996662c4c29780b2812b06e4076830501d24f1a049c0ed0286241202ac03b0d761472025c695014d00ee0a7802783aa01549db802706420eb41bb4027982e4edc02a86510cfe0bcc38b803b266a040c07880c90036008c2a6856f016a009c1ae403b85e61c5c9db80551c02012c008800b0ca21aec27f9187021e) (ReplayFast.packedGroup 6 0x1af455b8a5515522a64324929500be1d843ad89f70dae467c3b386170a522acc0048a668007001401b800f00420004339801109fe01e40018293002a122435e801d1d8200642eb82bb000e461c39f8ab714aa2ac4534811f0bce051c04d401d800a0084000867300060094006c005037200dc0078079002a461c5108aaf035600b40028037004200043398293204e49542a48e74800f001401080010ce6000ca3d8b2501e653a48c3800500020a4c00a89ab1352270400382d500e500262f1807080030204002804702c603b40068015230e000400e80370616002401c8041208601842b3903906fe008c0a681052046007c060900880c326ec56a817b14bd00e60028001003a00dc023816301da015c01083b700ea40e200ec005008e058c076800d004201b400e8f3100c640e401c839c800300140b180ed001a0084a5a938900c201b40008f31207a018c021407589f6041c82084812011018e6e89579206e014c81e40479552058c8b4400d82c653bc0028163002a01d46788001001a018c96e859101da40f402f807b00b213749dc89a5008e26ba03dc00519e201d4000800d02c603b481e805f00c62a64023800502c603b43898015037224ec8114075800a003403192dd0b221c4c6788163002a03b403a805909ba40dc9dc89a5008e0d5203ac005230e058c07694b5001a041c39f900880c7001438981631ead003600781631dd60052000c00502c600844a1800f0a1e03b46f8800d04de018c0148001026e052a000c00502c603b400780211be23cc4a2a883100024064054850f208205a427f82f720222bec58f818720121c94376807f07ee47bc0814063a082283c1bb903b004604f49e4800a801b001401089431be2058c076800f1b3e003401495790ca60402006c943000a058c076800f0042143c820911b207210cca2a901902d237c479884ff020e04ec0e78afb0019005600a878a806700e481c4015800a008435e81a50586018447c84b514ea32dc33982930006041c760807b002a00cc4b940618396001200cc061000a00647bc4061811a001202bc0050022250a023c00501da355c036809280873cc402b90388067001451d82c30d7a01640418a431d8228e200ac02d1485001e00280210ce619b42448293136226a44db89a704a6004490189c11366192407a845516961c543b487c3024214a4243848513560d8402484e300664162001c00500421a0c33f800b000612c427b800701da010c4f693070efa005409488f48087001400392510c424b6434380ed0042000c314938907960f1492285570846363402391e524b2500c02140478d02018c36283f2800f1a2427280052712000c083800b0cfe008425884f713da1e7404287ad02161df4a3f91db258a001a001c06d0e9a025403a800300c2237c02388c716fa2f6a04ac0ed0127036c3be4003800a18a434393890c424b64049855706c2000c344807514ea06e450883d9175647943e74093800a360c010406180c21d32047ca7507d102160428b1b1335021627580848117133c4a5408980263f74574408797be02aa042c4e713010206007894280ef149403b8605243a1fdc1ff8ef880ef100c1fd407383ae3e62032c0651f26015c8a9406580ca014c7ca4029805240da038c69f0c120b24147406f82264312035c2450f121d3c9639194803348bc00c4005800a002a00fc37f1a72008c00f855a80a33e7c8ad805d22c100fe291826a803b007482140299e62017481c401d803a40dc8df9039009201bc798401d808e0df481c4015810a461a007c0db01a61afc63382c300d2056c007851d002a1a1c97192832452018c00d808f089208c4098811d27e10056069800f0d7e319c28e80f3082e005401b844e802b461c00e80dd0051003e06982c302b6319c00780151bde49148c3805118a1005616186bf006e29d401f83e9002900fe01b82c3007e143c53a815b1bde08fc339866d047614dc1be821e801f1afc161831101a6056c65a80f309fa003c652403f85861afc035831118ce379c161815b196a03cc112803f230e37bc087406b85ce030c65b4015802a022a030c8df00c22792033c4b907c219da032c383151501861c68a8a80bb0e245454057871e2a2a029c39b151501361d28a8a80930e545454047870e2a2a022c3a1151500ee2528a8a80730d9454540338bda08a2018d45d226e3c02016c59d151500ae1698a56800b001401d4029800a292200ec005156900662eb834d025d0036029800c800b555c00240178146269a002c57b002e001432f89430032290c00e8a7f0056325416280e7102e1e2440986d7101a1dc490d80cb000a01cc04485db14da02fc571802915be47b403388fc80533f4490b87b0803b001400c8943002e032c15482c30d7e2b8c78f809f185a2b7a00cc943002e006400586170d7e0b0c15480cb099e2acc6168ab68033028478f8943002e011c00c82bf04b600741a7844911fe00a42eb855d025e14cc1a34029821206da00ec017018e197c2d88017019622240674019802e039c40b87891e9e250c00b80e7101a486c00e8019034201249738a7114ca29cc6dd88fc8033005c4a180e7003a050440b878910261b5c406921b01960064543886d14e646649f091932a4a307421580b102ce0b7c4ac40198bae005c073880b0196197c31e801914ca)) (q (ReplayFast.packedGroup 6 0x145c184db155e00ac559400394a62a845528a9b04b6000a005c943000a2e0c005808b099e13440398123153100264a180051706000400a80690bb20024056801d09ba269c03889ab137623bc2f38c58801300040348047002a044404f85fb011227bc2788e3e800300048c340038c8e00d2000c00100ae093406e800d00f600244a18093001e000c05c802500fe288400f95091a29007e0398a6912b209541538f1b0f722aca007c001049a037468a8001049a03740698f1500390026000824d01ba003a001c00911c90006126800100f201ca000c079004e00040018a2114d22744488400392860064013801f00f6024c01485d90bb6000a014c00112860064013801f00f6024c02b801d155229a4050807d058a191c60e808d005e1d32000c9430032009c00f807b000200a405f801c805301fc01e80930bb2000e54c8aaf00be0102000c25b00f6024c05c8025000602fc15f85d100020b2417d87830f02486c3f4919f04d2184c30780311565000e0048002804b02e4557893b005a02c200fc057176e275c3238029017e00cc57f8039178217442e98bbd1762007c0128403277100e601989d7017e01fc2da80390bae33ba01cc9d7177a038c2ee403393ae1a0c03f803d013e02545d88bbd1782007c015c5e300ed00a604d8b9b1f3230740eb875b2436467c3c1869f1e02510c48885df17822efca228afe804f015c5c1402183d6009a00dc46b08d20d24134401984de0032000c2b500010056040800080270114000400380062712007c057156d003601080008013000407680b50042036c00491871286007426e89a7001a024c048804f0b2226ec01f89b8801b00040fb8055048a007426e803b20620114819805b001a26ec29689f729a2175c551835325760262006c03b03ee13744dc89a72806016422b81ec801301cc26e80708003015c0008943014e16440428083230e2e0c007806d0b5e0fa400480db013e015400980dd156201cc51080b90bce0032009ca45002a28542f38245001b2c743c340098002250c04280831706003c03683e9014e16bc0048019001a067ca3f87e7012e0dec2fd801300a1006602a8001014e02140418f31205e018c02480330179002600083e91286029c042808300fe176414680ed1e62018c0218029001215542a6850f0886515448a9446801f02148c3808300fe028c0078019155e290c06e801b058a023c05b8ca2803700040538085010601540598e8b205e1524006947f1f0e44ac02e83772259006603f80a3001e00040538591010a020c03c8a3b007210e402f8a990032006c02a80b912764392007c01d22d2021400080db01da020c053800f2046007403f848908aa3d5c02c84db09ba11d44d794030f7e00f43b280168003041c000401b9e2a078c9cd8323166500666b781b88003250c0009186801f13c46478b0906ee00a2000c085001e020c03f806726c600040e7400f8002036c042808300da021400080ed000a4064041837d2072402402180291e62314400480a911f225942879455208220c42408019127205cc25f4001810a020c036800100360022000c001010a461c0028b830a1e2fd47cd80a5001d006e0008085230e0fa40418005003602bc7c889eb009a014c8a7800d2291006e000918f033e51fc5fe801b0095003e015801880030014000800e80970214041947f16260ddc0324001800a01bc15f80bf010a13f48c38b8307d2020c00083e51f36012c62881350016054411b92fb09d6060c51140859286021c04280ab020e0f8a024ca2b048a0122052c4eb0015021e0528942802301fc28d40018002021a002c0110009013e0278004817f07bc00240bd80022fc205cc001246d02d60008e66816700040da40b180020faa057c00116c102ae5af8004814f27f400240a593160012051cb5b000902860008f44813f419c002409d80021cda04dc0011589026692b8004812b39440024093a4060012048d4eb00090236a3d8004810b19f4002408389620012040c671000901fe35d800480f719540024075800229fa039c00114ed01c600089ac80df000417a40698b460012030c5a700090156000824e8093000454040478b520012022c6730009008e0008005008e250c004801d052a2abc0278023049e48dc02a86732286016c558852d01223e340248045227a4bf489c4055800200140238943155e002473386bb039a19d428b8ab10b222bc2011c0050d76008c1464047800a250c126800900421954020c0050d7600e42c89203005900e600e80370fee2a5451081111566178c0728077153100de000801d0c1647b491b81111565009600080050d7629dc00f802515fe452c8cc402593ae04440128bc0803f00140168593003d00962f189d701ca01dc5d8402380fa2792010c0010529007ea758bbe803b000c4d84019800229e200ac001146d003e00286bb0d4500260049186801b2c4c4c480050cd21534059400980123e5c86281170b124cd481e40099286001402a800522ca262c004903d24aa01bc845400982324312003d4dd0009000e51d80ed230e250c4fb8001000a036453b817900221aec55b8ba314d200f41279237202d00064a1800500f200040108673001e00dc001800706aa002403480ed12662abc016904880130034003d187000a000c03c8037001e00040088293002a) (q (ReplayFast.packedGroup 3 0x2400580791532017c22780228017082c00181a10002164403c801d155e02ec007400980ae0004030804700120224006800a801f015c5c1801d01ca2aca006c0071285002e2c8807915322abc03b8ab2801300240008015022227da004c003034200340108001008e018402b8b83230e164405d801d01b6002426e89bb1356005c322852304aa1d6c00d86d2801301d45368ba31371000e00c805700f2000a002c6a10c8e288a001c9431706000c000801500261644039801d14aa02e45108a3b1e3629a415f825b00d61ffc01b84390a3d000e4a180051706000400a8591001209340058edb057a00f407d80031286) (ReplayFast.packedGroup 2 0x49a000400a80571706002478f800300d201e4039801d14422ac4a8486450bce079453440038002000c02b80091e3e001c8c390cf170600540098591035624ec02c80dd09aa137477690212806209400880e309c602740024007808e002c003893a80172abc003c4d5000e4082004c0571706)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34752 : (runProg 6 (evenMask 217) (s34752,get4 s34752 0) p34752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h76 h80 h84 h87 h90 h106 h107 h109 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s34752 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,Z6988,(R u1 Z4 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5016 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1931,(R Z5532 u106 106),Z1931,Z1931⟩,⟨(R u56 Z2888 56),(R Z6304 u80 80),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z270,Z4239,Z7234,Z270⟩,⟨Z1375,(R (R Z5122 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2207,(R Z5686 u109 109),Z2207,Z2207⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6484,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z4757 u20 20) u76 76) u84 84),(R Z7589 u28 28),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1633,(R Z5213 u107 107),Z1633,Z1633⟩,⟨Z2459,(R Z5822 u109 109),Z2459,Z2459⟩,⟨Z3390,Z6672,Z3390,Z3390⟩⟩,⟨⟨Z777,(R (R Z4869 u76 76) u107 107),Z7801,Z777⟩,⟨Z1818,(R (R Z5381 u90 90) u106 106),Z1818,Z1818⟩,⟨Z2656,Z6098,Z2656,Z2656⟩,⟨Z3614,Z6822,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R Z7080 u80 80),(R u65 Z31 65)⟩,⟨Z1123,(R (R (R Z5063 u20 20) u84 84) u106 106),Z1123,Z1123⟩,⟨(R Z1975 u110 110),Z5580,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2954 121),Z6354,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4391 u109 109),Z7287,(R u7 Z335 7)⟩,⟨Z1447,(R (R Z5142 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2255,(R Z5725 u109 109),Z2255,Z2255⟩,⟨(R (R Z3234 u61 61) u64 64),Z6524,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4782 u76 76),Z7661,(R Z570 u28 28)⟩,⟨(R u65 Z1689 65),(R Z5258 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z5964,Z2507,Z2507⟩,⟨Z3449,Z6713,Z3449,Z3449⟩⟩,⟨⟨Z864,(R Z4893 u76 76),Z864,Z864⟩,⟨Z1834,Z5431,Z1834,Z1834⟩,⟨(R u56 Z2683 56),Z6136,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3649,Z6848,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4049 u20 20) u84 84),(R Z7134 u28 28),(R u65 Z63 65)⟩,⟨(R u87 Z1177 87),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u56 Z2044 56),(R Z5615 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3021 57),Z6404,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4575 u106 106),(R (R Z7444 u28 28) u80 80),(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2300 46),(R (R Z5764 u106 106) u109 109),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R Z3315 u120 120),Z6576,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z652,(R Z4811 u76 76),Z7716,Z652⟩,⟨Z1734,(R Z5286 u109 109),Z1734,Z1734⟩,⟨Z2560,Z6000,Z2560,Z2560⟩,⟨Z3522,Z6753,Z3522,Z3522⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4920 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1857,(R Z5469 u106 106),Z1857,Z1857⟩,⟨Z2757,Z6180,Z2757,Z2757⟩,⟨Z3716,Z6885,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7188 u80 80),(R Z164 u20 20)⟩,⟨(R u121 Z1279 121),(R (R Z5098 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),Z5656,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6436,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z460,Z4719,(R Z7502 u28 28),Z460⟩,⟨Z1580,(R (R Z5181 u20 20) u84 84),Z1580,Z1580⟩,⟨(R u46 Z2370 46),(R Z5788 u106 106),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3352,Z6628,Z3352,Z3352⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4845 u76 76),(R Z7753 u28 28),(R (R Z704 u80 80) u110 110)⟩,⟨Z1765,(R (R Z5342 u90 90) u106 106),Z1765,Z1765⟩,⟨Z2613,Z6036,Z2613,Z2613⟩,⟨Z3568,(R Z6788 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R Z1047 u23 23),(R Z4969 u106 106),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1888,Z5498,Z1888,Z1888⟩,⟨(R u56 Z2826 56),Z6240,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3784,Z6903,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R Z7043 u28 28),(R u1 Z9 1)⟩,⟨Z1103,(R (R Z5021 u107 107) u109 109),Z1103,Z1103⟩,⟨Z1953,(R Z5544 u106 106),Z1953,Z1953⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z6316 u80 80),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z293,(R (R Z4273 u90 90) u106 106),(R Z7249 u28 28),Z293⟩,⟨Z1389,(R (R Z5127 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2242,Z5698,Z2242,Z2242⟩,⟨(R u126 Z3199 126),(R Z6494 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z7593 u28 28),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1650,Z5222,Z1650,Z1650⟩,⟨(R u46 Z2467 46),(R Z5833 u109 109),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3420,Z6684,Z3420,Z3420⟩⟩,⟨⟨Z783,(R (R Z4874 u76 76) u107 107),Z7823,Z783⟩,⟨Z1822,(R (R Z5390 u90 90) u109 109),Z1822,Z1822⟩,⟨Z2662,Z6108,Z2662,Z2662⟩,⟨Z3619,Z6831,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3885,(R Z7097 u28 28),Z35⟩,⟨Z1127,(R (R Z5067 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u7 Z1986 7),(R Z5588 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),(R Z6364 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4471,(R Z7300 u80 80),(R u7 Z339 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2259,(R Z5731 u109 109),Z2259,Z2259⟩,⟨Z3255,(R Z6538 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z609,(R (R Z4792 u76 76) u90 90),(R Z7688 u28 28),Z609⟩,⟨(R u65 Z1698 65),(R (R Z5269 u106 106) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2524 57),Z5974,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3472,Z6720,Z3472,Z3472⟩⟩,⟨⟨Z881,(R (R Z4906 u20 20) u84 84),Z881,Z881⟩,⟨Z1845,Z5441,Z1845,Z1845⟩,⟨Z2706,Z6148,Z2706,Z2706⟩,⟨Z3665,Z6858,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4083 u106 106),Z7150,(R u65 Z67 65)⟩,⟨(R u56 Z1202 56),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2067,(R Z5623 u107 107),Z2067,Z2067⟩,⟨(R u57 Z3031 57),(R Z6412 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4607 u107 107),(R (R Z7450 u28 28) u80 80),(R u65 Z427 65)⟩,⟨Z1553,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1553,Z1553⟩,⟨Z2310,(R Z5770 u106 106),Z2310,Z2310⟩,⟨Z3322,Z6592,Z3322,Z3322⟩⟩,⟨⟨Z657,(R (R Z4817 u76 76) u107 107),(R Z7733 u28 28),Z657⟩,⟨Z1739,(R Z5291 u109 109),Z1739,Z1739⟩,⟨(R (R Z2585 u54 54) u58 58),Z6008,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3528,Z6757,Z3528,Z3528⟩⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z4933,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1861,(R Z5474 u107 107),Z1861,Z1861⟩,⟨Z2767,(R Z6194 u28 28),Z2767,Z2767⟩,⟨Z3725,Z6889,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z4175 u20 20) u84 84),(R Z7193 u80 80),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5105 u20 20) u84 84) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2141 46),(R Z5666 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3105,Z6446,Z3105,Z3105⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4739 u76 76),Z7520,(R (R Z487 u76 76) u90 90)⟩,⟨Z1586,(R (R Z5186 u20 20) u84 84),Z1586,Z1586⟩,⟨Z2407,(R (R Z5794 u107 107) u109 109),Z2407,Z2407⟩,⟨Z3359,Z6638,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),(R Z4852 u76 76),(R Z7763 u28 28),(R u7 Z714 7)⟩,⟨Z1782,(R (R Z5354 u90 90) u107 107),Z1782,Z1782⟩,⟨Z2632,Z6052,Z2632,Z2632⟩,⟨Z3574,Z6795,Z3574,Z3574⟩⟩,⟨⟨Z1056,(R Z4981 u106 106),Z1056,Z1056⟩,⟨Z1897,Z5508,Z1897,Z1897⟩,⟨Z2836,Z6260,Z2836,Z2836⟩,⟨Z3803,(R Z6922 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R Z7058 u28 28),(R u1 Z14 1)⟩,⟨Z1108,(R Z5035 u109 109),Z1108,Z1108⟩,⟨Z1960,(R Z5559 u109 109),Z1960,Z1960⟩,⟨(R u57 Z2945 57),(R Z6328 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4311 u90 90),(R Z7255 u28 28),(R (R Z297 u69 69) u72 72)⟩,⟨Z1393,(R (R Z5132 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2246,(R (R Z5709 u106 106) u109 109),Z2246,Z2246⟩,⟨(R u126 Z3204 126),Z6504,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z551,(R (R (R Z4766 u20 20) u76 76) u84 84),Z7605,Z551⟩,⟨(R Z1656 u80 80),Z5234,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2486,Z5864,Z2486,Z2486⟩,⟨Z3428,Z6694,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4879 u76 76) u109 109),Z7844,(R u1 Z823 1)⟩,⟨Z1826,(R (R Z5395 u90 90) u109 109),Z1826,Z1826⟩,⟨Z2666,Z6116,Z2666,Z2666⟩,⟨Z3635,(R Z6839 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7124,(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5072 u20 20) u84 84),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u7 Z1993 7),(R Z5598 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6374,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4515 u106 106),Z7392,(R u7 Z343 7)⟩,⟨Z1487,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1487,Z1487⟩,⟨Z2285,(R (R Z5755 u106 106) u107 107),Z2285,Z2285⟩,⟨Z3260,(R Z6554 u28 28),Z3260,Z3260⟩⟩,⟨⟨Z623,(R (R Z4798 u76 76) u90 90),(R Z7693 u28 28),Z623⟩,⟨(R u65 Z1704 65),(R Z5273 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z5984,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3500,(R Z6738 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z4911 u20 20) u84 84) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1849,(R Z5454 u106 106),Z1849,Z1849⟩,⟨(R (R Z2717 u84 84) u120 120),Z6160,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3690,Z6865,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4107,Z7158,(R u65 Z71 65)⟩,⟨Z1235,(R (R Z5090 u20 20) u84 84),Z1235,Z1235⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5630 u109 109),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z3045 121),Z6420,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z436,(R Z4643 u109 109),(R Z7466 u80 80),Z436⟩,⟨Z1559,(R (R (R Z5171 u20 20) u84 84) u109 109),Z1559,Z1559⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5775 u106 106),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3326,Z6600,Z3326,Z3326⟩⟩,⟨⟨Z683,(R (R Z4829 u76 76) u107 107),(R Z7740 u28 28),Z683⟩,⟨Z1754,Z5308,Z1754,Z1754⟩,⟨Z2596,Z6016,Z2596,Z2596⟩,⟨Z3545,(R Z6764 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z958,(R Z4950 u90 90),Z958,Z958⟩,⟨Z1866,(R Z5481 u109 109),Z1866,Z1866⟩,⟨(R u126 Z2803 126),Z6208,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3756,Z6893,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4191 u90 90),(R Z7198 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1358,(R (R Z5111 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2151,(R Z5671 u106 106),Z2151,Z2151⟩,⟨Z3115,(R Z6454 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4746 u76 76),(R Z7527 u28 28),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u87 Z1594 87),(R Z5194 u90 90),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2425,(R Z5801 u107 107),Z2425,Z2425⟩,⟨Z3376,Z6650,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4860 u76 76) u106 106) u109 109),Z7769,(R u7 Z722 7)⟩,⟨Z1790,(R Z5372 u90 90),Z1790,Z1790⟩,⟨Z2642,(R Z6062 u28 28),Z2642,Z2642⟩,⟨Z3591,Z6802,Z3591,Z3591⟩⟩,⟨⟨(R u87 Z1064 87),(R Z4992 u106 106),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R Z5512 u107 107),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨(R Z2851 u23 23),Z6276,(R Z2851 u23 23),(R Z2851 u23 23)⟩,⟨Z3823,(R Z6949 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R (R Z7072 u28 28) u80 80),(R u1 Z18 1)⟩,⟨Z1116,(R (R Z5059 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1969,(R Z5565 u109 109),Z1969,Z1969⟩,⟨(R u121 Z2949 121),(R Z6342 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4339 u109 109),Z7270,(R u7 Z306 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5138 u20 20) u84 84) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2251,(R Z5713 u106 106),Z2251,Z2251⟩,⟨Z3211,Z6512,Z3211,Z3211⟩⟩,⟨⟨Z559,(R (R Z4774 u76 76) u106 106),Z7639,Z559⟩,⟨(R u1 Z1663 1),(R Z5248 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2502 u80 80) u110 110),Z5956,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3443,Z6704,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z845 65),(R Z4887 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,Z5419,Z1830,Z1830⟩,⟨(R u56 Z2672 56),Z6126,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3642,(R Z6844 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4007 u76 76),(R Z7130 u28 28),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2030,Z5607,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6386,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4539,(R Z7419 u80 80),(R u1 Z392 1)⟩,⟨Z1498,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z1498,Z1498⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z5760 u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3294 126),(R Z6568 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R Z4804 u76 76) u107 107),Z7707,(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1723,(R Z5278 u107 107),Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R Z5992 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3506,Z6744,Z3506,Z3506⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4915 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1853,(R (R Z5465 u106 106) u109 109),Z1853,Z1853⟩,⟨(R (R Z2740 u54 54) u61 61),Z6168,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3703,Z6876,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7170,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z5648,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3057 121),Z6428,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z452,Z4671,(R Z7481 u80 80),Z452⟩,⟨(R Z1574 u23 23),(R (R Z5176 u20 20) u84 84),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5781 u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3337,Z6614,Z3337,Z3337⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4837 u76 76),(R Z7746 u28 28),(R (R Z700 u80 80) u110 110)⟩,⟨Z1761,(R Z5320 u90 90),Z1761,Z1761⟩,⟨Z2608,Z6026,Z2608,Z2608⟩,⟨Z3550,(R (R Z6783 u28 28) u80 80),Z3550,Z3550⟩⟩,⟨⟨Z1032,(R Z4958 u109 109),Z1032,Z1032⟩,⟨Z1871,(R Z5486 u109 109),Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z6224,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3778,Z6897,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z247,(R Z4215 u106 106),Z7211,Z247⟩,⟨Z1368,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1368,Z1368⟩,⟨Z2196,(R Z5678 u107 107),Z2196,Z2196⟩,⟨Z3120,Z6468,Z3120,Z3120⟩⟩,⟨⟨Z514,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z7548,Z514⟩,⟨Z1614,(R Z5207 u90 90),Z1614,Z1614⟩,⟨(R (R (R Z2451 u79 79) u103 103) u109 109),(R Z5817 u109 109),(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R (R Z2451 u79 79) u103 103) u109 109)⟩,⟨Z3384,Z6660,Z3384,Z3384⟩⟩,⟨⟨Z770,(R (R Z4864 u76 76) u106 106),Z7778,Z770⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5376 u90 90) u106 106),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2647,Z6080,Z2647,Z2647⟩,⟨Z3609,Z6811,Z3609,Z3609⟩⟩,⟨⟨Z1077,Z5008,Z1077,Z1077⟩,⟨Z1925,Z5520,Z1925,Z1925⟩,⟨(R u87 Z2869 87),(R Z6294 u80 80),(R u87 Z2869 87),(R u87 Z2869 87)⟩,⟨Z3828,Z6976,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R Z6999 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5017 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u46 Z1935 46),(R Z5534 u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u56 Z2897 56),(R Z6306 u80 80),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z290,Z4251,(R Z7238 u28 28),Z290⟩,⟨Z1377,(R (R Z5123 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2210,Z5691,Z2210,Z2210⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6486,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R Z7590 u28 28),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1637,(R Z5214 u109 109),Z1637,Z1637⟩,⟨Z2461,(R Z5824 u109 109),Z2461,Z2461⟩,⟨Z3413,Z6674,Z3413,Z3413⟩⟩,⟨⟨Z779,(R (R Z4870 u76 76) u107 107),Z7808,Z779⟩,⟨Z1819,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1819,Z1819⟩,⟨Z2658,Z6100,Z2658,Z2658⟩,⟨Z3615,Z6823,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R Z7085 u28 28),(R u65 Z32 65)⟩,⟨Z1124,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1124,Z1124⟩,⟨(R Z1976 u110 110),Z5582,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2955 121),Z6356,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4399,Z7288,(R u7 Z336 7)⟩,⟨Z1458,(R (R Z5143 u20 20) u84 84),Z1458,Z1458⟩,⟨Z2256,(R Z5726 u109 109),Z2256,Z2256⟩,⟨(R (R Z3235 u61 61) u64 64),Z6526,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4785 u76 76) u90 90),Z7663,(R Z571 u28 28)⟩,⟨(R u65 Z1692 65),(R Z5260 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z5968,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3469,(R Z6716 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z869,(R Z4897 u76 76),Z869,Z869⟩,⟨Z1836,(R Z5433 u106 106),Z1836,Z1836⟩,⟨Z2694,Z6138,Z2694,Z2694⟩,⟨Z3651,Z6849,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4055,(R Z7135 u28 28),(R u65 Z64 65)⟩,⟨Z1182,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1182,Z1182⟩,⟨(R u56 Z2047 56),(R Z5616 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3022 57),Z6406,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4583 u106 106),(R (R Z7445 u28 28) u80 80),(R u65 Z421 65)⟩,⟨(R u126 Z1542 126),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u46 Z2302 46),(R (R Z5766 u106 106) u109 109),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3317,Z6580,Z3317,Z3317⟩⟩,⟨⟨Z653,(R Z4812 u76 76),Z7725,Z653⟩,⟨Z1735,(R Z5287 u109 109),Z1735,Z1735⟩,⟨Z2576,Z6002,Z2576,Z2576⟩,⟨Z3524,(R Z6754 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z917,(R Z4921 u90 90),Z917,Z917⟩,⟨Z1858,(R Z5471 u106 106),Z1858,Z1858⟩,⟨Z2761,Z6184,Z2761,Z2761⟩,⟨Z3718,(R Z6886 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7189 u80 80),(R Z166 u20 20)⟩,⟨(R u121 Z1280 121),(R (R Z5101 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2105,(R (R Z5663 u106 106) u107 107),Z2105,Z2105⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6440,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z461,(R (R (R Z4733 u20 20) u76 76) u84 84),Z7508,Z461⟩,⟨(R u87 Z1581 87),(R (R Z5182 u20 20) u84 84),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2401,(R (R Z5789 u107 107) u109 109),Z2401,Z2401⟩,⟨Z3353,Z6632,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),(R Z4847 u76 76),(R Z7757 u28 28),(R u7 Z707 7)⟩,⟨Z1771,(R (R Z5344 u90 90) u109 109),Z1771,Z1771⟩,⟨Z2619,Z6040,Z2619,Z2619⟩,⟨Z3569,(R Z6789 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R Z1049 u23 23),(R Z4971 u109 109),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1893,Z5502,Z1893,Z1893⟩,⟨(R u56 Z2827 56),Z6244,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3787,Z6905,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3858,Z7048,(R u1 Z10 1)⟩,⟨Z1105,(R Z5022 u107 107),Z1105,Z1105⟩,⟨Z1954,(R Z5545 u106 106),Z1954,Z1954⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6318 u80 80),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4275 u90 90) u106 106),(R Z7252 u28 28),(R (R Z294 u69 69) u72 72)⟩,⟨Z1390,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1390,Z1390⟩,⟨Z2243,Z5700,Z2243,Z2243⟩,⟨(R u126 Z3200 126),(R Z6496 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z547,(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z7594 u28 28),Z547⟩,⟨(R Z1653 u80 80),(R Z5225 u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u46 Z2469 46),(R Z5834 u109 109),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3422,Z6686,Z3422,Z3422⟩⟩,⟨⟨Z811,(R (R Z4875 u76 76) u107 107),Z7825,Z811⟩,⟨Z1823,(R (R Z5391 u90 90) u109 109),Z1823,Z1823⟩,⟨Z2663,(R Z6110 u80 80),Z2663,Z2663⟩,⟨Z3620,Z6832,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,Z7112,(R u1 Z36 1)⟩,⟨Z1128,(R (R Z5068 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u7 Z1987 7),(R Z5589 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z6368,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4473 u106 106),(R Z7303 u80 80),(R u7 Z340 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2261,Z5736,Z2261,Z2261⟩,⟨Z3257,(R Z6542 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z615,(R (R Z4793 u76 76) u90 90),(R Z7689 u28 28),Z615⟩,⟨(R u65 Z1700 65),(R Z5270 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2525 57),Z5976,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3491,Z6727,Z3491,Z3491⟩⟩,⟨⟨Z882,(R (R Z4907 u20 20) u84 84),Z882,Z882⟩,⟨Z1846,(R Z5444 u106 106),Z1846,Z1846⟩,⟨(R Z2713 u120 120),Z6150,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3668,Z6859,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4091 u109 109),Z7153,(R u65 Z68 65)⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R (R Z5087 u20 20) u84 84) u90 90),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5625 u109 109),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z3032 57),Z6414,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4619 u107 107),(R (R Z7451 u28 28) u80 80),(R u65 Z428 65)⟩,⟨Z1554,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1554,Z1554⟩,⟨(R Z2321 u61 61),(R Z5772 u106 106),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3323,Z6594,Z3323,Z3323⟩⟩,⟨⟨Z663,(R Z4825 u76 76),(R Z7736 u28 28),Z663⟩,⟨Z1741,Z5296,Z1741,Z1741⟩,⟨(R (R Z2586 u54 54) u58 58),Z6010,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3530,Z6759,Z3530,Z3530⟩⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R Z4938 u90 90),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1862,(R Z5475 u107 107),Z1862,Z1862⟩,⟨Z2769,Z6200,Z2769,Z2769⟩,⟨Z3735,Z6890,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4183 u20 20) u84 84),(R Z7194 u80 80),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5107 u20 20) u84 84) u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2143 46),(R Z5667 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3106,Z6448,Z3106,Z3106⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4740 u76 76),(R Z7522 u28 28),(R (R Z488 u76 76) u106 106)⟩,⟨(R u87 Z1588 87),(R (R Z5188 u20 20) u84 84),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2413,(R (R Z5795 u107 107) u109 109),Z2413,Z2413⟩,⟨Z3372,Z6642,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),(R Z4857 u76 76),(R Z7764 u28 28),(R u7 Z716 7)⟩,⟨Z1787,(R (R Z5355 u90 90) u109 109),Z1787,Z1787⟩,⟨Z2634,Z6056,Z2634,Z2634⟩,⟨Z3575,(R Z6796 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z1058,(R Z4983 u109 109),Z1058,Z1058⟩,⟨Z1903,Z5509,Z1903,Z1903⟩,⟨Z2837,Z6264,Z2837,Z2837⟩,⟨Z3805,(R (R Z6936 u28 28) u80 80),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,Z7064,(R u1 Z15 1)⟩,⟨Z1112,Z5047,Z1112,Z1112⟩,⟨Z1962,(R Z5560 u109 109),Z1962,Z1962⟩,⟨(R u57 Z2946 57),(R Z6332 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z298 u69 69),Z4315,(R Z7256 u28 28),(R Z298 u69 69)⟩,⟨Z1427,(R (R Z5133 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2248,(R Z5710 u106 106),Z2248,Z2248⟩,⟨(R u126 Z3206 126),Z6506,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z553,(R (R (R Z4767 u20 20) u76 76) u84 84),Z7608,Z553⟩,⟨(R Z1657 u80 80),(R Z5237 u106 106),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2488,Z5868,Z2488,Z2488⟩,⟨Z3430,Z6698,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4881 u76 76) u109 109),Z7849,(R u1 Z828 1)⟩,⟨Z1827,(R (R Z5396 u90 90) u109 109),Z1827,Z1827⟩,⟨(R u56 Z2667 56),Z6118,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3637,(R Z6840 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3983 u76 76),Z7126,(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u7 Z1995 7),(R Z5600 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z6378,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4521 u109 109),(R Z7407 u80 80),(R u7 Z344 7)⟩,⟨Z1495,(R (R (R Z5153 u20 20) u84 84) u106 106),Z1495,Z1495⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z5756 u106 106) u107 107),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3263,(R Z6562 u28 28),Z3263,Z3263⟩⟩,⟨⟨Z625,(R Z4799 u76 76),(R Z7695 u28 28),Z625⟩,⟨Z1706,(R Z5275 u106 106),Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z5986,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3501,Z6740,Z3501,Z3501⟩⟩,⟨⟨Z897,(R (R (R Z4912 u20 20) u84 84) u107 107),Z897,Z897⟩,⟨Z1850,(R Z5456 u109 109),Z1850,Z1850⟩,⟨(R (R Z2718 u84 84) u120 120),Z6162,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3691,Z6867,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4119,Z7165,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5091 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5631 u109 109),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z3046 121),Z6422,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,(R Z4647 u109 109),(R Z7469 u80 80),Z440⟩,⟨Z1560,(R (R Z5172 u20 20) u84 84),Z1560,Z1560⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5777 u106 106),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3327,Z6602,Z3327,Z3327⟩⟩,⟨⟨Z684,(R Z4831 u76 76),(R Z7741 u28 28),Z684⟩,⟨Z1757,(R (R Z5317 u90 90) u106 106),Z1757,Z1757⟩,⟨Z2598,Z6020,Z2598,Z2598⟩,⟨Z3546,(R Z6779 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u87 Z961 87),(R Z4951 u90 90),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1867,(R Z5482 u109 109),Z1867,Z1867⟩,⟨(R u126 Z2806 126),Z6212,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3763,Z6894,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4199,(R Z7200 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1363 u28 28),(R (R Z5114 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2154 46),(R (R Z5672 u107 107) u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3117,(R Z6456 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z493,(R Z4749 u76 76),(R Z7529 u28 28),Z493⟩,⟨(R u87 Z1597 87),(R (R Z5198 u90 90) u106 106),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2427,(R Z5802 u107 107),Z2427,Z2427⟩,⟨Z3378,Z6652,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4861 u76 76) u106 106),Z7771,(R u7 Z723 7)⟩,⟨Z1791,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1791,Z1791⟩,⟨Z2643,Z6068,Z2643,Z2643⟩,⟨Z3593,Z6804,Z3593,Z3593⟩⟩,⟨⟨Z1067,(R Z4993 u107 107),Z1067,Z1067⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5513 u109 109),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2862,Z6284,Z2862,Z2862⟩,⟨Z3824,Z6955,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7074 u80 80),(R u65 Z21 65)⟩,⟨Z1118,(R (R Z5060 u20 20) u84 84),Z1118,Z1118⟩,⟨(R Z1971 u110 110),Z5568,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2950 121),(R Z6348 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4347,Z7274,(R u7 Z308 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5139 u20 20) u84 84) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2252,(R Z5715 u106 106),Z2252,Z2252⟩,⟨Z3231,Z6514,Z3231,Z3231⟩⟩,⟨⟨Z561,(R (R Z4775 u76 76) u107 107),(R Z7648 u28 28),Z561⟩,⟨(R u1 Z1666 1),(R Z5249 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2503 u80 80) u110 110),Z5958,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3445,Z6708,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z847 65),(R Z4888 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,(R Z5421 u106 106),Z1831,Z1831⟩,⟨(R u56 Z2677 56),Z6128,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3644,(R Z6845 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4011 u76 76) u106 106),(R Z7131 u28 28),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u56 Z2036 56),(R (R Z5608 u106 106) u107 107),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3018,Z6394,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),Z4551,(R Z7428 u80 80),(R u1 Z396 1)⟩,⟨(R u126 Z1530 126),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5761 u106 106) u109 109),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3302 126),Z6570,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R Z4805 u76 76) u109 109),Z7708,(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1724,(R Z5283 u107 107),Z1724,Z1724⟩,⟨(R u121 Z2550 121),Z5994,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3517,Z6746,Z3517,Z3517⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4916 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1854,(R Z5466 u106 106),Z1854,Z1854⟩,⟨(R (R Z2741 u54 54) u61 61),Z6172,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3712,Z6878,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4131 u20 20) u84 84),(R Z7173 u80 80),Z141⟩,⟨(R u121 Z1274 121),(R (R Z5095 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2097 57),Z5652,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3059 121),Z6430,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z453,Z4679,(R Z7483 u80 80),Z453⟩,⟨(R Z1577 u23 23),(R (R Z5177 u20 20) u84 84),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5782 u106 106),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3339,Z6620,Z3339,Z3339⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z4839 u76 76) u106 106),(R Z7747 u28 28),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1762 u106 106),(R Z5326 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2610,Z6028,Z2610,Z2610⟩,⟨Z3563,(R Z6784 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z1041,Z4960,Z1041,Z1041⟩,⟨Z1874,(R Z5487 u109 109),Z1874,Z1874⟩,⟨(R u126 Z2818 126),Z6226,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3780,Z6898,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z267,(R Z4221 u109 109),Z7213,Z267⟩,⟨Z1370,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1370,Z1370⟩,⟨Z2197,(R Z5679 u107 107),Z2197,Z2197⟩,⟨Z3121,Z6472,Z3121,Z3121⟩⟩,⟨⟨Z515,(R (R (R Z4754 u20 20) u76 76) u84 84),(R Z7568 u28 28),Z515⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5208,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),(R Z5818 u109 109),(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,⟨Z3385,Z6664,Z3385,Z3385⟩⟩,⟨⟨Z771,(R (R Z4866 u76 76) u106 106),Z7787,Z771⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5377 u90 90) u106 106),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2648,Z6082,Z2648,Z2648⟩,⟨Z3610,Z6814,Z3610,Z3610⟩⟩,⟨⟨Z1079,Z5010,Z1079,Z1079⟩,⟨(R u46 Z1926 46),(R Z5522 u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2872 u103 103) u120 120),(R Z6296 u80 80),(R (R Z2872 u103 103) u120 120),(R (R Z2872 u103 103) u120 120)⟩,⟨Z3829,Z6978,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,Z7003,(R u1 Z6 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5019 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1937,(R (R Z5542 u106 106) u107 107),Z1937,Z1937⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6308 u80 80),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z291,(R Z4255 u90 90),Z7244,Z291⟩,⟨Z1378,(R (R Z5125 u20 20) u84 84),Z1378,Z1378⟩,⟨Z2212,Z5693,Z2212,Z2212⟩,⟨(R u126 Z3195 126),Z6488,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R Z7591 u28 28),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1639,Z5215,Z1639,Z1639⟩,⟨Z2463,(R Z5828 u109 109),Z2463,Z2463⟩,⟨Z3415,Z6680,Z3415,Z3415⟩⟩,⟨⟨Z780,(R (R Z4871 u76 76) u107 107),Z7810,Z780⟩,⟨Z1820,(R (R Z5383 u90 90) u107 107),Z1820,Z1820⟩,⟨Z2660,Z6102,Z2660,Z2660⟩,⟨Z3616,Z6825,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,Z7091,(R u65 Z33 65)⟩,⟨Z1125,(R (R (R Z5065 u20 20) u84 84) u109 109),Z1125,Z1125⟩,⟨(R u7 Z1981 7),Z5583,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6358,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4407,(R (R Z7297 u28 28) u80 80),(R u7 Z337 7)⟩,⟨Z1461,(R (R Z5144 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2257,(R Z5728 u109 109),Z2257,Z2257⟩,⟨Z3244,Z6530,Z3244,Z3244⟩⟩,⟨⟨Z599,(R (R (R Z4789 u76 76) u90 90) u106 106),Z7669,Z599⟩,⟨(R u65 Z1694 65),Z5263,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),(R Z5970 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3470,Z6717,Z3470,Z3470⟩⟩,⟨⟨Z871,(R (R Z4904 u20 20) u84 84),Z871,Z871⟩,⟨Z1837,(R Z5435 u109 109),Z1837,Z1837⟩,⟨Z2695,Z6142,Z2695,Z2695⟩,⟨Z3661,Z6852,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4067,(R Z7136 u28 28),(R u65 Z65 65)⟩,⟨(R u56 Z1197 56),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2049 56),(R (R Z5617 u107 107) u109 109),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u57 Z3029 57),Z6408,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4587 u106 106),(R (R Z7448 u28 28) u80 80),(R u65 Z422 65)⟩,⟨(R u126 Z1546 126),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u46 Z2304 46),(R (R Z5767 u106 106) u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3318,Z6582,Z3318,Z3318⟩⟩,⟨⟨Z654,(R Z4813 u76 76),Z7729,Z654⟩,⟨Z1736,(R Z5288 u109 109),Z1736,Z1736⟩,⟨(R (R Z2581 u54 54) u58 58),Z6004,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3525,Z6755,Z3525,Z3525⟩⟩,⟨⟨Z932,(R Z4927 u106 106),Z932,Z932⟩,⟨Z1859,(R Z5472 u106 106),Z1859,Z1859⟩,⟨Z2764,Z6188,Z2764,Z2764⟩,⟨Z3719,Z6887,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z4161 u20 20) u84 84),(R Z7191 u80 80),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1282 u90 90),(R (R Z5102 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R Z5664 u106 106) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6442,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z462,(R Z4734 u76 76),(R Z7512 u28 28),Z462⟩,⟨Z1583,(R (R Z5183 u20 20) u84 84),Z1583,Z1583⟩,⟨Z2402,(R (R Z5790 u107 107) u109 109),Z2402,Z2402⟩,⟨Z3355,Z6634,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),(R Z4848 u76 76),(R Z7759 u28 28),(R u7 Z710 7)⟩,⟨Z1773,(R Z5345 u90 90),Z1773,Z1773⟩,⟨Z2620,(R Z6044 u80 80),Z2620,Z2620⟩,⟨Z3570,(R Z6791 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u87 Z1051 87),Z4975,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1894,Z5504,Z1894,Z1894⟩,⟨(R u56 Z2828 56),Z6248,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3789,Z6906,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,Z7049,(R u1 Z12 1)⟩,⟨Z1106,(R Z5030 u109 109),Z1106,Z1106⟩,⟨Z1956,(R Z5550 u106 106),Z1956,Z1956⟩,⟨(R u57 Z2939 57),(R Z6322 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4283 u90 90) u109 109),(R Z7253 u28 28),(R (R Z295 u69 69) u72 72)⟩,⟨Z1391,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1391,Z1391⟩,⟨Z2244,Z5701,Z2244,Z2244⟩,⟨(R u126 Z3201 126),Z6500,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z548,(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z7595 u28 28),Z548⟩,⟨Z1654,(R Z5227 u109 109),Z1654,Z1654⟩,⟨Z2472,(R Z5837 u109 109),Z2472,Z2472⟩,⟨Z3425,Z6688,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4876 u76 76) u109 109),Z7828,(R u1 Z814 1)⟩,⟨Z1824,(R (R Z5392 u90 90) u109 109),Z1824,Z1824⟩,⟨Z2664,(R Z6112 u80 80),Z2664,Z2664⟩,⟨Z3632,Z6834,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3975 u76 76),Z7114,(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5069 u20 20) u84 84),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u7 Z1990 7),(R Z5590 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),Z6370,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4475 u106 106),(R Z7322 u28 28),(R u7 Z341 7)⟩,⟨(R Z1473 u61 61),(R (R (R Z5150 u20 20) u84 84) u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2262,(R (R (R Z5753 u106 106) u107 107) u109 109),Z2262,Z2262⟩,⟨Z3258,(R Z6546 u28 28),Z3258,Z3258⟩⟩,⟨⟨Z620,(R (R Z4794 u76 76) u90 90),(R Z7690 u28 28),Z620⟩,⟨(R u65 Z1701 65),(R Z5271 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z5978,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3495,Z6731,Z3495,Z3495⟩⟩,⟨⟨Z883,(R (R Z4908 u20 20) u84 84),Z883,Z883⟩,⟨Z1847,(R Z5446 u109 109),Z1847,Z1847⟩,⟨(R (R Z2714 u84 84) u120 120),Z6154,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3670,Z6861,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4099,Z7154,(R u65 Z69 65)⟩,⟨(R u87 Z1210 87),(R (R Z5088 u20 20) u84 84),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5626 u109 109),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u57 Z3033 57),Z6416,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4627 u109 109),(R (R Z7452 u28 28) u80 80),(R u65 Z430 65)⟩,⟨Z1556,(R (R (R Z5168 u20 20) u84 84) u109 109),Z1556,Z1556⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5773 u106 106),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3324,Z6596,Z3324,Z3324⟩⟩,⟨⟨(R u46 Z665 46),(R Z4826 u76 76),(R Z7737 u28 28),(R u46 Z665 46)⟩,⟨Z1744,Z5297,Z1744,Z1744⟩,⟨Z2589,Z6012,Z2589,Z2589⟩,⟨Z3531,Z6760,Z3531,Z3531⟩⟩,⟨⟨(R Z943 u23 23),(R Z4946 u90 90),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1863,(R Z5479 u107 107),Z1863,Z1863⟩,⟨Z2770,Z6202,Z2770,Z2770⟩,⟨Z3742,(R Z6891 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z4185 u20 20) u84 84),(R Z7195 u80 80),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5109 u20 20) u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2147 46),(R Z5668 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3107,Z6450,Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4741 u76 76) u106 106),(R Z7524 u28 28),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u87 Z1590 87),(R (R Z5189 u20 20) u84 84),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2415,(R Z5797 u107 107),Z2415,Z2415⟩,⟨Z3373,Z6644,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),(R Z4858 u76 76),(R Z7766 u28 28),(R u7 Z719 7)⟩,⟨Z1788,(R (R Z5363 u90 90) u106 106),Z1788,Z1788⟩,⟨Z2635,Z6058,Z2635,Z2635⟩,⟨Z3579,Z6798,Z3579,Z3579⟩⟩,⟨⟨(R u87 Z1060 87),Z4987,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z5510,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨Z2839,Z6268,Z2839,Z2839⟩,⟨Z3806,(R Z6940 u80 80),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R Z7070 u80 80),(R u1 Z16 1)⟩,⟨Z1113,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1113,Z1113⟩,⟨Z1963,(R Z5561 u109 109),Z1963,Z1963⟩,⟨(R u57 Z2947 57),(R Z6334 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4331 u106 106),Z7261,(R u7 Z302 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5134 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2249,(R Z5711 u106 106),Z2249,Z2249⟩,⟨(R u126 Z3208 126),Z6508,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z555,(R (R Z4768 u76 76) u90 90),Z7614,Z555⟩,⟨(R Z1658 u80 80),(R Z5239 u109 109),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2497,Z5871,Z2497,Z2497⟩,⟨Z3433,Z6700,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4882 u76 76) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,(R Z5402 u90 90),Z1828,Z1828⟩,⟨Z2668,Z6120,Z2668,Z2668⟩,⟨Z3639,(R Z6841 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3995 u76 76),(R Z7128 u28 28),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u7 Z1996 7),Z5601,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),Z6380,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z387,(R Z4523 u109 109),(R Z7409 u80 80),Z387⟩,⟨Z1496,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1496,Z1496⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z5757 u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3291 126),(R Z6564 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z631,(R Z4800 u76 76),(R Z7696 u28 28),Z631⟩,⟨Z1712,(R Z5276 u106 106),Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z5988,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3503,Z6741,Z3503,Z3503⟩⟩,⟨⟨Z909,(R (R (R Z4913 u20 20) u84 84) u109 109),Z909,Z909⟩,⟨Z1851,Z5463,Z1851,Z1851⟩,⟨Z2719,Z6164,Z2719,Z2719⟩,⟨Z3692,Z6870,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4121 u20 20) u84 84),Z7167,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5092 u20 20) u84 84) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z5637,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z6424,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z443,Z4651,(R Z7470 u80 80),Z443⟩,⟨Z1566,(R (R Z5173 u20 20) u84 84),Z1566,Z1566⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5778 u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3333,Z6610,Z3333,Z3333⟩⟩,⟨⟨Z686,(R Z4832 u76 76),(R Z7743 u28 28),Z686⟩,⟨(R Z1759 u106 106),(R (R Z5318 u90 90) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2602,Z6022,Z2602,Z2602⟩,⟨Z3547,(R Z6780 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4955,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1868,(R Z5483 u109 109),Z1868,Z1868⟩,⟨(R u126 Z2807 126),Z6214,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3775,Z6895,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4211,Z7203,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5116 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2160 u58 58),(R Z5673 u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3118,Z6460,Z3118,Z3118⟩⟩,⟨⟨Z503,(R Z4750 u76 76),Z7539,Z503⟩,⟨(R Z1602 u79 79),(R (R Z5200 u90 90) u109 109),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R (R (R (R Z2449 u79 79) u103 103) u107 107) u109 109),(R Z5805 u107 107),(R (R (R (R Z2449 u79 79) u103 103) u107 107) u109 109),(R (R (R (R Z2449 u79 79) u103 103) u107 107) u109 109)⟩,⟨Z3380,Z6654,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4862 u76 76) u106 106),Z7772,(R u7 Z725 7)⟩,⟨Z1794,(R (R (R Z5374 u90 90) u106 106) u109 109),Z1794,Z1794⟩,⟨Z2645,Z6074,Z2645,Z2645⟩,⟨Z3594,(R Z6808 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R Z1074 u69 69),(R Z4994 u109 109),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z5517,(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R u87 Z2864 87),Z6288,(R u87 Z2864 87),(R u87 Z2864 87)⟩,⟨Z3826,(R Z6961 u28 28),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R Z7077 u80 80),(R u65 Z22 65)⟩,⟨Z1119,(R (R Z5061 u20 20) u84 84),Z1119,Z1119⟩,⟨(R Z1972 u110 110),Z5573,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2951 121),Z6350,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4379,Z7279,(R u7 Z315 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5140 u20 20) u84 84) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2253,(R Z5716 u106 106),Z2253,Z2253⟩,⟨(R (R Z3232 u61 61) u64 64),Z6516,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z564,(R Z4777 u76 76),(R Z7650 u28 28),Z564⟩,⟨(R u1 Z1668 1),(R Z5250 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2504 u80 80) u110 110),Z5960,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3446,Z6710,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z856 65),(R Z4889 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1832,(R Z5423 u109 109),Z1832,Z1832⟩,⟨(R u56 Z2678 56),(R Z6130 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3645,(R Z6846 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4027 u76 76),(R Z7132 u28 28),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2041,(R (R Z5609 u106 106) u109 109),Z2041,Z2041⟩,⟨(R u57 Z3019 57),Z6398,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4559 u106 106) u109 109),(R (R Z7434 u28 28) u80 80),(R u1 Z398 1)⟩,⟨(R u126 Z1535 126),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u46 Z2297 46),(R (R Z5762 u106 106) u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u126 Z3303 126),Z6572,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z4806 u76 76),Z7713,(R (R Z650 u69 69) u109 109)⟩,⟨Z1726,(R Z5284 u107 107),Z1726,Z1726⟩,⟨(R u121 Z2551 121),Z5996,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3519,(R Z6749 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4917 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1855,(R Z5467 u106 106),Z1855,Z1855⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6176 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3713,Z6879,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4135 u20 20) u84 84),Z7179,(R Z162 u20 20)⟩,⟨(R u121 Z1276 121),(R (R Z5096 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2099 57),(R Z5653 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3069 u107 107),Z6432,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z456,Z4691,(R Z7484 u80 80),Z456⟩,⟨(R Z1578 u23 23),(R (R Z5178 u20 20) u84 84),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5784 u106 106),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3341,Z6622,Z3341,Z3341⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z4840 u76 76) u107 107),(R Z7749 u28 28),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1763 u106 106),(R (R Z5330 u90 90) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2611,Z6030,Z2611,Z2611⟩,⟨Z3564,(R Z6785 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R Z1044 u23 23),Z4965,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1879,Z5493,Z1879,Z1879⟩,⟨(R Z2821 u120 120),Z6232,(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨Z3782,Z6899,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z268,(R Z4223 u109 109),(R Z7217 u28 28),Z268⟩,⟨Z1372,(R (R Z5120 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2198,(R Z5680 u109 109),Z2198,Z2198⟩,⟨Z3123,Z6476,Z3123,Z3123⟩⟩,⟨⟨Z518,(R (R (R Z4755 u20 20) u76 76) u84 84),(R Z7578 u28 28),Z518⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5209,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109),(R Z5819 u109 109),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109)⟩,⟨Z3386,Z6666,Z3386,Z3386⟩⟩,⟨⟨Z774,(R (R Z4867 u76 76) u106 106),Z7798,Z774⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R Z5378 u90 90) u106 106),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨Z2649,Z6092,Z2649,Z2649⟩,⟨Z3611,Z6818,Z3611,Z3611⟩⟩,⟨⟨Z1082,(R (R Z5012 u106 106) u107 107),Z1082,Z1082⟩,⟨Z1928,(R Z5523 u107 107),Z1928,Z1928⟩,⟨(R u56 Z2884 56),(R Z6298 u80 80),(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3830,(R Z6982 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3839,(R Z7038 u80 80),(R u1 Z7 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5020 u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1951,(R (R Z5543 u106 106) u109 109),Z1951,Z1951⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R Z6310 u28 28) u80 80),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨Z292,(R Z4259 u90 90),(R Z7248 u28 28),Z292⟩,⟨Z1388,(R (R Z5126 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2213,Z5696,Z2213,Z2213⟩,⟨(R u126 Z3197 126),Z6492,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R Z7592 u28 28),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1643,Z5221,Z1643,Z1643⟩,⟨(R u46 Z2465 46),(R Z5831 u109 109),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3417,Z6682,Z3417,Z3417⟩⟩,⟨⟨Z782,(R (R Z4872 u76 76) u107 107),Z7813,Z782⟩,⟨Z1821,(R (R Z5389 u90 90) u107 107),Z1821,Z1821⟩,⟨Z2661,Z6104,Z2661,Z2661⟩,⟨Z3617,(R Z6829 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3884,Z7093,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1126,(R (R Z5066 u20 20) u84 84),Z1126,Z1126⟩,⟨(R u7 Z1984 7),Z5586,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z6362 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4465,(R Z7298 u80 80),(R u7 Z338 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5146 u20 20) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2258,(R Z5730 u109 109),Z2258,Z2258⟩,⟨Z3254,Z6532,Z3254,Z3254⟩⟩,⟨⟨Z605,(R (R (R Z4790 u76 76) u90 90) u107 107),Z7674,Z605⟩,⟨(R u65 Z1695 65),(R (R Z5268 u106 106) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R Z5972 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3471,Z6719,Z3471,Z3471⟩⟩,⟨⟨Z873,(R (R (R Z4905 u20 20) u84 84) u90 90),Z873,Z873⟩,⟨Z1838,Z5436,Z1838,Z1838⟩,⟨Z2700,Z6144,Z2700,Z2700⟩,⟨Z3663,Z6856,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4079,Z7141,(R u65 Z66 65)⟩,⟨(R u56 Z1198 56),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2052,(R Z5618 u107 107),Z2052,Z2052⟩,⟨(R u57 Z3030 57),(R Z6410 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4603 u107 107),(R (R Z7449 u28 28) u80 80),(R u65 Z424 65)⟩,⟨(R Z1547 u90 90),(R (R (R Z5165 u20 20) u84 84) u109 109),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2306,(R Z5768 u106 106),Z2306,Z2306⟩,⟨Z3319,Z6584,Z3319,Z3319⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4816 u76 76) u106 106),Z7732,(R u46 Z656 46)⟩,⟨Z1738,(R Z5290 u109 109),Z1738,Z1738⟩,⟨(R (R Z2582 u54 54) u58 58),Z6006,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3527,Z6756,Z3527,Z3527⟩⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z4929 u109 109),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1860,(R (R Z5473 u107 107) u109 109),Z1860,Z1860⟩,⟨Z2766,Z6192,Z2766,Z2766⟩,⟨Z3722,Z6888,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z4171 u20 20) u84 84),(R (R Z7192 u28 28) u80 80),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5104 u20 20) u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2140,(R Z5665 u106 106),Z2140,Z2140⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6444,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z464,(R Z4737 u76 76),Z7518,Z464⟩,⟨(R u87 Z1584 87),(R (R Z5185 u20 20) u84 84),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2404,(R (R Z5791 u107 107) u109 109),Z2404,Z2404⟩,⟨Z3357,Z6636,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4849 u76 76) u106 106),(R Z7761 u28 28),(R u7 Z713 7)⟩,⟨Z1779,(R (R Z5353 u90 90) u106 106),Z1779,Z1779⟩,⟨Z2623,Z6048,Z2623,Z2623⟩,⟨Z3572,Z6794,Z3572,Z3572⟩⟩,⟨⟨(R u87 Z1053 87),Z4979,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1895,Z5505,Z1895,Z1895⟩,⟨(R u56 Z2830 56),Z6252,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3801,Z6913,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,Z7051,(R u1 Z13 1)⟩,⟨Z1107,(R Z5032 u109 109),Z1107,Z1107⟩,⟨Z1957,(R Z5552 u107 107),Z1957,Z1957⟩,⟨(R u57 Z2941 57),(R Z6324 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4291 u90 90),(R Z7254 u28 28),(R (R Z296 u69 69) u72 72)⟩,⟨Z1392,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1392,Z1392⟩,⟨Z2245,Z5704,Z2245,Z2245⟩,⟨(R u126 Z3203 126),Z6502,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z550,(R (R (R Z4764 u20 20) u76 76) u84 84),(R Z7596 u28 28),Z550⟩,⟨(R Z1655 u80 80),Z5231,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2485,Z5855,Z2485,Z2485⟩,⟨Z3427,Z6690,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4877 u76 76) u109 109),Z7834,(R u1 Z817 1)⟩,⟨Z1825,(R (R Z5393 u90 90) u109 109),Z1825,Z1825⟩,⟨Z2665,Z6114,Z2665,Z2665⟩,⟨Z3633,Z6835,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3977 u20 20) u76 76) u84 84),(R Z7118 u28 28),(R u1 Z38 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5071 u20 20) u84 84),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u7 Z1992 7),Z5597,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6372,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4513 u106 106),Z7337,(R u7 Z342 7)⟩,⟨Z1485,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1485,Z1485⟩,⟨Z2264,(R (R Z5754 u106 106) u107 107),Z2264,Z2264⟩,⟨Z3259,(R Z6550 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z621,(R (R Z4797 u76 76) u90 90),(R Z7692 u28 28),Z621⟩,⟨(R u65 Z1703 65),(R Z5272 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),Z5980,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3498,(R Z6733 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z884,(R (R Z4910 u20 20) u84 84),Z884,Z884⟩,⟨Z1848,Z5453,Z1848,Z1848⟩,⟨(R (R Z2715 u84 84) u120 120),Z6158,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3689,Z6864,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4105,Z7156,(R u65 Z70 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5089 u20 20) u84 84),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5628 u109 109),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z3034 57),Z6418,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4635 u109 109),(R Z7457 u80 80),(R u65 Z431 65)⟩,⟨Z1557,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1557,Z1557⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5774 u106 106),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3325,Z6598,Z3325,Z3325⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4828 u76 76) u106 106),(R Z7739 u28 28),(R u46 Z670 46)⟩,⟨Z1750,Z5303,Z1750,Z1750⟩,⟨Z2590,Z6014,Z2590,Z2590⟩,⟨Z3534,Z6762,Z3534,Z3534⟩⟩,⟨⟨(R u87 Z956 87),(R Z4947 u90 90),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1864,(R Z5480 u107 107),Z1864,Z1864⟩,⟨Z2771,Z6206,Z2771,Z2771⟩,⟨Z3754,Z6892,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4187 u20 20) u84 84),(R Z7197 u80 80),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1341,(R (R Z5110 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u46 Z2149 46),(R Z5670 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3114,Z6452,Z3114,Z3114⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4745 u76 76),(R Z7526 u28 28),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1592,(R (R Z5192 u20 20) u84 84),Z1592,Z1592⟩,⟨Z2418,(R Z5800 u107 107),Z2418,Z2418⟩,⟨Z3375,Z6646,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4859 u76 76) u106 106) u107 107),(R Z7768 u28 28),(R u7 Z720 7)⟩,⟨Z1789,(R (R Z5365 u90 90) u109 109),Z1789,Z1789⟩,⟨Z2640,Z6060,Z2640,Z2640⟩,⟨Z3589,Z6799,Z3589,Z3589⟩⟩,⟨⟨(R u87 Z1062 87),Z4990,(R u87 Z1062 87),(R u87 Z1062 87)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5511 u106 106),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2842,Z6272,Z2842,Z2842⟩,⟨Z3809,(R Z6942 u80 80),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R Z7071 u80 80),(R u1 Z17 1)⟩,⟨Z1114,(R (R Z5058 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1966,(R Z5562 u109 109),Z1966,Z1966⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6340 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4335 u107 107),Z7268,(R u7 Z304 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5136 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2250,(R Z5712 u106 106),Z2250,Z2250⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6510,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z557,(R Z4772 u76 76),(R Z7633 u28 28),Z557⟩,⟨Z1659,Z5246,Z1659,Z1659⟩,⟨(R Z2501 u110 110),Z5954,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3437,Z6702,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z843 65),(R Z4885 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,(R Z5413 u90 90),Z1829,Z1829⟩,⟨(R u56 Z2671 56),Z6124,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3641,(R Z6843 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3999 u76 76),(R Z7129 u28 28),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u7 Z1997 7),Z5606,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6382,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4531,(R (R Z7413 u28 28) u80 80),(R u1 Z389 1)⟩,⟨Z1497,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1497,Z1497⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z5759 u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3293 126),(R Z6566 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z4803 u76 76) u106 106),Z7705,(R (R Z646 u69 69) u79 79)⟩,⟨Z1715,(R (R Z5277 u107 107) u109 109),Z1715,Z1715⟩,⟨(R u121 Z2547 121),(R Z5990 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3505,Z6743,Z3505,Z3505⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4914 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1852,(R (R Z5464 u106 106) u107 107),Z1852,Z1852⟩,⟨Z2735,Z6166,Z2735,Z2735⟩,⟨Z3696,Z6874,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4123 u20 20) u84 84),Z7168,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2089 57),Z5642,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),Z6426,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z446,Z4659,(R Z7472 u80 80),Z446⟩,⟨Z1572,(R (R Z5174 u20 20) u84 84),Z1572,Z1572⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5779 u106 106),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3335,Z6612,Z3335,Z3335⟩⟩,⟨⟨Z695,(R Z4836 u76 76),(R Z7744 u28 28),Z695⟩,⟨(R Z1760 u106 106),(R (R Z5319 u90 90) u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2607,Z6024,Z2607,Z2607⟩,⟨Z3548,(R Z6782 u80 80),Z3548,Z3548⟩⟩,⟨⟨Z1023,(R Z4956 u106 106),Z1023,Z1023⟩,⟨Z1869,(R Z5484 u109 109),Z1869,Z1869⟩,⟨(R u126 Z2815 126),Z6218,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3776,Z6896,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4213 u106 106),Z7204,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5117 u20 20) u84 84) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2194,(R Z5676 u107 107),Z2194,Z2194⟩,⟨Z3119,Z6464,Z3119,Z3119⟩⟩,⟨⟨Z512,(R (R (R Z4751 u20 20) u76 76) u84 84),Z7542,Z512⟩,⟨Z1606,(R Z5201 u90 90),Z1606,Z1606⟩,⟨(R (R (R Z2450 u79 79) u107 107) u109 109),(R Z5810 u107 107),(R (R (R Z2450 u79 79) u107 107) u109 109),(R (R (R Z2450 u79 79) u107 107) u109 109)⟩,⟨Z3382,Z6656,Z3382,Z3382⟩⟩,⟨⟨Z764,(R (R Z4863 u76 76) u106 106),Z7777,Z764⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z5375 u90 90) u106 106),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z2646,Z6076,Z2646,Z2646⟩,⟨Z3596,Z6810,Z3596,Z3596⟩⟩,⟨⟨Z1076,(R Z5004 u109 109),Z1076,Z1076⟩,⟨Z1924,Z5519,Z1924,Z1924⟩,⟨(R u87 Z2866 87),Z6292,(R u87 Z2866 87),(R u87 Z2866 87)⟩,⟨Z3827,(R Z6972 u28 28),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R Z7078 u80 80),(R u65 Z23 65)⟩,⟨Z1121,(R (R Z5062 u20 20) u84 84),Z1121,Z1121⟩,⟨(R Z1974 u110 110),Z5577,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2953 121),Z6352,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4383 u106 106),Z7283,(R (R u7 Z317 7) u23 23)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5141 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2254,(R (R Z5717 u107 107) u109 109),Z2254,Z2254⟩,⟨(R (R Z3233 u61 61) u64 64),Z6518,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4780 u76 76),Z7660,(R Z569 u28 28)⟩,⟨(R u1 Z1672 1),Z5253,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2506 u80 80) u110 110),Z5962,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3447,Z6712,Z3447,Z3447⟩⟩,⟨⟨Z859,(R Z4892 u76 76),Z859,Z859⟩,⟨Z1833,Z5429,Z1833,Z1833⟩,⟨Z2680,(R Z6132 u28 28),Z2680,Z2680⟩,⟨Z3647,(R Z6847 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4035 u76 76),(R Z7133 u28 28),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u56 Z2042 56),(R Z5613 u106 106),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3020 57),Z6400,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4567 u106 106),(R Z7440 u80 80),(R u65 Z415 65)⟩,⟨(R u126 Z1536 126),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u46 Z2299 46),(R (R Z5763 u106 106) u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u126 Z3306 126),Z6574,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z4807 u76 76),Z7714,(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1729,(R Z5285 u109 109),Z1729,Z1729⟩,⟨Z2556,Z5998,Z2556,Z2556⟩,⟨Z3521,Z6750,Z3521,Z3521⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4919 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1856,(R Z5468 u106 106),Z1856,Z1856⟩,⟨(R (R Z2744 u54 54) u61 61),Z6178,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3715,Z6884,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4139 u20 20) u84 84),Z7184,Z163⟩,⟨(R u121 Z1277 121),(R (R Z5097 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2100 57),(R Z5655 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,Z6434,Z3071,Z3071⟩⟩,⟨⟨Z459,Z4707,(R Z7491 u28 28),Z459⟩,⟨(R Z1579 u23 23),(R (R Z5179 u20 20) u84 84),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5785 u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3351,Z6626,Z3351,Z3351⟩⟩,⟨⟨(R Z703 u110 110),(R Z4842 u76 76),(R Z7750 u28 28),(R Z703 u110 110)⟩,⟨(R Z1764 u106 106),(R Z5333 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2612,Z6032,Z2612,Z2612⟩,⟨Z3566,(R Z6786 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R Z1046 u23 23),Z4968,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1885,Z5494,Z1885,Z1885⟩,⟨Z2825,(R Z6236 u80 80),Z2825,Z2825⟩,⟨Z3783,Z6900,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z269,Z4231,Z7227,Z269⟩,⟨Z1373,(R (R Z5121 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2200,(R Z5683 u109 109),Z2200,Z2200⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6480,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z519,(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z7588 u28 28),Z519⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5212 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z5821 u109 109),Z2454,Z2454⟩,⟨Z3388,Z6670,Z3388,Z3388⟩⟩,⟨⟨Z775,(R (R (R Z4868 u76 76) u107 107) u109 109),Z7799,Z775⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z5380 u90 90) u106 106),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨Z2651,Z6094,Z2651,Z2651⟩,⟨Z3613,Z6821,Z3613,Z3613⟩⟩,⟨⟨Z1088,(R Z5015 u106 106),Z1088,Z1088⟩,⟨(R u46 Z1929 46),Z5531,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u56 Z2885 56),(R Z6300 u80 80),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3832,Z6986,Z3832,Z3832⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34752 ok34752)
