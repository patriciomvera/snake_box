import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s22863 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 442392) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 116561118134336) (lf 7046766631) (lf 7046766631)) (node (lf 123159329702032) (lf 1044936279357980704) (lf 123159329702032) (lf 123159329702032)) (lf 1153061708849987774)) (node (node (lf 80999653353768227677749252) (lf 1116978477548535836) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605713) (lf 128657088397396) (lf 35737416605713) (lf 35737416605713)) (node (lf 12913153249393756454942) (lf 936856486981271620) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309867)) (node (node (lf 46732801187861) (lf 1144040757645852712) (lf 46732801187861) (lf 46732801187861)) (node (lf 141300197744801) (lf 134703463465030) (lf 141300197744801) (lf 141300197744801)) (lf 61029808136231) (lf 3449251)) (node (node (lf 35736342732825) (lf 119852807847988) (lf 35736342732825) (lf 35736342732825)) (node (lf 12101532530700077023300) (lf 1044936278552674324) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 131407411994831) (lf 900825487650652224))) (node (node (node (lf 1204359) (lf 14227767320) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 119860189937736) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704818709) (lf 828759099465662500) (lf 5704818709) (lf 5704818709)) (lf 3350935)) (node (node (lf 1302673) (lf 94561624227880) (lf 1302673) (lf 1302673)) (node (lf 1466515) (lf 126459138850916) (lf 1466515) (lf 1466515)) (node (lf 6510338081) (lf 8191291225207982391364) (lf 6510338081) (lf 6510338081)) (lf 3440961)) (node (node (lf 18143619768341) (lf 1008900880973873196) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624713411) (lf 7674521151578461880332) (lf 13624713411) (lf 13624713411)) (lf 1908841) (lf 85770966892568)) (node (node (lf 1008911880453079196) (lf 1053962166686400564) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 129207314800843) (lf 7305631311597431685142) (lf 129207314800843) (lf 129207314800843)) (lf 1666396739890462770) (lf 125353654517836))) (node (node (node (lf 2483134469) (lf 1144042956669141016) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 1117009263874179148) (lf 130303739076749) (lf 130303739076749)) (node (lf 2040021) (lf 8560081975002093977638) (lf 2040021) (lf 2040021)) (lf 3211535)) (node (node (lf 3288473613) (lf 426024) (lf 3288473613) (lf 3288473613)) (node (lf 12819259563) (lf 134702523662358) (lf 12819259563) (lf 12819259563)) (lf 7181492323) (lf 3342667)) (node (node (lf 18143888236557) (lf 8265096202707324796972) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 7305793435686459179020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 128108541542600) (lf 9060139048)) (node (node (lf 15235113123) (lf 13422362678) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 999900282413105174) (lf 7449747535) (lf 7449747535)) (lf 8523817079) (lf 16644104312))) (node (node (node (lf 1188972293469110276) (lf 1035913683047710748) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 7449600047) (lf 16643981388) (lf 7449600047) (lf 7449600047)) (node (lf 120410617757850) (lf 828759099868315690) (lf 120410617757850) (lf 120410617757850)) (lf 3277083)) (node (node (lf 1812111379) (lf 981901273039798312) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117039) (lf 1103478676869480486) (lf 140200686117039) (lf 140200686117039)) (lf 1603338648727093284) (lf 3391845)) (node (node (lf 2080595991) (lf 9371981911925203976236) (lf 2080595991) (lf 2080595991)) (node (lf 1468229558850879559) (lf 8191075026037589147668) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 1071986469458690250) (lf 11543085067)) (node (node (lf 1026915284114751620) (lf 14630469686) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 7305793443383040573466) (lf 16040845519) (lf 16040845519)) (lf 16712016057) (lf 128649974317080)))) (node (node (node (node (lf 155659) (lf 12885426200) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 8634085138372831739968) (lf 1400875) (lf 1400875)) (node (lf 12470404363979179180050) (lf 7674728328156437577760) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 17249067201)) (node (node (lf 95118293049477) (lf 116558702215196) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 9150593986731289870426) (lf 106114751783085) (lf 106114751783085)) (node (lf 123710025195727) (lf 999907981276201030) (lf 123710025195727) (lf 123710025195727)) (lf 3211569)) (node (node (lf 117108525670533) (lf 94561624293420) (lf 117108525670533) (lf 117108525670533)) (node (lf 141300197630113) (lf 1103509464806129726) (lf 141300197630113) (lf 141300197630113)) (lf 131407277777095) (lf 3187075)) (node (node (lf 87045020344130017658339344) (lf 622644) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14027399367) (lf 7305793440084505690132) (lf 14027399367) (lf 14027399367)) (lf 140203773452495) (lf 109960491532360))) (node (node (node (lf 1335435) (lf 1117012562409111576) (lf 1335435) (lf 1335435)) (node (lf 11068262641749675245580) (lf 125357748158536) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1098995421161226388) (lf 891813892295540772) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211529)) (node (node (lf 1433739) (lf 954857684640038952) (lf 1433739) (lf 1433739)) (node (lf 169328347742228) (lf 136354877866086) (lf 169328347742228) (lf 169328347742228)) (node (lf 17248821471) (lf 8191291226307494019142) (lf 17248821471) (lf 17248821471)) (lf 3195205)) (node (node (lf 10404098780955983101962) (lf 8043645201829859950636) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 14161600707) (lf 7305631306099873546252) (lf 14161600707) (lf 14161600707)) (lf 66527500755017) (lf 116557292929048)) (node (node (lf 1335331) (lf 1035953265466703924) (lf 1335331) (lf 1335331)) (node (lf 1053962173398212746) (lf 7305649325995941199894) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 2007219) (lf 981901273039798283))) (node (node (node (lf 10000375941) (lf 85767007567900) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 1053962166686400588) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101239497) (lf 909828290939273254) (lf 15101239497) (lf 15101239497)) (lf 3326223)) (node (node (lf 663569) (lf 442408) (lf 663569) (lf 663569)) (node (lf 12752142506) (lf 1103473178908606496) (lf 12752142506) (lf 12752142506)) (lf 15369789603) (lf 3293521)) (node (node (lf 88521223397517) (lf 9371900847131911159852) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377215173) (lf 6124994653782087483412) (lf 125908377215173) (lf 125908377215173)) (lf 1925227) (lf 116553870016523)) (node (node (lf 55528894275619) (lf 123151745384502) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989319) (lf 7305793441184017317910) (lf 6375989319) (lf 6375989319)) (lf 8523800631) (lf 774704900767711256))) (node (node (node (lf 1188989886728962064) (lf 1026906483658768412) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 16040468655) (lf 8634058127770183745620) (lf 16040468655) (lf 16040468655)) (node (lf 745549) (lf 882806693846089776) (lf 745549) (lf 745549)) (lf 3211553)) (node (node (lf 10134659219) (lf 14227767336) (lf 10134659219) (lf 10134659219)) (node (lf 1144019871287591070) (lf 1103490771497566246) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 130307766132901) (lf 3391851)) (node (node (lf 6375596055) (lf 119852807667764) (lf 6375596055) (lf 6375596055)) (node (lf 15503777987) (lf 7674584206371291693076) (lf 15503777987) (lf 15503777987)) (lf 15906726117) (lf 119852807651339)) (node (node (lf 1368103) (lf 15301640246) (lf 1368103) (lf 1368103)) (node (lf 53331750363153) (lf 828753601639006240) (lf 53331750363153) (lf 53331750363153)) (lf 2007277) (lf 981879282806915096)))) (node (node (node (node (lf 548899) (lf 1144024264971190296) (lf 548899) (lf 548899)) (node (lf 11611234467) (lf 128655746220096) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 8560181050895361425440) (lf 14295916691) (lf 14295916691)) (lf 1157564758855778496)) (node (node (lf 774704907479523466) (lf 8634085118581622439964) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318457409680) (lf 9371999951612480929882) (lf 97318457409680) (lf 97318457409680)) (node (lf 140202833862863) (lf 999913478834339920) (lf 140202833862863) (lf 140202833862863)) (lf 3424565)) (node (node (lf 116558232961156) (lf 981879282806980652) (lf 116558232961156) (lf 116558232961156)) (node (lf 1153027620231053472) (lf 1103509465343000646) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 131407143526599) (lf 3383707)) (node (node (lf 123705863954589) (lf 1026937269984591924) (lf 123705863954589) (lf 123705863954589)) (node (lf 15638012101) (lf 7453376399873705295892) (lf 15638012101) (lf 15638012101)) (lf 1076488969238724782) (lf 1035937874518523976))) (node (node (node (lf 1597603) (lf 1117015860944044056) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 9150639012831959007304) (lf 97318390292621) (lf 97318390292621)) (node (lf 2023647) (lf 7305793448880598712356) (lf 2023647) (lf 2023647)) (lf 3326217)) (node (node (lf 1695879) (lf 1144008871808172072) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 1103478675124649996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345490593) (lf 8191291228506517274698) (lf 141302345490593) (lf 141302345490593)) (lf 3211591)) (node (node (lf 10537361555) (lf 8412616112101741101100) (lf 10537361555) (lf 10537361555)) (node (lf 8338874188302428700867) (lf 828755799320117260) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66527500738601) (lf 128652189450264)) (node (node (lf 11208532131) (lf 15435874356) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 7674593214670058078230) (lf 44535388921869) (lf 44535388921869)) (lf 1859795) (lf 1026940568519524363))) (node (node (node (lf 13221666949) (lf 774704901304713244) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 15033172044) (lf 3288719399) (lf 3288719399)) (node (lf 6107586635) (lf 1071957877524906022) (lf 6107586635) (lf 6107586635)) (lf 3211543)) (node (node (lf 10805715085) (lf 954873077803057192) (lf 10805715085) (lf 10805715085)) (node (lf 1564735) (lf 1103473179177041956) (lf 1564735) (lf 1564735)) (lf 15772442819) (lf 3162463)) (node (node (lf 87971467575436) (lf 9371927868729675431980) (lf 87971467575436) (lf 87971467575436)) (node (lf 954873085387358340) (lf 8559964871516177481748) (lf 954873085387358340) (lf 954873085387358340)) (lf 1630361895557480490) (lf 94561624227851)) (node (node (lf 55528894341157) (lf 981901273039798326) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448519) (lf 8191246163922941165590) (lf 14027448519) (lf 14027448519)) (lf 2089207) (lf 10469212184))) (node (node (node (lf 352267) (lf 9371810766343270563868) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 9150593983432754987092) (lf 12819226791) (lf 12819226791)) (node (lf 794653) (lf 7305793455477668479024) (lf 794653) (lf 794653)) (lf 3195173)) (node (node (lf 10403111059) (lf 1026943867054456872) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028256) (lf 1103509463463952426) (lf 175926223028256) (lf 175926223028256)) (lf 9003074085041039229092) (lf 3342703)) (node (node (lf 12819112095) (lf 981890277923356724) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453701) (lf 7305658332095684329492) (lf 44535120453701) (lf 44535120453701)) (lf 69826438324327) (lf 116553870131211)) (node (node (lf 95668720124038) (lf 15704342582) (lf 95668720124038) (lf 95668720124038)) (node (lf 12396644407632502259728) (lf 828759099197227040) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1720444884563640414) (lf 5100699672)))) (node (node (node (node (lf 1204357) (lf 139646433067032) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 13422395464) (lf 15772016811) (lf 15772016811)) (node (lf 14698569923) (lf 7305658340891777351716) (lf 14698569923) (lf 14698569923)) (lf 3252619)) (node (node (lf 385055) (lf 8634103132980131954716) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 128657893703776) (lf 1466419) (lf 1466419)) (node (lf 17114587343) (lf 7674737351848366751806) (lf 17114587343) (lf 17114587343)) (lf 3522871)) (node (node (lf 1252017190694215698) (lf 1116987273641361452) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 5033730115) (lf 1103512766159634536) (lf 5033730115) (lf 5033730115)) (lf 8781695141208057757862) (lf 9060024331)) (node (node (lf 123708011454621) (lf 1117009263874179124) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979623499) (lf 8560226080294565445652) (lf 58829979623499) (lf 58829979623499)) (lf 974947) (lf 116553870311435))) (node (node (node (lf 172037) (lf 1144039658134208536) (lf 172037) (lf 172037)) (node (lf 130303739125901) (lf 1008922871206674508) (lf 130303739125901) (lf 130303739125901)) (node (lf 2023575) (lf 828755801064947750) (lf 2023575) (lf 2023575)) (lf 3260685)) (node (node (lf 7600842271574581133446) (lf 116553870114856) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16644571321) (lf 1103473178103300116) (lf 16644571321) (lf 16644571321)) (lf 141302345375905) (lf 3457353)) (node (node (lf 14698111123) (lf 1026915279751970860) (lf 14698111123) (lf 14698111123)) (node (lf 46734412161093) (lf 891813890684928012) (lf 46734412161093) (lf 46734412161093)) (lf 128108608659657) (lf 85765531074571)) (node (node (lf 11476983971) (lf 17046683700) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 855785094336987158) (lf 1695823) (lf 1695823)) (lf 2040053) (lf 1053967664244621323))) (node (node (node (lf 1630343) (lf 954848888547082268) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 15435874380) (lf 4228243499) (lf 4228243499)) (node (lf 120410684874907) (lf 7674737338654227218470) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 14027071633) (lf 123151745384488) (lf 14027071633) (lf 14027071633)) (node (lf 11732417495893667069982) (lf 1103490771363348516) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 57731139018789) (lf 3342687)) (node (node (lf 2214846491) (lf 9371954890327439704108) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276696404100) (lf 6493974571253223391252) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 131407411962059) (lf 981879282806915083)) (node (node (lf 125905692565667) (lf 14227767350) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 828750302701420570) (lf 14966972619) (lf 14966972619)) (lf 206716307161192) (lf 3489988632))) (node (node (node (lf 1400971) (lf 954848888547278876) (lf 1400971) (lf 1400971)) (node (lf 26941189365801) (lf 9150611997831264501844) (lf 26941189365801) (lf 26941189365801)) (node (lf 1826911) (lf 891817192172601406) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 1220629) (lf 15301640232) (lf 1220629) (lf 1220629)) (node (lf 106115691389089) (lf 1103496269726875696) (lf 106115691389089) (lf 106115691389089)) (lf 1892455) (lf 3252619)) (node (node (lf 14966579355) (lf 1008916274136809524) (lf 14966579355) (lf 14966579355)) (node (lf 7047028807) (lf 7305703368091958116372) (lf 7047028807) (lf 7047028807)) (lf 13503516619794991923246) (lf 125351036895243)) (node (node (lf 1035923583015338118) (lf 12885524544) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008921229322158224) (lf 891813892027105312) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 140204310388927) (lf 426008))))) (node (node (node (node (node (lf 155653) (lf 1008911876090232856) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 119859653066816) (lf 3288670245) (lf 3288670245)) (node (lf 1728595) (lf 1071957877122252832) (lf 1728595) (lf 1728595)) (lf 1153061708313116862)) (node (node (lf 81000833945388945089052676) (lf 8265096193911231774748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91880723694654925561987088) (lf 136353669906516) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12913288357932668928030) (lf 1044942878038360132) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3391789)) (node (node (lf 83417800140907063963435012) (lf 15704342568) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115288670369) (lf 134703731900490) (lf 106115288670369) (lf 106115288670369)) (lf 131407277777123) (lf 3473785)) (node (node (lf 53328528777241) (lf 123151745384500) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912455614661) (lf 7305766418486741418004) (lf 114912455614661) (lf 114912455614661)) (lf 131407411994799) (lf 1008911878707740736))) (node (node (node (lf 1335431) (lf 1117009263874179096) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 9150566955237920948296) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531270608053633044) (lf 7305703376888051138596) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3449251)) (node (node (lf 1433745) (lf 864785690750451752) (lf 1433745) (lf 1433745)) (node (lf 169328347856932) (lf 128658162139236) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332689952801) (lf 8560226106682844512324) (lf 53332689952801) (lf 53332689952801)) (lf 3522881)) (node (node (lf 1677910037) (lf 1026915279751790636) (lf 1677910037) (lf 1677910037)) (node (lf 14161584323) (lf 828747003226963980) (lf 14161584323) (lf 14161584323)) (lf 66527500755045) (lf 9060024344)) (node (node (lf 8265006124671624773776) (lf 14630469684) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129207314768067) (lf 7674566193072293806102) (lf 129207314768067) (lf 129207314768067)) (lf 2023669) (lf 1105996))) (node (node (node (lf 4630618117) (lf 16643981336) (lf 4630618117) (lf 4630618117)) (node (lf 792728653582860428) (lf 1144030862041055308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1843401) (lf 855785095410728998) (lf 1843401) (lf 1843401)) (lf 3244303)) (node (node (lf 5435957261) (lf 136347495333928) (lf 5435957261) (lf 5435957261)) (node (lf 12819259547) (lf 1103489670912180246) (lf 12819259547) (lf 12819259547)) (lf 15504023779) (lf 3178833)) (node (node (lf 15944730714125) (lf 8412670155297269645356) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 7674737324360576057356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1117020816129425608) (lf 3624206347)) (node (node (lf 8338730055520019054755) (lf 1144024264971190326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 1044936278686892054) (lf 5302214727) (lf 5302214727)) (lf 8121147495) (lf 16643981323))) (node (node (node (lf 1188989885655154692) (lf 1116978477548339228) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 11879702699) (lf 1144050653250650188) (lf 11879702699) (lf 11879702699)) (node (lf 999919527894007962) (lf 7305703380186586021930) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293467)) (node (node (lf 3422724115) (lf 1008922871206674472) (lf 3422724115) (lf 3422724115)) (node (lf 140200686117023) (lf 134702523793446) (lf 140200686117023) (lf 140200686117023)) (lf 128108474425541) (lf 3424613)) (node (node (lf 4228112411) (lf 136350985551916) (lf 4228112411) (lf 4228112411)) (node (lf 1468229558850871362) (lf 8560009907512451268628) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 1071986469458690218) (lf 3624304651)) (node (node (lf 125355399856260) (lf 1026943867054456886) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712209) (lf 7674737332057157451802) (lf 1712209) (lf 1712209)) (lf 9445854497302812360888) (lf 327704)))) (node (node (node (node (lf 548875) (lf 1144019866924613656) (lf 548875) (lf 548875)) (node (lf 10994466657705893576714) (lf 123158187999296) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1745107) (lf 8191237162221244547104) (lf 1745107) (lf 1745107)) (lf 17249018081)) (node (node (lf 6346382602072256233604) (lf 9150539909450900865052) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 9371954915616207143002) (lf 106114751766673) (lf 106114751766673)) (node (lf 140202833862875) (lf 1044943977549987910) (lf 140202833862875) (lf 140202833862875)) (lf 3244337)) (node (node (lf 85771907383428) (lf 864785690750517292) (lf 85771907383428) (lf 85771907383428)) (node (lf 869299194036617376) (lf 1103490773510832196) (lf 869299194036617376) (lf 869299194036617376)) (lf 131407277777063) (lf 3219847)) (node (node (lf 87046200935750735069642768) (lf 139646433067060) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128107132035271) (lf 7674728321559367811092) (lf 128107132035271) (lf 128107132035271)) (lf 140203773452463) (lf 954873081225707592))) (node (node (node (lf 1597579) (lf 1026943867054456856) (lf 1597579) (lf 1597579)) (node (lf 1351104630041640972) (lf 9150611991234194735176) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728711) (lf 936849888569327652) (lf 1728711) (lf 1728711)) (lf 3227913)) (node (node (lf 1695883) (lf 1008900880973791272) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 136355146301546) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321377) (lf 8560226107782356140102) (lf 15101321377) (lf 15101321377)) (lf 3227973)) (node (node (lf 85232590831888008332066826) (lf 8412580083304722071596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 828752500785184780) (lf 15235342531) (lf 15235342531)) (lf 66527500754985) (lf 119855827861528)) (node (node (lf 2617548835) (lf 15301640244) (lf 2617548835) (lf 2617548835)) (node (lf 1053962173196812426) (lf 7674584207470803320854) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2023651) (lf 1026937269984591883))) (node (node (node (lf 11074117765) (lf 954848888546983964) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693858444) (lf 14630469708) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16711950549) (lf 936849888703545382) (lf 16711950549) (lf 16711950549)) (lf 3195157)) (node (node (lf 3288604689) (lf 139646432886824) (lf 3288604689) (lf 3288604689)) (node (lf 12752142490) (lf 134702523744288) (lf 12752142490) (lf 12752142490)) (lf 15772475619) (lf 3342673)) (node (node (lf 86322065875085) (lf 8265123224305089069100) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571875973) (lf 828744804740546580) (lf 125907571875973) (lf 125907571875973)) (lf 61030076604459) (lf 123154362794024)) (node (node (lf 29140078370853) (lf 125351037075510) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731143) (lf 7674728322658879438870) (lf 7449731143) (lf 7449731143)) (lf 17114800375) (lf 1026906483658555416))) (node (node (node (lf 1138699) (lf 10469425180) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 119860995244116) (lf 11745452199) (lf 11745452199)) (node (lf 745501) (lf 891813893100847152) (lf 745501) (lf 745501)) (lf 3244321)) (node (node (lf 10403094675) (lf 1144030862041055272) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 1103496269055787046) (lf 1581121) (lf 1581121)) (lf 128108474179749) (lf 3441003)) (node (node (lf 6375858207) (lf 125351036895284) (lf 6375858207) (lf 6375858207)) (node (lf 15503843527) (lf 8560027921910960783380) (lf 15503843527) (lf 15503843527)) (lf 15906726061) (lf 125351036878859)) (node (node (lf 56628540153895) (lf 1144039658134208566) (lf 56628540153895) (lf 56628540153895)) (node (lf 101553310987325458780586000) (lf 7305658338692754096160) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17181868268) (lf 1026915279751708696)))) (node (node (node (node (lf 9518817198302440800260) (lf 128649974611992) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 129204227498147) (lf 9150639008433912496192) (lf 129204227498147) (lf 129204227498147)) (node (lf 1794259) (lf 8560226086891635212320) (lf 1794259) (lf 1794259)) (lf 3162371)) (node (node (lf 253969) (lf 123155772080156) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 136354072559706) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967070927) (lf 1044949475108126800) (lf 14967070927) (lf 14967070927)) (lf 3473717)) (node (node (lf 116558702747780) (lf 1008900880973856812) (lf 116558702747780) (lf 116558702747780)) (node (lf 1153027619828400288) (lf 1103512763877933126) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 135805726941383) (lf 3408255)) (node (node (lf 123708011454623) (lf 1035944469373550644) (lf 123708011454623) (lf 123708011454623)) (node (lf 15638077641) (lf 7674737328758622568468) (lf 15638077641) (lf 15638077641)) (lf 1144045712696787118) (lf 13422878792))) (node (node (node (lf 7158066364012550996100) (lf 1144037459110920216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 136352864600136) (lf 130304007577771) (lf 130304007577771)) (node (lf 1826967) (lf 7674737337554715590692) (lf 1826967) (lf 1826967)) (lf 3178765)) (node (node (lf 1433759) (lf 3624304680) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503480342) (lf 134702523580428) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 17248821457) (lf 8781695128555888640080) (lf 17248821457) (lf 17248821457)) (lf 3227975)) (node (node (lf 120407060603027) (lf 109962706092076) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 828759097855049740) (lf 1613893) (lf 1613893)) (lf 57731139051561) (lf 1105944)) (node (node (lf 11476967587) (lf 1144040757645852724) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 8191102048734865047574) (lf 42336231399437) (lf 42336231399437)) (lf 1859763) (lf 14630871130))) (node (node (node (lf 13221798021) (lf 7822194192156302082076) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 1117015860944044108) (lf 4228259887) (lf 4228259887)) (node (lf 52232909840411) (lf 7305766428382346068006) (lf 52232909840411) (lf 52232909840411)) (lf 3227927)) (node (node (lf 11879456909) (lf 1026930672914726952) (lf 11879456909) (lf 11879456909)) (node (lf 35738356211759) (lf 1103478676735262756) (lf 35738356211759) (lf 35738356211759)) (lf 15772442787) (lf 3244383)) (node (node (lf 86321998758028) (lf 8412724198492798189612) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026930679425286276) (lf 828747003763834900) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 131407546245347) (lf 900814488306286603)) (node (node (lf 55528894275589) (lf 1008922871206674486) (lf 55528894275589) (lf 55528894275589)) (node (lf 14966989007) (lf 8560181045397803286550) (lf 14966989007) (lf 14966989007)) (lf 2023655) (lf 1116978477548142616))) (node (node (node (lf 614411) (lf 900805692481929244) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 9371954912317672259668) (lf 16040452263) (lf 16040452263)) (node (lf 696397) (lf 7674728336952530599984) (lf 696397) (lf 696397)) (lf 3227941)) (node (node (lf 12013723795) (lf 1053965465221333032) (lf 12013723795) (lf 12013723795)) (node (lf 1441187619047604256) (lf 134702523875376) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 9003056068993060733092) (lf 3482023)) (node (node (lf 14966595743) (lf 1026926274868150324) (lf 14966595743) (lf 14966595743)) (node (lf 57729259987013) (lf 7674593213570546450452) (lf 57729259987013) (lf 57729259987013)) (lf 61030076833839) (lf 116557561364534)) (node (node (lf 1035923583015338118) (lf 1144042956669141046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085573321) (lf 7305703374689027883040) (lf 123709085573321) (lf 123709085573321)) (lf 1720444884563640382) (lf 123151745187864)))) (node (node (node (node (lf 1335429) (lf 1026937269984591896) (lf 1335429) (lf 1335429)) (node (lf 15771984035) (lf 1117002666804346952) (lf 15771984035) (lf 15771984035)) (node (lf 14698569875) (lf 7674593222366639472676) (lf 14698569875) (lf 14698569875)) (lf 3260675)) (node (node (lf 9961593105864873607178) (lf 125354795368476) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 3691421747) (lf 9371999954911015813216) (lf 3691421747) (lf 3691421747)) (node (lf 17114587295) (lf 8560181067388035842110) (lf 17114587295) (lf 17114587295)) (lf 3309887)) (node (node (lf 1252030385236402194) (lf 1144008871808237612) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 5570601027) (lf 828743704692031500) (lf 5570601027) (lf 5570601027)) (lf 9076843046387410583718) (lf 9060139019)) (node (node (lf 123708011454609) (lf 1144030862041055284) (lf 123708011454609) (lf 123708011454609)) (node (lf 99739700883462732043010058) (lf 8560289130689348747284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974899) (lf 119852807847947))) (node (node (node (lf 303109) (lf 15435874328) (lf 303109) (lf 303109)) (node (lf 97318390243469) (lf 1026937269984591948) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568218308758) (lf 828759099599880230) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293453)) (node (node (lf 1187857) (lf 119852807651368) (lf 1187857) (lf 1187857)) (node (lf 2031801) (lf 134702523645972) (lf 2031801) (lf 2031801)) (lf 1153045214564843680) (lf 3162443)) (node (node (lf 8043492070650799079562) (lf 11543347244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55530505183301) (lf 909828289194442764) (lf 55530505183301) (lf 55530505183301)) (lf 136904835899593) (lf 85767007469579)) (node (node (lf 12013854883) (lf 12885426230) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 882806692101259286) (lf 5436465227) (lf 5436465227)) (lf 2007269) (lf 15301640203))) (node (node (node (lf 4899151889) (lf 981870486713958428) (lf 4899151889) (lf 4899151889)) (node (lf 7449468971) (lf 1117019159478976588) (lf 7449468971) (lf 7449468971)) (node (lf 122060489244874) (lf 8560181054193896308774) (lf 122060489244874) (lf 122060489244874)) (lf 3162395)) (node (node (lf 14027202705) (lf 125351037075496) (lf 14027202705) (lf 14027202705)) (node (lf 12953575599) (lf 1103509463061299236) (lf 12953575599) (lf 12953575599)) (lf 1603338648727339076) (lf 3490145)) (node (node (lf 2214846487) (lf 125355869110316) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 828750302298767380) (lf 1630279) (lf 1630279)) (lf 131407411962027) (lf 1008900880973791243)) (node (node (lf 125905692565637) (lf 1144030862041055286) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 7305631313796454940698) (lf 16040714443) (lf 16040714443)) (lf 25233924214) (lf 109955994943512))) (node (node (node (lf 1663115) (lf 1008892084881031196) (lf 1663115) (lf 1663115)) (node (lf 35737416622125) (lf 9371972926716181774420) (lf 35737416622125) (lf 35737416622125)) (node (lf 69825498701915) (lf 936853188446388286) (lf 69825498701915) (lf 69825498701915)) (lf 3162411)) (node (node (lf 29139004497941) (lf 1117018059967332392) (lf 29139004497941) (lf 29139004497941)) (node (lf 141300197744825) (lf 1103509463866605616) (lf 141300197744825) (lf 141300197744825)) (lf 61029942616135) (lf 3375481)) (node (node (lf 12819095703) (lf 13422362676) (lf 12819095703) (lf 12819095703)) (node (lf 5436416069) (lf 855785094202769428) (lf 5436416069) (lf 5436416069)) (lf 13503584176538449985582) (lf 126452897726518)) (node (node (lf 26940786663461) (lf 1116998268757835840) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912791167120) (lf 909828290536620064) (lf 114912791167120) (lf 114912791167120)) (lf 140203773386943) (lf 136347495333912))))) (node (node (node (node (node (lf 286725) (lf 1026926274868150296) (lf 286725) (lf 286725)) (node (lf 7046766629) (lf 9150566950839874437184) (lf 7046766629) (lf 7046766629)) (node (lf 6107603027) (lf 7305766425083811184672) (lf 6107603027) (lf 6107603027)) (lf 17249067257)) (node (node (lf 81000834017446539126980612) (lf 8412670146501176623132) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 139652204838996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12913288357382577569822) (lf 1071964475802632260) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3457325)) (node (node (lf 83418980732527781374738436) (lf 16643981352) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 141300197695665) (lf 134704134553680) (lf 141300197695665) (lf 141300197695665)) (lf 128108608643271) (lf 3506553)) (node (node (lf 53330676293661) (lf 125351037075508) (lf 53330676293661) (lf 53330676293661)) (node (lf 13490512069) (lf 8191210134026410508308) (lf 13490512069) (lf 13490512069)) (lf 140203773485263) (lf 12885426187))) (node (node (node (lf 1597575) (lf 1053962166686400536) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 123158724870216) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916693) (lf 8560081973902582349860) (lf 14295916693) (lf 14295916693)) (lf 3547567)) (node (node (lf 1695889) (lf 900814488306286632) (lf 1695889) (lf 1695889)) (node (lf 169328347856916) (lf 136354743648356) (lf 169328347856916) (lf 169328347856916)) (node (lf 1585320401457250336) (lf 7674755370644922777670) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3547567)) (node (node (lf 2214797335) (lf 11543167020) (lf 2214797335) (lf 2214797335)) (node (lf 15235326147) (lf 7305604284502109274124) (lf 15235326147) (lf 15235326147)) (lf 57731273498697) (lf 109960223064088)) (node (node (lf 1008911880453079184) (lf 1026943867054456884) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 981897982089117834) (lf 8560009908611962896406) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007267) (lf 622603))) (node (node (node (lf 4630683653) (lf 17046683672) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907620) (lf 1008926169741606988) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 2040033) (lf 882806693175001126) (lf 2040033) (lf 2040033)) (lf 3260687)) (node (node (lf 270353) (lf 139646432870440) (lf 270353) (lf 270353)) (node (lf 12819194011) (lf 1103490770423824406) (lf 12819194011) (lf 12819194011)) (lf 15772459235) (lf 3211601)) (node (node (lf 18143888187405) (lf 8634031084182186917932) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 8560181039900245147660) (lf 125907571876035) (lf 125907571876035)) (lf 136355080093896) (lf 109960223064104)) (node (node (lf 1351717) (lf 116553870311478) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 1071957876451164182) (lf 6375989323) (lf 6375989323)) (lf 8121147447) (lf 16644137080))) (node (node (node (lf 1188989886728896516) (lf 85767007682588) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11879702695) (lf 8265123246295321624660) (lf 11879702695) (lf 11879702695)) (node (lf 794715) (lf 7305793452179133595690) (lf 794715) (lf 794715)) (lf 3326235)) (node (node (lf 5570207763) (lf 1026937269984591912) (lf 5570207763) (lf 5570207763)) (node (lf 17114325167) (lf 1103486373450989606) (lf 17114325167) (lf 17114325167)) (lf 125909316706469) (lf 3457381)) (node (node (lf 6375596059) (lf 139649520484396) (lf 6375596059) (lf 6375596059)) (node (lf 15503794375) (lf 828752501322055700) (lf 15503794375) (lf 15503794375)) (lf 1071986469458493610) (lf 109960223064116)) (node (node (lf 1026915284114751620) (lf 15033172022) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535523156041) (lf 828752502127362080) (lf 44535523156041) (lf 44535523156041)) (lf 2105589) (lf 94561490010136)))) (node (node (node (node (lf 286739) (lf 1008916274136809496) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 9371954901322555981888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 8560172043696106668064) (lf 14698586323) (lf 14698586323)) (lf 17249018049)) (node (node (lf 702640716170477700) (lf 119857237147676) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 864788446912544912) (lf 125358956118106) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123710025195679) (lf 1071965575314260038) (lf 123710025195679) (lf 123710025195679)) (lf 3309873)) (node (node (lf 954848892909928580) (lf 94563100688428) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1153027620231119024) (lf 1103496271069052996) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 135805324288199) (lf 3416479)) (node (node (lf 87046201075363972919787536) (lf 981901273039798324) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15638012103) (lf 8191237155624174780436) (lf 15638012103) (lf 15638012103)) (lf 1144045712696983758) (lf 1008916276754251848))) (node (node (node (lf 1335443) (lf 1053965465221333016) (lf 1335443) (lf 1335443)) (node (lf 1351106279510409228) (lf 126457259802696) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728663) (lf 1044936279626416164) (lf 1728663) (lf 1728663)) (lf 3260681)) (node (node (lf 1302663) (lf 11543085096) (lf 1302663) (lf 1302663)) (node (lf 11437260579116744491030) (lf 139654620758136) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 141302345490641) (lf 8781587036667273412678) (lf 141302345490641) (lf 141302345490641)) (lf 3342661)) (node (node (lf 10671595675) (lf 8043681230626878980140) (lf 10671595675) (lf 10671595675)) (node (lf 14161633475) (lf 828753600296828940) (lf 14161633475) (lf 14161633475)) (lf 57731273269289) (lf 123154362794008)) (node (node (lf 2885984291) (lf 1117018059967332404) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478159274122) (lf 828753600967917590) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023635) (lf 14227767307))) (node (node (node (lf 13221601413) (lf 1008892084880736284) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1117012562409111628) (lf 1433647) (lf 1433647)) (node (lf 136354475966664) (lf 999900283486847014) (lf 136354475966664) (lf 136354475966664)) (lf 3227925)) (node (node (lf 5436088337) (lf 1026926274868150312) (lf 5436088337) (lf 5436088337)) (node (lf 12752076954) (lf 1103490771094913056) (lf 12752076954) (lf 12752076954)) (lf 15504007363) (lf 3277139)) (node (node (lf 88521223348365) (lf 8634058105779951190060) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182341) (lf 7305586274501646270484) (lf 125908377182341) (lf 125908377182341)) (lf 1630363545429098570) (lf 1105960)) (node (node (lf 55528357437477) (lf 622646) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 8560172038198548529174) (lf 7449862223) (lf 7449862223)) (lf 2040055) (lf 1035913683047514136))) (node (node (node (lf 106507) (lf 8412580074508629049372) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 8412724220483030745172) (lf 12819226795) (lf 12819226795)) (node (lf 794709) (lf 1044936280431722544) (lf 794709) (lf 794709)) (lf 3277089)) (node (node (lf 12013707411) (lf 1053962166686400552) (lf 12013707411) (lf 12013707411)) (node (lf 35738356162593) (lf 1103503965637296166) (lf 35738356162593) (lf 35738356162593)) (lf 130307497435301) (lf 3285391)) (node (node (lf 10805829787) (lf 442420) (lf 10805829787) (lf 10805829787)) (node (lf 8486430125394151096454) (lf 6494001592850987663380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906676909) (lf 425995)) (node (node (lf 10846928735012546469922) (lf 15435874358) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 12396576851988690042896) (lf 7674593220167616217120) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2089087) (lf 1053936877918584856)))) (node (node (node (node (lf 1106053) (lf 622616) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 136352327729216) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 6494001601647080685604) (lf 1728707) (lf 1728707)) (lf 3195139)) (node (node (lf 385041) (lf 9150593952646429409308) (lf 385041) (lf 385041)) (node (lf 105564995960976) (lf 139652607492186) (lf 105564995960976) (lf 105564995960976)) (node (lf 17114587355) (lf 1071984267011932264) (lf 17114587355) (lf 17114587355)) (lf 3522869)) (node (node (lf 30238650343447) (lf 1026915279751774252) (lf 30238650343447) (lf 30238650343447)) (node (lf 1597507) (lf 1103509466014089296) (lf 1597507) (lf 1597507)) (lf 9076870068535266394310) (lf 3441023)) (node (node (lf 106113677893777) (lf 1053958868151468084) (lf 106113677893777) (lf 106113677893777)) (node (lf 1044949476249747652) (lf 8191246162823429537812) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1144045712428351662) (lf 1144024265575612488))) (node (node (node (lf 1089541) (lf 1053967664244621336) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 139651399532616) (lf 95119232770189) (lf 95119232770189)) (node (lf 2023623) (lf 8560181053094384680996) (lf 2023623) (lf 2023623)) (lf 3195149)) (node (node (lf 1695903) (lf 105557411659816) (lf 1695903) (lf 1695903)) (node (lf 1573049) (lf 1103490769752735756) (lf 1573049) (lf 1573049)) (lf 15101206689) (lf 3260743)) (node (node (lf 14698127515) (lf 9371846803936382615596) (lf 14698127515) (lf 14698127515)) (node (lf 42336097181763) (lf 7305703363693911605260) (lf 42336097181763) (lf 42336097181763)) (lf 66527500509225) (lf 136348502523928)) (node (node (lf 12013838499) (lf 15704342580) (lf 12013838499) (lf 12013838499)) (node (lf 5436448837) (lf 7305703369191469744150) (lf 5436448837) (lf 5436448837)) (lf 1728691) (lf 15033491552))) (node (node (node (lf 1237127) (lf 900805692213329948) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 15301640268) (lf 7449485359) (lf 7449485359)) (node (lf 122610245066955) (lf 7305793449980110340134) (lf 122610245066955) (lf 122610245066955)) (lf 3277079)) (node (node (lf 14026940557) (lf 13422362664) (lf 14026940557) (lf 14026940557)) (node (lf 69823350956087) (lf 134702523777060) (lf 69823350956087) (lf 69823350956087)) (lf 1876069) (lf 3277151)) (node (node (lf 87971467526284) (lf 8634085127377715462188) (lf 87971467526284) (lf 87971467526284)) (node (lf 8412670170696942895236) (lf 7305604288900155785236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407546245291) (lf 94563100622859)) (node (node (lf 88253503491431971867082756) (lf 1026937269984591926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040730831) (lf 8560226081394077073430) (lf 16040730831) (lf 16040730831)) (lf 2039929) (lf 1144000075715018776))) (node (node (node (lf 1155211) (lf 7822320292945868685340) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 8634103163766457532500) (lf 16040583343) (lf 16040583343)) (node (lf 696349) (lf 7674737344151785357360) (lf 696349) (lf 696349)) (lf 3162407)) (node (node (lf 14161207443) (lf 15033172008) (lf 14161207443) (lf 14161207443)) (node (lf 175926222913568) (lf 1103489672657010736) (lf 175926222913568) (lf 175926222913568)) (lf 9003074083391570215076) (lf 3359091)) (node (node (lf 10671579287) (lf 12885426228) (lf 10671579287) (lf 10671579287)) (node (lf 4899528773) (lf 8191102047635353419796) (lf 4899528773) (lf 4899528773)) (lf 69826438291535) (lf 119852807667723)) (node (node (lf 126455045701766) (lf 16643981366) (lf 126455045701766) (lf 126455045701766)) (node (lf 123709085524113) (lf 855785095008075808) (lf 123709085524113) (lf 123709085524113)) (lf 1720444884563509310) (lf 125351036878872)))) (node (node (node (node (lf 1597573) (lf 1035944469373550616) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 116561655005256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 8560036937906308562980) (lf 1744981) (lf 1744981)) (lf 3293443)) (node (node (lf 1187979) (lf 128653330300956) (lf 1187979) (lf 1187979)) (node (lf 3691405331) (lf 136354475212896) (lf 3691405331) (lf 3691405331)) (node (lf 9371954918371161129118) (lf 7674737355146901635140) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3350935)) (node (node (lf 10671546515) (lf 954857684640120876) (lf 10671546515) (lf 10671546515)) (node (lf 5033746499) (lf 7305577262904345001996) (lf 5033746499) (lf 5033746499)) (lf 9076870068535266164902) (lf 109960223064075)) (node (node (lf 864779649745649808) (lf 1026940568519524404) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99740291179273090748661770) (lf 7305604289999667413014) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 811059) (lf 125353386082380))) (node (node (node (lf 565253) (lf 15704342552) (lf 565253) (lf 565253)) (node (lf 130304007577765) (lf 1053958868151468108) (lf 130304007577765) (lf 130304007577765)) (node (lf 1843413) (lf 7305703377987562766374) (lf 1843413) (lf 1843413)) (lf 3326221)) (node (node (lf 139277) (lf 123151745187880) (lf 139277) (lf 139277)) (node (lf 16644571321) (lf 1103490770289606676) (lf 16644571321) (lf 16644571321)) (lf 6913040483) (lf 3195211)) (node (node (lf 1286173) (lf 1116987273641558060) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 936849886958714892) (lf 55531042054213) (lf 55531042054213)) (lf 1117020816129425608) (lf 9060122664)) (node (node (lf 15235080355) (lf 981894675969933366) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 891813891356016662) (lf 5436465223) (lf 5436465223)) (lf 2007253) (lf 15436144742))) (node (node (node (lf 4899282961) (lf 1008892084880834588) (lf 4899282961) (lf 4899282961)) (node (lf 4228243495) (lf 15704342604) (lf 4228243495) (lf 4228243495)) (node (lf 122060489244826) (lf 8560226090190170095654) (lf 122060489244826) (lf 122060489244826)) (lf 3195163)) (node (node (lf 1204243) (lf 622632) (lf 1204243) (lf 1204243)) (node (lf 12953575583) (lf 1103512761596231716) (lf 12953575583) (lf 12953575583)) (lf 1603338648727339044) (lf 3514795)) (node (node (lf 4228128799) (lf 9150611975841031946284) (lf 4228128799) (lf 4228128799)) (node (lf 1468216364308684866) (lf 7010483405318030360596) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 131407411765419) (lf 1026915279751708683)) (node (node (lf 94569074278532) (lf 1008926169741606966) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 828753601236353050) (lf 14966972615) (lf 14966972615)) (lf 25233924200) (lf 116553870016536))) (node (node (node (lf 1155085) (lf 1026906483658948636) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 126458065109076) (lf 35737416622121) (lf 35737416622121)) (node (lf 69825498701903) (lf 891820490707484740) (lf 69825498701903) (lf 69825498701903)) (lf 3195179)) (node (node (lf 46731190542357) (lf 1144039658134208552) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115691323553) (lf 134702926594110) (lf 106115691323553) (lf 106115691323553)) (lf 61029942616103) (lf 3408249)) (node (node (lf 14966841503) (lf 1144024264971190324) (lf 14966841503) (lf 14966841503)) (node (lf 7047028805) (lf 891813891221798932) (lf 7047028805) (lf 7047028805)) (lf 13503584176538181550126) (lf 1105974)) (node (node (lf 2751782949) (lf 1144019866924712000) (lf 2751782949) (lf 2751782949)) (node (lf 123159329751184) (lf 936849888300892192) (lf 123159329751184) (lf 123159329751184)) (lf 1153061708850118878) (lf 123151745204248))))) (node (node (node (node (node (lf 548869) (lf 1053947873035026456) (lf 548869) (lf 548869)) (node (lf 7046832169) (lf 8412724209487914467392) (lf 7046832169) (lf 7046832169)) (node (lf 5704933395) (lf 7305793446681575456800) (lf 5704933395) (lf 5704933395)) (lf 17249067233)) (node (node (lf 95118293082253) (lf 8486457122796149047324) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132547092496) (lf 123159932829786) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101321435) (lf 936857586492899398) (lf 15101321435) (lf 15101321435)) (lf 3178801)) (node (node (lf 117108525670547) (lf 17046683688) (lf 117108525670547) (lf 117108525670547)) (node (lf 141300197695649) (lf 134705745166440) (lf 141300197695649) (lf 141300197695649)) (lf 135805726957799) (lf 3539321)) (node (node (lf 53330676293657) (lf 128649974612020) (lf 53330676293657) (lf 53330676293657)) (node (lf 128106595147973) (lf 8560145015501272629268) (lf 128106595147973) (lf 128106595147973)) (lf 140203773485231) (lf 109960223096904))) (node (node (node (lf 1204363) (lf 14630469656) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 8486529204579442917448) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295802005) (lf 882806693040783396) (lf 14295802005) (lf 14295802005)) (lf 3178761)) (node (node (lf 1302667) (lf 94563100622888) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 139653278580836) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101321425) (lf 8191264204709729747014) (lf 15101321425) (lf 15101321425)) (lf 3178821)) (node (node (lf 2214797333) (lf 1144008871808253996) (lf 2214797333) (lf 2214797333)) (node (lf 13624729795) (lf 828750301761896460) (lf 13624729795) (lf 13624729795)) (lf 57731273498665) (lf 9060319256)) (node (node (lf 1008911880453062800) (lf 15033172020) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1053955576127045770) (lf 828752501456273430) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2007251) (lf 1138764))) (node (node (node (lf 4630814725) (lf 900805692213231644) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907596) (lf 1026940568519524428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 2040009) (lf 891813892429758502) (lf 2040009) (lf 2040009)) (lf 3293455)) (node (node (lf 401425) (lf 125351036895272) (lf 401425) (lf 401425)) (node (lf 12013887643) (lf 134702523695130) (lf 12013887643) (lf 12013887643)) (lf 15369789635) (lf 3244369)) (node (node (lf 88521223397525) (lf 116559775957036) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182403) (lf 5903633724897170210836) (lf 125908377182403) (lf 125908377182403)) (lf 136355080077512) (lf 116557292929064)) (node (node (lf 29139809902627) (lf 119852807847990) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449731147) (lf 7305766419586253045782) (lf 7449731147) (lf 7449731147)) (lf 8523800679) (lf 17046683659))) (node (node (node (lf 1188989886728962052) (lf 1008892084880850972) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 12819243183) (lf 8412697198885266473044) (lf 12819243183) (lf 12819243183)) (node (lf 745557) (lf 7674737340853250474026) (lf 745557) (lf 745557)) (lf 3178785)) (node (node (lf 1812127763) (lf 1053958868151468072) (lf 1812127763) (lf 1812127763)) (node (lf 17114325151) (lf 1103489671985922086) (lf 17114325151) (lf 17114325151)) (lf 130307766132933) (lf 3359083)) (node (node (lf 4228112407) (lf 116553870131252) (lf 4228112407) (lf 4228112407)) (node (lf 13893165251) (lf 7305649324896429572116) (lf 13893165251) (lf 13893165251)) (lf 1062978719843958954) (lf 116553870114827)) (node (node (lf 125355869642884) (lf 1144037459110920246) (lf 125355869642884) (lf 125355869642884)) (node (lf 53331750395977) (lf 7305649331493499338784) (lf 53331750395977) (lf 53331750395977)) (lf 2105581) (lf 954857684640038936)))) (node (node (node (node (lf 548883) (lf 13422362648) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 125357211287616) (lf 11745468587) (lf 11745468587)) (node (lf 14295916739) (lf 7674737335355692335136) (lf 14295916739) (lf 14295916739)) (lf 17248821441)) (node (node (lf 774698310208405636) (lf 8412724189696705167388) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105564995961004) (lf 9371972930014716657754) (lf 105564995961004) (lf 105564995961004)) (node (lf 17114603743) (lf 936859785516154954) (lf 17114603743) (lf 17114603743)) (lf 3391797)) (node (node (lf 116558702747794) (lf 954857684640104492) (lf 116558702747794) (lf 116558702747794)) (node (lf 1153027620231119008) (lf 1103512763743715396) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 128108608413863) (lf 3359103)) (node (node (lf 106113677910173) (lf 1008922871206674484) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027399365) (lf 8560172037099036901396) (lf 14027399365) (lf 14027399365)) (lf 1144045712696983726) (lf 1026930675263766600))) (node (node (node (lf 1597587) (lf 15033171992) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 128656283091016) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827015) (lf 7305766427282834440228) (lf 1827015) (lf 1827015)) (lf 3293449)) (node (node (lf 1433735) (lf 1116987273641295912) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 1103473177566429196) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025113761) (lf 8560289158177139441734) (lf 123710025113761) (lf 123710025113761)) (lf 3162439)) (node (node (lf 120407194837147) (lf 8265042159511796252716) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 7305658327697637818380) (lf 15235375299) (lf 15235375299)) (lf 66527500738633) (lf 126452897726488)) (node (node (lf 2886000675) (lf 1144039658134208564) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 7305658333195195957270) (lf 44535388921925) (lf 44535388921925)) (lf 2023603) (lf 1144030862041055243))) (node (node (node (lf 11074183301) (lf 10469310492) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 1026943867054456908) (lf 3288719403) (lf 3288719403)) (node (lf 1794139) (lf 1044936279760633894) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 5436219409) (lf 109956263641128) (lf 5436219409) (lf 5436219409)) (node (lf 11946770586) (lf 1103509462792863776) (lf 11946770586) (lf 11946770586)) (lf 15504007331) (lf 3391829)) (node (node (lf 87971467575444) (lf 119858310889516) (lf 87971467575444) (lf 87971467575444)) (node (lf 1026937276696404162) (lf 7674521155976508391444) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1630363545429098538) (lf 94561490010123)) (node (node (lf 55528894308389) (lf 139646433067062) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027448523) (lf 7674737329858134196246) (lf 14027448523) (lf 14027448523)) (lf 17114783975) (lf 1053928081825431576))) (node (node (node (lf 221195) (lf 8633941003393546321948) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 123159530176596) (lf 16040452267) (lf 16040452267)) (node (lf 794701) (lf 7305766433879904206896) (lf 794701) (lf 794701)) (lf 3326241)) (node (node (lf 14161191059) (lf 14630469672) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028272) (lf 1103509463195516966) (lf 175926223028272) (lf 175926223028272)) (lf 9003074085041039229124) (lf 3309935)) (node (node (lf 10805829783) (lf 139646432886836) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 828753600833699860) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 109960223064118)) (node (node (lf 10847144907794660253730) (lf 1144040757645852726) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12396644407632502292496) (lf 7305676353091263610912) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 69826438225983) (lf 11543085080)))) (node (node (node (node (lf 1138821) (lf 136347495530520) (lf 1138821) (lf 1138821)) (node (lf 129204361715875) (lf 954873077803089992) (lf 129204361715875) (lf 129204361715875)) (node (lf 1728659) (lf 828753601907441700) (lf 1728659) (lf 1728659)) (lf 3227907)) (node (node (lf 647185) (lf 9371954881531346681884) (lf 647185) (lf 647185)) (node (lf 105564995944592) (lf 125359358771296) (lf 105564995944592) (lf 105564995944592)) (node (lf 14967070879) (lf 7305793463174249873470) (lf 14967070879) (lf 14967070879)) (lf 3359031)) (node (node (lf 10256632915856673923090) (lf 11543150636) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4765294659) (lf 1103509466953613406) (lf 4765294659) (lf 4765294659)) (lf 9076870068535266394278) (lf 9059893259)) (node (node (lf 123705863938193) (lf 14227767348) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 8560181044298291658772) (lf 1663051) (lf 1663051)) (lf 9372022478413690945710) (lf 116557292929100))) (node (node (node (lf 106501) (lf 15301640216) (lf 106501) (lf 106501)) (node (lf 130303739125925) (lf 981901273039798348) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630359) (lf 8560226089090658467876) (lf 1630359) (lf 1630359)) (lf 3244301)) (node (node (lf 1695919) (lf 5100699688) (lf 1695919) (lf 1695919)) (node (lf 16644571321) (lf 1103509461450686476) (lf 16644571321) (lf 16644571321)) (lf 17248821409) (lf 3342663)) (node (node (lf 14698143899) (lf 981879282807177260) (lf 14698143899) (lf 14698143899)) (node (lf 46734143692867) (lf 882806691430170636) (lf 46734143692867) (lf 46734143692867)) (lf 136904835916005) (lf 139647037456408)) (node (node (lf 15235063971) (lf 16643981364) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 7674638250666331865110) (lf 44535388872717) (lf 44535388872717)) (lf 1108019663920054450) (lf 1117015861950873696))) (node (node (node (lf 1368199) (lf 85767007666204) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 1117018059967332428) (lf 3154468903) (lf 3154468903)) (node (lf 122610245001371) (lf 7674728331454972461094) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 11879587985) (lf 116553870311464) (lf 11879587985) (lf 11879587985)) (node (lf 69823216672815) (lf 1103489671851704356) (lf 69823216672815) (lf 69823216672815)) (lf 55531981545509) (lf 3318163)) (node (node (lf 1302559) (lf 123156845821996) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 6125039689778361270292) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 130307900137643) (lf 954857684640038923)) (node (node (lf 88255274378863047984037892) (lf 1053958868151468086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198023) (lf 8560289131788860375062) (lf 13893198023) (lf 13893198023)) (lf 206716307161192) (lf 94560953106456))) (node (node (node (lf 1269899) (lf 109961632350236) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (node (lf 630813) (lf 8560181059691454447664) (lf 630813) (lf 630813)) (lf 3227943)) (node (node (lf 12013756563) (lf 1035953265466703912) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389105) (lf 1103490772168654896) (lf 106115691389105) (lf 106115691389105)) (lf 9003074085041038983332) (lf 3391859)) (node (node (lf 12819095707) (lf 109956263641140) (lf 12819095707) (lf 12819095707)) (node (lf 5436416071) (lf 8560036929110215540756) (lf 5436416071) (lf 5436416071)) (lf 69826438291503) (lf 123154362794038)) (node (node (lf 126455515504774) (lf 17046683702) (lf 126455515504774) (lf 126455515504774)) (node (lf 123159329751240) (lf 882806692772347936) (lf 123159329751240) (lf 123159329751240)) (lf 141304358887615) (lf 126450682724376)))) (node (node (node (node (lf 1138823) (lf 1053958868151468056) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 9150539933640156676168) (lf 1417261) (lf 1417261)) (node (lf 5704933445) (lf 828755800930730020) (lf 5704933445) (lf 5704933445)) (lf 3318163)) (node (node (lf 1187975) (lf 136349911810076) (lf 1187975) (lf 1187975)) (node (lf 1466531) (lf 9372063005305799114848) (lf 1466531) (lf 1466531)) (node (lf 1843297) (lf 8560181070686570725444) (lf 1843297) (lf 1843297)) (lf 3408193)) (node (node (lf 86871553228934) (lf 981879282806997036) (lf 86871553228934) (lf 86871553228934)) (node (lf 13356277955) (lf 7305586270103599759372) (lf 13356277955) (lf 13356277955)) (lf 9076870067985174806694) (lf 9060319243)) (node (node (lf 1008894837821505680) (lf 1035947767908483124) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 120410416439491) (lf 828750302432985110) (lf 120410416439491) (lf 120410416439491)) (lf 679987) (lf 125351037075467))) (node (node (node (lf 1409392645) (lf 1117021358502264856) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 14227767372) (lf 130304007577741) (lf 130304007577741)) (node (lf 1745097) (lf 7674638259462424887334) (lf 1745097) (lf 1745097)) (lf 3162383)) (node (node (lf 2214731789) (lf 125351036878888) (lf 2214731789) (lf 2214731789)) (node (lf 16644571321) (lf 1103473178237517846) (lf 16644571321) (lf 16644571321)) (lf 7181475939) (lf 3244363)) (node (node (lf 18143888236565) (lf 1144008871808434220) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 1044936278015803404) (lf 55531042086981) (lf 55531042086981)) (lf 136355080093924) (lf 3489988619)) (node (node (lf 12013887651) (lf 1008916274136809526) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 936849887629803542) (lf 6376005711) (lf 6376005711)) (lf 2023543) (lf 15435874315))) (node (node (node (lf 4899282969) (lf 1026906483658752028) (lf 4899282969) (lf 4899282969)) (node (lf 7449468967) (lf 1117021358502264908) (lf 7449468967) (lf 7449468967)) (node (lf 122060489179290) (lf 8781587019075087368230) (lf 122060489179290) (lf 122060489179290)) (lf 3244315)) (node (node (lf 1543675923) (lf 139646433067048) (lf 1543675923) (lf 1543675923)) (node (lf 17114341567) (lf 1103475378334548006) (lf 17114341567) (lf 17114341567)) (lf 1603336999258325028) (lf 3375461)) (node (node (lf 6375612447) (lf 9371972904725949218860) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106405347394) (lf 7305631310497920057364) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 129207851638955) (lf 1053936877918584843)) (node (node (lf 125355869642914) (lf 1053962166686400566) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714439) (lf 936849887898239002) (lf 16040714439) (lf 16040714439)) (lf 17249018089) (lf 125351036780568))) (node (node (node (lf 42334217805837) (lf 10469605404) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416605737) (lf 9371981933915436531796) (lf 35737416605737) (lf 35737416605737)) (node (lf 69825498701855) (lf 909834889216999492) (lf 69825498701855) (lf 69825498701855)) (lf 3244331)) (node (node (lf 46732801155093) (lf 15435874344) (lf 46732801155093) (lf 46732801155093)) (node (lf 141300197744817) (lf 134703329247300) (lf 141300197744817) (lf 141300197744817)) (lf 57731273252903) (lf 3424633)) (node (node (lf 1318945) (lf 116553870311476) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 936849887495585812) (lf 7047094345) (lf 7047094345)) (lf 140203773485287) (lf 442379)) (node (node (lf 3288670247) (lf 8043735284817523802176) (lf 3288670247) (lf 3288670247)) (node (lf 1008921229322158224) (lf 999900283084193824) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1153061708850118846) (lf 125351036895256))))))
set_option maxRecDepth 524288 in
private def p22863 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a06024814d0d011be60368d208deb01b46c7450d80b21432379c0cf1b191bc60ad8d1c8ddf03246bf46ed877e3422242c3cd0909186612e86188dcf01646c846e582b635aa371c3bd1ae9191e03686468dbb013c0ee412980de04a2042c06d01090836038820c825701bc095408180da02021cec07307390e6e039839a810701b404146bb8e021b8a341c70d0d05185e37c86168ce71be4339464d8df2193231fc7090c7d184e38486128d4b1c2435d46a38d4a1a8a34ac6a50d291b6e36e86da8d731bcc35c46d98de61b922d0c7110b411b5e38886e68d3b1a7437846cd8d3a1b62365c69d0d951ab634e86ac8d531b5c37744098dda1022336c6ed0cd9185638586148ce31c2c354461d8e1619c22d0c6f50b411026366840880271874009461b8c36004a30bc6170025185630a80128c27184c0094d4f818a353a6c3c1591b0d07c602b81f0880301e42004dab809e337a666c0d919990e9603d83a4811f01d404744f18b7613c21d3c07b074d0eae03d83aa83eb015c0fa41f380ae07ca0fbc05703ed087603c821c86db01641b6411f80aa047a045c0750115024603a809089df16ec27744f78b7613da279c5bb09e513d62dd84f4885316f421445e38b72178a09dc077027507e602b81f89b53181c2f54d4f9a9e0182685c0551a15361e03780e1027e04a2698c4d100651a1634986f30d091a260638d308d030344046c075011919f6106867d0d021c2c36b86890c760a0c04082eb1b0d369e27583529b4b05cc255819e9b4712746d0c41308c1367e06c83fa8d371b5c34d46c18d3a1b0232dc7090cb5367603680c1044e01040404d9b81a60a526ccc02f06ad365e0e78cbc8dab05bc05c46458362078a04dc09b0c8a1bb436a84809b2b09bc2cb43dd87ba147a6c9c6450135364606d83d10171363e69480849b1b0ddc1f64d8b85da0622480c5ef1201362635786269b0f04f40ce4d8587c210ea6c1c6b10d7b1c2c35e43a980f60ea26b1c5011ac5360602b8265017135fe1bd83ea8c33058c03786189afb029405b82908cf30aac33c461981ce0aac30c4647806e02122bec09b0c8e1b5c377857c9af7029414a4d798c5619fa6bbc3bb063a35d61bb835e8c87190c04d4d738d860fb26b8c26f0b25190e3218d6f8c5601926b6c4b507fd1926324809a890b17bc2424d6b824a04626b4c0a11acf02cc1484cc9894633226b2c62b0d8d358e31083609a9304946a4463f8c7e026a6b0c21f0509079e0f381ee8def1c3437b85a09abf07f401d80608d1718ac3454d23807a0df40314d0989460fc233ccd230dae19e40f6800d000a3422691c62f0cae348a688c09b1a2206326aec0a101660a526adc21f0519356636b86809aaf02dc1ff46ab8df21aaa6aac1b3048d1ade34e86b69a5334a404d4d53809608d46a8c1b303b91906320809a9a2b026c68a81289993026c1f88cc90c7d353e69a81889a9b18ac31b4cf980ae33e2105c0710415352e13f82f49a9303140ad8189022e194c3354d3f81a634fa6a3c0d705293516365869d0c79350e069823b051934be03a80d3047634ba6a0c6ff0d4134fe11d829083e309940f84cf984ca33e22ecc5c10bb10e2e1c583fa8dff1c0437f4d3d8c8e026a367c70d0d9d34ee2918cbc99f7034467d470f8e221c3c6794d3987aa02e269bc3e1093919ee384867a8cef1be433b4d358cd618ae37c862a9a6307fc6984d3381b212d40d24d318072018231ac70b0c6933fe67f82849a5f012c0454d2d8e1619f2695c199062534a631f87090c65188635b809b0c421922693c6430135349604d835f0c861ace37c86b29a47018400181169a43020414186350e161a22346c68d0135194e37c86528d1b191432a81168c33026c32186190ca6046a30fc61f0d1933ee03a814d19f5193e384864e9a3f073c48b4d1d807603140928cfd80c2026c67e86269a3709c468cc05703e1198637686608ceb1c2433a465d8e161972357c7090d5d345e30c86b306b9345632e870b0c81344e333818a9a2333f43334d0f8136190c686c6190ca60462685c0e9023d342608b80610c9e1c243134d078cd2192e385864a9a0b187c33c4d038e261ba638686e883cf19e404d861f0c8d077e0ef801b03cd34061418cff81361a1c67ec7090c7d33ee024808a99f306c40f84cf78b8217cc67accbb0bad1a6600e803103b918963128698837b06ec0de85b699e717042fa4cf18dfa1a3e386868e8c471bfc31186a105dd33be0db803299db06cc02581e099d717242fa46978e221a5a674c5cb0bfd339e02781e099cb0b2c166829f04391a46380869088030704137821c87ef0fdc052840099c7172416a82ae99c30064017835099bf03b40854cc5864e33121d6c07b07ae0c9c1d64cdd81d2042a66dc6090bd5336602c85d306d9335e35a86558dda1952286c36d0a0a14342db4cd5815602c401941b7836a06dc2db4cd387c202e2668c3bb07dd1b4638486d0999f03a408641a7813e02b40d141a1834e02840d04ccd895e0f4c1ff4ccb81ae0c0c14a4cc98e121b0a663c2690b29331603d83d7074912e625c85ea895b12b42f54cc3833a067c660c60f0bd532fe03d8321079e0e9265ec5d909ba1b8637e83f58e1a1b821f9c3f307ea02e265dc6fb19731c443874cb78a6a177265ac5c50bb510462078411006507e60dc826b03f1) (q (ReplayFast.packedGroup 6 0x2e5415584ff0ef52ece02c805517ae2f441bc82010e892dd602b8055004200545d9812302222dd277fc2eb1e0130fe09a814e8f1b1e3439281870f012d3e0928127169d2e1e604837d18251d1e5e7837917a91cf639e872300b2008400a8747022203fc5c9837917311d063a087230bc2008400a812502460aac220811116c60be45c34c1b802a008c60d81e31dea015c02a805f0ede1e440f58c5d1762081c0928c3f06063bfa781c05900ae0de41008c589e0302bc04f829496af015c5b1820116ad3bfe02b8bed0402304a60dc0571dfe08141008c1a9dff015c62e81fd186d3bf60928bf89df707fc0fe8c209df307fc3914ef780aa2efc0928bfc9deb016402b84c30a353bce02c81fd18513bc602c81ff18d53bbe00a802303c53bb6058809f07fd3bae31686b506ee0d74003806283cf09440f34ee98b6216d40e14d6f87d635bc3634ee787be0db2772c0b5014a0692771c32107493b8612a80c11a4d3b7e0de8d189dbb05a469e4edb882a0cbc2db4ed988ae331276bc34d009e13d276ac5c5091e10f476a886b1c7e3b4276ac5c5087a11d44ec4ed387b6156419783a69da33b442348467147d3b465358ecf88e6292a766cecd1d9e1f2c07f88849d9f03ec080881a9d9b1fd442f80fd13213b2e2e785fc9d9316741534ec7897e136a762c41308b60d6421d4ec3867614bc26d4ec182e239a275fc151029e01240474ebd868a0d2c0194d9980323662116c1cd04fe08b2178c2d505e1377e03d80791bbd3aee6228375188d3ae661c8c490a96314275bc4c31d6b0d9428d4eb38c1a178a758c68f054d3abe07c82a69663089c5984ead839a13825a9c07b00ee117a014c0291a312c6e5ad8b5302822c6a755c2a50d2a1c1c2ed4ea98db21a4a753c29b01f60a92752c29b05492d7603a807716b93a8e25f84dc9d3f01ec03b848b08bd2d760cc815096b301ec03b8e9e968f2d5c5a382ab03fe2d7417b8b589d4301d403b81509d3f10342304e9d802e00a40ee4e9b806e0182281c5030b6d0ac62e282b09d2f08f414846258d2a3a5a158c2b10bb618943834da180f601dc6d04e99815202741484e978e0e175a74ac04d011d234647288d7067623420e0c5b703820b3a749c071049e34f2309c1ab0c2537fe18f8dfe9d2301cc1e2863e9d1f081c6274e8d84ba05ac69341d583fa06ac0ea4e8b8092034c118808e9d13171c2f94e8781ae3a160b880b89d07035c740c173017139fe13182909cfb0f441fd4e7b8a5e28b273cc5290a4628a2387c70f0df539de37085d68f3b12fc26f47879cee1e1c19e879c9cef0cfc19c878e9ceb0af40b88e749c3f387c1ae4e75888a0692714c3df0bf90ace1de83771c520d82156c2ad0b360aca739c0370762020a738c453073539be02781109cdb35941f64e6b81920eec6874e6980f209b405c4e678c2a18a26bccd79041539961118e63835e082a730c4eb03c5397e30385fc835b093c0d6822104190d7e1e584fb06bd0d661eb83589cbb10f422183509cb708fc14bc0d3011d0a3e14b80a3051d39664db88c10a6226aa72bc4bd09b9395630685ea821f044c00c810e9ca709b41744359864e0db21a7c34f003a0d62728c40d0851393e14d82d50561393610a82ce9c9706641874e49826a1172723c5c10bb5391637e85da9c87132426380329c83103422d4e3f826a38f6209845c9c7735041784191832e064405c4e39842a158a71bc215059138d60d9821c9c6701cc0388551897e1542718c07501a202e2717c04d011938b631a86b09c570d7c714cd8900c9389e0a280809c4b16ec0f14e2381820ecc02186f49c4300f41ba835f1c3f36240314e1d8926386e209845a9c33099c148411782ce0aac08b4e1789d60e441a94e158826121c22d4e138186010c1db80849bb715a46ed4e11852202dc1fd4d318c4e0192658c16f05fa0692653c4d31a61144e28983bf07923292289ccb1077a329a288c5110a2616da707c32b065216da68ac07104b23452706c4b507ed382e13382f71c0112e625c8e09861217aa25cc4b9052a02dc1fe4e0787a20db2702c23f011d380e07081289c03036c14a4dff870e0db26fec6271bf70efc31f4df980aa05ec05c4df789d6151a6fac6dd005a042a6f9c5d10c0e123c3004df1806e0dec1db80631bdf35340414ded8c621b2c1f84d138c9e344a6f5c4c509dd1b5602a86d49bd30bf41338d469bcf096c6934de58c1217fa6f1c1630251378616e80b899a705f466945938b2a164c6efc4cb0acd377618b835c9bb30f846ec4cd384ea334a6edc4c50acd34d669a818a9bb317ec6e14dd7876e020a6eac2a30d1e1a7c1774dd38232195430d4dd187a20fe26e7c2410bd5373627c854485f70bec2f54d759aea189a6e5c1e51b9300c41a94dc78c7e344a6e2c63f1ae5370e13a85949b83129c1ff457b8d5215ea6dfc02303b936f610f808e8cfb031c1278071044600dc33e4dbb836e07926dcc3df063e0db26dbc5b9057136d625b85ea9b670c5c1af4db182f6342a6d7c16101ce04626d6c31f070e0d526c8c6c307d5363e2fd827505d1363601681e49aff13ac1aa4d758c9e1b926b5c0d5011d34862b5824686470c9419185b69a3b012c120808e9a13059431f471184ea17dc174470d8c0e174424785fc8e17189c384c64f02311be60608041044e1be2380c0d907f1) (ReplayFast.packedGroup 6 0x101e1138084870302c405780ad013e01640128015004614f42b4856d07f60e9c2c8821d011e32946568c670cfa2d0a0f7cb1d0de22da41b7805900aa31f45c48b0b179205a41c08c9d01920efc1bf8c9f0bc218642038c07096e17ac35c805900ae31545f08c7103fe094433b8dcd03dd1ae602c805718aa008c0d781ab18ca30c411bc2370db919de02c805718aa094433b8d051a4e3a4c0368c65168208e467d467d8a9619f2203c059193a0efc02a8bc9024a101a30cc059193a0efc06480551792186460484a3024a1cb230cc05900ae315402a8bc9015a027c0d2819f05f2051c30c438186de02c404f83ff00b21bc458e805718aa01545e484b5180e04941c082010e450e063788b1d00b201545e484b5180e04941f18c7d193e0e042f086b90e6a108e38185dc880f05a424f8445087a1cd439485dd0dfa1b3c2118407080a04645aac4810d9a196258ec37706ea1bc41b78b1d0162027c1fd8b8a963b2da423c8b5506ee0dd4378836f00b2015458e8c810bc22ecc22684250876174c2f08b9a963b02c404f8b1c96ab0de41bb83750de20dbc058809f171e328c58ecbb307f11bc61b780b1013e009400a86f106a2109c58e837706f22e645a6ce5d07f12c765be87478bc20aea39ecbe1060b3c0418285ea8de32df45b480591dde1d1c5c9825f00b20dfc5cb8b790bc201545a68169077e032402b8b7106de1cf45c88d270cee151c2758b6703fa06ac37881ed16be0aac15c82f917051cf602c8055169a2c745af81250e792c76227805916f201545a68169077e032404d809f00b20054036806f163a2d5477bc14901192de602b805916e2094412e8b7917060bdc7804b91816201640398ee317213bbe1b78b7296fb0dbc012801506a22df41b78eee9ddb12d47764eef8162027c21e83fe96fb2df43a38b7e96fb0ddc02c874716f93ace2da85af087538b62eb8cf199e20a92715c0c703fe094431f8d0f0c4e000c0304e2184ee07fc3de4dd582ce19e2387c70f0bb135fe1138cfe9ac7009400a85bd0b760d52650c021002a328265bc0af013e0a42650c5bd02212dce058809f07f52da65b48bb316e5306e012801506a130665fe837717f1302660383771811302e65084b518151d1e2138746976710f43a34b9b86de15125cac6fd0d1e3a925c6c2ab19312da65b48b7397662dca5b4cb6900b201545a68b9509562d7c092843d0e52121c5a3c4670e551cf602c837f172e2d1c02b8b7106de009400a835309d61cf45b34b6986de02c404f837706f22da45cc8dc117352da65d9836f171a3bb45b4474b83fe1d2a5b4c37506ee2da45c54b738e5a017c3a54b6996e61e345b44b7380ae2dcc0fe874a971b0dbc1ba8377004a005460c8e5d1719306621e8025002a129c1a88b8a80131ad435986551a4e002408c4bb3893e2eca609c723196e1cd25f6c5470a8a130c27a4be1815e027c2a3856d05212ece08a82bb1765136e25e84da8a3b1a3c15445198a3a16ac28c4bdb815a027c0d24bb384be0dbc058809f17660ffc5bf4bd7977604945fb4bb384be0dbc08a80b1013e0164226842707fe2dde6438b5786ea3202592c36f1dd91e8e01280151afd1e362758eee8f171e2c5ed814316511e2e0a2813f1649186664b861917c11dbe27385ea8ecb016402a8ba102462d7a3a6c35308511d1638c863e8e7b07f43914733863a0e6a392c6fd0e3b1a3c151453783a2138212fc3e70f45045639e85370e66178408a80af013e016402b8377188e1d3414a8ef0822b1c9422380ad0a6e027c0d287330bc21cf402c805700aa1c743c6876f17f22fa45cf8bff077a0aac064811517ea363c601825f1ac51cce29b873d0e66111c22080ad013e06945bb8021002a0444056809f034a1e343c5876516ae1d12002c011000a38aa5abc0ff16ad2dde02c805506fe0ddc5e9812518211c96223872496db0d0c338862896d70dec5e445378a6e1cca5a3c05906ee0dec5c445e380aa1e1a29bc4410e7a178c5a385370bc2009400a844706aa1e4c02c8b4986ee0dec63e45378a6e1d325a3c5e30bc2015c02a8021002a2eb4091811116dd1e3e31386af06b91d0671680828bc7111c2f1460d8ada336a2f1c60d0e7a1e3c2f1837700b2015c02a837f00be316c3a08bd28bc717342f1478f8f1e1dba3c8c56d0bd51e3e3c8805700aa008400a85cd08821e2c3b2811101fe1e3c5a4479180ae015401080150b9a1104759878b0e8a1d9408880ff0f1e2ddc103812516da0c0c5a3478f8eca1d1400a802303d61e4477a878f03c6073c1008b6a8efb0a6c6ea45378a6e1df25c3c3171c411ef602c80571832080c61e477d8efa07ac3de4b619d520a8a5a5c68b05091dee09187328e7b1ccc223873d0ef51e1e3c38125024e2d2a3c3cb5b02462e7a3a3c021002a044239ec44108622ecc5b085e11dda1cf402c8057004a00541a887471826303c6048bed170e13fc3c587911dea1e1a3a3c05900aa04943a3878c976702b42208431013e008400a81a51dda1cf45d9811116fd2ece02a8b8582462efa39ec5e118361cf43a2477b88821dea5bac12517fd1dee223877b1dda32425b0c0b1013e0ffc77b477b888e1ccc2e6805900aa10ec2d880570bc2146c3bd8b75004200540888bb3024604945b0477b96ea02b404f8021002a069417c811100b22ecc0918b851736))) (q (ReplayFast.packedGroup 6 0xe40458055177a048c7768c870192037c02b8c470ca21954325862d020a357c20e87a31851045602a8059177a015c6238c7904ba0aac38d868c81c7016c02c836f011601545de8eed190e148402b8c4708f2045412f87b701c606bc1558776835f0164635817f18f20bf43c182f31a821772071c05900b60dbc0458eed190e097c02b874b188d016e1b782930042022c0d7805900aa3bb416c85e10f1a19dc182812300b62f3c5da8ba901c62f1c0ea8b1f08fa0a140a480e11739075602a805900ae048c5d78039013e01b41138337027a03ec6d281d517a219cc1df8e8c866f094437c82eb05710a1602a805900ae2ebc128809f002a11f419b86630c3e36f4142433780aa016409e81491bc62e72071cd63004a005417c80e309ce0d4a19ac22701010c16010808b035e0dbc02c82931dda0b643c686770bc200e402a830501920184313864f066e3be45da80df022e0cd4637433786de016477682d90f1a17840d7803900ae30f402a805900ae2ebc06487170cee0184313833518a6094c0b3863f07ca1c9a19ac2f905710c16045836f00b23bb40d7805718b23be463a42d9835e016402b82d90246037c38b830505f22f6c255833506fe316463a8ca90d1205a438543358246016402b8c5b195631dc657825101921a240b48dfc860b0b6402c8057060a316c6558c771936094406481ff1ba90c1602c805706fe3c0c62c8c75193209440638dd485b3016402a8bcf06fe2f4a149c08b0042095c3bd805900aa2dac5e7425786de3bb211bc23706f60df46554237993a0dfc64f41ed815e027c0128015052615b41a941af86063c02071cdb517b5022e010805901c62fe40458bf3035e32dc11f8059159a0c120d7c05900aa2e8406f805717d603e43b2803906de009400a8b2900da02f40d781ed0c6e0204041821f0a262f9c6af81ab0c5218543258335020a301c20e835083db06bc02c8b29017a01545d080df00ae2fac07c876500720dbc315864d0ca601846af8105022e08045f3841d180a30443d18e0b180e0dec60741af80b22ca405e80551742037c02b8beb01f21d9401c80af013e1e2c0f68c0502ce097415581170cf2195c0fe869b17ce0b64175828d043e08bc0d78bee83db02bc04f805905ee0b145f78d5b035f015c02c8beb035e095c05e806d06de009400a820b0cfe356431586170c7601846af864704022f9c19a8c111b4e301a045c02100b201540718ba101be015c5f580f90eca1a2412886270cf6193c08b8c0503da022c594878b058a39945f7408b8042038c02c81ed027a03e43b2805717d61a24317861f04a207fc063809f002a358404541ed80b201545d080df01f21d9402b8beb0d12189c314864b0c6a031c01c836f020a107460d8c0706720cdc041842516522fbc6a98be70e3e184a071c02100720dbc02c805700aa049c77786b9046e19f404c815b02ba2ef45d78bcf176a0dec1bf868903fe2f245e986270c52178433a864b18361074082800d01c607b415887348cfb0084093805900ae015433e8c59179e31d4367c0df0d9d19f60108127018a00e41b7805900ae01541bd837f04be062c335862b0c9a018433b86dd0d122ebc62a867d18b51b7602c805518e231dc5da867d8f46037c20e8104856b016402b8ef1188d08de35c80c5004200e402c80f9015e027c02b80550dba1bc412f82b51602311c5de867d02b608dc0aa8ef31a3a33046a142b58e320bdc15a471986de008435c86f106f60dfc3de8ab501be3bfc38c47bd80b20dbc02b8ae90f7a316a55ac05900aa2b145e987bd8bc21cf238cc127018a00e402c815b1a9206246a782ab0cd607f464b8c9b0c9a30bc082841d0f451bc635c8eef0042016402b8055190e31645e780df1e020bac17b8b8d1a911b7635c8021024e1c8235cceef0042049c062809f00b2015c02a8015027a051409f86dd18b22f3c5a18be302b6022c10f86b91a5e08c46198c671abe06ac12b8d788d73015402c8bcf00ae316463a86b90d1207fc33c8627193219ec1628e6318cd1b760108145027a016404f8055002a1b740468b1e8dbb04f4010814500b2027c02b80150dba023459746dd8042037c09e837f028a049c02c836f08fa2ce45a28ab50bc21cf459a86cf9aea1a2235cc05904a2097412b8c6f058a318a33eceef0042049c02c8c8704be1cb233bce2100b21ef40fe8c228c33037c6864513802a36fa23ec09f002a02321c0c1450701109603881af0c290e0605f808283df16c421441e7881610a2010cb6908f20dbc02c8057163a07bc1be81e7188e2dc40108c5a83cf2c740f38381084a12cc02c847d157a17aa23ecca10bd51096592838183de0df41bd8b1d16d211e41b78059190e2e4c0108caa846f049469a80608043178402c80550042005408884250a8a174c21d41e783de0dec58e836f00b2008c1c0847d03ce06bc0d58b7318ce08dc619447d80b22dcc5c9438183de0dec378836f0162027c02c83fb16ed079e0f7837d06f62c741b7805900aa079c5e98cab1dda304409280af013e016439181ff03fa31dc74b8c3483cf07bc1bd8b1d16d211e41b780b100b2015401285e117c22dcc5e78c7508fa05a406381ff07021c642a384f903ce15a41e283a70a2511f62f3847900b201545e78c75181e12ec0b48125089a1c5c39684251c5611f421d85d10e6d) (q (ReplayFast.packedGroup 6 0x3540464b1f879e0e9a58ec5230bad2c3619383d7074d16fe2df860096170b3c566c2c902ee04ea562c29b0e492b0e2618abd8ba616da47bc5350a5223da415c185030220aa55ac51d0bb51c5e38b886c944f02d417448cf830a1f3a3dec5d10b6d1ee6302870a8f2b00543ca4781802a1e023dbc2d50e3d1e8e5f684f68f1b02d408f478b81f20a923c1c2d1055d1dee14d82a68eef03fc152460b8b72182c2f5476f882a00ca3b2c5c905aa17ca3afc6071d951d2e30485fc8e8f174c28f474582ea03c409d473d8e4a177216cc2df05b11cde2b88a2c8a3b147437e473580660a8420bc4170b6d1cbe0678dc48e5b14c46cb472b803a078a394c28b04950b6630482d88e4f16e472a4723972a32d2390ccf119691c7e71d8cb48e3705b405c429584c60a5238cc5d30a891c5e0c188048a330e4c28c42d98c0618042e782d88a330e2428c470b8b961802382c18514291be62e085c512dd1bce65a896e8de303246b746ed80a6385a36ec1631a29016e1ed805a8db7032477546cf80da3b82159c0c905651ae61e086f285270f8c14940238ad6008a203c0d71961010602084068d37148c73d468d8186375a344c2671d0d19fe01f8e268cfb030c6f8467b84b2082a33cc0cd0dd912160b58484834f0eec0d3405982f201620eac17903a90e0601f83808cef0b54675467582fa363a339c0d51c09191e05e86468803156c20046638c0a33a2326c5570472185e30b864d011d195e1d483a7081a0c84214464d8036007410e80b7074d18ee09a861d88ba16d416746178146029410e8031074d17d61f085e384de02e22dfc5af0591163e0e8822a8b1b16343ae85690ebd16362b6856b0f7112ee0cc84ba8a2704d412b44b383623462252c2df0bfd123e29381cd1cad11f613281f6884b00b400c81e287cb17446f2433780160d7219ac3a51bb50c16262856909e10bce17c8e7485b30f6c137855d0b210ad6303860085270ddc11b4285867e0cf4467425f945639e451341e18366078212bc40d08b9075e26780328357170467a85f0834f0c641d7839a80bb1424773405b8aba0e9a02cc3d908ae127202bc5d30a2901562c680b70b1d008e10a824480430c5c1de8e131a2e18da00ac05900b6008c02e802100aa0dbc058809f004a00541ba837706f2097c1fc81a717462f541a982570edd008602e805900b6008c010836f06ea097c09380c506f20ddc01c80550162027c02b8025002a0fe40d38bb117aa0d4c2f084d509d61cf45d58bb703fa06ac6af86290c6a187414281d71b7a2c82142c1450669097e02a8d6315850176777836f004601640d3805500b6008407c837706f22f542f0805d17462d3c02c802306f201541bb8bd506de069c6b1805b04be1cf45db425f80b20154011837700ae3be45d8405d9ac601720d3c05506ea0ddc5e540598046016412f837506ee3bbc14981a7181212ac60581690509069e02d802306ea0ddc1bc825f1dde328c2f0836f034e015c62b802102461b3c39e8c728527016c011837506ee0de412f8eef1946178401080f906de079c2264285893e0084091802301be0f24045843d0cb21ca436682b484bf016c3a380210246097c220825f0e521114236872c84bf0dbc012801506a20a1412f843d0e5a304c38286db094a11e423884650e4238fc3954285850a0084090846f0e4d0a1601081210e5a111401081210e5a0dbc0ad80df0046009400a8735087a0d5439481190cb21b34149828507920ad62338480852716fc2e18ef50e5d0a161b7802102421cd421e8729004a00541aa871702b6037c01185db0df632e414287370bea17c41e58261018a343a142c0550ba2123c77a8ec5168d097e1bb802284af0c1c5ed41d588ae04ea0d7c5a70b4610ea08bc15b022d069e6b18b0c822f032c687405b804203e402d85e300460dbc02a83771dda2e1202ec4b70bd6306c273844b0a8d016e02d805d0e45016e011837906ee016402b805b022e2ddc6258c931abe1e3461541178042016c011837506de02c4057809f00ae045c57f8c451abe1a246138c690522380411e8cc107fd045e1b780b1013e009400a8b4c80b7008c1bc837706de02c404f805b192635b40d7405b8c4e193c314802306ee008402b805500b606bc0ea8bbf1896037c08b8c7b034e12ac0458c90834f0084011837700aa2efc06f836f1ac6192c01c8025002a0d441a9841d09ce041409e81a703db0c042f541d584ae06be777802100aa189c327802306ee2ff45df81a382b6045606f811881c712cc2f5408b82d2046202dc6270c9e008c1bb8375004201546408bbb01be016c25a86e517ed016e011837506ee2c94640402386de02c404f80590116016c0118b4901c5008e02c805b01160dbc058809f0046322c1bf80e39ada321a011c02100aa016402d8bbd0246015c623808b06de00540118eed190e032407186271abe398461440e380b6008402a8059177a048c06f836f01163bb464380c901c612ac6448169077e045425b8b01034631ac17e81ed0bd5068e02c8057188e07fc128874481c7016c02c836f0042022c02a8bbd02463bb464380c900ae311c0718c8902d20efc0d18c6b056a094434487450c4d068e02d802100aa01645de812301be0dbc0458eed190e03240718c8902d20efc08a80ad013e0bf40d1813d0232016c02c836f0042) (ReplayFast.packedGroup 6 0x170439688e308ce108248fcc1b179e1004539442194ca252c0e8842091db10044d347e980a6372a370c4bf184d128625f88c11cb22d0a200c4650dc21fa42de84a10816100460d8c2f123e253454881d10b822d8429888ec9253108c26e491f897e1b8460d87e9185e30cc48f8cb50dfa0fd421f89371d8624b2370cc1b185e24444d088bb039a14c4370473d96e214bc39e47e9985e308c60d898d0b8229a423684bf0e5a2382250cc2f185617b425089ff12d225c4494891f0fd20b540c3871e92e317040e88b610a5e2b1421f89bc92d311b44e844a1985617b461789ff12e212844b449ff826a27fc71f4c2b985e308c6188c2b186a11bc49b4c35985630ce56289e09863308c61589a2985f11940e08c1b1525100616f85d108020f92615c513026a12544ffc49717a1274623289d1094227fa614c531120d309e2988b4298472f3c2368a8494d707045358a9c983704d45bc8135006238fc2098c1389260e9c2304a6b88da29aa608c1c11549303e6a283ea880b101437b4c0b819e0fb2604c5b300ad301e352863288471b642114a8b893217f2370c6e10bb929be067825519fd29ae0e08a828def171437b46e18dc23a8a0e0ca6b03821104543846714dd29ce5458a72838316e409a85cd175e38fc20981c10926125c6038da28eef0a6c3bb4b2f83a22cbc48d4a6b981229aa4e8c46d13a1153e25f854e981316e409a85cd1c7e104c24984610382301e1d382a1003a2ec42208110838307045bc498d88da11944c64c05839a1f62535c46d08ca1104535470b8c0a198c1f0870a97e7053c0a8804902212fbe1398ede97db13bc02981dc97d7176c65d85f297cf02d41fc4be38b9e17fa5f0c0d9034a02d41fe4793882a1ef200ac0150f250ea61ec83a897a70f3c1d44781826a38fc5e98b790f02006c016811097a704d45e94bdb97622f56026815297a716d4150846107b20e9c00e811117612f461678e5305952f3e5d78a3697973ac43894bb3976629ba5e4c46d132d1a5616f8694978f0f641d3409f813e11b404f8bb388e6294204fc09f17662eee2378a3e976f174c75a4bb580ae09cc68c44f3898613ca5d9c09f14dd29162e889e6946f291451b4bb1829e054c068808e9473006c0188350946f28e42378465146d28e651c846914c92ebe24a8e3e975723d429a8a2497530a7c16442af853617141574ba384fe0bba00fc077003e2e725d0cb8b05912e662e089ef8b8a170c4f74b8d87b22e3204fc09f1363269c23789888e331c642db478196f2053c0a9801b032a023a2cfcb93059605c40a742a5918214d44bd40b18a5626c2056c46f08ca260204fc09f054a0d341a483470b3e102c2e88a49015a2e6403b8b9b05be2e72056c5d10b7602c43c0860905be0f942f584e701592e7616582cd00f22e2a057c07700f20b32056c0af1dea164204fc2eb054a0d341a3859f1736102c2e88a491732027c0568e95034a109c0aa4b9b813a029c0d28ea097332e2c019813116f12e2e14f82a100652e2603b807502a52a7e0398e6a8f1b13240e142a58b3e2e2c205842901f211045c482a505362e4234ac2cd059601e42d78a9e875b0eb41d4878d08750a9615286950e0e293465a8b90972f0b7c1874b9588ca2a4a5c9c14f02a603440d24b9188de11944e34b898b3e2e2c5c44b8f84c608725c5c4950a252a7e30482df19ca0b34525c26f0bfd100616484010b6d04160828d070315279e30482df0c01167e2cf840d0a2604d423083d9171a1104214843101f229245bc82991496279c54f846f14c52a7e2378721139d279e54f872113cd292e2cf840d026a118428983d9171a10a42188a4901f211045c58a4b08de2982525cb790532292a5c5c59f0a26103409a846107b22e342208b8a971b0c841d34b8b885210c407c8a4916f20a6454e8a4b8b823aaa524c5bb053e13242db478b94922e222cfcb8908ca11bc52544038806167c3c546bb84121aea3c5c78b08512e26543846914a12cd60e5888294d311b42328a6885b30b643048b3493e717042e289f2970b0c841d54b618bb21c7665e86fd0b3a1c722cdc59b16c1147628e85dc949311bc2328a48948f11bc2328a46951307440e788aa949b2934234846514a52936544846f14992e0e15d830e96fb07440e788ae96f30b3c165826d04392dde14d8eaa8d770b4416646918b660b2226fc6910d760a9c5b484de96e701441a94b718a5e32f25b5c1cb11e11cf62cd873c96d30ccc07c8428912b0a6c39e488196d22204237889496d311dc2388a5289430b5465a87b70df6128465c8cea96cf2d9c237847110f9213623b884c96cf293c23b888e90bb2d9c4c1847710b92d9e237847110ad2d7e0298b4f809e10a2260c5710982340c74449d193a211944e946238c46175a3bec2d50ef92d3673b8ec6968f130468185c6914707440e788a2968b119c2398a468b8f15c42e385f08def0a6c37b8e449687073465e4a4588ce11cc2368a449517119c2368a8a968300b410e4b3982760ba41664b3585be16fa597c1cf116112f625e85c31a75116622c85b6958b07443cecac519691c960e8829b0e4a176a210c5db0dfa0fd4347879d08420aa258ec5c316392ca60e8888385360a8a260c4c10ae2153243ccb29165e21e42378882965f11c423b8a38965311cc236847510f52c96025808c9643)))) (q (q (ReplayFast.packedGroup 6 0x12ee30784ba80830304020467f817e19fa264c56d099112e606a84b88dcb0dec01e80628007049436d83770caa1b9400780031c3d299614582890171162e2e7858b0bfd298e028835094bf036469c4a5b841e0b3204fc5ff04de027c16680f70275292e71d85d6948f03ec75549ff861a0b8e1348e8285c30b8c17080b88e53021c39449f780ee01ec230401f814e02a4174801e93e7131c1a384ee93bf197431449dd833205524ebc45b08c238740bc80b88b3f2e2c2cf8032899313240ec84f093a305540a880eb1cdd271e0198131173926fe16a8622937b05c45e8440f868e103c21444178ba6105a4dbc07700f20b3a4d0cc611662307a4aac07b12a906ae0be82ca826704cc0d549959b46117a4c6c26304d2158a4c3c0a117cd250626284f1128225f602984ee8d1b010c34649718b6606d45f6496f82ea25a6078811e92ab0c84019432d865a0e922cbc2750b2d17262e48e4e929b106c0998c1308b611741d3813319a904be097845c8b3f041c098859e856700ec159494b8072018a493c9271df6305a4a0c4c50ace3544278493d809a35aa49bc439085a16da493c203124d24d613981f2925f17045f547958f2a2e4a496cc6d03fe313a493cefb1875247e028811091c703b407785b68f83081c1008c3a8f2b05cc0a74727882a0cc230ec1eb19c517ce5d9846d1775177e04381508357106c22e4025898a15ac10a85630356009409a861d0cea0b32185c17d05d100962dd84c50ad608542b1856707b60e9419084ef09ea00bc012807b0bbe15fc1858087048e035c2f581550c0a151421f8e6e8bbf17cc0d585bb098a15ac10a85630ace0f6c1d2832109de17ac2ef86108be713142b582150ac6159c1ed83a5064213d4017802500f6247c0d587270ad6131410a85670ac60f6c1d2832109ea16ec277860b0bd6238c14c8607038a009403d8247010e12dc556856f13ea26dc2e48795017204b4166814f05a203e45e585f28e4f13142b582150ac6159c1ed807b074a0094017832109ea1c9c3e0891f847609a40c88155087a39ba3e0c215098a15ac2b185bb0ace0f6c1d2832109de1c9c2f5802f004a01ec1238087096e10f43e048e3859e0b2409687108f832fcc2ea812d01721e562c184430a891c9e2b584c5042a159c2b183db074a0c840d585d509de1c9c2bf8545087e28da393c5d50b7618442f5430b8b0e02e4173891e835713142b582150ac6159c1ed807b0e7a238c2d7830b026a1874166872719a606ac3e0430b842a13142b585670ac60f6c39e807b074a009449082cd025a02e4144824702921c9c15d830a83571cf42b785bb026a18741668cdb08f2334c6ec8ef50a7214840d5879492430b6c6f0491f825a0b32476c56b1981238e03d82cf059204b409a82db017200941d2473d810e0a2c123472588320e9a390c53111591c562e985168de717042e289f68dd707445b046e1826a118235dc43d00ad1a4e05180a105d1153625f854c8a4b149455444df8a5e14c446a44a188ce11cc4e3448784ce0ba2210c2d505dd070619f81c0880b122c724440185be37ca1d6c4871c7d082635e86c483830cf450d40ad867614cc756409f85ca292c164405780ae02b404f8a96815b11bc0e080ad00ae027c1048a47053216d409a8e3f175e1184249865701f20eb42e08eab13090eb64d7872113d508262368057013e29da0e0c057013e306c52340ad813e304402bc057153202b40e0820900ae100414c83ad1242171439e41c18382015c54e420994d6015c0568209097e10140e8879d13a6119c4ee440592822484202894a841302b45358bcf00ae10042da81351c92118423c839704120eb60e8879d13c9082649086bb12b102b64d38057815a015c2008209075a108423289df158a2532210c2990b6a04d4724846107b2195c07c8eab175e27ca1d6c057038211bc52f420980ae11bc4c340ad94d6015c5e789f3015a11b44eb8725128902b602b846d1329015e02b8209015a0eb4232894e875b07443ce8b90815b082405643a987520eb2104c05708020a642da81351c7e118424984a10cae03e4210813508c20e5c71f8479175e12fc10486e1124e32d421f86fd126a24fc1fa8ec2841312fc0e884df054e1e7437587150d26154436c82091d460b3429782d119e610fc4e144218b6a38fc09a8461072e11e45d784bf0de6108465a896c8de71bcc37e843f07ea25f4761898a8943100471f8479175e015c25081350b6a11841cb88e308da252435d891c91c70744236879d13b61b862e084210bb5128609a84010b6a11841cb8e3f08f22ebc02b84a11236242435dc421196912865d78057094225bc2e086e11165128602b81c1013e171425044218dfa1bec3748cb90aa21aec679405780ae07045ca405794d610042d982990b6a0704289813508c22ebc249865701f226dc02b846f1279015e1cb8479097e074426f82a70dd61a4c2a6846f0db215bc7518521085e015c5318b4714b51006200842115311cf6205891e8843108420588e311da100439e89210b8a0a6c48fc91f087e24ba48fc52f169a2da4755473d8842238c25f88ed08020744562873d123d166e2cd84dc923f10fc4df48f38ba616dc0ebc4cd03ad238e20081c1153910864768401084225540e88a6b179e2a6c2e08b610a6223ca210cc1b097e29ac4768401123e) (q (ReplayFast.packedGroup 6 0x2f126d9c9d7074202e4097c497025d369e2b3856104de16526d1c0d70349070e10d81c299c301442138ce1022135de5f48125175905de0bb82e89a2b0b7c3fbc7f713cd319e2b48d1497771824633459d877a0fb226ec1d107ea1a3c2ce84dc93270e4c1fb48d382b6062a468c1271775207628582728923173c24885898b1217f23fbc609061e0c3417185fe850b0a143fb88da8e83030c01b87411aed01f603e822313411fde46882850672234a142c28511a11f363e6881d01fa04043fb481d903a03ec4c9409181a202426d0c5cf0c01025e358862906ba025c0314d97879e0e926cac3c51ce1363e69c83bd0f1d35e60a88049029d1dbe027804b02a503be077876e9617085409c80251615165e6ca85970591334e075813a9643012459048f781d605b409d452587b63b8a12fc25f0a4a14bc47b45258a4a2a924cfc48d025d188666983cb0c4126762b58215049124461fa868f1d92137245dc99d11762444247899e899b13341b485149aeb00bc00e810a9adf01ec1ec8e809ad7179c1864bbf977e048c5bf4935926a158a6b1c60f1c95358626584c50a79291e14d8a468d0b08a434282a29abf15b427a4cff819633fa5d1c2d51745138629784e09ab715ac10a85669a630efc0b5863e8d8309d47424665819634c231cc3bf01860ec4229812b0cca198436086390736001c041469b819a37ea12fc25f0d3628ca4aac04d12a9353e02a859507b6159a6a4c0d3046239fa6a1c38d00b9120e25184829a8300f41bd80649a7706e467c82489a730ddc0324d359bda019267ac26319e934c612a8d269a370ef41b88db29a2b131427a4d0181b20f5468048c3863e230a688c15f1d21341606d8d049993057c6644d0d878209846934d07998a120622784809a0b09a469c400980120d72681c3711bb9000e06683bd00050fee1b783fa9823031c6084d01872635b267ac22f052133c6064864299d70eec18c839c99930efc6644ce982ba094c31f4ce580e20964693406581920192671c0cf07e12c6e1e583608a0f08ec49e45038a0e140a461c38700b9214e4618b1a90a310d421585b68fcf32d44f547c98f921f9c42980ff10a11f9e07d80fd121d1f263f387c902021f92669c31706bd32f632981a28c8b16ec3224cb780a60d5a5f5c3af17d5184e18e8612996335141f64caf9a1e0024654c00f06b930764438c2d03fa313a443c201040a305a430c2cf02ee0b223e6c7cd110e03fc4304c1592e2077a55ec49d132a02e2466cc15183922d645a88a311991ece2058abc8f4f36843d984690f4d265605580a700f601dc4ca4ca580ea01e42f382488b27164c2b242378a420de411b4c158402081c1028c14994718dc650c6b3172d327e0a0818a993b0d5c1ca4c69898631a264dc23104ce0b3c0bb80b898c314c46304139898a00bc10a82a114d6376c16783db02720e9264cc07900f6376a046c21500460924069808c992f0b1c2db4c7d98fa2c52644c2750ac531f61bb8b1098ef04f44454c7583721c525b5c0c9018e2be2544c8bd134a0734489495395122dac4a9459d8b3a0a8a639cd89172d31c606a8c6f879e0fea636cd8900cd1a9e35786a69117030c5cb83b10e811b9606486e490c716a44db4747911603fc43147158e2a1d1c1b2854693ff132c2b1470b85be1c2c3dc86630c1227fc5344c6b899615fc2b14c698372147a633c2df061931960e88598837b147c0de8d1a98c70844167401b80363722630c1cf0b31316e2b684f085c70f841714c418ba2126c30041ab82f206aa28bc5cf0afe145a612c4130659307660e81ff03fa309260ecc1d0406310262bc0c7049e364a375c5c10dd531562de85ea820b037c0ad8104987b012c6b5445988b20b3a4d6c56b042a0b3416485b301ee07542b348c3987a230c4d64c5381d603bc22e4c3d828a26b25b6c03d06320ecc5b68c35817a0192619c0550b220f843004b238c120b8430049ad964e04fc59148c382862f62293c9230a4e2412457c8fb11860744457496b839607344d64923986630d447c4909921225ac0e589229213073c0e68908986b148c47f4c338a5614c45504527954a149c55445338a662a92014c0290171304601d8c109863081c0344c2f8076018a615c0370101309e073812a842f160c10b856298470f6422b8ee2983f113c1ec8ee28d171a2c1414c1b84a63442608c20300c12fb601b8062941b028405a83fa912f0064017835290e30f041138a6e8d5b01c412782211a0109ae356863c837306e41358d1890172e4c0b7814e8fab1f54506880b030621c23eac7d5112e060441947d5830e06143ea4b718ad22dc238ec48b08b909ce13981f68b37117423083d9064224845ce45998e3a16642cd471d8e3a175a5a5c0c7169601925f5c3bb07d92f9e02981e4865f16c422e8461065e2f1a5e7c3d907492f2e1d1845a9783014c4aa492d8f8224b210cc219041e015a5ddc03901c204fc062812b13be018a5d9c16902292e5e1e1831d06b92e56070815902552e4607881d496eb03541e7808d003a0e925b8c4c50ac52da606380648c2707f43094b61899629aa5a3c1350b6a0b2a5a1cb7517812cc609a82ca958b04047524a9b86ea328a309c03b0c2634c2548ce6700c907be2b681ef09e929ce53582150d2129ae2b58e388db70ef436d41a38242068a534c609172d) (ReplayFast.packedGroup 6 0x1e745bb81c501f213cc5ed813511ad3996379847311922ddc07f88149cc70714730c79d138133fe07c8c3e90ff11d4239887e98db11cc52a47b7996a1c1c3518c6d079a1edc210815f19fd397e2e2829b01fe3aaa729cea50b9204843db42b182420ac26e6c5b1091637347024e1b91d214ac53e40b18162230224ac4951d89383e24a8e1a945b20bc236882091af119c767484b91ae11dc42548ff88e6212246ac8ff11aa14ac51648ff8a6a14a447f4b259ca623a227bc4f70a4227cc2dd87a709de16c42d58e0e926b07e449a4247964a091a27bc7a70a4213dc278834d1c6125c62d9897109e1395e23b8a3a9cab102c21d4a6d88e629b2097c413025d394e236847311b1393e3598ce49c9706540a74e498b7a10342db4e45848a360c1234e0f99de10a2514c4430a65285e237846d1475270e2b7892e8daf14cc36b4875882a23ca439c87310ea285a36bc9c114421b5c37e868f145225ec14d82a3039e235236fc08906a5041609081048daf175c2ec85c5138516062c0858301711436707850c8a9f1b7c36b854e9c87102c4794b3f99162cfc6498021190538ee0968a649c73126405c4c7f857629a25dcc5d116770aec5244b378c120bf45dc4a25944a2cec1d883af166d2cee63f83b71675289659e8c8f076632022c4c5d109321622510ca21087a2866512846f14312fbe199840388061bda405c96f1015229611388a488b7122c22d4015802a2fba2fac0150be91c6e00a871a9bab00546ea4dcb802a372a524c01514911cd600a873499df00546774bb9802a2ee2601c01518050f7e00a83de8e1700543854db3802a36ca3fbc0150fed35be00a8d6e81df005407741d7802a075a479c01511e5255600a8954978300545e04d05802a3412360c0150d81326e00a8c9a9c6300547214abd802a2af2591c01516452e8600a8ba0805300540144a65802a2992170c01505c1297e00a8a5e8b3700542cd42e3802a0b8a4e3c015138d275e00a89d68b3f00542cf4921802a24825c5c01517152e7600a8b9c9c57005475e4e29802a3b02713c0151d05388600a8e688d1300543444e1f802a38c20c8c015032102e600a80b887e700541f94033802a00ca208c015082128865108a1c9c3b060417a479389a21e4a510c873175e119c51045f78bee29aa392c48b0e3a1c9422f4463961a118a439c47508e621ca5a3c5b30cea158a348c2150d22356a515c34d1dae10a250fcb470dc1070650f81c114552f2e00a8dcb179600ca70bc5b7194f00546534e0b8afe2d82702c48b1cbd16b624a8a4488b7279c2d682d908b537f62e88e3d12de3b126fdc57f1d9537c62b585ea9bdb05b40a3819c9bd700542b58a51042a356c2b285b310c2341214ac0d70529379618b83409a5707143ce47978c1e34aa00ac015087e1e5a3dac6550db51e5e22187b508da11bc3cb4de18b7a36a26edc3bd06b9376622783a49a2b15b462a4caf8126018a5f1c60717c530960af818a9813109c48f45df832a177a5f7c5b51b962f5610d82ce953701445ea47118ad6085472682cd0b5216cc0be85eb0e2229aa524c2df015e3452149c293153632aa28dc5b30b5e16d428d8bef18111cd62dd8a490e6913d62638699068e13d2544c3b10c8d254e4a98a888e3701dc38d45338a66137e26f8a290a6a23e2299ca330a662412595c3d71849002e1108b2a801332bc005800888ab16dc196c45507b20cb265dc4a31975152e2a58d329baf09fc4b14d4587760ec41f58d45010934961e58d249bab16dc6e5c41b083200ca6d6c3c107e136466ad83db14d5360e02581e2909b11bc42649df972a277c0304d21870a0d62528c2151a41224e449887f08e229422fac0790be934260378d0899770eec0668d111b2131b665a8cbb0ec92cbe59788c5123707340e7891a90eb11dc23988748e5f0f043974c0397162f425dcc5ff05c618025d2c4cb10a1018601c80c5024e01824ccc37513312dee08f816f17f92d8e038824f1a4d28266018aac9333377401e8c6c8e671ccc6c18b9686db174418f8dcb06d9170e2e1852b0bad040606181009047193c0d147fb87b60e923e9c05309d636b23a3c0bd1d3504061d883bb0de903f6080874701fa03ec4cc410190461f4c08087fa912711bc23b889290bf2d8c0918ba4830b269442f818512e522465bd8bf502422ee212ec8970851096612e8259187120b60c18a09112206044164705953a1c1444f4dcd9da6116a6e5c4991c51327e0ac8c9e91a3056446847b38b7a1eca62bc07118ad30c60638c3098170f04605401f805a007a6e4c1ff1d1d1cce1e1873296ab0e245aa4d33875e33aa681c3bd1a0513362e984cc99db08d4676451782de34ca267c4cb0a2d085e267821697db02f45f64c35806e30d25cac13f1729005e01580168923181c24848f7828e23da537c5691bd50b9606a8e2e813f0b9404f402186e200824ebc41313ad25361e08a6e803f00644a64017802e007a194c31f065210a25aac3d11b3d178e5aa811487bf15842b383df0bc537160688e2e9b7f034477b4cef809e33ba64fc0bf193d30ae1118c2a9aff01341908352919f03046bf42ff85fe17aa2f7c26f0aba38d22bec16b0bde15f2437cb49190d07de13881f68307233c0c1818710dd233e46788069b7b135429f4db58b761e42601caa90ae22aaa5e2cc03024a))) (q (ReplayFast.packedGroup 6 0x2c42e285d70dfa1a3c18d87e103921ba43f641c980260c6c40387e108121f3c05885c50bae1bf434781c9103e2b144da41c98b7a004c18d88070fc2102405885c50bae1bec34b86fd0d1e26d429581c905aa135c420856d1b5202c42e285d70dfa1a3c2ea82bd00260c6c40387e1081226d40e484d70ada220c0e287070d4620b40d0861a881302c42e285d70df61a5c37e868f0812207c239881288131cc405889b511063a9429581c9038a03e4168883503de103c1a689c7042221b218dc31b002602c42e285d70dfa1a3c20f89b48637102405885c50bae1bf43478013136a1ddc228831b166a239a228c6bb0813004c4da80b10b8a175c37e868f00261ddc54085d5016217142eb84510dfa1a3c38386a308120af437b843d0cad1bde0098902881302c42e285d70dfa1a3c2ea82bd00261ddc37b8ea501f2102237bca750392239a374cb35136911460098a108393073c4414013802620040e48013016226ec464896d124a177438386a31a96072c093851c839302c437481c9002625b42ee87070d4621ac4648e1d01f6080c28e41c98026072443283ad08a1072600986f7002627340e4856d002611a44f08c550952144a37bc9cd08de27920e4c0b1002623244b681c913d11ba600989ba839312fc0e7892881cb1f4423b88148027082c0728013016217142eb86fd0d1e1f8c0e487ef166a1fe20e4c8090fc616ec2e285d70df61a5c37e868f0ada07246d4884505aa1fe4295c5c51106188c0fd82ae839320bc237881481cb039429580b10b8a175c37e868f03921ba405885c50bae1c1c35188c1132e245c2338d4b1056268a374c77711d22cd44a341c981ca1ba429580130b7615b46d480b10b8a175c37d86970dfa1a3c0e4899708ce0eb44d141c98eee0722072c6e90a5628041d680e48dd317cc295c43d0a55195e4418ea5038a03e432b452b8a56004c37089b1016217142eb85d5057a1c1c35186fd0d1e220c75281c501f2015c32bc56d10161e1c0bf865705e91b8646b88f48a5710f4295465784ee249c2a6c1b9048914ae505846f13f1100e1c98546808f007c09a8bf28027011c295801318c2011c14bc6f7132d011e21e80468027011c058843d0b8a175c37e86e907ea3b1c751868f00261532023c047052e215402f85d50162195c22640478162011c41b8c610fe611bc3f840478b8a175c37e868f07ea1f7c3ec8ec7008e100c3ee42978dc210fc14b852b18c2265a37bc47313111b8621f8b248caf23e44bb88c08c370bd413b81fb048a06e45f445518212041c718454d917211cc45b40139652011c00944a1914622d40e6890a88a312844ec441f907a3a9c44e4409887a102c412878b1dca195c370431b8fda1ddc4a2420b90fe10f444941c9932e2a14729882081cb119c5014047996a1bec2e2829b083d004e0238e33097e3a940e486f706360394009861b1ab21024228854d0aa2096c1054879893638e2415c17f10f11f2e20882111dd1135e44c88351d4e26d2201c79d0666135c20147178f9620ac38b8a06819f033c6d64877817a30aa241c3bf09051c762d7871c8a7314e443b401f805e007a2cdc9f70b351cbe12a872e93db01d464d409f8166027a4e9c4131b65263e1bb8d8e93031714523407d84ee01f23a0c3b10e8125060658ce88d37057c34d448382be120a31cc1650c7102362b5808c911f15a44a0486d815e2e82412c14f12de1e1c4098c3f08d220923e5c86d0f96061c44749778bba1bf434783f5097e2fbc763495988d62602467cc8319160dc4649471d8b6a2eac38e4323864601441ab45a180da233a20fc4bf169a107c2d0493f86d2147a24cc9cb08de278a170c3e509320b8243cc135187e2fcc01680ed16f114ae6368a76854b04d45e840b1854a10fc0584297945a11b472f89a6816317540588983131e274c72f8e58816321e41528521016225dc49f8056847708ec14b40b19c3625642958e5f0161274e3f18531106d260e53b853111d114ae41d852b0fc525fe07c8e5090f3260c152844310f122264f4852313d92166444885908e6215a444c47508ee25fa43fc87f111127264e5847710d125664ac88c8938b11dc44d498f93d214c44644983887e0a924bbc4430549256629589ec927f0d9426484c3176a21da47fc8390ffe0b544024889947e11dc444451b8b52146a442cb45147611a4533486790ce221246cca1714da293a442ce5711092136426879d10b9235649f846f12b121f65e4898f08e6260a432c865139211cc4e9486588de11b44e2484d90ca11c423b89c89093213446c84711091219e23a847310f915f61e6857c90cb219423788669097212c23a88fe90ef174c75b42a5854a235236bc131138e054c167814f010e12dc1808ee51c51091e123824489bf16ac6e642a589be28742ea85210dae130c62d81c51cc20a9242ac5d50dad137e26f843d00ae287443b897708ee215243bca1d1c862ddc43b4e43943a27025d5c48b1755287626f843d14391bce76a86f297570b0c15a4b778b8a11dc5238814943b14d45d588d788de2372439c5bd1c8513ce1bf8379190d137e26f84c309e6148415288730986398c62d48738a42316c0e285350f3a2322279c4f3143a13cc29a88e889e70a9426f88d710e6270449984f303961e7246bc87f054a14d426f84f38a42399402b8ed51192) (q (ReplayFast.packedGroup 6 0x1b6419f8c6513151b66632899a8c4b1b6438185d718ca1be22d8c43d002a176437e83f50b6218943758ead132e0cfc4c446258bb21bf434784db08e6219459a89908b6316c4630890f08e624322d8c94308e624e2207cc6110b10a1600a85d50a4e00542078285097a12ec00fc5b10dd6007c45e45b1915611bc45344bd916223f463288c4897723c423788da850b00541428b9909790a162078285002a175415d85b10c4a245c0e684ba8c4b17540e784ba8b63176437e868f135616c459a84988b631fac21f805f126112f62d8891b097a26cc63289608b6326bc4f5862512bd136e4c28b35139512ee29f8c2c881f10f4142c285081e2c92247c8b111fa2ca4462447d85760c32207c015050a0fce46c8c6110f90a1626d8b99002a17542d882bb081e1e5c23e85271ac61e5c13382d116ba00542ea85d70dfa0a142478479097635a41f9448f87ea1c3c247846711762a3c26e8950850b150c6418c1d0509103e2d8801510ce212c630840e8b63175400a84db05760eb4221810f04be150c6168b8119063b343e481cd0509136e00a85b1146e00546cc8b99123e136c36bc13517b5136e2ea82bb002a149c26d45b188860d3a26dc0151b32247c1a783330bae1bf41fa839117023b3426d87cc8b37072c610455181863512197c5b10aa210a2105c6fd0bae17644f741c3902a00cc2da83690875007e23788b6802b070c105801500260cbc2b685bb003d0cbe0e1832f0415070e10581c3002907263048c548387319c64c80250386072200ac01513b211cc4e6401f98aa32940f78347069a1624108824505fe21b200ac01f002a1b822c4cb8b0066109c36b432f802a015a0e4c34d068e00cc213813117b500562dd80150ada0724660801283930054012820a802b10f4768801504161e040094015887a00520e1c4c5038500567688569041616ec64c8c67198204d42ad8da9153600544cf8c02803f166c1058589003e0cbc14d85c5114617542eb86fb0d2e015c68a8ca5039207be6af855103dd072668a8ca50b760d241a3834d1716072439884e30e311cc66528b8b18b6132471881070dad166e21e801e8b13082c00f8c6706920cbc45188b9004a24cc02f87ee8697162443f401f8fe2004c1a5856d0b76007c6608a36803f082c1a587310fe2004c2ea85bb0ada336c3948db5194a04d400f87a314722a6c6e5859a8fe3082c012834a8e63082c2b685bb0baa330449480128697082c1a580130f020cbc45188b9127611a44a7434b8baa082c63383050fe215a419788a30b761cc41a589028e6322e44a38467129d0d2e2ad813515362e7417d82ff124d0cbe4c4892500260cbc4a28344865f26244928297065e0d1623789a6865f082c00988a30baa112415d8d630f2e0b4439884bb08f21c3c4b689b8803f007c4ca8135065e357c1a583451c5625fe5c58c62928b15b44a2497785761e5a4b6c19918fd25662398996928b16ec6604925924a17541058929804a240e18287f1051e240a492c5690b7633044d8490b887a2172481c2bb124d18963128b3491eb10f442448e7887a18421bbcc7906ee31ea46bc08d009a26720e1c29f038522e60e5889483870c143f881c29147148418280b08bc705a42f1448f94fe29ec475848f129122762818511046e0e545104829913a24121ccc8290732205a2b2c3591dce159244ecdd71429153e2a78ea2913327ec509839914091dbe3b78bb09127161c2c280b890ff21e4591423b809608ea43dc5b10ac121d62908a6f016121be538833f14a50dd620987bc8673322c1ba8c8283830ce40e045fd87b617f23a6c5b109a21d3212ec40b087e0972435c5630aca13441d2480f811a01244ce47ed8fda203a434c03b1a71216e5ac885a90cb275442fc4731395216e6538e4890af28c450d839914450ba6164886105d11e0e21387828f170d646dc85608f071e0c3c5433d89a60cf2422c96f0866095a19ecca7067a01e43e5436786ce369a2cac84517ed156e09a8419074611822a9c0b7144d0e7e05180a50b290cf602a8ca70ab6154c054839e8673215c53c8339067a295a42bc33b067a2902231c42f08c521161ba8bf886630ea419848418ba21614545439f89a21f2c66a8594825f04bc1cf89d6907b30040928bc2906b0e3421d46e78dce14aa40fcddf103d20be29e84f28def015437b8c94905b174c0eb851e87530ea401783aa9057038431c45058a0a2142412c85f024e04945a8481f8996205620b88750065202626587b286ab00bc1aa480791ea0f9c46e47f3981a04945e647ed8fda20ba3f8c1b9103a2dc21cfc39f01711bde37b8a2e8fdb0f9c40a47e199e2190c05e8b3c8fbb1f7427e84ff19191f7662384fb18a11f66623837718951f466a785628f9f1f2c6638d4f09a233523e5c5630aca01ec653478b80a20d5232bc65717f91e0e017801d02191d7e6b3819e852703140c64237846e0a4a398c0db1c2114ae295837f06f6320a279c4f30e611cde4378b4916ad1cc6649837719151bde39b8a348dd30f9c530465786f62fda30dc2690b2114ae649837d190114760c88d78881f103c23b895889af10340f4832108c11146235846910f5107e23a8868882325fc28e440f90ae11a442d44098e3a16da18dc48b0ebd07a62068c1304ad072620885b50f9608440f487830591004e00989f10026) (ReplayFast.packedGroup 6 0xdc61d8927182e0a0c67e469181b22fa434887cd82be056c626843317591a463488c470796036c61d82550ade0354596803700da036405d80a10f9a0e7c67e47cd871e036c61d809d1b92249c275805306a600bc41685408d23036c61d825501aa2cb401b806d01b22fa405d80a5013a2b8c1c1831f19b210bc21b842b189a2eb46bb83cd02be33f408b892701ba06dc3e6463b98961f641bd8dff18890e7e5f48d77024e342c5b742d9826a0854388863a848f15ac10a8a730d2226b416c83db073e331c12347cf8b761f3a225c3f708960d3a45ac0c51b8d1be637c81de916313ac1a748af88ae2f3a455c037017a36546038082915301c46f348a793ea0a5c4f4488d9bba0d846428501188922160ca80b890ff077c56d886790ce22ba43ec73710a9219e433896b16fa2462433c8fb12d625720bec17d1c41215643e886712f6148451988550162398c182487d90fa288451a487d90ce28cc42a897b10ce28cc2ec86fd0d1e21f40e28883138121f643380151465219e2228a188f23319c01288d68c0b18142dc879090cb071400f4449804a11223f2c7e5141d21764a7827f11dd216610a8b389097076c0ec803281ef16dc0db80f7178121260628068908301cc1e18d2690670edc40ac37110290a0e06582271b3a060414148158c6e1aac35983171a360d0c27c8dbc8943128445a8973039624aa409c29700250fce30482df07e6112239ace4d0b66356a256c40b068e0d3439a4209900608240d34241987a090425640c181822d8a407c8e31cdd200e1dd83af0ddd16761b8859c8793193c35783c91952022a3b7cdcf0edd1ff641987fd05aa200a3fbc0b71af51fc66d180b31a8d1c064de82ca86ab00641aa46639dca1c02139c0a31aad07de0fb82730cc50f761f083dc8fdf311c1e48c4c8fcb23e413f895a8f1b08443c64727882a1c9c21d83d909391f5e124829504951f3e2b48cc08f9b014c01943df87ae0f7a3e4c1b1126907960f28be7169d150e2a18c1c8f4726343e7478184fe245a3a5c74b1a3e22b23a5c1cd03a22302395c72b0fae073c3f2473d8bce0c4a398c109153610a211bc34f046d1ba654e86e914651cae0e88c048943135425046a78d4e379225dc21117510236099808c852f12ec14b852f09aa110c42a44bb852e14bc26a8855087e12ea2fecd6f0bf91ca629f8b068e43138467743f387e6294238cc2bb160d0a5e00f81c50b320a5a270c0310e550cee39e8920852f007c14b8989038a135419d84e08e1b224c539470392de047c15082ca8df3373c4e8458398d606e426744e1887e2152228c451150e11c444642e9842a2d842c182e8884710a40278d8d02150cee19d842309c11b9e2c087148db30b4413b8622881316f420684df0811103e3128c611216103a312c8f5109518860658104825f00ac097445188ca11422bec2610af90dce1b986208c37033466444958ba212522d8c2c1168d02365a98bca803f007c16f808c8a6f1824420408d803e175429b860908fa0a2c14480af011a21e46d0408d803e175429b860908fa0a2404685b10ba230ca2d8c3e5003d023629b8345011914de00f85370b620b7c30485d508fa3a646be861b0b9e0aec3fb45b1803e023429b82df0baa161c304847d052206545c14537803e0b7c1f244db8ba21d2a046c08d1092023426d8c61011a2172224c215135a16fa200cc6511590fd60e5895a826f15fc386408d8802007a023c57f17c5007e00f804701620d142ea8015003e011c05887a700460854046828b003a149c2658b611b2212f42c08921026e0b32023c3f5008e0a14630890687eb011c00a8aa6808f011c23b85d90dfa0fd4142801f002a0d1422486250b8214dc25f872d0dc114de2378a98889329542378a96868b15ac011899d0e5201d404483f3124236442d98ca702623932023c477003e00540238b5d0c1e175462a84490a8e21544bb82bb051208fc6b189dd084e0b743738338808f11dc2ec86fd07ea0a1400f83450a6e011c46e81cf1d46244440980ff1479011e1428477003e06641a280470b6214da312c8dd039e3a8c52e45b188e6318423488e08a6f005400f8477068a06640238884868b2d7447685a90b4a0d1228dc215011a235c4078019003a394425e85b3159a393226dc01516cd12f66ad8d91074911de1428015097a11dc63088dc88ef318423b884e897b271452a43458ad61ca4011899d1b2227b41f9428593120a141a243f3842a1a441668a7307b638ea142c989087a256200fc015050a0fcc00f448f98522a9a1f9c3f30a4202c42ea833f0a650fce1f9848f097714c4592448f8a62175429988dd08e611244c143f38baa02c42998521067e23642ea8a28867f0d9428d8808815b1c844ad401f891e00541f980ad003e12f2056c015091e0fcc05688d518ca26e2056c015091e0cfc1f984bb0dd626241f985d90dfa0fd437580ad08de10fc4bc44bb802a123c1f984bb18c2243225dc015091e0fcc23789530b32244a1f9c4bb0c4a176437e868f07e6136c49c43f38bb21bf4347846f12a6269444189e2867f005419f801507e6123e2d88015087a0cfe36c88eb116223f446f88cb118a0cfc2478ea90a6d1b6636c86f90dd6230237cc8a708e622a236cc8db08e623922d8c43d0b6118964d789eb1172257a2d8c5b1002a2a9c4b286251d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x36605080a3014a016462584a317d2387c59680d718760efc02e86470c6e1acc315832b03aa340c1b08c4509f213ac1c88540819f016462584a317d2035c61d80a10146029470f8b2d077e017418e80cf19462a22067c05918960ec402e80bb0146087c1138223182e30e471a8549073a1a946b9400180b2312c62683bf00ba00046238117165a12045f480d7187600dc0608c49076203642a882790de1030601b80d71876033c02c8c4b077e017405d801107d61bc436289270c6a191c10f82230bf5004606b8c3b00da016462583bf00ba02ec05280a1076e016c6228c390642093c1d38549002234b46ac86411dba05940d340118446093c10681ad0352004460b8bc11a2e03040b2816917ba03c45d6405b876e016c1908c448903057c02c8c4b077e017405d80a508961b1c36983eb07620edc6248c4509023b8a225c17f00ba016462586b30c562fb46bb812716de03a4681833798123112067cc51019e30ec06b8be900ba016462583370cf21b1c361844b0da215dc241444b80ba1acc58d433797d201b402c8c4b00ba186a067c06d00b2312c1df805d0176028412a80cf0d8618fc6848169034f2f744b48bac822f00046238c4d00ba016462580d301a230ec5f48117189201cc0d38c5104aa186a0d3cc49063a03445f480d3187601646258c4d00ba15bc19b81a718890cde1df803d10060ebc37886c70d8a32ec10382030d561af412783430a9e34ca0d3cc49063a03445f4815f01a630ec02c8c4b077e017405d81a71872345c5b141a7809a312406980591896028c0d381d5046a38d40f084eb111d07564938869182d069e18e805918960efc02e878e822f034c61d805918960efc02e8ce301a22fa402c8c4b077e017436386c30d66045c19b869a822f034c61d805918960294571825304aa093c6218c51187215741d383151db61b8c2fc84f90b2d00066268001022e312419381a7165a034c0ea41a7989a069c00041d583aa30ea0d3c1171892112c61d80d7034d112e19381d584aa093c628805b1871069e08b8c490132016462583bf034e189c3688d06834f01740ea411780b2312c1df805d022e1b1c362862b0d561af40d38c3b01a6035c59681d5911a2fb20d3c05d00b2312c1298255049e310c6288c3903aa2cb40d38c4511860caa0d3c1a708a61a42195cdc91869075613b805d01a22fa40ea8c4f125a30c40308d771b622dba0eacc5100ba016462585211186311401e83af1a820c6469983430406153a08bc05d00b2312c05d83eb07622cb40698ce31875000602c8c4b189a0efc04d8b2d01a6034461d811717d20164625805d0176223436386c30c561a6c0008062822f017402c8ce31895026e02c8c4b189a0efc02e80bb00da10dc5d681690135036601b8c3b00da016462583bf00ba02ec1d8855107d6088c3618c391a1234c45ee82c51885026e31f809b0d86113c1f583b101b1017602c8c4b00ba0dfc62740d9998a312202ec05d00b2029406c85090c75036602e8059189602ec0528ae301b2313408b8c451bfe0c7c27c8505086e2eb40b481d51876034c06b8b2d17d235dc251837d16de0144195437d828a344c0d1432b813a2e2a0eac09d03aa2cb40268b8a83ab01646258c5104aa31341e080bb014a01b476e857d0d52310c2bc854905820e9c75c411780b20dec62540d9885e01763ec80598176036c06a8c3b165a00dc33f80591822018c3a38c1706de372402e8ebb09d6112c2a3405d822e314406d8c3b01aa2cb433f80590e8e372401b80bb00c603645f487cd06de304460b80a501462b8c21788c30a1201746268c45086e10d41ac85910a8a0c541958bad1892152422083b3078a203c1ce8b6f0c321afa02cc67f022e314406c8be901aa2cb406d8c3b0176029405186270c5218ac352863500b20dbc3e681d516de1a1c62688b1117231141be8c4f0a1201741ac8591062a31242a483b3078a0e7245cc427116f0c7c53148b186de01b46238ebb0fde0de421389410182313c6218c391162305c6ce81410d230b145ee4687894e10bc62383791326313a2fdc5ef1871016606c8be90f9a01641c4885483ab18b433686290c6a05141c0846f03150166623862d0cda189c327867f022e314406c8be901aa2cb406d8c3b01761a1c1e187ef1892129c2198bad1b5e04645ee80dd00b207542fd813d1b16310a343c6270d5e18ac0608c3906ba2e5c18a805b189119fe06c80a1073d056e6048eba822f0354596803701b202ec3488117189a19fc75d815b00c60f2e2198d7682b719fc62383cb022e313406d8c3b04aa0354596806d01b22fa405d862702b618fc0ac8bdc8cff045c141c42f1899045e34880db187609542b780d5165a00dc03680d917d202ec1e6815f0d9e190431f86b30c5618d433386871d7622dc67e811716de051433f827f0311045e06c8be902be0354596806d079a02ec06d8c3b04aa1a4462286cf0c5615bc35986871d7622dc141809d15c6013c21b8bad085610d408b81b701ba00cc1938c491c46087c34c48b781b2223621b8d768d0f2fb46bb8437111a311a0adc6290c6a189c3488c4501b630ec12a80d5165a00dc03680d917d202ec34389410c7e310c0ad8bad116e0ecc6248b91027a21dc41648b7810a088c416c2c518711a1e1e583c7188e3b64624428380da18fc34386410c6a) (q (ReplayFast.packedGroup 6 0x44061806d0002016409e868d0c660a44126809b8c7e059c02dc163175a25bc5ee405980122fa46f48c4300220edc061806d0002016436286c30d7a0a44126826304d218fc6988c3918a2059c0b18c4d0a962eb45ee8b9118910166377849f0ebd01065968c3b00821aac61d8b2d008218ac19586b3076e01643c48d03071a311a020c3b70c6e1afc36386470082302c10f8223182e314461c81b30bde09bc10e8c490a9233aa02ccc3b076e010c03686b30c5630d4195892700b22dbc02d8d03188e10dc5718bad00ba1cbc6288d43062a105421a834309aa1c8202ec1690505016e5b7802f01d203ac5d68bdd02c21cbc6288d431a06311a02cc123175a340c21b8c4680230f041df8c5105c63132004c00902fe35dc008805902f60b2a02cc17f073d00460bf896f1aed00360748c09086e3aea004c009165a05fc1e58c4d02be049c5b78d7701d203141cf8db112de10dc0598bdd188e1fbc0a0815b066e310c01b806d0002377435886b30c6a349c0408253043e0a4461d400982fe0f2c626815f024e2dbc6bb80e9018a01241cf817b02ea2f7421b8cdf0fde311c0378c43009201d409e8009037e00cc18a800d06ba1acc69382531d1630ea006c36f141a1f62004cc4700de30e412c86dd19ca34f4007800d0d66356433d835d043e1f6449e8eba80030284008839f00b62cb40698c3b001231340088be900b2312c02e809b000230e204dc071049e186a000c05b165a034c61d8009189a00445f4815f00b2312c25183bf000216cc2d785b501762b8c64b82c117ba310c03782ed1835016e0048c4d00222fa402c8c4b09460efc02e80bb00b60fac3628635013600dc041409b81822dbc0088be90136028409e8141019d016e02c8c4b076e016c62240c180b2312c0048c4d00222fa425183bf00ba02ec01f8145034e311402d8c0f0105016e04d8059189602941d880c08023002462680a50142028c70f80d7165a30ec02d8b6f0022197c068811717ba05940a18e0281a3004431b80a10146029470f8b2d013601646258e1315123114060cee31891004602d8b6f0142028c0528e1f165a0024626805d0d6618ac5f68123175a10dc6238011172e030202dc0a10146029470f8b2d006e035c04d8009189a00042d785b500ba0164625809d15c603b447b8bdd02ca034402d81b519de0c54113892d03c6077426a84eb043e31141db8e1304d60d0a113c0010142028c0528e1f165a01b401b80d7187601646258009189a0efc02e87e104a6093c62182c11871016e05080a3014a387c596806d006e035c61d80591896002462683bf00ba02ec4938c17186a1f84113862904aa093c31a8c5118722a24042805b1891034606b8c3b0142028c0528e1f165a017402c8c4b009e01444938c17188a30d41138d4d1c25026e00480010b6a117402c8c4b001231341df800101420b0c62182c702d630e404d8b2d01a6034461d8be918ae128c176866d073e0a4a04dc0010586310c163825918720024626816b00b2312c1df80bb04ee30ec06b8be90946026c672844b188d09de00082c7187201c41618c4304b20024626816b04ee088c02c8c4b001231341df80010b6616bc2da805d01762b8c01b8cf102021bd44938c49076e03dc622420d82d2078621b8bac8183030462441a7876e303c3464117800216cc2d785b515c6088c08b400980b2312c0048c4503c21b9431386af1a06069a0f0c4330012311402c8c4b085e311c05280a1014635dc70f8b2d076e120a004c059189600241de81a7885e311a08bcc97187100260008059189600242178433188e2eb408b86db0caa36bc1618bdc822f00040918b6f01da3022004cc43013a029405181a717d2389c61d8253022e2cb401b806d0002017405d842f0866311c5d681670012192432181230d6e249c5b78b97036a03b45e08c48834f016406c8c4a822f016462580d117d203662178117188d033e6698bdc8003069c59680591896033c62383bd0002017405280a1014602740f08be90956389c61d820d01b20cb42418c45072209e46248a21093a113c3994481890218da241c059189602ec2ce86c709031acc681432d9876305c0ea8d4d008109e619086ec841b027405280010146033c62381a703c22fa47138c3b165a017402c8c4b07620edc6248c4506420834315832b0dda0752106c001034e2cb402c8c4b076231241db8c45064222bc5ee8b8d065a027405280a3019e311c0f08be91c4e30ec1de8ae3086210cc2db8bad0ab205843678c5083c3016408b8c4a835b2f746118c48834f01646258001019e311c0688be9022f10cc0018bac819f10bc000c0591896029405080a315c631341df800109462fa470f80d7165a30ec0088c47019e03641c684350856143206cc05d00b2312c05d8e6d0655033e0008011188e028405180a500b2312c62684a317d2387c5968ae307620edc6248c45161a2e9469040118142028c0528059189631342518be91c3e2cb401b80d7187601740678c4901b20edc0088c4518a20c847718255074e045c5a58dc90dda249a08bcc4b076e311461d821f044e088c03f8c171872014c0d981e1011a13ac496884e81b3033c62480a10146029402c8c4b09462fa470f8b2d00da035c61d83bf00ba036410f82270446305c61c85ef1c6a31442a482550e5e1ae423f857b0d91) (ReplayFast.packedGroup 6 0x2eb40b083c90256307c626409980de043c002813d029a0262049c06f021d01fe03f8c4507ee024c62540998cfa2cb2049c37b10a902463f78ddc81031fb4625407f810201bc1aa807f188e11340028ae30b9a238c27184e5189e30741bc87da810301bc48f407f80de22da021cd0300860edc353406f887e016c625806f00b6312c2138c4506f61074002880d007a1b9431386290c9e19c46f28341188e003c510842f102210dc626847f02322eb2037c427076a311202dc43f07ed01665cb8c46808300041e783fc802336bc5ee4009863a0f0c3c78bec800b001459680bd00da0044625800917d2000425a8041033e36940ab8171188601641b7839307120e3c6278c470fde311418b835d0d661adc693863104a6096461a8c3b19ea221a02cc00917d200040088c4b096a01044c3819e808300245f48011189612d41fb801118960e3c6228389188e0c5c1c98c4f0f4e0dbc0048be9096a001459680bd00da000402c832b186a30ec44387f11bd2010467a818f18862f7412c8d05028e31445b783730246016a02cc0111896000431386af06be31441ea83fc80831e9c6238005165a02f40368011189600245f487f11bd2063c6218d0502c631443ee82611a49001602c801118960fdc0048be9008205345b78123175a00446258517086631345aa816f00ea0e4c62780051a0a0bf4184823b18a2180c3ee85191886307448040058022312c0048be9008205345b78b55188e0e3c62283170726313c1b78123175a10cc3f7814917ba03040b7803900de038403a8c3b125a031c5488643000a093452f87dc80b300245f48011096a312a020c011189600245f48001008212d40cf404180122fa40b780591759004603f801100122fa4048800100fe00245f480b301a2067404080930132183c1758ae300220104623821f1986373c11f8c3b124e1a2c0ea40d180122fa40b78bad00fe048c5b780cf887a043a040c07f002200245f4809115c600040048be9002201fc05981930192183c1758041188e0ef46e78cc3182e08e411f8080816700245f4800100fe067c0b78bad00220166091805880ff010462383bd00220f8c0048be900022b8c09e814d02922dbc5ee80e10fb203240918039175a05bc03f81a5018202cc6228317086631340678c4306ba01bc35886b30cba349c686812b049a31442298e1f07b63122067c03903da101c1808439085a263c4968927009613a46e78dba818305942198c4c81670bac064806f15c602cc0f68e09188630ec36e8253187233c4496892709d633b2059c04d0002347460b8e951cb608e4040cc3b124e1ab461c407f802200245f480c902922f740208c47077a000457184ab096e31342f5816500fe31140268d1d1cb6023c0ea8c3b047218ac5b18c3880ff00440048be902922f740a68b6f0956313425b849f007201041f187d9188e01fc0408c4908a60822040c00917d2004457185eb019205345b7814917ba038409e8041188e0ef4326876f1872249c36e8de9188501fe06483bd1a6901966238b9706c2312429287dc808300440048be9008201663408b6e8083048c0f04011965a00245f4807f02da2f740328bad008231140918b6f084e039c0b88c4300b2029c00880c3021e04f40c786dd052a30e203fc041188a01640328bad165a00245f4800102462dbc0288de900fe06746d18ded027a12ac5ee8c4d01ce18e46248321173901fe0048be90082311402c8065175a048c5b78de9084e014403f8d63022501fe02c800917d20c240328bad15c600040918b6f1bd2310c0b38b2d0186067c09e81470bd62f74073807f189a0efc31c86dd189230e42ab823300ad01fe061806d000210bc62383bd0dba30e413185f51ade314462482611a5239ca032c437165a00245f4816f1a162dbc01f896f17ba050c02c83e3188e019462487d9111501960048be902de25bc08f802f003200045ce816f023e009c13382fd0d12101c2a985d10c0e17f201bc03700a20f8c190831f1892311c3ec8c7719b901661f180b3175a016421b87d880b301fc09e8b2d006e30ec02c8c17124e36746a6806480b301fc09e8b2d0082311401b8c3b0186014c02c8c4906421bb419586290c6a21dc060808080b301fc09e8b2d006e0ec41dd8058816701fc09e8b2d0082311401b8c3b018600245f4812316de01440a38bdd02c202cc627892d06fe019431486351b3a21dc0408c17018330e410f8d508167109c59680b3187601b446187d318a2305c493887081670e4459683e3188e1f640598b730a820c8427c8741189102ce61d8b2d09d6139c60b892704962292041c0e9181101fe0208c450106313c1c8807f0137017c42a407f80122fa40008da5189a0efc0418c4f0082311461d8b2d00da0f8c03f87d91186314412a820d129a168410f8c1709d61fa203fc03701860194423862f0c62187c36583ed00fe0fc2041c08306fe215203fc49f00fe0684175828681070dbc61d8041188a2cb403683e300122fa400087c1006e01943188da5070a1b2c3f78ce3093e067c0ab81710fc2094c6214059818632c4041404186f62cb40048be9008201646f480ae80b300245f48011076e37a402c821f1c2618f436586ef093e1fc40048be90612087c709863318860044571809b04b208cc2f5409b9886030c036809a80b300245f48de91886))) (q (ReplayFast.packedGroup 6 0x624175808300c102460488bdd012601660078c4900b20dbc0408051078a057c0398005116a127c1fb409382ea01dc000824d01720f54628826104b620b46214091818a000c5b78081001e312402883c502be01cc002845313be2e54330865b1b26199c1268189011b0bac041c27d1c0230ea02cc08317ba01dc0468175001e3124028800316de00140008039018a018c31386af1a22093405c83d100b102360018b6f000a2eb401c80c500c6208c313408380a2003c624800316de114c468408180062dbc09e814505ca2cb2034c13d1c5d0146626842f00a21f64626806900ff00041e98dc080a30144626401180062dbc0a2801080a310bc623800f1892000c0288b6e80d310bc623800f1892000c5b7836f00a310cc5cb807f1759003e00780810505003e0078b2d00a22fa40018b6f028a01a4008408180a22fa40af800f165a000c5b7814500220f3c05f800500020e2421b8bad06fa127c1fc407f99ae068a007c00f00a22fa4034838918e101460008051001f312c0078c45000a01fc31386e480ff003c62286af0c9e340c03f8c4680a30f3c25a83fc801f01440078b2c80df31cc03140119896030c0018b6f007e00140378c49076239cc00886370fb2194c03fc42f00823132037c00f18963114002867c80cb1204346404180062dbc00284370081014603d80011d2a38bc0268051070a0d642178cc5161a15ac046821713a501460268321000a39740288c7101010146623804d000238bc74a832100062dbc002836f071e0e4421f8c4b189e0d5c01c80c9077a132403189550c4e0374357808300ca2eb42198132801f0c8403d8005000201b4037836f070a0e3c1c88c471896313c0648bed077a189c357835d06c2003c3ee808307b62eb42198c4d00a22fa404886d480df000c5b7800500fe01bc2178437189a2eb40b481150caa18b45f6407f80fe312c1e780691b3e2fa203fc0c300fe311c1de800316de00fc19080050db6018c33086270d5e0d740078083175a10cc626809317ba05940a1812880a3000c5b7814509460142049c321188e01fc061800500062dbc01f8063077a189c357835d001e020c4b78bac81231b041268d311885020e00286db0caa36bc0458bdd115e313203fc3e30fb101be2178c4d00de0dbc1eb8001198a113c03f8c6f189501fe0018b6f000a00041df8437175a178c1f484a307ce01fc5f48b2d029238ba03fc06d00062dbc002800101be05a46878115049a194438d863507022fa2037c42f1c7a3312034c069188e000c5b780c500de189c31686af0cda01fc09e8145165a2dd41728457188a3aec048407f879e00041fe8005093e129c0c5815f189901be062800316de00e41e7800500020fec031406980062dbc0028bdd01c204fc0ac8039018a01bc33586690c561974031812b00d23aea037c0c500062dbc01c8bdd02b204fc1e780050002062c24f83f906de018c315800316de197c6c34069889e32fa020cbb3175900de1d88351009a2cb2006c6e51aca200a001c003019e000c24f8005027a0034596814d02962fa45ee8159006e31140208c4b019a062c335862b0dc9010601b8c45001a2cb40a68be902962f740ac8003027a127c0028001007a03140c5866b0c56018c1b78e7d1d7500de0068b2d029a2fa40a58bdd02b2012409e8003000200dc020849f000a2b8c062818b0cd619b43158069182e304461d867301c501a649e8ae30a0e08d41208c3b18721fbc62b4037801a2cb40a68be902962f740ac813d0006127c0028c4b019a062c33786cb006e311c1de87d907e100de0068b2d029a2fa40a58bdd02b2000c24f8005027a312c066818b0cd618ac0008037109230bc60b8d1d0c1608ec49683871bed00de18f836f084e298a006c00d188a00dc5ee80eb1811014605e800517da01a43168c4d0cda3092020c3831cf900de01b8be9001a3114001849f000a327c335862b17da0dbc6704037801a3114028813d0006051c5ee8041175a12d462580371cb901060028161008212bc6268daf0ca21974613844f08a632fc624404181ce05840028709189602f43198e7318920c8472e400d817a000c0068bad066604f424f8005000219f462584b517d2234c335862b17da348c75d8c4f07a20e2a006c003027a127c0028433189a19f462584b517d2057c0c5866b0c5600345f6401197da02f46f74003800601040418c45000601fc1b7806f189200440748393189e02640868049009e024c59640998106311401e8c4900fe0dbc002813d01322cb45f680bd076637ba04cc01108663134624800502962f7422f8453104d0046001807f07262eb40088c488127305c60e84d916d900460418c45000601fc1b780050712311c1e18009172e266459686b5125a307432a80111a5d020e001838f00fd00460a5801080d303340028bed0c5218b431a866d1ce6327c0d64007989e0d6c00286b30c562fb40318069165a001c4968c1d0dc61f741348d3e8007312c04c8093000a000c62286e50c5a19b45f480cd027a19f4596814b17ba05640c584a301b23132001cbe90006020c5d6400380fe0e140018c468133312c03f836f00de00140008099188a01441c28c47016636940868ccf189a03745d687b5011502ce62580c9188e001409e814d028e2cb45ee8bed0c4e18a432d86351ce63124604808301ba) (q (ReplayFast.packedGroup 6 0x14aa09cc25f0a7a1bda095c5630ff6159a075c01f0dd20fdc61b8c5d03fa02f2020c56b081616f44db8e4d042a03ac0208cef049104a62798854823312ec02b40078a6e174459180070b0e21e208bcabb0bd5044e4198e12821b06c46c1410b884a39ba082c40d1ca235fc23041038156075c1ee40ed919a02f2073c4410be5039607287f90b8220dc25f872d01790396232882701ca039c23c8e3e81cf152405885d90df632e42e085c70be233cc41d856f05a22cc450f81350b5e2c3463482cc81c3071400a40d981b203e439188c0817b02f437040d981ce23240708441120a0a5c06c88f881cf189407080bd088210fc15e87e3101621543c3880717c22efa071c5e70fae0552070c0bd0be503664608d2b0029025e64c809680870dc402140d18ba6070a067c4c50e9903362158462818b132c19e40c1888e215205ec0bd018217543f18905018a2302063c1c508ed031642789811191030621e88e908ce0eb447740bd888a2412059c5c50efa0b540e288a30c4502b62628d5b02722f0204cc5bb0c19025e0248790801f385404c84910916181c6fd87251b42173c007845b00260b1420484df0e3a025c222845901fa36dc55d400f812e026424885cf1d3e003c61f40978916314c04c831b181202b45d7871d021e16f42068097113902b62458e4108be04d408740978132122c3038dfb080a025a04cc48b088637f204bcd75163d025611b8a20812703f42078ecc812314a442a408d869221d2041c399107d01fe0278df480e725f4278406f8d32354419a406985ba0c42033c5bb1585018e48488b3114207444634061965e23f44af81cb135d00e6395803880bb219c61640598bd616a416440518b022d82025c2df0c121122024c4c51ab607640ed8139074600ca022c20f05b60b32020c04901d6052c08540398fd61fd40e587de806f077c01b895b13560afc0204037808a00e43a580370b32245a01bc039008a012c3a581df051e01444ba8781006d014601c804518c9012e20088c0808b00e40ef8521015a149c29980b11cb20adc020853111ba11cc19f88e880830a3c3f2859b11f100e6147882903be219c01bc2bf1841003e0c8848b1c0a09d415a400d974e04945f240098bce1cf470c830e800f0b8426d400598ba32cc2808caa8007317c27f8cac800300041b78009001e31240028389070a312c62280c90dca18c43658bea800300346268003188a00240038be9000a000402086550c5a1b9462583d11ad9003621780088007000c5b78009000e2fa40078c4900e60014000800d118631441e38037189603242178437189a2eb402080df02d219443298a9f1a1a22a431a824d04aa310c61c8c3b05fa0a3410f823115122cb201bc009000239f2006c009000e2fa40068b551895003600481e1000a313c1bf800316de00e406480630c4e193c004805d022900260038be9006e00246238379189e12d44c9400980062dbc01c8037001a04f40078c49188e0c740038be900e600145718009172e025c59686b70c9605243188bdd00ce252c07080c70c2a040c61d81c70972305c0258672806f1f6462580c9001e31246238b970d6e18c40018b6f000a252a006cc47001e31240018b6f000a003462587d900720324037400d800e2fa425a800717d200340b78001033d004609d8019005e21b2006cbad188e003c624800316de001401c800d00222e5a006c00316de00e40068bad01be003c6248c47063a0f0c0038be900e600141b787d906f2313c6808c5100fe31340b4808b1ba6194432c81a90d7a1adc1ce83630a923ae42b98d0f018e02f461d8b2d04622e3a006c00316de2eb40078c49188e0f0c002800d188a3aec0228ddd00231ad435b86550c6232bc08a400d975a0034625800717d20e3c706400d801e31240038be900020ec41d78b2d188a01346e28e951b7e04f45ee80c902c2000c5b780df188e001c5f4800f1892003432886530cba2104095824d08a631340b98e1f07c2314412a825b187608c461c400d82c2000c5b780050229001e002800100a2057c02c8c4b002203342518b2d001a3114717813d031619ac041805100b2312c25180cd00222cb40068c4500020184717813d009a023c003807502fe003c624800316de0c7c01b8353083a36d40a78069175a00e4082406981e22e2c2c4884b0f1901860308bad00d210dc041c059188e1f640078c49063a1acc02c8ddb189501a602c80511896128c066800f18921b1c668406180062dbc02880591896128c066800f18920f141f78cbd0d8d003602c80511896128c0078c49000a0032003c05100b2312c251800f18920014003800d1889001e0038385188d001e1b78061000e3112030c00f18920c7402880591896128c06683c5075e0fac36386b31bb5001e1b7805900222cb40288c4b094603340af800500020e44003866b00d2062a02cc05900c2311c75d808280c301840078c4900a20f140af8073008219540628d9281070184028815f001e31240628ca110810206603839a80c302540018b6f00b23114022800f189200140308bad086e311c75d806e80c3000c5b781a30caa18b4329866b012a09340018b6f00b23114022805102be0014000806300c23aec1b783d107fe127c046818c80b301440af800316de00140408091175a068c32986550cd618b402c824d012a) (ReplayFast.packedGroup 6 0x10e07387c2803713542ea82970be6006c021895708de010c49d85f3052e1354026c5d50035010e26a8297007f087c018c5d5006d008603c807b015202ac2c9401b803600ac21e81a080370adc00d802b087a020a00dc031164e006c015843f043e016c5fe8855007e2fe4010878317ed00fe32b831f16e5006e018802b043e10f40d082bd01062d6c593803f009a2fe400d8bfb07860c74021844f16b201d45fe8deb0026220203ac0c3076202040424043805610f4228401b805610f404181a1057a00c40268bf9164e10fc20e801b00ea00bc44b8d9717ee010c5fe4075887e00ac020843d0036020c0d082bd006201345fc8b27083a01d45fb804317fa2f4c4c3827310b101d67718b85016e02d442c401b887a0af40d088451ca2097400d8bc108ee0562026c02b087a0684020843f0816087c2de8437086a10bc0268b0d198a0d642658e5104ae03dc46b404d973e2ffc0b48b5b01be2c9c0368bfb078a01346e880bb01b61a4c5f88bf50f0e094c687404d97f62e7c5ff816916b6037c593803f009a2ff406181010762093404286370ca6045408d807502ee224203ac2d705a627f2026c85316b62ff45ff8b2717b220ac5fd4031805610fc018868116420ae4213843d0106195c42a4031857210f40158041087e0684018808310aa195c2ca80d51ba100c60d08075112e006c172804d1c5e35fc01980a10d260c9418f811f0f0e21541bb8c190ffa1c143ea8d5b01ca060a015c43f081600c4015843d0852054c03b85d3019a202c3ca843b02c20c7c0a040cd80ee174c015840b08522e2406684c309590336018802b029e063c21f80770ba6054c2058429087a11040208141112e0414194811f1caa34dc2a384cc80ef110415d80cd006200ac21f814f088216f403b856d0a8a132470481f5125a02f203bc02b081610fc018815302820ca403b843d088201041fb882f0271033603b840b005610a401884d7087a11040098a4c80ef10f422080410b7a37c43088345087e00ac21e803102a60fdc0a785bd1be20c1c2b5840b08521cc4067878b046a159c6bf84eb025100ae21e81070882102c0188731008216f4015856b1be203146ad82151b22184403d82cd0bbe2482015c1070882102c018873100ee00ac3e281428057110421f843d00ee1ba41fb84270062102c39881070082033401580550a8a2824659825f0ada13da015c02b0ba6075c1b48330819b033407182bd10f9038e2ef8045025d01de142843f087a0fdc071803101d60b2c168807681d7004c05885dd0dfa1a3c07c829910ca0a9a071c427020e102c01887310b7a07a4071407780ee010405885dd0dfa1a3c213802b020615b4075410380260a5c55340eb820e03e4220840b00621cc421f81ef065e13bc0e28545054e0a644394077802600c402280b1087e10f41fb8427020e110420587310b7a1c3c49784790ade38f4071802b00ee15b40f7832f09de151425985d3127d01de21f8441084e01dc42a40e380260a5c2ef8b9d02860eac03a8ea103da0bcc2b68a250f4101de15d813e8063110407180770062042408381d700821ecc03b8109020e075c2e9896f026a04b45c58369087a109c39340e380b610fc42a843f01c6151415d852a81c7109c018c40b0852038c18f801d005e10f44b780410b7a00c42e98e5502f204d424e80b71dbe040a018c119087e10f407183f7081610a41a38031029a11044b7853d04be21540a5814901d60a240ab8ccb1a32150c40340eb81d6092a0a5c3f7104a1fb40ab4119881610a4071834709c103ae12185e702b5038e075802501c503ae098814d087a01dc21f840b0b7a03ac0448141006615b4425821102320bfc12240eb825a10f40a68441087e16f40aa814b061238246f48db5047a04642a3853303e203aa0a5c13100ee102c0b1824b02962d7c42581e282c711040a6843f081610a42f3856d06a62d7c121815b858a11f20a6c14d02b50586220843d0082184468a415b887a11040098135149905663c3881708de20c20a6c441087a01042de86111be1038e2058429087e0d4c0a08b5f1339026615e81a11802020e382840f0e2d0106041856b0392020c10a856b18aa010472682cd0b6617da020c08301322ebc21f843d07ee1104705802504be14f415e8b9b043e04b402085b3058612f46ad870d064233140438b3e808302640988083087a2e6c2b58c550ba2102c2de87931c2e01040448b5f01c5026604182151c1611042b5843d087e102c2de851b057a02641fb814d02b21ef43c98861161635842b2813b1442097c44b88ce82b316f42e8840b036e020c2d982a11b56356c5e08428829b020c21f8e0b0132053410a856b0ba2393439a82cd198a16c472a414d842a1d1472682cd05420b9c08f4099908a1252041c4410ba2020c59d8012810705345d7814d027a10f42e8843f0816026415e81590cc61ba41d48083191e215c0ad8429190223dc340831917be2cf45128737115610bc648415b884e202c5df405b887a016a0acc43d087e0fdc04c843d087e102c37485d107520af45fe8083191e22640c38a9c813310f421f809907ee1ba429981578a8e0aec649414d977210f421f82bd03421c141fb86e917f9052e6aa824a828b00c42b584d3042604aa0a1c97f0065050636f84288107383c0418c8e81d703ac6d1413f8a8e)))) (q (q (ReplayFast.packedGroup 6 0x152048c5bb0b7221fa03ec5bb0b72149c039c2bf160d01562dc805514122c62038c0710b7a29f42398a5880e316ec2dc852700e616942de800700e217a44c687d103f22bbc2dd89e903d616ec47c40738b4a16f400380710bd226343e880730b7a2c7437e8523050a137403e894680e711cc29185bd000e082c29185e90b4a16f4003898d0fa201cc03ec22f15b60a140e780bc80e7148c14284dd127501c62de80070162015458c80710b76204c55040718b7a001c2dd80710ae2040a038c5bb10262a8a037c093022d01ae2dc85bb03be16f415d8ad50002219c031803903fa0a5c4728e5f117d0176070889480930a7c5ea400b8ab62e2c6ea40078be6002c0248607000e37c40568e0b1b6a175415e87288093181c0038e0b1b6a1754024400b80ba01ac0078007001601c2035c00f0bda00c4003852f00162a3202ecdf305a2001c09b80ad1daa0a142338a0113b229f414d8443012238b441082b114950126221825e801716ec2b48da8800f02b4009400394d2182416f80af0ba22cdc23e84470b96279c2558003199a11042e58a490bc2279c008842f0c0a0252001c6090006173c2bf84a4800b2684035800b1665000e0018005000e012429380ad0c122c1c6f8804b83be0172024c005000614fa003c2bb000b000c2e582df015e29240fb8b370bc201240ef80ec8007326400184c50ad2012c38582df0bc20c140398d5100f9000e05b800707ee13142b480ad0c122aa43748545060a13bc3e4836d00061614002804108990016262856900e60c142dd897106ea01ba001c0030009001e02582df098a15a42dd80070a761ee42e5897108aa223a003c00701ae0aec5dd40079932001a05bcc990336001a056c5d51771027e30083e10bfd025e14b85d5050a229c44d8981106d000e00184fd09f63162046c5b505323abc21440118c121744522869505be16b402b809f093604ec5a080108087010c3db40858086371a017c0430cc9009e0218648803310fc07980f5023a019c07880e9005e009c223844300320f6c76983a7082e160455d80931c962e4a00cc0f501e610dc033802f00323274021836f01ea03cc06e8019005a2074281800116022c145818e2515aa032430940838bce35ac1878d6901ae3602040c1f303f206ec167407d982a0b22036c85d140500c654a803101822a4a018c031052e01e4546403180da00c403cc015038a268c03bc79d13c101c64d1894f18ca2a32036c06d00e2006c5464071802615ac6f08ed080db00540ec81c5002602b443a89a3112a2782024c2df0092382c123406b934201f41128c2080d310dc643404d85ba04b4034814f02a23a2c166404985be18241f982150b7e29cc04382cd02f2224a021c0490e86010c06c8049809a1f1c021808d00921bf43bf85c50bae14d429880c30b861efc26587130d3e15243b28ba30ade163453585630ea602dc3ae404d8186023402180490dfa170c3df8e0b050a1d8403c877e8093030c03581c5009a01b40248043011a0bac23b82d90102176a035c071018601342b5868f0086023417580cf0b7a020c3b18077054601ac3bc82991b521664174888881071a3c03880cf018601342b580490086171444185d70a42020c207876b098a025c4f984bc810700ac0264081809a010c2e280db00561dc2038c04d01860234175807105b211cc23a873a80e3119c20e868f0106220c3ba406d88ce0134061808d05d6010c23b847301090136026806d0ec21db40e887ba80db1a0c036807104560202026c683008600540e2804c81031a3c05d406b8086006c062404d811a01b403880810ec101263b680490d1e1a0c0368071009a033403581c5055203e4728822b01bd01ae066804d00860124341806d00e2005423b806b01aa163c06fc75508d21d62035c0c300d6394409a855b0212041c5c58bd500650336026808d0086012434180c305d601ac0368071019a005423b87bb0b1e1d54234875908de04d42ad85130eb62a6c5c581ab001e0a92066c68f0d06071444180cd0ea1036e3ba846b0e710136061868f00920234021807705d6013206ac79f08d21ec203bc791038a0a8c14c8097161501260248799009201dc23380c3011a0bac3cd847505b21cea042c2d90f3501de03b80850eaa071434180cc8103020411440778f761a0c046806d00e21d542c7822d0e7d012602180770092035400a87ba81ab1a3c34181c5019a02ee3a788830ea1012606a84670176071402440bb818602341758043002a11dc16c87b080931a3c0618049110602ec01287788093030c035876b0092020a06ac68f00861eac00a81c5019f1d9c4418770819b01b4038822a80ef1bec65c8683011a010c036807108e6103c2f98771019a1d942f6856f00ee1d5c11581cd0e9101de061808d05d615ac10a8a7305b201da066c7af001e11a43d440c3808602341758012816f06e429c408d80861e1414b80b7017a1dfc2e285d70f76010c29a8855011a1e9423987ac816f1e1405b80c2818b1de4441876a8187010c14b87ba816f1bf434780b681771ce423a8770816f1db43bf804301c2220a042c0150085020e3b384670ed1020613f80bc80f30a6c036807104fe072c34240778aa621aa03ac44501cd0146043808905b204b40988215004601440a280c50f45010e02184450f85016e2b582150675) (q (ReplayFast.packedGroup 6 0xe621e8297007200942328a96807300d421e80390e460a5c24c4039807203e472886d70081011e72387e68083103423b87e9084500f62ea8723114d00e601c8096807704d4012403980721754015844c8073004401c88ed016200d42ea803b0bb21bf4347804101f200f445340418022066430781551b9e007a01ec8650ef500ee14b80ad154d00e601c8035052e02c423b81c5112a272201cc01111d900d614b89aa8063264475289d4805f0a5c53b4025817a009404d8826804b111c5498039004a004a011c1c500461b6401a4025807600e45498a03017a2784012806d005e02cc4d1402f806214d402e89a2804b0094017403b952602f45468c61134500e6549829713462a4c5468015038a01da017c02f00722a4c2078a8c807300bc03c8a92805f209c223885500be02f200cc40f0032283a013c9ff099631d200cc5d5005e13e40138007003210f421f853d0131009e2078027154d00be013802f091e004c01789230a42001c26780390ad611dc0d8840b03c900e601785210026160c491402f805e031c44a402f8b8a103c2eb87070d46009c009802f135e26a417782f505a2011c0c2402f804e103c4d78007117e09fc0208914804f00e4009840f004e00bc2ea852716c21f9201cc2d5138500be21086a10dfe32d2013c02f05aa004c2e285d719ee1c3c38386a305de09541e6854905e2057c06585790d3a009a017c03b081e0b5427c85c50baa149c06c889b0bae33dc38781eb0df615d4525869702be0604017861d055a194c01c403b89f217142ea8527137d00e614e808a806b004c10a856b059a26740288476803313e44914011817a00d401c8019007600f402980110b76138427c85b90b7a2dac10381ff15d62bbc0008adf0a8e015408582bf1572049c0918ac9157e0e441c682f908662b9c5748ae515da0ef468d816b1c9d015627c805515ce1b9431386af1a360d9457440558b7616f465b4053802201845794035803200ec00885bb0b7201540ef81b31aa6087c712803500a602f402c8af915c22ac457a82011c260edc1bd8afb102a21541c68af680b302f402a81b31c4a014c01a85bb03be087c6a98019007616e410381ff15d62abc5738aef1c260edc2a38815071a2ba202ac019017a00f601e820303fe2b4201ec01115a607f45704039803200442dd85b90a7e149c57d8aef03fe02f200cc0110b7616e42f480190a7e149c0fc8afb007200f456d8245040622b201ec0110b7617a40d8803c807316ec10f81df00222bec56d822115e100a614280bd0e960fd200cc03900b2019400c80550076018c0144065807616ec2dc836f0a8e31f2031c5bb03be13e4031850b162a2c4456d82030565018e42a85a50b460e4428a40298b76016400c81df00aa00e401d80630a1600a4037406398fa0e5442a4029805213e42dd85a50b4616e428a854706de01945898b0f15ba346c6c4806280cb02f41018ad915ae346c35986c7076a302a02cc0550072143c05e820300b22b6a00cc055003202f4101805915b1006601d806b00de0ef4008803b16d6015427c85bb0bca17a414280bd0406018456a8aff021a00645c38ab3022e03ec032406f8b720aec582406b802217a4035854c80ab00e401d80110bd22bec57c850f15ee01542a68011007600e457d850f15ee2be402a8ad30b7616e401b801f10cd015600885bb0b7201ac322810d03be2bd401a8ab1043e044a01cc0110b7617a402a801100722b4c10280bc80d7014c322406384062da201dc03b00c316e415d4059802216ec2f48055836206e401ece4503bd00ee2dd85b90076100c583403b80222bcc01cc207017900a601e803b15ad00660278644802316ec00881df1afa35a400c85b905762b5401c806b04ca00a403780d71595004603183b9016a015402c836506de004400c84f90b4a168c2f285b90bd20aec4218b0106c21ac432e806f15960bf457e8061158206bc09183dd022e1a0469d406180c204f44b7811f158e03746f1406f8bca17a40938125022e342c560406380220064145828910c617942dc8a650576210c030818f061e2b2c6fc8125158101862dd85e50b7216f42f4810f00dd01662dd85b90a8e14cc38c401180320a2c00f801100aa16ec2d285a90b7233d467c87150ade01642dd85a50b7214845db853280b333dc16882c880230064431801100aa0a24145806100b20a5c2dd8aa680c3168c2f2834a80b316e45564011803216ec2dc81df00b2219c56a82f7155a006402a8df307ca15fc00840598b7616f40038297091e27ac0308895135d00662dc85bd00320164039800713e9006603185e91aba16e415b80550b7616942d185a704ce38046cd8d3b0e2a01c433a8bb7106a006408f407380c617a42dc82b700aa179457e80591b42162c6cd8d3b00020aac2198ac080b3018c3fb80550b5238dc2dc85bb0b4a17942f48059037235c438a40639aba16e415b85bb0b7a077c56a88670942018c003848700c20b5457e40718b7216ec2a3853300e501562dd85b90a7e16ec2dc852700fa2c1c1818acf05ee2c240ae85b900e22aa42d285e50bd202441448093016a310402a8cc70fa2369c58c81f91a922bbc55b8501017e2c4419380950aea2ab204ac261016a009c36683a5089e125c2428b16812701f40388091160e0bdc43185a30b521794532809f1c6e) (ReplayFast.packedGroup 6 0x3aca00fc00f0022005c02b8037006a35e40a8801d003e02c4050808e803f00440078057006e005c01a814f1af2012400f803101de00440078057006e164c1608d79029e012400e8017004203a403e80b9007a01e46e18da700c62f142d58001106a13f441e40218082329c2e98da6803f003c008801700ae00dc01a8151029e35e400f80a100920b2c2d982a11a16010c6d3401f801e023a00bc0170036008402b401d8022007403d809d014e02a40558017015a006c55e401d803200b400f80450092007401285b501160b2c167803304da1472012c4a9004901160228081013d0116016801b003200440078045004a12c40a88d790c2e024c051808e808b00b400f808d074d007e04b801e805b0064008800f00ae00dc016809b015a027c1f0887a806f086416782cd0b663222016c00f00ae00740248037029e35e45c58033059e0144045809f0abe10c401640378c2200d60c78884803b023404c809e802300d4030801108da0172009c00f006d004601a800f00ae07240328b9b0076004c04f80490e6202642cf400f8056004400e8007001d007601585f280230044035803a8023004421e801d008a11a4036404588ce007600e801f8102009200ec011003e005c022815100aa065c00e4055859a0b2c10785b50322025c01240458022007c00b8089010e011404b8055012a016202ac011003e005c0448045010e0072022c051004a02340a1401d8022007c388809702fa015402f401180ca00ec022801100ca00ec308801900b60b3416582390b6a0a840a9809f004a2f1c00e802b0221016e00880650076017c02a823905821c040a8405585a2015401d82cf0b6a16bc2d9809f004a0e5c58680930cea1304138851f00f10046032803b042a1cd400882cd00f6026c02d8610808b01142ef808101220092049c30b059902460488093157902e61fb80730172323a056c03b015902ee05a80a501560f7a037c43d0176111403740bb81f2277422281990c1e0aec004406b88d201aa004c3130032034c11f8008817332442298bde816702cc05e406588ca11a403240b786f22152059c52d10a902c6227849c804b117401240ad88be009204fc4610049026e1d0802481330e8c01240978912009204ac48d0049024e24980248123125c012408d88320092045c41b00490206209802480c709c4040404d831e0132021c1d70085011e031843d008d018e02e847500c5011e030847100c5001e0038046810b001c552404b800e012a03ec007108501e60038aa880ef001c4374073800e1ba2038c007038101be00380fc80db001c520406b800e2982032c00714a5018e003889e80c3001c54e405f800e2ab202ec0071505016652d80b880ab001c5554053800e258a028c1330049004e2068024800f001c2f984430025001e21f8006803f2514221801e808f119c541401f888a007c15d8797047e006a00fc02b088a06643078047003e0d3c0a888430a66151c0e0896f0fe5003e0078024802300446f8404780221be2021c01101a101060088e16807f0044191403d8022207a01cc011126d00d60088da88063004417d402f802206f2016c01111c5006e0088cc0803300442f5401590aa13bc2958339098e130c7034013802a175400381c5089a0a14379879d156a276407f8800800f10f40038015038a2132005c0111d3a07742a281b511e5001e0088007002600542ea88550056006c3e783f7001613ac00c81b3036a0aec4478b7109e60d64595851080170044003801300361f3c1fb80ad0ad2131464c80150baa21540f382bb0212041c39b8437085610bc4288435036a002c67780d1198a0d9a00dc0110056001c00984c5002a07142ea8855057a10f41fb801b10ea177437e87370d1e2144046828480370fdc15e8569098a21541a3834d09d6006401681b3036a223c5b8812b10b613cc1ed8cd880330d340ee40138056004400380150162004c0e282850032273402b8cc109da11a4208802480330a14058805d000d005600a80078032006c20780070047119c1d68024800f215400c852f007a17040178031000e00d4009803f0072259c3b980230b3100fe42a80190a5e00f42ec86fb0d2e1bf434780350036127c207813d050a0b542e088831d4a074c2e486230c42292a01ec031003200bc00388550a5e103c00985dd0dfa00fc4cd8a4318ca11a401e8948807f1a3c23989cf10321ddc4c5403d85b2009201cc00712ce276c375891c806b006400d8035075a103a01ac02f004a00c42338a008063006421e801a803327a401a802f003200c4015895a806b00bc01f4031805e0a1400380470df61a5c37e868f006a00c410f803d007227547298a00807b011c38386a30df61a5c65c86fd0d1e1ffc47f88050cee220c157842104a207ec0214031800e00d402386fd0d1e00c409e87070d461bec65c803d0ffe23fc40d87eb100a19dc177892f0e3e057c140827b079a11b4042403d800e011c38386a30df61a5c37e868f007228044ea85c905e204847524039800e011c37e868f0eee217a01ac007007900be01a8039005d00f64f588391cbe29ea017c297015a011c37e868f006200bc3ff881b0e4603e42f98467033230fc012402f807a0094233802e807b0a5c05680470dfa1a3c01885f3033200f44ea8cff0e4500f607f803c80633b340188ea5083d))) (q (q (ReplayFast.packedGroup 4 0x52001c441008e000c2138c66800f110415d400380561aea000c0030ad200640038003001e002400d80110002006400d8057098a04c400b840b145613d400f400998aa004447340038006004a002c2bb0095000e15d800300be003c00285270a7e012a002c00f0042015c001807d000a000400b812d12de009c2c0819503be00a40064005801e008402b84cb0bce013400280af061a0c3c6be819501061b9a002c5e7009a174c007802100ae132c03e82db0012065417e8005171200d42c081df00520dac5b2802f085a048c5d34005801e008402b84cb003a051c67d80491a32339c38a8555000900262f3804d0ba6000c03e8021001e015c0428313001235f40a8815500760b0c4b780b1101200fc5a18bd708f601da010c00f002601bc0cc81df005201f415d8d6308862d9421e8db1069e01c45eb401f8066086c3e5856707b6376200ec00f00a5006601d801c8003003c00080a51d7e003c00c801f016a015c18082cb0e0616d42d785b3017636142b0401f816a029400783d707b23afc18082cb0e063aca000c011001e015c01b8049003a005c01a8d79003e3764268832700420b2c16780310aba00f401c807900c601f45e280010a023bf45de4021801e004400b8057006e00d40a88d79003e023c00e8dd9064e0284058814f1a16) (ReplayFast.packedGroup 2 0x324c5df80b700d1001e22082bb0882000c03e840b0852138c21f843d00e60fdc5bf8bbf0072049c0798b7a800700240068427087a000c2908a6f00ad000e220843f087a01cc1fb840b001a041c0048003009e001c0058c92801b000c03f80098882000c21f840b0ada00ac6d582bb00ce01e42a280b3084e)) (q (ReplayFast.packedGroup 1 0xc02e80470002008c02b40038882000c21f8533088200140158046800b110421f80030a8e0012001c4410576110403e8007087e000c21e807307ee) (ReplayFast.packedGroup 0 0xea000400780468003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22863 : (runProg 6 (evenMask 217) (s22863,get4 s22863 0) p22863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h46 h56 h64 h76 h84 h90 h91 h93 h94 h102 h107 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s22863 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R (R Z5614 u56 56) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z7451 u28 28),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,(R Z3260 u125 125)⟩,⟨⟨Z268,(R Z5010 u102 102),Z268,Z268⟩,⟨Z1196,(R (R Z5783 u56 56) u120 120),Z1196,Z1196⟩,⟨(R Z2423 u43 43),(R Z7743 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3524⟩,⟨⟨Z459,(R Z5186 u84 84),Z459,Z459⟩,⟨Z1642,(R Z6542 u28 28),Z1642,Z1642⟩,Z2632,Z3861⟩,⟨⟨Z770,(R (R Z5365 u90 90) u102 102),Z770,Z770⟩,⟨(R Z1839 u44 44),(R Z7135 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2863,Z4422⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,(R (R Z5684 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u46 Z2154 46),(R Z7512 u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3328⟩,⟨⟨(R u71 Z320 71),(R (R Z5058 u84 84) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5854 u56 56) u120 120),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u46 Z2458 46),Z7809,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3616⟩,⟨⟨Z547,(R Z5215 u91 91),Z547,Z547⟩,⟨(R u65 Z1692 65),Z6912,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2666,(R Z3974 u76 76)⟩,⟨⟨(R Z807 u76 76),(R Z5393 u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1911,Z7195,Z1911,Z1911⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4532 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4900 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1121,(R Z5715 u102 102),Z1121,Z1121⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7586,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3384⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1484 93),(R Z6194 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u57 Z2518 57),Z3670⟩,⟨⟨Z654,Z5270,Z654,Z654⟩,⟨Z1734,Z7009,Z1734,Z1734⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4130 u84 84) u91 91)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),(R Z7254 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3019 57),(R (R Z4722 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4947 u90 90),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u7 Z1149 7),(R (R (R Z5750 u56 56) u102 102) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7633 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3446⟩,⟨⟨(R u1 Z392 1),(R Z5149 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1588,Z6406,Z1588,Z1588⟩,(R (R Z2586 u54 54) u58 58),Z3776⟩,⟨⟨(R u7 Z716 7),Z5306,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1790 u3 3) u43 43),Z7079,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R Z2766 u125 125),(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5485 u56 56) u91 91) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2023 71),Z7370,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u108 Z3117 108),(R (R Z4764 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z5634,Z1023,Z1023⟩,⟨(R Z2105 u43 43),Z7463,(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R u126 Z3294 126)⟩,⟨⟨Z290,(R (R Z5018 u56 56) u120 120),Z290,Z290⟩,⟨Z1210,Z5821,Z1210,Z1210⟩,⟨Z2429,(R Z7751 u28 28),Z2429,Z2429⟩,Z3546⟩,⟨⟨Z484,(R (R Z5193 u90 90) u91 91),Z484,Z484⟩,⟨Z1652,Z6594,Z1652,Z1652⟩,Z2645,Z3866⟩,⟨⟨Z779,(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),Z779,Z779⟩,⟨(R u108 Z1849 108),Z7145,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2868,(R Z4472 u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4881 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1097 u30 30),(R (R Z5695 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2187 u110 110),(R Z7524 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3352⟩,⟨⟨(R u71 Z325 71),(R Z5063 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5866 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2486 108),Z7824,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3633⟩,⟨⟨(R Z620 u29 29),Z5239,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1700 65),Z6939,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2674,(R Z4010 u76 76)⟩,⟨⟨Z811,(R Z5403 u90 90),Z811,Z811⟩,⟨(R Z1921 u102 102),Z7208,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u121 Z2953 121),Z4559⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4910 u84 84) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1127 u94 94),(R Z5728 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 Z2279 108),(R Z7591 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3390⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6298,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R u121 Z2542 121),Z3694⟩,⟨⟨Z680,Z5276,Z680,Z680⟩,⟨Z1752,Z7040,Z1752,Z1752⟩,Z2719,(R Z4151 u84 84)⟩,⟨⟨Z873,(R (R Z5457 u91 91) u102 102),Z873,Z873⟩,⟨(R u7 Z1995 7),Z7265,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3031 57),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R Z4960 u91 91),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u71 Z1165 71),Z5764,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7689 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3470⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1604 u91 91),Z6422,(R Z1604 u91 91),(R Z1604 u91 91)⟩,Z2599,Z3803⟩,⟨⟨(R u7 Z723 7),(R (R Z5319 u90 90) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1805 107),Z7090,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u126 Z2803 126),(R Z4283 u90 90)⟩,⟨⟨Z917,(R (R (R Z5496 u56 56) u91 91) u120 120),Z917,Z917⟩,⟨Z2048,(R Z7413 u28 28),Z2048,Z2048⟩,(R u126 Z3204 126),(R Z4776 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4848 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u93 Z1054 93),(R (R Z5647 u56 56) u120 120),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2119 121),Z7472,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z297 u102 102),Z5038,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5834,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2435,(R Z7760 u28 28),Z2435,Z2435⟩,Z3566⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5200 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1656 u94 94),Z6646,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2651,Z3881⟩,⟨⟨Z788,(R Z5376 u90 90),Z788,Z788⟩,⟨(R u108 Z1858 108),Z7152,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R Z2874 u120 120),Z4494⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4887 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z5703,Z1105,Z1105⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7539,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3359⟩,⟨⟨(R u71 Z329 71),(R Z5072 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),Z6058,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2490,Z7834,Z2490,Z2490⟩,Z3644⟩,⟨⟨(R u93 Z631 93),Z5252,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1706,(R Z6972 u28 28),Z1706,Z1706⟩,Z2681,(R Z4036 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z7222,Z1928,Z1928⟩,(R u121 Z2961 121),Z4627⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4921 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2300 46),(R Z7596 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3424⟩,⟨⟨(R u71 Z362 71),(R Z5128 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1553,Z6350,Z1553,Z1553⟩,(R u121 Z2550 121),Z3750⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5291,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1760 u102 102),Z7051,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R (R Z2744 u54 54) u61 61),(R Z4195 u91 91)⟩,⟨⟨Z882,(R Z5465 u91 91),Z882,Z882⟩,⟨(R u71 Z2010 71),Z7275,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 (R u107 Z3056 107) 121),(R (R (R Z4748 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4990,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),Z5772,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7705,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3489⟩,⟨⟨(R u65 Z424 65),(R Z5172 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6486,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2608,Z3825⟩,⟨⟨(R u71 Z739 71),(R Z5344 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1819,Z7100,Z1819,Z1819⟩,Z2836,(R Z4331 u91 91)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5503 u56 56) u91 91) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z2055 u56 56),(R Z7434 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z4788 u76 76) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4858 u76 76) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1064 93),(R (R (R Z5660 u56 56) u102 102) u120 120),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2126 121),Z7494,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3322⟩,⟨⟨(R u7 Z314 7),Z5043,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,(R (R Z5847 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u107 Z2444 107),Z7777,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3579⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z5206 u90 90),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u1 Z1666 1),Z6710,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2662,(R Z3903 u84 84)⟩,⟨⟨Z800,(R Z5380 u90 90),Z800,Z800⟩,⟨Z1879,Z7165,Z1879,Z1879⟩,(R u57 Z2939 57),(R Z4515 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4893 u76 76),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1112,(R Z5710 u102 102),Z1112,Z1112⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7568 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3376⟩,⟨⟨(R u71 Z333 71),(R (R Z5078 u84 84) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z6118,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,Z2500,Z3656⟩,⟨⟨(R u93 Z644 93),(R Z5262 u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1723,(R Z6994 u28 28),Z1723,Z1723⟩,Z2695,(R Z4063 u91 91)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,(R Z7248 u28 28),Z1977,Z1977⟩,(R u126 (R u121 Z2992 121) 126),Z4679⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4942 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5744 u56 56) u102 102) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2339,Z7613,Z2339,Z2339⟩,Z3430⟩,⟨⟨(R u71 Z369 71),(R (R Z5141 u84 84) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1574 u29 29),Z6374,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2576,Z3757⟩,⟨⟨(R u7 Z707 7),Z5297,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1764 u102 102),Z7071,(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z2757,Z4223⟩,⟨⟨Z897,(R (R (R Z5470 u56 56) u91 91) u120 120),Z897,Z897⟩,⟨(R u71 Z2018 71),(R Z7297 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5002 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1183,Z5777,Z1183,Z1183⟩,⟨Z2401,(R Z7734 u28 28),Z2401,Z2401⟩,Z3505⟩,⟨⟨Z440,(R (R (R Z5180 u56 56) u84 84) u120 120),Z440,Z440⟩,⟨Z1638,Z6514,Z1638,Z1638⟩,Z2613,Z3854⟩,⟨⟨(R u71 Z746 71),(R Z5356 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u4 Z1828 4),Z7121,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2848 u56 56),(R Z4347 u91 91)⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5605 u56 56) u102 102) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2078 u102 102),(R Z7446 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3255,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4831 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),(R (R Z5629 u56 56) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2083,(R Z7452 u28 28),Z2083,Z2083⟩,(R Z3261 u125 125)⟩,⟨⟨Z269,Z5014,Z269,Z269⟩,⟨Z1203,(R (R Z5786 u56 56) u120 120),Z1203,Z1203⟩,⟨(R Z2426 u43 43),(R Z7746 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3528⟩,⟨⟨Z461,(R (R (R Z5187 u56 56) u84 84) u120 120),Z461,Z461⟩,⟨Z1649,(R Z6546 u28 28),Z1649,Z1649⟩,Z2640,Z3862⟩,⟨⟨Z771,(R (R Z5366 u90 90) u102 102),Z771,Z771⟩,⟨Z1845,Z7138,Z1845,Z1845⟩,Z2864,Z4442⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4866 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,Z5685,Z1079,Z1079⟩,⟨(R (R Z2160 u44 44) u58 58),Z7515,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3333⟩,⟨⟨(R u71 Z321 71),(R Z5060 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5857 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2463,Z7810,Z2463,Z2463⟩,Z3619⟩,⟨⟨(R u4 Z548 4),(R Z5216 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1694 65),(R Z6922 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2668,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z808,(R (R (R Z5394 u56 56) u90 90) u120 120),Z808,Z808⟩,⟨Z1914,Z7197,Z1914,Z1914⟩,(R u121 Z2949 121),(R (R (R Z4542 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1123 u94 94),(R Z5716 u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7588 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3385⟩,⟨⟨(R u7 Z338 7),(R (R Z5086 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1485 93),Z6202,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u121 Z2535 121),Z3689⟩,⟨⟨Z657,Z5271,Z657,Z657⟩,⟨Z1735,Z7017,Z1735,Z1735⟩,(R Z2716 u84 84),(R (R Z4131 u84 84) u91 91)⟩,⟨⟨Z859,(R Z5453 u91 91),Z859,Z859⟩,⟨(R u7 Z1990 7),(R Z7255 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3020 57),(R (R Z4723 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4950 u90 90),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u71 Z1158 71),(R Z5752 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2347 u125 125),Z7636,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3447⟩,⟨⟨(R u1 Z395 1),(R Z5150 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1589,(R Z6410 u28 28),Z1589,Z1589⟩,Z2589,Z3778⟩,⟨⟨(R u7 Z719 7),(R (R Z5310 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1791 u3 3) u43 43),Z7080,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R Z2767 u125 125),(R (R Z4255 u90 90) u91 91)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5488 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2030,Z7378,Z2030,Z2030⟩,Z3119,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4837 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1044 u29 29),(R (R Z5635 u56 56) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7465,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3302 126)⟩,⟨⟨Z294,Z5019,Z294,Z294⟩,⟨Z1222,Z5822,Z1222,Z1222⟩,⟨Z2430,(R Z7752 u28 28),Z2430,Z2430⟩,Z3547⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5195 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1653 u94 94),Z6602,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2646,Z3868⟩,⟨⟨Z780,(R (R Z5372 u90 90) u102 102),Z780,Z780⟩,⟨Z1850,Z7147,Z1850,Z1850⟩,Z2869,Z4474⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4883 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5696,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7526 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3353⟩,⟨⟨(R u71 Z326 71),(R Z5066 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,(R (R Z5869 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u108 Z2487 108),Z7825,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3635⟩,⟨⟨Z621,Z5241,Z621,Z621⟩,⟨(R u65 Z1701 65),(R Z6949 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2675,(R Z4018 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1922 u102 102),Z7210,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u121 Z2955 121),Z4567⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4911 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5729 u56 56) u102 102) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u108 Z2280 108),(R Z7592 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3413⟩,⟨⟨(R u7 Z342 7),(R (R Z5101 u84 84) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z6310 u28 28),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u121 Z2544 121),Z3696⟩,⟨⟨Z683,Z5285,Z683,Z683⟩,⟨Z1754,(R Z7043 u28 28),Z1754,Z1754⟩,Z2735,(R Z4162 u84 84)⟩,⟨⟨Z875,(R (R Z5458 u91 91) u102 102),Z875,Z875⟩,⟨(R u7 Z1996 7),Z7267,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3045 121),(R Z4745 u76 76)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4963 u56 56) u91 91) u120 120),Z194,Z194⟩,⟨(R u71 Z1167 71),(R (R Z5765 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7690 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3471⟩,⟨⟨(R u65 Z418 65),(R Z5156 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,Z6430,Z1606,Z1606⟩,Z2602,Z3805⟩,⟨⟨(R u7 Z725 7),(R (R Z5321 u90 90) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1808 107),Z7093,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u126 Z2807 126),(R Z4291 u90 90)⟩,⟨⟨Z926,(R Z5498 u91 91),Z926,Z926⟩,⟨Z2052,Z7416,Z2052,Z2052⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z4778 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4855 u76 76) u102 102),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1056,Z5648,Z1056,Z1056⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7481,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3317⟩,⟨⟨(R u7 Z304 7),(R (R Z5039 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1232 u120 120),(R (R Z5835 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u107 Z2438 107),(R Z7761 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3568⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5201 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1658 u94 94),Z6650,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2656,Z3882⟩,⟨⟨Z794,(R Z5377 u90 90),Z794,Z794⟩,⟨(R u108 Z1861 108),Z7153,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R Z2875 u120 120),(R (R Z4502 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4888 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1106,(R (R Z5705 u56 56) u120 120),Z1106,Z1106⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7547,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3372⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1366 u28 28),(R Z6062 u28 28),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2497 108),Z7848,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3645⟩,⟨⟨Z632,(R (R Z5255 u56 56) u120 120),Z632,Z632⟩,⟨Z1712,(R Z6982 u28 28),Z1712,Z1712⟩,Z2682,(R (R (R Z4038 u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z5411 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z7224,Z1931,Z1931⟩,(R u121 Z2962 121),(R (R Z4640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4927,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R Z5736 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2310,Z7598,Z2310,Z2310⟩,Z3425⟩,⟨⟨(R u71 Z363 71),(R Z5132 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1558,Z6358,Z1558,Z1558⟩,(R u121 Z2551 121),Z3753⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5292,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1761 u102 102),(R Z7058 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2746,Z4207⟩,⟨⟨Z884,(R Z5466 u91 91),Z884,Z884⟩,⟨(R u71 Z2012 71),Z7276,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4991 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z5773,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7707,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3491⟩,⟨⟨(R u65 Z427 65),(R Z5174 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6494 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2610,Z3830⟩,⟨⟨(R u71 Z740 71),(R Z5346 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1821,Z7102,Z1821,Z1821⟩,Z2838,(R Z4332 u91 91)⟩,⟨⟨(R Z966 u84 84),(R Z5505 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2061,Z7437,Z2061,Z2061⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4792 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4862 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1067 93),(R Z5661 u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2128 121),Z7496,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3323⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z5044 u56 56) u120 120),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u57 Z1239 57),Z5849,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2446 107),Z7780,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3611⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z5207 u90 90),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R u1 Z1668 1),(R Z6891 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2663,(R Z3915 u91 91)⟩,⟨⟨Z804,(R Z5381 u90 90),Z804,Z804⟩,⟨Z1893,Z7170,Z1893,Z1893⟩,(R u57 Z2941 57),(R Z4523 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,(R Z5711 u102 102),Z1114,Z1114⟩,⟨(R u107 Z2241 107),(R Z7578 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3378⟩,⟨⟨Z334,(R (R Z5080 u84 84) u90 90),Z334,Z334⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z6130 u28 28),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,(R Z2504 u110 110),Z3661⟩,⟨⟨Z647,(R (R (R Z5265 u56 56) u102 102) u120 120),Z647,Z647⟩,⟨Z1724,(R Z6995 u28 28),Z1724,Z1724⟩,Z2706,(R Z4079 u102 102)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),(R Z7249 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4683 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z159 4),(R Z4944 u90 90),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u7 Z1145 7),(R Z5745 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7616,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3441⟩,⟨⟨(R u71 Z370 71),(R (R Z5142 u84 84) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1581 93),Z6394,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2581 u54 54) u58 58),Z3762⟩,⟨⟨(R u7 Z710 7),(R (R Z5300 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R Z7072 u28 28),Z1765,Z1765⟩,Z2758,Z4227⟩,⟨⟨Z909,(R Z5472 u91 91),Z909,Z909⟩,⟨(R u71 Z2019 71),Z7300,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4756 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5005 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1184,Z5778,Z1184,Z1184⟩,⟨Z2404,(R Z7736 u28 28),Z2404,Z2404⟩,Z3517⟩,⟨⟨Z452,(R Z5181 u84 84),Z452,Z452⟩,⟨Z1639,Z6526,Z1639,Z1639⟩,Z2619,Z3858⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u4 Z1831 4),(R Z7128 u28 28),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2849 u56 56),(R Z4350 u91 91)⟩,⟨⟨Z971,(R Z5606 u102 102),Z971,Z971⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z7447 u28 28),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3257,(R (R Z4797 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4832 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z986 4),Z5630,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2089 57),Z7454,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3291 126)⟩,⟨⟨Z270,Z5015,Z270,Z270⟩,⟨(R Z1205 u56 56),(R (R Z5787 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2427 u43 43),(R Z7747 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3531⟩,⟨⟨Z462,(R (R (R Z5190 u56 56) u84 84) u120 120),Z462,Z462⟩,⟨Z1650,(R Z6550 u28 28),Z1650,Z1650⟩,Z2642,Z3863⟩,⟨⟨Z774,(R (R Z5367 u90 90) u102 102),Z774,Z774⟩,⟨(R u108 Z1846 108),Z7142,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2865,(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4879 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R (R Z5690 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u108 Z2166 108),Z7520,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3339⟩,⟨⟨(R u71 Z322 71),(R Z5061 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5860 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7818,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3620⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1695 65),Z6925,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2669,(R Z4002 u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z5397 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1919 u102 102),Z7200,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u121 Z2951 121),(R (R (R Z4543 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1124 u94 94),(R Z5725 u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7589 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3386⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z5087 u84 84) u90 90),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u93 Z1487 93),Z6206,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u121 Z2538 121),Z3690⟩,⟨⟨Z663,Z5273,Z663,Z663⟩,⟨Z1741,Z7020,Z1741,Z1741⟩,(R (R Z2717 u84 84) u120 120),(R Z4142 u84 84)⟩,⟨⟨Z864,(R (R Z5454 u91 91) u102 102),Z864,Z864⟩,⟨(R u7 Z1992 7),(R Z7256 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3022 57),(R (R Z4724 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4955 u91 91) u102 102),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u71 Z1161 71),Z5761,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7660,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3449⟩,⟨⟨(R u1 Z396 1),(R Z5151 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u93 Z1594 93),Z6414,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2596,Z3780⟩,⟨⟨(R u7 Z720 7),(R (R Z5311 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1799 107),(R Z7085 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R Z2769 u125 125),(R Z4266 u90 90)⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5491 u56 56) u91 91) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2031,(R Z7401 u28 28),Z2031,Z2031⟩,(R u126 Z3200 126),(R (R Z4768 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4842 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,Z5637,Z1046,Z1046⟩,⟨(R u121 Z2115 121),Z7466,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z295 u102 102),(R (R Z5033 u56 56) u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1229 u84 84),(R (R Z5825 u56 56) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2431,(R Z7753 u28 28),Z2431,Z2431⟩,Z3550⟩,⟨⟨(R Z488 u76 76),(R (R Z5197 u90 90) u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1654 u94 94),Z6610,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2647,Z3875⟩,⟨⟨Z783,(R Z5374 u90 90),Z783,Z783⟩,⟨(R u108 Z1852 108),Z7149,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R Z2872 u120 120),Z4486⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4885 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5699 u56 56) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7529 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3355⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1362 u28 28),(R (R Z5872 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2488,Z7826,Z2488,Z2488⟩,Z3641⟩,⟨⟨(R u93 Z628 93),Z5250,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1703 65),(R Z6961 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2676,(R Z4022 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5406 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1923,(R Z7217 u28 28),Z1923,Z1923⟩,(R u121 Z2956 121),(R (R Z4579 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4914 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z5730 u102 102),Z1129,Z1129⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z7594 u28 28),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3415⟩,⟨⟨(R u7 Z343 7),(R Z5121 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6322,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u121 Z2547 121),Z3703⟩,⟨⟨Z689,Z5288,Z689,Z689⟩,⟨Z1758,Z7046,Z1758,Z1758⟩,(R (R Z2740 u54 54) u61 61),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨Z877,(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),Z877,Z877⟩,⟨(R u7 Z1997 7),Z7270,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4985,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),Z5768,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7695 u28 28),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3472⟩,⟨⟨(R u65 Z421 65),(R Z5168 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1614,Z6438,Z1614,Z1614⟩,Z2605,Z3823⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1814,Z7096,Z1814,Z1814⟩,(R u126 Z2816 126),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z938 u3 3),(R (R (R Z5500 u56 56) u91 91) u120 120),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z2053 u56 56),Z7418,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3211,(R Z4780 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4856 u56 56) u76 76) u102 102) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1058 93),(R (R Z5650 u56 56) u120 120),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7490,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3319⟩,⟨⟨(R u7 Z305 7),Z5040,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5836 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2439 107),(R Z7768 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3570⟩,⟨⟨Z499,(R Z5202 u90 90),Z499,Z499⟩,⟨Z1659,Z6682,Z1659,Z1659⟩,Z2660,Z3883⟩,⟨⟨Z798,(R Z5378 u90 90),Z798,Z798⟩,⟨(R Z1867 u68 68),Z7155,(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R Z2876 u120 120),Z4510⟩⟩,⟨⟨⟨Z35,(R Z4890 u76 76),Z35,Z35⟩,⟨Z1108,(R (R Z5706 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7550,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3373⟩,⟨⟨(R u71 Z331 71),(R (R Z5075 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z6074,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,(R u108 Z2498 108),Z3647⟩,⟨⟨(R u93 Z635 93),Z5257,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1713,Z6985,Z1713,Z1713⟩,Z2686,(R Z4042 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u46 Z1935 46),Z7241,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z2963 121),(R (R Z4662 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4940 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5740 u56 56) u102 102) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2332,Z7605,Z2332,Z2332⟩,Z3427⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1560,(R Z6362 u28 28),Z1560,Z1560⟩,Z2560,Z3754⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5294,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1762,Z7061,Z1762,Z1762⟩,Z2749,(R Z4211 u102 102)⟩,⟨⟨Z885,(R Z5467 u91 91),Z885,Z885⟩,⟨(R u71 Z2013 71),Z7285,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3071,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4992,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z5775,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7713,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3498⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6502,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2611,Z3833⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u4 Z1822 4),Z7104,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2842,(R Z4339 u91 91)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5506 u56 56) u91 91) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2074,(R Z7444 u28 28),Z2074,Z2074⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4793 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4863 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1072,(R (R Z5669 u56 56) u120 120),Z1072,Z1072⟩,⟨Z2136,Z7499,Z2136,Z2136⟩,Z3325⟩,⟨⟨(R u71 Z318 71),(R (R Z5051 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1251 57),(R (R Z5850 u56 56) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2451,Z7798,Z2451,Z2451⟩,Z3613⟩,⟨⟨(R u107 Z532 107),(R Z5212 u91 91),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u1 Z1672 1),Z6894,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2664,Z3927⟩,⟨⟨(R Z805 u76 76),(R Z5391 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1894,Z7181,Z1894,Z1894⟩,(R u57 Z2946 57),(R Z4530 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4898 u56 56) u76 76) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1115,(R Z5713 u102 102),Z1115,Z1115⟩,⟨(R u108 (R u107 Z2269 107) 108),Z7581,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3380⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z5081 u84 84) u90 90),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z6142,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,(R u57 Z2509 57),Z3663⟩,⟨⟨Z652,(R Z5266 u102 102),Z652,Z652⟩,⟨Z1726,(R Z6996 u28 28),Z1726,Z1726⟩,(R Z2713 u120 120),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5446 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),(R Z7250 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4698 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4945 u90 90),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u7 Z1146 7),(R (R (R Z5747 u56 56) u102 102) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7625,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3443⟩,⟨⟨Z387,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),Z387,Z387⟩,⟨(R u93 Z1582 93),Z6398,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2582 u54 54) u58 58),Z3763⟩,⟨⟨(R u7 Z713 7),Z5301,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1787 u3 3) u43 43),Z7073,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,Z2761,Z4231⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5481 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z7322 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4758 u76 76) u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5006 u102 102),Z247,Z247⟩,⟨Z1187,(R (R Z5780 u56 56) u120 120),Z1187,Z1187⟩,⟨Z2409,(R Z7741 u28 28),Z2409,Z2409⟩,Z3519⟩,⟨⟨Z453,(R Z5182 u84 84),Z453,Z453⟩,⟨Z1640,(R Z6534 u28 28),Z1640,Z1640⟩,Z2620,Z3859⟩,⟨⟨(R u71 Z751 71),(R Z5362 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u4 Z1834 4),(R Z7130 u28 28),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z2850 u56 56),(R (R (R Z4358 u56 56) u91 91) u120 120)⟩,⟨⟨(R u4 Z973 4),(R Z5607 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z7448 u28 28),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R Z3258 u125 125),(R (R Z4806 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4834 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z989 4),Z5632,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2093 57),Z7461,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3293 126)⟩,⟨⟨Z287,Z5016,Z287,Z287⟩,⟨(R Z1208 u56 56),(R (R Z5820 u56 56) u120 120),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u107 Z2428 107),(R Z7749 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3545⟩,⟨⟨Z473,(R (R (R Z5191 u56 56) u84 84) u120 120),Z473,Z473⟩,⟨Z1651,(R Z6562 u28 28),Z1651,Z1651⟩,Z2644,Z3864⟩,⟨⟨Z777,(R (R Z5369 u90 90) u102 102),Z777,Z777⟩,⟨Z1847,Z7143,Z1847,Z1847⟩,Z2866,(R Z4470 u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z5693,Z1088,Z1088⟩,⟨(R u108 Z2177 108),(R Z7523 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3351⟩,⟨⟨(R u71 Z324 71),(R (R Z5062 u84 84) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5861 u56 56) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2485 108),Z7820,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3632⟩,⟨⟨(R u4 Z557 4),(R Z5221 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1698 65),(R Z6936 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2670,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1920 u102 102),(R Z7205 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u121 Z2952 121),(R (R (R Z4544 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4909 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1126 u94 94),(R Z5726 u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7590 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3388⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z5096 u84 84) u91 91),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u93 Z1490 93),(R Z6254 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u121 Z2541 121),Z3691⟩,⟨⟨Z679,(R (R Z5274 u56 56) u120 120),Z679,Z679⟩,⟨Z1746,Z7038,Z1746,Z1746⟩,(R (R Z2718 u84 84) u120 120),(R Z4150 u84 84)⟩,⟨⟨Z866,(R (R Z5456 u91 91) u102 102),Z866,Z866⟩,⟨(R u7 Z1993 7),Z7258,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3029 57),(R (R Z4727 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),(R Z4959 u91 91),(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u71 Z1163 71),Z5762,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7668,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3469⟩,⟨⟨(R u1 Z398 1),(R Z5153 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1595 93),Z6418,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2598,Z3801⟩,⟨⟨(R u7 Z722 7),(R (R Z5317 u90 90) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1802 107),Z7088,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R Z2770 u125 125),(R Z4275 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5493 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2041,Z7404,Z2041,Z2041⟩,(R u126 Z3201 126),(R Z4774 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1051 93),(R (R Z5640 u56 56) u120 120),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2117 121),Z7469,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z296 u102 102),Z5036,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5827,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2433 107),(R Z7754 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3564⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5198 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1655 u94 94),Z6626,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2649,Z3880⟩,⟨⟨Z787,(R Z5375 u90 90),Z787,Z787⟩,⟨(R u108 Z1855 108),Z7150,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z2873 u120 120),Z4490⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R (R Z5702 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7532,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3357⟩,⟨⟨(R u71 Z328 71),(R Z5071 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),Z6050,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2489,Z7830,Z2489,Z2489⟩,Z3642⟩,⟨⟨Z629,Z5251,Z629,Z629⟩,⟨(R u65 Z1704 65),Z6964,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2680,(R Z4030 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5407 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z7220,Z1925,Z1925⟩,(R u121 Z2957 121),Z4587⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5732 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2295,(R Z7595 u28 28),Z2295,Z2295⟩,Z3422⟩,⟨⟨(R u7 Z344 7),(R (R Z5127 u84 84) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6342,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u121 Z2548 121),Z3708⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5289 u56 56) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1759 u102 102),Z7048,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R (R Z2741 u54 54) u61 61),(R Z4191 u90 90)⟩,⟨⟨Z879,(R (R Z5463 u91 91) u102 102),Z879,Z879⟩,⟨(R u71 Z2007 71),Z7273,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3055 121),(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4987,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5771 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7698,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3475⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6442,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2607,Z3824⟩,⟨⟨(R u71 Z736 71),(R (R Z5326 u90 90) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,(R Z7097 u28 28),Z1818,Z1818⟩,Z2825,(R Z4322 u91 91)⟩,⟨⟨(R Z940 u3 3),(R Z5502 u91 91),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z2054 u56 56),Z7427,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3231,(R (R (R Z4781 u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4857 u76 76) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1062,(R Z5653 u102 102),Z1062,Z1062⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7491 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3321⟩,⟨⟨(R u7 Z306 7),Z5041,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5840 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2440 107),Z7769,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3572⟩,⟨⟨(R Z514 u3 3),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u1 Z1663 1),Z6702,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2661,(R Z3895 u76 76)⟩,⟨⟨Z799,(R (R (R Z5379 u56 56) u90 90) u120 120),Z799,Z799⟩,⟨Z1871,Z7156,Z1871,Z1871⟩,Z2877,(R Z4514 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1109,(R Z5709 u102 102),Z1109,Z1109⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7559,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3375⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6094,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R u108 Z2499 108),Z3651⟩,⟨⟨(R u93 Z641 93),(R Z5260 u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1714,(R Z6993 u28 28),Z1714,Z1714⟩,Z2694,(R Z4046 u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,Z7243,Z1937,Z1937⟩,(R (R u121 Z2964 121) u125 125),Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4941 u90 90) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5741 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2336,Z7607,Z2336,Z2336⟩,Z3428⟩,⟨⟨(R u71 Z368 71),(R (R Z5138 u84 84) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1571,Z6370,Z1571,Z1571⟩,Z2570,Z3756⟩,⟨⟨Z705,(R (R Z5295 u56 56) u120 120),Z705,Z705⟩,⟨(R Z1763 u102 102),Z7069,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2755,Z4215⟩,⟨⟨Z887,(R Z5469 u91 91),Z887,Z887⟩,⟨(R u71 Z2016 71),Z7290,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z4751 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4999 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R (R Z5776 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7716,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3501⟩,⟨⟨(R u65 Z430 65),(R Z5178 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1637,Z6506,Z1637,Z1637⟩,Z2612,Z3835⟩,⟨⟨(R u71 Z745 71),(R (R Z5352 u90 90) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u4 Z1825 4),Z7105,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2843,(R Z4342 u91 91)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5507 u56 56) u91 91) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z7445 u28 28),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3246,(R (R Z4794 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4864 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,Z5670,Z1076,Z1076⟩,⟨(R u46 Z2141 46),(R Z7502 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3326⟩,⟨⟨(R u71 Z319 71),(R (R Z5054 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5852,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2454,Z7801,Z2454,Z2454⟩,Z3615⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5214 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1689 65),Z6910,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2665,(R Z3931 u102 102)⟩,⟨⟨(R Z806 u76 76),(R Z5392 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1908,(R Z7192 u28 28),Z1908,Z1908⟩,(R u57 Z2947 57),(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4899 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1118,(R (R (R Z5714 u56 56) u102 102) u120 120),Z1118,Z1118⟩,⟨(R u108 (R u107 Z2270 107) 108),Z7583,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3382⟩,⟨⟨(R u7 Z336 7),(R (R Z5082 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6182,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u57 Z2512 57),Z3665⟩,⟨⟨Z653,(R Z5267 u102 102),Z653,Z653⟩,⟨Z1729,(R Z6999 u28 28),Z1729,Z1729⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5447 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),(R Z7252 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3018,(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4946 u90 90),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u7 Z1148 7),(R Z5748 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7626,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3445⟩,⟨⟨(R u1 Z389 1),(R (R Z5147 u84 84) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1583 93),Z6402,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2585 u54 54) u58 58),Z3775⟩,⟨⟨(R u7 Z714 7),Z5302,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1788 u3 3),Z7075,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2764,Z4239⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5484 u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),(R Z7357 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u108 Z3114 108),(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5009 u56 56) u102 102) u120 120),Z267,Z267⟩,⟨Z1193,Z5782,Z1193,Z1193⟩,⟨Z2411,(R Z7742 u28 28),Z2411,Z2411⟩,Z3521⟩,⟨⟨Z456,(R (R (R Z5184 u56 56) u84 84) u120 120),Z456,Z456⟩,⟨Z1641,(R Z6538 u28 28),Z1641,Z1641⟩,Z2623,Z3860⟩,⟨⟨Z758,(R (R Z5363 u90 90) u102 102),Z758,Z758⟩,⟨(R u4 Z1837 4),(R Z7132 u28 28),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2862,(R (R (R Z4359 u56 56) u91 91) u120 120)⟩,⟨⟨(R u4 Z976 4),Z5609,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2081 u120 120),(R Z7450 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R Z3259 u125 125),(R (R Z4807 u76 76) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22863 ok22863)
