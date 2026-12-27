import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36873 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963853892201398296) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 126450682724392) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 136353669906516) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796814) (lf 96767089967126) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695879) (lf 13691314252) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 117659287601196) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 9150539935839179931724) (lf 14698586323) (lf 14698586323)) (node (lf 136905708339384) (lf 91270471270436) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 84023517546408279781031942) (lf 1053965467167572064) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136351858475160) (lf 1008918473160097844) (lf 136351858475160) (lf 136351858475160)) (node (lf 123710025195735) (lf 1080990362862747750) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408169) (lf 130853695766576) (lf 3408169) (lf 3408169))) (node (node (lf 2214830101) (lf 774704900767809564) (lf 2214830101) (lf 2214830101)) (node (lf 56630687899719) (lf 1035927978309894198) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 7674539165976971395084) (lf 135805726941383) (lf 135805726941383)) (lf 3440993))) (node (node (node (lf 2483101701) (lf 100064618266664) (lf 2483101701) (lf 2483101701)) (node (lf 1333091880732508196) (lf 14630469672) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14966972619) (lf 14630764634) (lf 14966972619) (lf 14966972619)) (node (lf 16175194289) (lf 122055857782806) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805715085) (lf 15435874315) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 954857687458938924) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 8634103163766457532500) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 1044949473765752868) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 8264843990133075312664) (lf 1253401) (lf 1253401)) (node (lf 434221) (lf 1053959967663112244) (lf 434221) (lf 434221)) (node (lf 193520556818464) (lf 8191029983444245594120) (lf 193520556818464) (lf 193520556818464)) (node (lf 3359031) (lf 14899675230) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 85770363109404) (lf 6375612447) (lf 6375612447)) (node (lf 8486466154191170060422) (lf 9150485882748046737466) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 1044931879968833548) (lf 136905372803301) (lf 136905372803301)) (lf 3391851))) (node (node (node (lf 79791760605864921497911300) (lf 11543085063) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 1117010363385823272) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 131957099724906) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023603) (lf 108861986488346) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 1008916274136809483) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 1053936879261270060) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798001593970114710) (lf 8486511197877514797142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 8191291208715307974694) (lf 3162383) (lf 3162383))) (node (node (lf 101715631349897) (lf 1035911484024455192) (lf 101715631349897) (lf 101715631349897)) (node (lf 860289795624386718) (lf 1117018059967332404) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007363) (lf 96766150443016) (lf 15504007363) (lf 15504007363)) (node (lf 3424585) (lf 114362497499206) (lf 3424585) (lf 3424585))) (node (node (lf 14966841503) (lf 136349911810076) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 8855419042361449857082) (lf 1663051) (lf 1663051)) (node (lf 1630363545428901930) (lf 7674539170375017906196) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3473779))) (node (node (node (lf 81000834017453136196747268) (lf 12214919222) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 96768634421388) (lf 1026915279751774252) (lf 96768634421388) (lf 96768634421388)) (node (lf 123709085524113) (lf 8855419050058031251528) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130791) (lf 12349341728) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657363) (lf 981902375571374166) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642841239) (lf 14227767348) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410617757850) (lf 1035947769519194202) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195163) (lf 114360618450986) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603027) (lf 131951596797976) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369609411) (lf 112162400469046) (lf 15369609411) (lf 15369609411)) (node (lf 65427854647335) (lf 122054918258696) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473749) (lf 15571075166) (lf 3473749) (lf 3473749))) (node (node (lf 1008894837687255184) (lf 8855446047466539712540) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 981897982156300482) (lf 117661435084876) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826572574823) (lf 122055723565076) (lf 69826572574823) (lf 69826572574823)) (lf 3441023)))) (node (node (node (node (lf 155659) (lf 1080947482513244184) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 12214255656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 125358687682646) (lf 7449747535) (lf 7449747535)) (node (lf 1080995317645164718) (lf 12349259798) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 927837191354318982) (lf 14227767307) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452263) (lf 126455380754476) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 8265123241897275113548) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563509310) (lf 96768029491236) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 100615985504407) (lf 123154363039840) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638576050203) (lf 963886874261880884) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162911) (lf 1117024657439916144) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244331) (lf 127556101013566) (lf 3244331) (lf 3244331))) (node (node (lf 88521223397517) (lf 1053928081825529884) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768159698950) (lf 109963645616186) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394310) (lf 7453205258689818394636) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539297))) (node (node (node (lf 73735) (lf 109960223064104) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 15704342568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 131956428636256) (lf 16040845519) (lf 16040845519)) (node (lf 132506789224625) (lf 6272613645666841002010) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879456905) (lf 16107233392) (lf 11879456905) (lf 11879456905)) (node (lf 131953275027600) (lf 8265123224305089069100) (lf 131953275027600) (lf 131953275027600)) (node (lf 65426780905495) (lf 8855491114249139077204) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 1044957170347261988) (lf 3547567) (lf 3547567))) (node (node (lf 18143619751945) (lf 9150287705672744402968) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 1008926169741606964) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 828750301493461000) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178813) (lf 130857454469230) (lf 3178813) (lf 3178813))) (node (node (lf 4228112407) (lf 7896044218846057807900) (lf 4228112407) (lf 4228112407)) (node (lf 180325276262470) (lf 8043699252721969889338) (lf 180325276262470) (lf 180325276262470)) (node (lf 9150666052579048063176) (lf 7453340366678639755276) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3285391))) (node (node (node (lf 109960827576454) (lf 94567060717612) (lf 109960827576454) (lf 109960827576454)) (node (lf 3020251173) (lf 125352782102568) (lf 3020251173) (lf 3020251173)) (node (lf 114912858317001) (lf 16107159664) (lf 114912858317001) (lf 114912858317001)) (node (lf 135255098540210) (lf 122056126218266) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10403111059) (lf 109959619084299) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 1026920777309929524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 1026938371241181270) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293455) (lf 130853024677926) (lf 3293455) (lf 3293455))) (node (node (lf 828746454143238280) (lf 100065759117336) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1663171) (lf 1117019159478976564) (lf 1663171) (lf 1663171)) (node (lf 23891583074) (lf 12349145096) (lf 23891583074) (lf 23891583074)) (node (lf 3293515) (lf 130855172161606) (lf 3293515) (lf 3293515))) (node (node (lf 10625473221738958618640) (lf 8265060165114212745244) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99740291179273090748661770) (lf 112163608428616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962027) (lf 87970862596116) (lf 131407411962027) (lf 131407411962027)) (lf 3408249))) (node (node (node (lf 112711552966797) (lf 1008906381149601846) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 94566456131628) (lf 4228259887) (lf 4228259887)) (node (lf 8855378520966094717072) (lf 9150593976835685220424) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577781943) (lf 104464342564896) (lf 16577781943) (lf 16577781943))) (node (node (lf 85772108734610) (lf 1053959967663112203) (lf 85772108734610) (lf 85772108734610)) (node (lf 135801968320663) (lf 15301640244) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701915) (lf 9150612004428334268512) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 1044957170749915178) (lf 3211553) (lf 3211553))) (node (node (lf 120409073901723) (lf 8043699234030272217112) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369674953) (lf 123157516910646) (lf 15369674953) (lf 15369674953)) (node (lf 13208400242012120989734) (lf 8781650052977196253192) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3424599)) (node (node (lf 3422871587) (lf 11543085096) (lf 3422871587) (lf 3422871587)) (node (lf 1053962173398212802) (lf 126457528238156) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 69826438324327) (lf 8191048005539336503318) (lf 69826438324327) (lf 69826438324327)) (lf 100064618266635)))) (node (node (node (node (lf 548899) (lf 819740903148535836) (lf 548899) (lf 548899)) (node (lf 126455515504774) (lf 981886979388424232) (lf 126455515504774) (lf 126455515504774)) (node (lf 6375989319) (lf 136353804124246) (lf 6375989319) (lf 6375989319)) (node (lf 202317723713616) (lf 8191210135125922136086) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5435957261) (lf 14630838362) (lf 5435957261) (lf 5435957261)) (node (lf 26941055115281) (lf 11543756844) (lf 26941055115281) (lf 26941055115281)) (node (lf 8043744303020015894674) (lf 1026932873683042380) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974497) (lf 936849888569327652) (lf 1974497) (lf 1974497))) (node (node (lf 118208171532435) (lf 1117019160485757030) (lf 118208171532435) (lf 118208171532435)) (node (lf 102816351084699) (lf 1035944469373550644) (lf 102816351084699) (lf 102816351084699)) (node (lf 8265145767599913156766) (lf 828743704423596040) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178801) (lf 127556637884486) (lf 3178801) (lf 3178801))) (node (node (lf 87971467575444) (lf 774704906270769180) (lf 87971467575444) (lf 87971467575444)) (node (lf 118211393167559) (lf 119859250413626) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266164902) (lf 90169349013516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457381))) (node (node (node (lf 1122439) (lf 116557292929064) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 1008918473160097832) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843434569) (lf 128658162139236) (lf 62127843434569) (lf 62127843434569)) (node (lf 974931) (lf 1044925283838492698) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 1106046) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 8412724198492798189612) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068487) (lf 1080980467258097748) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227913) (lf 1044931881713664038) (lf 3227913) (lf 3227913))) (node (node (lf 84122774184073) (lf 10200875032) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732412989545260630046) (lf 1117012562409111604) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 828752500516749320) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 114361960628286) (lf 3350935) (lf 3350935))) (node (node (lf 10805829783) (lf 116558702215196) (lf 10805829783) (lf 10805829783)) (node (lf 13490512009) (lf 8265096210403906191418) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664621465800) (lf 8191264172823892541452) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3408241))) (node (node (node (lf 221195) (lf 109960223064116) (lf 221195) (lf 221195)) (node (lf 3288702989) (lf 1080992560946429992) (lf 3288702989) (lf 3288702989)) (node (lf 132505178595529) (lf 8265060189303468556360) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147479) (lf 1044925284241145888) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 1080976069815566412) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 12482723892) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287405265141786) (lf 1053959969005453398) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211543) (lf 12349423658) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 112160387203096) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 128651317035060) (lf 14161600707) (lf 14161600707)) (node (lf 23891583012) (lf 8191210127429340741640) (lf 23891583012) (lf 23891583012)) (node (lf 3490125) (lf 15570911306) (lf 3490125) (lf 3490125))) (node (node (lf 123705863954589) (lf 8486457122796149047324) (lf 123705863954589) (lf 123705863954589)) (node (lf 129206509478091) (lf 123158724870216) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857656139946) (lf 1044931880505704468) (lf 130857656139946) (lf 130857656139946)) (lf 3506553))) (node (node (node (lf 253969) (lf 12482723851) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 102266124582956) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1035937873914544200) (lf 1728595) (lf 1728595)) (node (lf 25233924214) (lf 114359947362336) (lf 25233924214) (lf 25233924214))) (node (node (lf 1237015) (lf 117656200593419) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 16643981364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701903) (lf 9150639026026098540640) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227941) (lf 127555698294832) (lf 3227941) (lf 3227941))) (node (node (lf 981886983952629915) (lf 9150539907251877609496) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 125358554284226) (lf 131953610063926) (lf 125358554284226) (lf 125358554284226)) (node (lf 135805726957799) (lf 7453160222693544607756) (lf 135805726957799) (lf 135805726957799)) (lf 3440987)) (node (node (lf 55528357437477) (lf 1080958476085461032) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495239061920104460) (lf 13691240524) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110620845065368920025317422) (lf 87970996813846) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 131950455947275)))) (node (node (node (node (lf 1597587) (lf 963856091224653852) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 13422362664) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448519) (lf 126458467762266) (lf 14027448519) (lf 14027448519)) (node (lf 16175194345) (lf 1044946174291296278) (lf 16175194345) (lf 16175194345))) (node (node (lf 3288604689) (lf 15301640199) (lf 3288604689) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 900814491930394668) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 186922681647124) (lf 8265105231896812109908) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195139) (lf 104464611000356) (lf 3195139) (lf 3195139))) (node (node (lf 7895918115861830975622) (lf 131950456062064) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 102816283967642) (lf 116556688949300) (lf 102816283967642) (lf 102816283967642)) (node (lf 1004422578034032798) (lf 6124994647185017716744) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424565) (lf 13960151120) (lf 3424565) (lf 3424565))) (node (node (lf 1302559) (lf 1035913683047710748) (lf 1302559) (lf 1302559)) (node (lf 127008023044291) (lf 128655343566906) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608659657) (lf 7453250294686092181516) (lf 128108608659657) (lf 128108608659657)) (lf 3408231))) (node (node (node (lf 40133852209157) (lf 126452897726504) (lf 40133852209157) (lf 40133852209157)) (node (lf 128654538801323) (lf 981901273039798312) (lf 128654538801323) (lf 128654538801323)) (node (lf 53331750395921) (lf 128658296356966) (lf 53331750395921) (lf 53331750395921)) (node (lf 679987) (lf 12349292570) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 963880280480464968) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1026915281496997932) (lf 12550824083) (lf 12550824083)) (node (lf 999917328870719638) (lf 8486484176279750525014) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244301) (lf 127555698212902) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462601) (lf 94568200896536) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015844192430) (lf 1080987063388209204) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504023779) (lf 91268592222216) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 1044957172092092478) (lf 3227975) (lf 3227975))) (node (node (lf 12819095707) (lf 125354795368476) (lf 12819095707) (lf 12819095707)) (node (lf 14027399305) (lf 8412679170193105797178) (lf 14027399305) (lf 14027399305)) (node (lf 61030076801067) (lf 15570403340) (lf 61030076801067) (lf 61030076801067)) (lf 3506545))) (node (node (node (lf 80999653353768227677749252) (lf 128651921014836) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 11543150636) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 8855392028460266979400) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523800631) (lf 96767761055776) (lf 8523800631) (lf 8523800631))) (node (node (lf 46731190542357) (lf 1080980466318344203) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 1026922976333217844) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 8486511200076538052698) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 108863060230186) (lf 3326231) (lf 3326231))) (node (node (lf 87421711769747) (lf 123155503644696) (lf 87421711769747) (lf 87421711769747)) (node (lf 13758963907) (lf 102266795671606) (lf 13758963907) (lf 13758963907)) (node (lf 127558718603428) (lf 1044946173351772168) (lf 127558718603428) (lf 127558718603428)) (node (lf 3342673) (lf 130855843250256) (lf 3342673) (lf 3342673))) (node (node (lf 725166411895472272) (lf 8043744272225569259548) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 120410416439491) (lf 131954818023496) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856929895) (lf 108861583835156) (lf 62129856929895) (lf 62129856929895)) (lf 3416479))) (node (node (node (lf 1433745) (lf 13422362631) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 837764097147093036) (lf 11879702699) (lf 11879702699)) (node (lf 5704933395) (lf 9150666034429723279432) (lf 5704933395) (lf 5704933395)) (node (lf 16712130793) (lf 15570567200) (lf 16712130793) (lf 16712130793))) (node (node (lf 84022336846697872777953286) (lf 1117012563415990362) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416630936) (lf 109959619084340) (lf 12416630936) (lf 12416630936)) (node (lf 69825364451359) (lf 1080989263351119972) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227943) (lf 114361021104176) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236557) (lf 8265123213309972791320) (lf 18143888236557) (lf 18143888236557)) (node (lf 47833655337027) (lf 9150503894947532996662) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805324288167) (lf 828747003226963980) (lf 135805324288167) (lf 135805324288167)) (lf 3318163)) (node (node (lf 1409189) (lf 112155286732840) (lf 1409189) (lf 1409189)) (node (lf 114912724082829) (lf 125358553464916) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192058063) (lf 91269531746326) (lf 132507192058063) (lf 132507192058063)) (lf 83571943735320))))) (node (node (node (node (node (lf 155653) (lf 981868290710913048) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 131948911951912) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465227) (lf 14228111444) (lf 5436465227) (lf 5436465227)) (node (lf 1080995317913796782) (lf 1044931880639922198) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1433759) (lf 13690830859) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 119858310889516) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8265105227498765598796) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 1044926384021225508) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87421443301523) (lf 1053965465221333003) (lf 87421443301523) (lf 87421443301523)) (node (lf 16644513944) (lf 1080976068271767604) (lf 16644513944) (lf 16644513944)) (node (lf 123710025195727) (lf 1117019159881777254) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457321) (lf 891817192172601406) (lf 3457321) (lf 3457321))) (node (node (lf 2214830093) (lf 85765396955164) (lf 2214830093) (lf 2214830093)) (node (lf 98530627489893313900199942) (lf 1053942376819408950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 84671790792716) (lf 135805726941351) (lf 135805726941351)) (lf 3473761))) (node (node (node (lf 1409392645) (lf 327687) (lf 1409392645) (lf 1409392645)) (node (lf 1333088032240467976) (lf 15033172008) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040714443) (lf 125359358771296) (lf 16040714443) (lf 16040714443)) (node (lf 132507191877809) (lf 15570485270) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 15704342535) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 8043744281021662281772) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641470487) (lf 8634112170965712289876) (lf 52232641470487) (lf 52232641470487)) (node (lf 3449251) (lf 122056797306916) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768341) (lf 8486204919017992585240) (lf 18143619768341) (lf 18143619768341)) (node (lf 434205) (lf 1080981565829988404) (lf 434205) (lf 434205)) (node (lf 1585320401457250336) (lf 1044917586049024008) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408183) (lf 1900728) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 100066027552796) (lf 2080595991) (lf 2080595991)) (node (lf 8486466157489704943750) (lf 900822188511789114) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 12349177868) (lf 132506789388489) (lf 132506789388489)) (lf 3441003))) (node (node (node (lf 110511187435657) (lf 11543830572) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 1117012562409111592) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901283135817486237712) (lf 136355146301546) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 1044943975536443418) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1035937874518523976) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1116987274044571692) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8855446079352376918102) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 1044949473899970598) (lf 3211535) (lf 3211535))) (node (node (lf 6789122479188201341064) (lf 1053925882802372632) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1597507) (lf 125352782102580) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 1044931879700398088) (lf 15772442819) (lf 15772442819)) (node (lf 3457353) (lf 1044949476047454278) (lf 3457353) (lf 3457353))) (node (node (lf 1318945) (lf 10470015004) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 1026922978078392378) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 84672327663636) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506547))) (node (node (node (lf 95118293082253) (lf 12214255627) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 1053936877918650412) (lf 1433647) (lf 1433647)) (node (lf 132505178546321) (lf 9150566955237920948296) (lf 132505178546321) (lf 132505178546321)) (node (lf 16712130775) (lf 999900283084193824) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108257235091) (lf 1008923973335646294) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 14362001460) (lf 100617327796375) (lf 100617327796375)) (node (lf 999919527894007962) (lf 1080983765792981082) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244315) (lf 8191291210914331230250) (lf 3244315) (lf 3244315))) (node (node (lf 120409073885339) (lf 136349643374616) (lf 120409073885339) (lf 120409073885339)) (node (lf 15369674947) (lf 116560447045686) (lf 15369674947) (lf 15369674947)) (node (lf 13208400242012121219142) (lf 15570370568) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490133) (lf 130856782774366) (lf 3490133) (lf 3490133))) (node (node (lf 2617548835) (lf 1008892086894460956) (lf 2617548835) (lf 2617548835)) (node (lf 1053955576194228418) (lf 119860458373196) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129856897103) (lf 15570468884) (lf 62129856897103) (lf 62129856897103)) (lf 3473791)))) (node (node (node (node (lf 548875) (lf 1116976279532273688) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 12482723880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 126458199326806) (lf 5302214727) (lf 5302214727)) (node (lf 1076488969238724782) (lf 999900282413105174) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140957193) (lf 14362402902) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 128654404042796) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 8855419052257054507084) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884026638398) (lf 1044931881579446308) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 118208171548823) (lf 123153758814219) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015911276715) (lf 981901273039798324) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245099727) (lf 7453115184498247565320) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260715) (lf 1071961177267748926) (lf 3260715) (lf 3260715))) (node (node (lf 86322065875085) (lf 85770363011100) (lf 86322065875085) (lf 86322065875085)) (node (lf 113812943986883) (lf 112162668904506) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076870068535266394278) (lf 7674566187574735667212) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375461))) (node (node (node (lf 188423) (lf 112155286634503) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 16107044904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 136354475212896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16174948529) (lf 7674566195271317061658) (lf 16174948529) (lf 16174948529))) (node (node (lf 14026940553) (lf 16107044875) (lf 14026940553) (lf 14026940553)) (node (lf 131953275011216) (lf 8412697176895033917484) (lf 131953275011216) (lf 131953275011216)) (node (lf 12618104422856248672326) (lf 9150639019429028773972) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3383707) (lf 1071984265669754916) (lf 3383707) (lf 3383707))) (node (node (lf 1261025489527685140) (lf 774702701744554008) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823216705591) (lf 1026940568519524404) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321377) (lf 7674566185375712411656) (lf 15101321377) (lf 15101321377)) (node (lf 3162431) (lf 108864402407486) (lf 3162431) (lf 3162431))) (node (node (lf 6375596055) (lf 8264979100320919928860) (lf 6375596055) (lf 6375596055)) (node (lf 180325276262408) (lf 9150503897146556252218) (lf 180325276262408) (lf 180325276262408)) (node (lf 1117024664621465828) (lf 7453376395475658784780) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309935))) (node (node (node (lf 109961364447366) (lf 425991) (lf 109961364447366) (lf 109961364447366)) (node (lf 24741897609229) (lf 1053968763756265512) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 16644030584) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 15570518042) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 981896874993221643) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 1035927976698888244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275482) (lf 9150621006130030886998) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326223) (lf 1044957170481479718) (lf 3326223) (lf 3326223))) (node (node (lf 828750302635278472) (lf 102264782405656) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1728707) (lf 126452293746740) (lf 1728707) (lf 1728707)) (node (lf 195719848542244) (lf 999900281473581064) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375437) (lf 1044957172628963398) (lf 3375437) (lf 3375437))) (node (node (lf 10625756950164884652056) (lf 8855355975473992138780) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 99740291233317385788735498) (lf 116561655005256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 1044923084412551188) (lf 131407411765419) (lf 131407411765419)) (lf 3424633))) (node (node (node (lf 94568470151309) (lf 1035927978913873974) (lf 94568470151309) (lf 94568470151309)) (node (lf 7449485359) (lf 100067101294636) (lf 7449485359) (lf 7449485359)) (node (lf 8855446076609906966672) (lf 1008916276150272072) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16577650871) (lf 108862389141536) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558434312338) (lf 1080981567373705302) (lf 116558434312338) (lf 116558434312338)) (node (lf 7010591510958326464662) (lf 15435874356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690001999) (lf 1026943868799320160) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244321) (lf 855785096081817648) (lf 3244321) (lf 3244321))) (node (node (lf 120409073868947) (lf 8486457120597125791768) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369674957) (lf 125356540198966) (lf 15369674957) (lf 15369674957)) (node (lf 131407277777123) (lf 1071984263790706696) (lf 131407277777123) (lf 131407277777123)) (lf 3490135)) (node (node (lf 6644097059) (lf 900814488306286632) (lf 6644097059) (lf 6644097059)) (node (lf 1679437) (lf 128656551526476) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 1044919786011836438) (lf 69826438324303) (lf 69826438324303)) (lf 1105931)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469212167) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126456052375686) (lf 1008908577555300392) (lf 126456052375686) (lf 126456052375686)) (node (lf 7449731143) (lf 14362329174) (lf 7449731143) (lf 7449731143)) (node (lf 202317723713584) (lf 1044939577221431318) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2214731785) (lf 14630469643) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672361) (lf 7822320301741961707564) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 9150666036628746534988) (lf 1744981) (lf 1744981)) (node (lf 16644964576) (lf 12349374500) (lf 16644964576) (lf 16644964576))) (node (node (lf 118209782145171) (lf 1080992560946429963) (lf 118209782145171) (lf 118209782145171)) (node (lf 104466155454634) (lf 1053958868151468084) (lf 104466155454634) (lf 104466155454634)) (node (lf 1008928926708973726) (lf 7674512142180183867400) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244337) (lf 13557497930) (lf 3244337) (lf 3244337))) (node (node (lf 87971467575436) (lf 10469408796) (lf 87971467575436) (lf 87971467575436)) (node (lf 127007486189767) (lf 123157785346106) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 1044925282898968588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506533))) (node (node (node (lf 1237127) (lf 117656804573224) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 1053954470104891432) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750395977) (lf 131956697071716) (lf 53331750395977) (lf 53331750395977)) (node (lf 974899) (lf 7674611231267590848538) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252833928) (lf 1032203) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 8486511174787770613804) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 1117009264277127252) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 855785095410728998) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462613) (lf 1026904284635398168) (lf 101715094462613) (lf 101715094462613)) (node (lf 11732696719070832476190) (lf 119855223881780) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6913040483) (lf 90169080578056) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 1044949475510583358) (lf 3547567) (lf 3547567))) (node (node (lf 12819112095) (lf 117658213859356) (lf 12819112095) (lf 12819112095)) (node (lf 114912455614601) (lf 8855392020763685584954) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117024664621449416) (lf 1044946173620207628) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3441009))) (node (node (node (lf 352267) (lf 112159246352436) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1117021358502264872) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556937) (lf 9150503904843137646664) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 91270202834976) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 112158642372619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 963872580610506804) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066955) (lf 1080981566769725526) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 999900283755282474) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 116558433779736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 1117024657037197364) (lf 15235342531) (lf 15235342531)) (node (lf 15638241507) (lf 1044939576281907208) (lf 15638241507) (lf 15638241507)) (node (lf 3178833) (lf 1044957172897398858) (lf 3178833) (lf 3178833))) (node (node (lf 88521223381137) (lf 8634031075386093895708) (lf 88521223381137) (lf 88521223381137)) (node (lf 120410282221763) (lf 125357748158536) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857655943338) (lf 891813891221798932) (lf 130857655943338) (lf 130857655943338)) (lf 3539321))) (node (node (node (lf 81605370723245044590002182) (lf 900822189115768890) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 7379535393577343860780) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 8855491107652069310536) (lf 5839167571) (lf 5839167571)) (node (lf 25233924214) (lf 8191291205416773091360) (lf 25233924214) (lf 25233924214))) (node (node (lf 30238247673875) (lf 1008926169741606923) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651826838) (lf 1032244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701855) (lf 9150666047623862812768) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309861) (lf 104465416306736) (lf 3309861) (lf 3309861))) (node (node (lf 981886983952621714) (lf 8043744270026546003992) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125358554316994) (lf 136351656640566) (lf 125358554316994) (lf 125358554316994)) (node (lf 131407277777095) (lf 82472767504396) (lf 131407277777095) (lf 131407277777095)) (lf 3473755)) (node (node (lf 55528894308389) (lf 94566456066088) (lf 55528894308389) (lf 55528894308389)) (node (lf 182524098199564) (lf 117661971955796) (lf 182524098199564) (lf 182524098199564)) (node (lf 132507192090855) (lf 1044923084546768918) (lf 132507192090855) (lf 132507192090855)) (lf 136348502523915)))) (node (node (node (node (lf 13020315782) (lf 1116978478555529244) (lf 13020315782) (lf 13020315782)) (node (lf 22542605918217) (lf 13690830888) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966989007) (lf 128657491050586) (lf 14966989007) (lf 14966989007)) (node (lf 132507192074449) (lf 114359276273686) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5436088337) (lf 15301927012) (lf 5436088337) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 9150503889449974857772) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 22817710100) (lf 8412679184486756958292) (lf 22817710100) (lf 22817710100)) (node (lf 3227907) (lf 1044939578160955428) (lf 3227907) (lf 3227907))) (node (node (lf 7896026202252887867526) (lf 131949851967499) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 483381) (lf 981902372551442484) (lf 483381) (lf 483381)) (node (lf 1843297) (lf 7305586267904576503816) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 999913478834339920) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 1053928081825628188) (lf 2214846491) (lf 2214846491)) (node (lf 127008023109831) (lf 131953878499386) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 93467883945996) (lf 136905372803303) (lf 136905372803303)) (lf 3424615))) (node (node (node (lf 40134926082057) (lf 128649974317063) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064430763) (lf 1053958868151468072) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 62127843418129) (lf 131956831289446) (lf 62127843418129) (lf 62127843418129)) (node (lf 1666396739890462770) (lf 999900282681540634) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812127763) (lf 981894678989979720) (lf 1812127763) (lf 1812127763)) (node (lf 102266796662930) (lf 9150620983040286703660) (lf 102266796662930) (lf 102266796662930)) (node (lf 1108007568553951382) (lf 8855419057754612645974) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260685) (lf 1044939578295173158) (lf 3260685) (lf 3260685))) (node (node (lf 88520954912905) (lf 8412490000317058220056) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015844192414) (lf 1117015860944044084) (lf 105015844192414) (lf 105015844192414)) (node (lf 15772459235) (lf 1044926382142177288) (lf 15772459235) (lf 15772459235)) (node (lf 3260743) (lf 1071984267414585406) (lf 3260743) (lf 3260743))) (node (node (lf 14966579355) (lf 126454307012636) (lf 14966579355) (lf 14966579355)) (node (lf 15638012041) (lf 963872583295090746) (lf 15638012041) (lf 15638012041)) (node (lf 61030076604459) (lf 828744804740546580) (lf 61030076604459) (lf 61030076604459)) (lf 3359091))) (node (node (node (lf 81000833945388945089052676) (lf 9060728884) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768634470564) (lf 900814488306352172) (lf 96768634470564) (lf 96768634470564)) (node (lf 123709085556881) (lf 8043744296414825070664) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798679) (lf 1044931881311010848) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801155093) (lf 1117009264881107028) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 102263037575220) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060489244874) (lf 8855446081551400173658) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424537) (lf 1044943976610185258) (lf 3424537) (lf 3424537))) (node (node (lf 102815008792731) (lf 125354526933016) (lf 102815008792731) (lf 102815008792731)) (node (lf 14295834819) (lf 8043618185729653817398) (lf 14295834819) (lf 14295834819)) (node (lf 1892455) (lf 114358336749576) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 1044957173300052048) (lf 3375445) (lf 3375445))) (node (node (lf 1008894837821505688) (lf 8265105201110486532124) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 129206509461699) (lf 136352864600136) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574827) (lf 1044946174157078548) (lf 69826572574827) (lf 69826572574827)) (lf 3359103))) (node (node (node (lf 1695889) (lf 13422878792) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 109962706092076) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 1080973870188331080) (lf 6107619411) (lf 6107619411)) (node (lf 16712130745) (lf 130852622024736) (lf 16712130745) (lf 16712130745))) (node (node (lf 84023517438318590189256710) (lf 119855828156506) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16644513974) (lf 954875276826345524) (lf 16644513974) (lf 16644513974)) (node (lf 69825364418639) (lf 9150639029324633423974) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260711) (lf 8191291214212866113584) (lf 3260711) (lf 3260711))) (node (node (lf 2214830107) (lf 981868290106933272) (lf 2214830107) (lf 2214830107)) (node (lf 56629748359235) (lf 8265105215404137693238) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608413863) (lf 7010456379322219577356) (lf 128108608413863) (lf 128108608413863)) (lf 3342687)) (node (node (lf 1867941) (lf 116553870114856) (lf 1867941) (lf 1867941)) (node (lf 13758980237) (lf 126458065109076) (lf 13758980237) (lf 13758980237)) (node (lf 132507192058031) (lf 93468555034646) (lf 132507192058031) (lf 132507192058031)) (lf 837753102634795032))))) (node (node (node (node (node (lf 286725) (lf 1026904286984699928) (lf 286725) (lf 286725)) (node (lf 30239724199971) (lf 136347495333928) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436465223) (lf 119861129461846) (lf 5436465223) (lf 5436465223)) (node (lf 8855513644349823500462) (lf 891813891356016662) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695903) (lf 14227767303) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 123156845821996) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 8412679180088710447180) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640414) (lf 93469494558756) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100615582834835) (lf 1080987063388209163) (lf 100615582834835) (lf 100615582834835)) (node (lf 1531963) (lf 1117004865827602484) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 9150666053121420951658) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522857) (lf 936853188446388286) (lf 3522857) (lf 3522857))) (node (node (lf 1946329101) (lf 10469310492) (lf 1946329101) (lf 1946329101)) (node (lf 98531217785703672605851654) (lf 1080963974583681078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 8191048000041778364428) (lf 131407143297191) (lf 131407143297191)) (lf 3490145))) (node (node (node (lf 2483134469) (lf 1105960) (lf 2483134469) (lf 2483134469)) (node (lf 1333091880732508168) (lf 15301640232) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14966972615) (lf 126458870415456) (lf 14966972615) (lf 14966972615)) (node (lf 16175145169) (lf 130851950936086) (lf 16175145169) (lf 16175145169))) (node (node (lf 14026940557) (lf 15704580202) (lf 14026940557) (lf 14026940557)) (node (lf 131953275027628) (lf 8265105209906579554348) (lf 131953275027628) (lf 131953275027628)) (node (lf 47834326425623) (lf 8855473099850629562452) (lf 47834326425623) (lf 47834326425623)) (node (lf 3482023) (lf 15570599972) (lf 3482023) (lf 3482023))) (node (node (lf 13745439023113) (lf 8633778871607937433624) (lf 13745439023113) (lf 13745439023113)) (node (lf 368669) (lf 1117010363385823284) (lf 368669) (lf 368669)) (node (lf 193520556703776) (lf 84671522357256) (lf 193520556703776) (lf 193520556703776)) (node (lf 3424567) (lf 15973417070) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 8486322014807327686684) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 7822338323837052616762) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 999900281742016524) (lf 136904835899593) (lf 136904835899593)) (lf 3457387))) (node (node (node (lf 83572548509830) (lf 11543085067) (lf 83572548509830) (lf 83572548509830)) (node (lf 3288703019) (lf 1026943867054456872) (lf 3288703019) (lf 3288703019)) (node (lf 101553901350691461298487312) (lf 15704506474) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 114359544709146) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 1053952271081603083) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 12214255668) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905995) (lf 9150593984532266614870) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 122056931524646) (lf 3244303) (lf 3244303))) (node (node (lf 720660063086346376) (lf 1080947480969248792) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5033746499) (lf 1053968763756265524) (lf 5033746499) (lf 5033746499)) (node (lf 1053968771944571074) (lf 855785093397463048) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 3162443) (lf 122059079008326) (lf 3162443) (lf 3162443))) (node (node (lf 53328528777241) (lf 7822320292945868685340) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979639883) (lf 1053944575842664506) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164155175485482) (lf 828750302298767380) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3252619))) (node (node (node (lf 112710479126669) (lf 900819990092513334) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 1080958476085526572) (lf 3288719403) (lf 3288719403)) (node (lf 8855446076609906966728) (lf 981894678385999944) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16712130743) (lf 127555698163744) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 1008923970718318603) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 14630469684) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 1117012562812010586) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 122057199960106) (lf 3277083) (lf 3277083))) (node (node (lf 102815008776339) (lf 10201579544) (lf 102815008776339) (lf 102815008776339)) (node (lf 14295867593) (lf 117659958689846) (lf 14295867593) (lf 14295867593)) (node (lf 13208400242012121219110) (lf 130851011411976) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539285) (lf 15973810286) (lf 3539285) (lf 3539285))) (node (node (lf 2885984291) (lf 1026906485403975708) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173398221003) (lf 123158993305676) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 69826572574799) (lf 1071984264596013076) (lf 69826572574799) (lf 69826572574799)) (lf 3506559)))) (node (node (node (node (lf 286739) (lf 83571944439832) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 918836583665713192) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989323) (lf 128657222615126) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 127555698081814) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 14362001419) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 131952938975276) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 8486511192379956658252) (lf 14698569923) (lf 14698569923)) (node (lf 2040049) (lf 855785095276511268) (lf 2040049) (lf 2040049))) (node (node (lf 118209782161559) (lf 125352782102539) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911276699) (lf 1008922871206674484) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245099679) (lf 76974940848136) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309867) (lf 13289062470) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 94568469331996) (lf 88521223348365) (lf 88521223348365)) (node (lf 118210990497987) (lf 116560715481146) (lf 118210990497987) (lf 118210990497987)) (node (lf 8781695141208057757862) (lf 87970325725196) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391845))) (node (node (node (lf 319495) (lf 112159246352424) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 16643981352) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 15033417824) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 87971265249306) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879587985) (lf 16644104312) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 8634058105779951190060) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 1053958869493825620) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178761) (lf 828759099599880230) (lf 3178761) (lf 3178761))) (node (node (lf 1261025489527668744) (lf 83566373699608) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 69823216672815) (lf 1053962166686400564) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101206689) (lf 87970057289736) (lf 15101206689) (lf 15101206689)) (node (lf 3277119) (lf 1044943977952362558) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 109961632350236) (lf 6375858207) (lf 6375858207)) (node (lf 14027399367) (lf 7896161328929044070458) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110461640) (lf 108861046964236) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342703))) (node (node (node (lf 900803498022609030) (lf 1105972) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288703013) (lf 1080990361923141672) (lf 3288703013) (lf 3288703013)) (node (lf 132505178595533) (lf 7822338331533634011208) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523817079) (lf 130852219371546) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 1008918473160097803) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 1116992771199516724) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224209946) (lf 1035945570495938646) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 1071984265803972646) (lf 3227925) (lf 3227925))) (node (node (lf 828750302635262088) (lf 7527109335172172431384) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1859779) (lf 1080992560946430004) (lf 1859779) (lf 1859779)) (node (lf 195719848542244) (lf 127555697967112) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391821) (lf 8191291228506517274698) (lf 3391821) (lf 3391821))) (node (node (lf 10625756950164750401552) (lf 7896161312436369653788) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 113813212455107) (lf 117661166649416) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207851638955) (lf 828753600833699860) (lf 129207851638955) (lf 129207851638955)) (lf 3449251))) (node (node (node (lf 112160656195725) (lf 1080963975187660854) (lf 112160656195725) (lf 112160656195725)) (node (lf 3154468903) (lf 8264961094718503436332) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906933904) (lf 8634112164368642523208) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1117028512710705334) (lf 1044943975939096608) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 116558702747794) (lf 1117010364392734806) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 15704342580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701911) (lf 9150621011627589025888) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 936849889374634032) (lf 3277089) (lf 3277089))) (node (node (lf 837756402579759250) (lf 8634031073187070640152) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 116561924391106) (lf 126456051843126) (lf 116561924391106) (lf 116561924391106)) (node (lf 128108608643271) (lf 81373255860236) (lf 128108608643271) (lf 128108608643271)) (lf 3359067)) (node (node (lf 1351717) (lf 981879282806915112) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 131955086458956) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291535) (lf 828750302432985110) (lf 69826438291535) (lf 69826438291535)) (lf 117656804573195)))) (node (node (node (node (lf 1204359) (lf 10470088732) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 1053944574500093992) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449862223) (lf 123159932829786) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792661942320) (lf 108861718052886) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3288473609) (lf 15033491552) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672337) (lf 7896107278036934131756) (lf 62125695672337) (lf 62125695672337)) (node (lf 22817710162) (lf 1117004866230616140) (lf 22817710162) (lf 22817710162)) (node (lf 3162371) (lf 127555698196516) (lf 3162371) (lf 3162371))) (node (node (lf 118209782210711) (lf 128651317035019) (lf 118209782210711) (lf 118209782210711)) (node (lf 104466155454618) (lf 1080980466318344244) (lf 104466155454618) (lf 104466155454618)) (node (lf 1008928926708908190) (lf 81372987424776) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309873) (lf 999910180299456586) (lf 3309873) (lf 3309873))) (node (node (lf 86321998758028) (lf 963856087936040988) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023060679) (lf 125356808634426) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404901) (lf 7453232280287582666764) (lf 132506789404901) (lf 132506789404901)) (lf 3539301))) (node (node (node (lf 1368199) (lf 123154362794024) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 1080976068271767592) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843418185) (lf 136354743648356) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 8191120065332397817882) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 918844280247222283) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 9150593961442522431532) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068439) (lf 8265123247394833252438) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178765) (lf 936849888703545382) (lf 3178765) (lf 3178765))) (node (node (lf 88520954929289) (lf 774702702281457688) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911309487) (lf 1026943867054456884) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 1044925282630533128) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 122058542137406) (lf 3162439) (lf 3162439))) (node (node (lf 14966595743) (lf 119857237147676) (lf 14966595743) (lf 14966595743)) (node (lf 128106595147913) (lf 954865384040333370) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 8781559983183671934988) (lf 1925227) (lf 1925227)) (lf 3457393))) (node (node (node (lf 614411) (lf 117656804573236) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 131949851967528) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178579145) (lf 918844283602698312) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523800679) (lf 1044926383752790048) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 1008922873824018516) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 981886979388424244) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 1117010363788755030) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 127555698245674) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 117657945423896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 131949851967540) (lf 14161633475) (lf 14161633475)) (node (lf 15369789605) (lf 108860778528776) (lf 15369789605) (lf 15369789605)) (node (lf 3211601) (lf 122059750096976) (lf 3211601) (lf 3211601))) (node (node (lf 123705863938201) (lf 8855392004271011168284) (lf 123705863938201) (lf 123705863938201)) (node (lf 129206375243971) (lf 126457259802696) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207784521898) (lf 12349243412) (lf 129207784521898) (lf 129207784521898)) (lf 3187075))) (node (node (node (lf 1187975) (lf 963872583899070522) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 8412553061706957799468) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 9150639012831959007304) (lf 6107603027) (lf 6107603027)) (node (lf 25233924214) (lf 1044949473497317408) (lf 25233924214) (lf 25233924214))) (node (node (lf 30238650343447) (lf 1053962166686400523) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 918844280247222324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 1080987064327864416) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 1044939578966261808) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 8265105198911463276568) (lf 1286173) (lf 1286173)) (node (lf 125358554317000) (lf 12214845494) (lf 125358554317000) (lf 125358554317000)) (node (lf 131407277777063) (lf 1044917586317459468) (lf 131407277777063) (lf 131407277777063)) (lf 3490139)) (node (node (lf 55528894341157) (lf 426024) (lf 55528894341157) (lf 55528894341157)) (node (lf 182524299550732) (lf 119860995244116) (lf 182524299550732) (lf 182524299550732)) (node (lf 132507192090831) (lf 90170020102166) (lf 132507192090831) (lf 132507192090831)) (lf 9060728843)))) (node (node (node (node (lf 872488965) (lf 85770967695388) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 14227767336) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040730831) (lf 131956025983066) (lf 16040730831) (lf 16040730831)) (node (lf 132507192074417) (lf 8191291199919214952470) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5436219409) (lf 15301640203) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 8043735273822407524396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916693) (lf 9150548947436481200212) (lf 14295916693) (lf 14295916693)) (node (lf 3260675) (lf 108862657576996) (lf 3260675) (lf 3260675))) (node (node (lf 7896026205551489900678) (lf 136348502573176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 483373) (lf 1008923970718318644) (lf 483373) (lf 483373)) (node (lf 53332689952801) (lf 7674521149379438624776) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 127557308973136) (lf 3506485) (lf 3506485))) (node (node (lf 2214846487) (lf 1080949679992504348) (lf 2214846487) (lf 2214846487)) (node (lf 7896134315035445444742) (lf 136351925076026) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404873) (lf 828759097855049740) (lf 132506789404873) (lf 132506789404873)) (lf 3457383))) (node (node (node (lf 79790579942186610048679940) (lf 131950455947304) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128655344107691) (lf 981902372551442472) (lf 128655344107691) (lf 128655344107691)) (node (lf 62128917192777) (lf 136354877866086) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 8191210137324945391642) (lf 2023651) (lf 2023651))) (node (node (lf 3422740499) (lf 1008916274136809479) (lf 3422740499) (lf 3422740499)) (node (lf 3557187621) (lf 1035922480751755308) (lf 3557187621) (lf 3557187621)) (node (lf 1108003719927611542) (lf 9150566962934502342742) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293453) (lf 108862791794726) (lf 3293453) (lf 3293453))) (node (node (lf 101715631349909) (lf 10200973336) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015844126878) (lf 123153758814260) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369789635) (lf 93467615510536) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 111063962566726) (lf 3293511) (lf 3293511))) (node (node (lf 12819095703) (lf 128653330300956) (lf 12819095703) (lf 12819095703)) (node (lf 128107132035209) (lf 8265123232001670463546) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630363545429098570) (lf 7674521155976508391444) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391859))) (node (node (node (lf 81000834017446539126980612) (lf 8456142859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634470540) (lf 963864884029063212) (lf 96768634470540) (lf 96768634470540)) (node (lf 132505178579089) (lf 963880279876485192) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986798647) (lf 891813892027105312) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 116557293273172) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 13422362676) (lf 135802102669463) (lf 135802102669463)) (node (lf 122060489244826) (lf 9150593986731289870426) (lf 122060489244826) (lf 122060489244826)) (node (lf 3490073) (lf 111062083518506) (lf 3490073) (lf 3490073))) (node (node (lf 120407194837147) (lf 126454038577176) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369576643) (lf 9150422830154240180278) (lf 15369576643) (lf 15369576643)) (node (lf 56631493189671) (lf 8191291192222633558024) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391829) (lf 8781650092559614853200) (lf 3391829) (lf 3391829))) (node (node (lf 1008894837821505680) (lf 8265123215508996046876) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129207314800843) (lf 13422805064) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929871) (lf 114359142055956) (lf 62129856929871) (lf 62129856929871)) (lf 3383707))) (node (node (node (lf 1302663) (lf 13422362635) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 112161729380396) (lf 12819243183) (lf 12819243183)) (node (lf 6107586579) (lf 1117002667207360584) (lf 6107586579) (lf 6107586579)) (node (lf 136905775456441) (lf 1071984265401319456) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84023517546404981246148614) (lf 119855223881739) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136351858475160) (lf 963882476215304244) (lf 136351858475160) (lf 136351858475160)) (node (lf 69825364418591) (lf 1053968765098475622) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309863) (lf 122057602613296) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 1008889887871205400) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 9150548930943806783542) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 7305604284502109274124) (lf 131407143526567) (lf 131407143526567)) (lf 3375457)) (node (node (lf 15302230181) (lf 119852807651368) (lf 15302230181) (lf 15302230181)) (node (lf 14027432077) (lf 128657088397396) (lf 14027432077) (lf 14027432077)) (node (lf 131407411994831) (lf 1044928582104989718) (lf 131407411994831) (lf 131407411994831)) (lf 10201653272))))) (node (node (node (node (node (lf 548869) (lf 1035911486239457304) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 8456142888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 123159664394326) (lf 6376005711) (lf 6376005711)) (node (lf 1080995317913600174) (lf 936849887629803542) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1695919) (lf 14228185172) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 125355869110316) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 9150548943038434689100) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640382) (lf 828759099465662500) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118207768879251) (lf 1117015861950873696) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341803) (lf 112158642372660) (lf 4228341803) (lf 4228341803)) (node (lf 123710025162959) (lf 1117021358905032810) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195179) (lf 12752191550) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397525) (lf 954848888546983964) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821735768226848774) (lf 1116992771602710582) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 8781343810401557757964) (lf 135805189808295) (lf 135805189808295)) (lf 3514795))) (node (node (node (lf 1105927) (lf 327691) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 15435874344) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 128657893703776) (lf 16040714439) (lf 16040714439)) (node (lf 16175145137) (lf 1044957169407737878) (lf 16175145137) (lf 16175145137))) (node (node (lf 10805715081) (lf 15704342539) (lf 10805715081) (lf 10805715081)) (node (lf 1080961229026328720) (lf 963864886713696300) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641372183) (lf 1035944470984310868) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 130852890460196) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768329) (lf 8855139800492854706200) (lf 18143619768329) (lf 18143619768329)) (node (lf 1423169371576303644) (lf 117656200593460) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 15101321425) (lf 1044919785072312328) (lf 15101321425) (lf 15101321425)) (node (lf 3522871) (lf 127558248497246) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 102265050841116) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 7896125300132025040954) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803273) (lf 127555697999884) (lf 136905372803273) (lf 136905372803273)) (lf 3506539))) (node (node (node (lf 900803498022609030) (lf 900814492534374444) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941055131661) (lf 1080987063388209192) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 136355548954736) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 8191291202118238208026) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 109959619084295) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 963870381587218484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 8634103164865969160278) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 15570616358) (lf 3260687) (lf 3260687))) (node (node (lf 828750302635278484) (lf 1116976278525083672) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1630403) (lf 1080990361923141684) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 891813890416492552) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 15570878534) (lf 3195211) (lf 3195211))) (node (node (lf 53328528744465) (lf 9150485866255372320796) (lf 53328528744465) (lf 53328528744465)) (node (lf 99739700883462732043010058) (lf 1080966173606936634) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962059) (lf 7674566191972782178324) (lf 131407411962059) (lf 131407411962059)) (lf 3375481))) (node (node (node (lf 112711552868493) (lf 963870384875814966) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 1116987273641361452) (lf 3288719399) (lf 3288719399)) (node (lf 8265082710607389065360) (lf 8486511190180933402696) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577781975) (lf 1071957877122252832) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525703317) (lf 1035945571099918422) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802505322647) (lf 15033172020) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 8855464099248444571744) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 15570649130) (lf 3178785) (lf 3178785))) (node (node (lf 120407194820755) (lf 7896125281440327368728) (lf 120407194820755) (lf 120407194820755)) (node (lf 15369609417) (lf 119858981978166) (lf 15369609417) (lf 15369609417)) (node (lf 13208400238163494748198) (lf 1044957168468213768) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359063) (lf 1071984269562069086) (lf 3359063) (lf 3359063))) (node (node (lf 2886000675) (lf 1116978477951549468) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173263995074) (lf 125358016593996) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 69826572574767) (lf 7010456384819777716246) (lf 69826572574767) (lf 69826572574767)) (lf 83571943604235)))) (node (node (node (node (lf 548883) (lf 85764591550471) (lf 548883) (lf 548883)) (node (lf 100067236438150) (lf 954865381221548072) (lf 100067236438150) (lf 100067236438150)) (node (lf 7449731147) (lf 131955757547606) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 104463671476246) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473613) (lf 14630469639) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688745) (lf 136350985551916) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569875) (lf 9150593979034708475980) (lf 14698569875) (lf 14698569875)) (node (lf 2040033) (lf 891813892295540772) (lf 2040033) (lf 2040033))) (node (node (lf 100615985488019) (lf 1080990363466727526) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911211163) (lf 1026937269984591924) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708973774) (lf 1044912088490803208) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326251) (lf 999907981276201030) (lf 3326251) (lf 3326251))) (node (node (lf 720662262378037388) (lf 7895981168451274506268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127007083520195) (lf 117660227125306) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076843046387410583718) (lf 1044923083875680268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424613))) (node (node (node (lf 581639) (lf 116553870016519) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 1032232) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750412361) (lf 126459138850916) (lf 53331750412361) (lf 53331750412361)) (node (lf 974947) (lf 1044923084815204378) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 16643981323) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 981879285223211052) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631495) (lf 9150666041026793046100) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 96768163708966) (lf 3211529) (lf 3211529))) (node (node (lf 88520954929301) (lf 819738698689347608) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216672799) (lf 1080983764853276724) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709957996704) (lf 1044923083607244808) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309887) (lf 1044946176975650878) (lf 3309887) (lf 3309887))) (node (node (lf 10805829787) (lf 112160655638556) (lf 10805829787) (lf 10805829787)) (node (lf 15638012103) (lf 8043735281518988918842) (lf 15638012103) (lf 15638012103)) (node (lf 1117020816129425608) (lf 7674755338759085572108) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375473))) (node (node (node (lf 106507) (lf 425995) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 1117019159478976552) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 8043699260418551283784) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 90170691190816) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 1053954470104891403) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 100064014286900) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558295504352788506) (lf 9150639020528540401750) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 96768432144426) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 109961363914776) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 1117021358502264884) (lf 13624729795) (lf 13624729795)) (node (lf 195719848542244) (lf 104462731952136) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457357) (lf 122059347443786) (lf 3457357) (lf 3457357))) (node (node (lf 88521357631641) (lf 8043735265026314502172) (lf 88521357631641) (lf 88521357631641)) (node (lf 120410416455883) (lf 119860189937736) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857656139978) (lf 1044926382947483668) (lf 130857656139978) (lf 130857656139978)) (lf 3473785))) (node (node (node (lf 112161729937549) (lf 12483354682) (lf 112161729937549) (lf 112161729937549)) (node (lf 4228243499) (lf 819749698637578284) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609772716176) (lf 8855473093253559795784) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2039929) (lf 1044946174962384928) (lf 2039929) (lf 2039929))) (node (node (lf 116558702772373) (lf 117656804900950) (lf 116558702772373) (lf 116558702772373)) (node (lf 9076653869361651925142) (lf 16107044916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690001951) (lf 1035951068054077536) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195173) (lf 12349472816) (lf 3195173) (lf 3195173))) (node (node (lf 981871590655615122) (lf 8855392002071987912728) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 125358017413314) (lf 128655075131446) (lf 125358017413314) (lf 125358017413314)) (node (lf 128108608643239) (lf 5682272791614206427148) (lf 128108608643239) (lf 128108608643239)) (lf 3391835)) (node (node (lf 29140078370853) (lf 1008900880973791272) (lf 29140078370853) (lf 29140078370853)) (node (lf 182524299550794) (lf 136353133035596) (lf 182524299550794) (lf 182524299550794)) (node (lf 69826438291503) (lf 7674566193072293806102) (lf 69826438291503) (lf 69826438291503)) (lf 123154362793995)))) (node (node (node (node (lf 1597575) (lf 10469212171) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 1080966172666970152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448523) (lf 125358956118106) (lf 14027448523) (lf 14027448523)) (node (lf 202317723467824) (lf 1044943975268007958) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5435957257) (lf 15033171979) (lf 5435957257) (lf 5435957257)) (node (lf 62125695639569) (lf 8043681230626878980140) (lf 62125695639569) (lf 62125695639569)) (node (lf 186922681647124) (lf 8043744303011894837332) (lf 186922681647124) (lf 186922681647124)) (node (lf 3187075) (lf 1071957877390688292) (lf 3187075) (lf 3187075))) (node (node (lf 6715326495144419672198) (lf 1117024658043895920) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104466155389082) (lf 1117009263874179124) (lf 104466155389082) (lf 104466155389082)) (node (lf 1008928926440472734) (lf 1044916486537379848) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391797) (lf 127556906319946) (lf 3391797) (lf 3391797))) (node (node (lf 87971467526284) (lf 1008892084880834588) (lf 87971467526284) (lf 87971467526284)) (node (lf 118211393151171) (lf 126456320278586) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835916005) (lf 1044926382410612748) (lf 136904835916005) (lf 136904835916005)) (lf 3359079))) (node (node (node (lf 1630343) (lf 125353386082344) (lf 1630343) (lf 1630343)) (node (lf 102266259734699) (lf 1117004865827602472) (lf 102266259734699) (lf 102266259734699)) (node (lf 62128917192781) (lf 15301853284) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 1044928582373425178) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 954873081225707592) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1008900882987483180) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 8412697199984778100822) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195149) (lf 12349390886) (lf 3195149) (lf 3195149))) (node (node (lf 101715631349911) (lf 6862963498122637312024) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911309471) (lf 1053965465221333044) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181492323) (lf 828753600028393480) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 15570812990) (lf 3211591) (lf 3211591))) (node (node (lf 10671579287) (lf 123155772080156) (lf 10671579287) (lf 10671579287)) (node (lf 15638077641) (lf 8043744288718243676218) (lf 15638077641) (lf 15638077641)) (node (lf 61030076801099) (lf 122055186694156) (lf 61030076801099) (lf 61030076801099)) (lf 3482023))) (node (node (node (lf 1155085) (lf 119855827861556) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 136347898544168) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 8265096218100487585864) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800663) (lf 828759099197227040) (lf 8523800663) (lf 8523800663))) (node (node (lf 29139004497941) (lf 1080980467862077524) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505339063) (lf 1008908577555300404) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245001371) (lf 8412724223781565628506) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 104465013653546) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 119856968712216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 136347898544180) (lf 15235375299) (lf 15235375299)) (node (lf 15638241445) (lf 111059801817096) (lf 15638241445) (lf 15638241445)) (node (lf 3244369) (lf 15570960464) (lf 3244369) (lf 3244369))) (node (node (lf 123705863938193) (lf 9150539909450900865052) (lf 123705863938193) (lf 123705863938193)) (node (lf 129207314784459) (lf 128656283091016) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 127555698065428) (lf 1957999) (lf 1957999)) (lf 3219847))) (node (node (node (lf 1302673) (lf 102263642112058) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 9150422824656682041388) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 1053952272424058952) (lf 5704933443) (lf 5704933443)) (node (lf 3080313) (lf 122056528871456) (lf 3080313) (lf 3080313))) (node (node (lf 47832447000599) (lf 1080983764853276683) (lf 47832447000599) (lf 47832447000599)) (node (lf 136901614297241) (lf 1080973869248479284) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825364451407) (lf 1117015861346893920) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211559) (lf 108863462883376) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236565) (lf 963853891597418520) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 8265060179407863906358) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 6272586616372495335436) (lf 135805324288199) (lf 135805324288199)) (lf 3277151)) (node (node (lf 88255274378863047984037892) (lf 109955995041832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027432139) (lf 123159530176596) (lf 14027432139) (lf 14027432139)) (node (lf 132507192090799) (lf 1044925283570057238) (lf 132507192090799) (lf 132507192090799)) (lf 702645113813434392)))) (node (node (node (node (lf 1409359877) (lf 3489988615) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 14362001448) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 136354072559706) (lf 13893198023) (lf 13893198023)) (node (lf 16175194321) (lf 1044949472826228758) (lf 16175194321) (lf 16175194321))) (node (node (lf 9731940489) (lf 15436144742) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 9150539918246993887276) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295908500) (lf 8265123246295321624660) (lf 14295908500) (lf 14295908500)) (node (lf 3318163) (lf 114360215797796) (lf 3318163) (lf 3318163))) (node (node (lf 7896026205551422750854) (lf 85772107743256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 483357) (lf 1026938369496236084) (lf 483357) (lf 483357)) (node (lf 193520556818512) (lf 82472499068936) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522869) (lf 1071971072872398928) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 1116978477548339228) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 12483280954) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 96766418878476) (lf 136904835915977) (lf 136904835915977)) (lf 3359083))) (node (node (node (lf 79791760533807327459983364) (lf 136348502523944) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128655344124075) (lf 1053959967663112232) (lf 128655344124075) (lf 128655344124075)) (node (lf 53331750363153) (lf 15436071014) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023635) (lf 1044939577489866778) (lf 2023635) (lf 2023635))) (node (node (lf 5570224147) (lf 1008916276754251848) (lf 5570224147) (lf 5570224147)) (node (lf 3557072917) (lf 9150638997438796218412) (lf 3557072917) (lf 3557072917)) (node (lf 1108007568553853078) (lf 8412724221582542372950) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326221) (lf 114360350015526) (lf 3326221) (lf 3326221))) (node (node (lf 101715094446217) (lf 1026904284635496472) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015575691422) (lf 1080989262411497524) (lf 105015575691422) (lf 105015575691422)) (node (lf 15772475619) (lf 828759097586614280) (lf 15772475619) (lf 15772475619)) (node (lf 3342663) (lf 1044946177512521798) (lf 3342663) (lf 3342663))) (node (node (lf 14966579351) (lf 131951865233436) (lf 14966579351) (lf 14966579351)) (node (lf 1044949476249747592) (lf 8486484160886587736122) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1630363545429098538) (lf 1044917586854330388) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424627))) (node (node (node (lf 81000834017453136398098442) (lf 12214255623) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95119165653132) (lf 1008900880973856812) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353737) (lf 8265123239698251857992) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986667575) (lf 936849888300892192) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980732527781374738436) (lf 116556688949259) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642841255) (lf 13690830900) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489179290) (lf 1026940570264436826) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522841) (lf 8191264189316566958122) (lf 3522841) (lf 3522841))) (node (node (lf 102814874558611) (lf 128653061865496) (lf 102814874558611) (lf 102814874558611)) (node (lf 14295867587) (lf 109963377180726) (lf 14295867587) (lf 14295867587)) (node (lf 61029808136231) (lf 1044949471886704648) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 1071984268622544976) (lf 3424597) (lf 3424597))) (node (node (lf 1008894837821472912) (lf 981870489130188828) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129207314768067) (lf 116561923440716) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929839) (lf 8191291198819703324692) (lf 62129856929839) (lf 62129856929839)) (lf 3408255))) (node (node (node (lf 1433735) (lf 13690830855) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 116559775957036) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 8412670172889455689804) (lf 14430150867) (lf 14430150867)) (node (lf 16712016057) (lf 828753601907441700) (lf 16712016057) (lf 16712016057))) (node (node (lf 84023517546408279848181766) (lf 1035951068658057312) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136351858475160) (lf 981896874993221684) (lf 136351858475160) (lf 136351858475160)) (node (lf 105784551419033653416149022) (lf 9150666050922397696102) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326247) (lf 15570698288) (lf 3326247) (lf 3326247))) (node (node (lf 18143888187405) (lf 8855464059666025971736) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 1026920779055136822) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 7453178237092054122508) (lf 127008828350631) (lf 127008828350631)) (lf 3408225)) (node (node (lf 15302230181) (lf 123151745187880) (lf 15302230181) (lf 15302230181)) (node (lf 114362968260748) (lf 131955623329876) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407411994799) (lf 828759098526138390) (lf 131407411994799) (lf 131407411994799)) (lf 954846692946640920))))))
set_option maxRecDepth 524288 in
private def p36873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x145428b870b890e1382372c70b0dc91cbe3bc872ea13b06a40064aa389da2a8a84dc0b7024603e284cc01906e5425e0f98f86a12b04140695093821612f2848c3950979423e142860a809300c4024508d884a164a840c31d134d1b1e2ce804880e71b1c03950478162295620d80888deb1bd402e40458262011239ac7350d59294601480550d4242023a3c7370fae1d1a39cc27901111b1615080888d8301cc82380fa800f01cc36086c50faa1f143568739007e001c1c14a4d949a29442f48a54a11700d413d8088a10f06940289086a1130b14006508781760b14828508580f60aa2841c01d00b942062018029068a0e9c1c247538ea6110a83fc6f500b1409e81380728d971b2c039507d8052049c07d46eb824e1baa83dc6c100e541e61848a708f7b408410446fd8fb21ef431d46bd8d7a1bf283bc62905514136014821b004200f2817c12701260874133800c8daf1474223400d80521b5c3bc86fd040e0034002902e8daf00a435986d720991cb63d4872ca0eb1b4c3715035802601cc81a86988e1b1de43865073810e11b2838c61d1f31416606090588e7f1cc439f46f58dea01ca837c25703f11b0e3618072a06f0c24039903702a5415e82b81c8a0db04f4181506b8052022c02c803f0d631ac435c5069817603e25d1caf906362e8a833c47b09ce132a831c4e719d5274e01a9062933709f419e496d88ea1252114c05304511d6618d8b988dd700a4049819d039203e436986ea8e171ea438546bf8eb21cc435f49438e1a1af63bc86bc8d3f1a7c3ac4925924a250c58980d91335249649280d701b6274a492c96d01ba2492381c7b70e05419623a90128d4f1a9c3b1506384f6083a830c7df0edf1f643b7446f8a4211bc33a47cb8f9a1f2a364c6c900e51dae3b587870fc91d763ec875ca0bf195c2768688868306e41a047db8fba1f6c8054135814e04d4022505d883a022282dc4290a29416601981bd05aa045a37cc7c50df1415e37586b18f8a1ac2388c02d043a1c42828c02b00e6411c0804711803e00f235bc7d70d6d0a6e388829aa08b3de43c550298a961cf631d90290f151bde029802d03ce414411586f70e0f1f5c38346f58d821f5435a46a18e7e1a7e03986a10d951a5e37a86fd0d2e1a7c356873d208941563628072a08b411402050538f8a1ce2828c1e70411413e05d8714a09b00f400180f8853b0a74039504b882e0222824d04700e51c5638a80728da71f1436950478da61f1436247158d8e3ef407c429d8d920a7434f8714a08b001c1c246cf8faa1b3a80cc02b0042024c093803d00e640643565043850e00d4169820ea0831ea4372502ba0561bd281fc1a301f140f614382f0a0771f5437a503980620112370c7d70dc11cd63ea8734a06f1b8481ac7d70d8540ce04c86e6a04f409c36446e7839201cc80c86e6a06301dc15146fb8182045a36ac6d50f521bea817c0f9007a40b6367902b8faa1ab2814c7dd0f75409e10390258d3e1bf2811c7df0f431f643d050218dfa01cc34f86c8a03f0a0c11d501d819205ca80dc2990e2301cc38890198faa1b0280bc035050e083a025c03100953dee01a828704211ed63f186130d4b1a943da433b8c9a3dea19cc33b01060ce280ac08506791c9e21e8fd28d531aa43935013892e40463b186750d4f1a9c3e846ab8d561f6a807c10d05e140363278670a017193434450098f921c5e3ec87168d571aac3e38674a00f196c1c084aaa00b070419e9003810e145a800c64d0ce93ffe29084730f023ff63af84969ff7196434447218fba1c827fcc51f1fef1d743ec877e9feb074c07381909fe711fc7f8c0e7093d3fbe23a84969fdb0e047a447bf8f7e18ea3afc7cd0ebd3fae06880cf0c911b7635386dc9fd31d6c3b6c7dd0ed91a8e351872505913f9e255875b0ecf1f743b3423984720c5a7f2cfe30c911c663e687189fc700642a24fe1850a08e27efc65f1fbb03dc2564fdb850608da7ecc28104713f5e34286111fab1f6c3ee87ae9fa719c47e8c51f08df1f2c3e6878088cb119403d846e9f9f11cc24a4fcd80320db27e5c31506323f2614182389f8f00c405480449f2b0d3c7ca4fc5883e0d3c1f44fc38d1e1a442d94fb380ee01ec28a472b9f661a02199c269053a0ccc38887d50e553f0601b839f0cce0e72023c031014e04ec0234fbf8e763ef63d486d48aef15b42bb86489f7706d428a4fb98102006a25cc667097200dc20f839e9f6f00dc20f839c9f6b10841f44fb38cc6143a7d8c42901113ebe06384909f5b18f432184ba9f5719843404fa9803203b27d3c0a70062050402241e180ea01f40ee41db83c201dc0ed4fa580620ef40244fa3883611b27d0c2a91f3f020c0ee4f9d806202a40244f9b80620eec0244f99815a0aa27cbc27f0c113e5620f83e0897f12fc31f84b89f27106c23680770a293e4625d84b90cce144a7c5c3491f15144e20c8037075a0d1c1cf450f8a2602142874f8f806202ac1dc80489f1b06d4294841b0a293e2e1fb841707c13e261e185c09f0f19cc2a58f858f921e363ec878c9f070f0c2674f81818e03440c84f7f889e11840444f7d8c9a164c2eb8f7b8ce61a1c3e38f798fba1f6a7bbc6510ce93dd6068816e9ee7194c33a4f718906121400d42178502085a7b7c4e71edb11ec2644f6988663da27b5c435087a323a7b4c3810751) (ReplayFast.packedGroup 6 0x5ca360c02b0d8146760d1815320ea03ea8cdc55703f546662a091978cd219228cac1b70192047a8b0c41f22c141260ce904901fd3f6e1878fdaa3271d7424d51918b7e463e1948227062546363ba87e50ee61e942ed85bd0c5e1a12155c33d061a3ec2152c2ab00f20a928c5c069032d4626036825ca30f19ec33c8f22a30b45f427691838eb646067bc8684a2ff14cc2a5517d88e6125a8bdc56522f31e5c3c5517188e645c2814c533205145de276905f22eb14848b9c7850fc945c682f849722df1d7c3f0516d8c9a41928b5c48709b945a62ed8686a2cf0a0c19f5165885218228b1c0a508d545861a7839ea2bf15248aec7870f45456e052806ea2b30fec8abc34906d945563a783f2a2a713a429051518902127a8a7c3d721c145363ae878d0a9218d424a44d189ea13428a5c4730eba12528a4c069228f058c0ca51458bae1a128a1c74d0efd4506086913f8cd6130289ec66b05dd449e893912ca27713b429051398ebe125289bc7a50b8544d61a5836ca26711fc24f513189ca402a897c233063144b62ed85c0a25714ec2e7512987ae136a893c79f0e9544963ae84ed22471dfc28f51218cd6043425d511f82c6137288ec4e909993ff623a8ffd0ee1446e141833ca2331f2433a51178a7a006a88ac42d0a3d444e24084daa223015402985c08d8b0a7c362510f83ae0744044510d84661742885c53b0ab144261198312a20f1d3c3b9510580aa013c1f8510380aa014c71e51018f961e8a1f8c43707e143fe83390fd8ee21f2c33a4e3d8a6a170a708c475099d0d06141830f06811ba605080888393072437480589bd30d241f44de79bce068c7084de79bd2379c0d58e3c9bd306a40d281ad1bd142ee05790ba9c23069c0d28e10a1f70e1439ac735008129560da80af14a943e6011802b011a43dc3dd86cf0d6943de0bf8058a1eb14fc2e750f384d21b243978330a1e31cd401f4dab9b6a157c6d550ef8a1643b624384daa1d706dc064816ca1d313547ba50e781523e6a872c133022d415e0cf9056a1c706a416280f8a1c3121c28084daa1bf030c0d7818702d943760b6817101a2136a813c051005a09cc0d29026a1b706c40ef50d98366077a311c623055115162a28648a1af429c0c7435186a60d44324503780a609bc81b50d59f420db2869c419073d43463cd87710991433e23a84c8a19b0c6c0a95031810640c2815c1e3209a40ac1035077816241da865c3af073d432613e82a2a18f030409980e8a18b06fc08b50838152420a861c62b0551430613f82a2a17f1a4415450bd810e119a85dc52903b93ec619e833f056a0c62378c1c11f6107960f2822b0de207da85cc5f5011142de060811e8dd31adc37450b59f420dc2859c429210d3ec61458fb0a16314ec2ea46cd8d9a1ae2857c53f0b1d250e00e808b1285376e1dd8ddaa15b1db43be851e8dab10641ce420b8daa082a009cfbd00250bce31282f2a157106423342f381420bca854c2c305f5426e1a3836c8ea71d143a9508785161822841c13f20711b961a383a2845b054c372822ca0fb109c83dc347073d41ae0608116a05f0a2c19e47dd85861f72816c55706e1406605283fd00dd250e02c894304553e861a6834b0c91294601e902d207d1f7633f82fa8e130a2c19f46f18de21c223ecc0a7027640e23ebc7850a3d1f56057846685e714b423642eb85d6190417946f5809e1bd23dec02d0f791f362058a508d2f00bc34b47c5833a406225cc4b909751b5e20386d68f8709cc84347c1809e41aa3dfc0ad1f411eee0ce909a8d8f00c436347b7833a41f23d6c19d205d1eae02790828def09b437b40418052010201ec029007900fe014803e82a701440a94207805a081a02ec04f00b9018602780608457014c115415580a205520abc05102ad0e16017838480b3013c02c43c980aa0f221c1c02f07050e260178388870f00bc1c3420b805a082a104c02d04110406015810081f700ac07d40fd805603f207fc02b01fd03e601580f8878f01541e3405b809e016a02fc04f00bd1ea621b83ee845b014c11643cb80aa0f2a022c03300891e6e3e687be8f1f1f343cd47698f9a1da23a0c7cd0e811c963e687248db71f3436d47878f9a1e3a3a6c7d90e991a6e3e2869a8de31f1437846cd8f8a1b323a2c7d520f51a563ea86948e671f543a2471f8e661c7a382c7330e091b7e39986de8f0b1e1c3c247758f0e1dd23b1c7870ec51d463c387508f4b1edc3d2479d8f6e1e723a7c7b70e9d1d0e3db87428f231edc3c8469d8fba1a723cfc7dd0f3d1e5e3ee87968e631cc43d6477b8e621dea3bcc7790f551bce3bc86f28eef1ea43bb46ed8f521bb234cc7d70d311bbe3eb86ee8c771f0c31d47298f8218ea34ec7bb0c750c9e394832680271a74009469b8d36004a34cc69900251a5634a8012a0af024c0149056a07f02ec015903ea147066c85150a7813e40e209ac0310269083e01a820e842700d41094211806a084210ac03504290e7e01b839e822f00cc08b411d8066047208fc033023d0136018804c823700cc08d4119806604621d0c03707410e7601b839ca0b304cc82c4fb7869e3eda7d2c0ab1f49085e01a8216a14b00cc0d88137022d415e82b803c8df706c4019812f0df5428e02880b902ee054a850c54300351c4604a8710a0d3069401682c520d10e8e01b83a2a13f)) (q (ReplayFast.packedGroup 6 0x355223bc42f087e10f42d383a70e8e245c33b87c90f8e1f443ae8f790f0a21ac43688d71f9e126c24a85210c6211e423b86a1024621cc40446a18fe200d40198031004e346448c86890d0a067c139855f0d420e22439c121074a067407d86d90e7e0e242ad85b090db10cc21e874711a221ac2d383a506d616ca435c3a710d300c46b14747874e00c46b183a7010201f401887470f87145c6b04747886610bc1d3861910d21f0c3a38035006234e23a3c4870942130c018886b09ae35943a38d5690d701fc03e8037006600c46b484c10abe19ac333833f1a4221aa3a3c34523b20f1e3a383c68f8710fc21783a70062358403e80810a2e128403f8035006600c468f8d391b76349433587c3067e353a434c08100fa00c428a8d608fd31b4c07f46cd804e0b1413987e92091037e3c2852080231b3406f40058022001487d48658386050a41ec5330a9103d6428831b10e503ce07a80f3206920e61d38d66906f0e9c787483181ee3882410c0db0935169e2d388371062208421680370062209441c83bf10f520e63fe807d00ea077c729821b24f607ec2d2887a906f00c46f68d60906320846f6882d806e00c46b083a71e8920a601b8033074e38540938e6a8b4f21a46f68821006e00d401980311ac238847628f45074e169c10d8f211d463d8417b886503f5169e2168037006220d44198829094a0efc2d385a50b3e20f441b8839086e14cc416854906ca1e4c8fd883090d337b48d648658b2e16844328869087a21b4101890ea50321340f9889aa4ff198c93848658b2e1694432527d8432086c6a04f5980fa00dc0198e1b1e820b142af8f310e123d62410cded104136ee040807d006e00cc28b8dbb0a2949ee01980311c9f37d469981271c9d394e01a8033006234e46fc81271ca549c601b803308fe12f2434c869040623fa410c0331c423d5493b807d00ea20840ef8e77024e00d4762807f24f61fe2410c0351d8a00cc7108f5524ee49c403f807d05ee49ec41082c5067e3cd293dc21d24f33d8483b8efca4ef00c46b05275806600dc939c4bf111549c66f68f20a4df020403a846d1ea937b6040807d006e00cc28b85150cc636ee24384bc9a3b347409381291b7534766e281251bd9344e68e81231a2549b60938e629aa301d4040862508d9348601980311a420b146a8526b9d963d2c2af8f66a4d31f5c34452678d0a1f5e3eb87e4a4cb08646a1526382c6064292cd2591fbd36f609381291b79188e03f80750c45397612982a28ff70c6c3fd4e05863621ba694c03b1a51351e01b8033006238146a381271cb9498601a80311a6e3ab410f8e7e9187087410d8e8690cb219410188c2a4bf086c6af525d806e00d492dc5390b1d49663b3877ca403020403a9200a4af036c8be52558b9617342c447bd84ce1ef234bc6970411494e06780c50321494611f924f856a0c52926c1e304ea0822925c09f009949267dc839ea48f109c1cf52458af60842921ce5b043a3952920c5fd0a7e16223bcc3fb0e930d241f044d589aa05ca2f8c3c90be21de43a44101834602ec080523f805606ac364523d8142062403551f586ae1922398c0750e1f0d2400d412f825e0462383c1a902011bfe1e790ee8523027c024422b805e157c02a85bb03ce08ac3de82090dee1bfc14a87310be108ae148822b0e1e1c1c39886c3052e17c2148c293052247d42f8523b8326065c06181728b8f108c2e3835707c548e63d28772a46f1f243c68548a46b11fc919c66b0c9148c6241836e8ecb126c3b087650f221c7c917c54f0c6e0b02804c5350a911c6e33584ba8c6718cc3c8854b0c5e18dc3399009058118ce38d87cf058218cc339522d83664682914c4e9245218d4318922b8b7a408c342522989d2463490b471d83e60b0438d871d0f221d8c2a58635092d489e31a854ea44b1ec430b52238ea21e4a910c53b0462174290fc66b096d48761e883fea437176c8afc53522be16f290cc0e5032d485e27484c8a42b176429b85bca42701a412e521186ba006a907c28d0c2548363c387b2a417080c75c4dff9bfe3ab41628eeaa4131d6c903c767095948160f88550a40710d430852018c3611b28ffc2bb0c9147f67bc86868c7718ec8fdc763092947e62eb8686a3ef1e4438d50918cce42428fac7790d9147ce195833aa3e30f0c2de51ef878613228f6c3c30b8547ae38f87648fa71204270456b8ad61922351c6a30fc11eae33a86a98d521f4a358c4e9099500fe00e803f0d621eaa6c0c17f02ee36028f4c79b0fc136360be8d8ca3cf0a0410851e584f608428f1cf6f09ce47863b7877f0a41477e02982650d91477628b807708d50f2e205834507121d1c1e551db869611fc1b9859906d91a5601681e30d29432e1a390caa3b3103c1a2855f0711475e02a840d0e89475613981ad20a9474e32a8686a3a302b48e7c1b30111473605691cb836a02228e4c27904a608da8e3c0a720711f6e3ed87c6a38b3d94763855f1e8d470e29a8f86a38311d426551bf8aa246f67c28672a3770e3400d51ad806646b28dcc487223d46de29a854ea35f46bc18051b58c2646ce35287cea35f06cc8d750f1a1e20e0a8d8d061099546be34781dea35b00dc25f4735880a0e9c39a8386a3570fb402d51a984fa0cfa8d3c6b100b1469609e8194a347025c20186c0a3430a0c044519f819e) (q (ReplayFast.packedGroup 6 0xbca487c42f0b212406348846890670ff4036482d82fe023402d47ef8cd60bd23e2c037006a199c2c747bda366184234fc2c50f590176127805c888b1f3c33b442f8c4e20b21e3c69f08890dfe30e882c86f717842b14207806e00cc321863d098102fe32380bd8c821302006c6a70929000e05f84e5235a00d40198031120200341e3800308f210444348d411ab6347c69c809d04ce129c3f6919b247e34cc81281e30432081c01cc2c3058a24446a7400391a2000c01b8f47105213940198f411dee385404b8407043a099c0d5919b1d3a008401c842f1cd614743f787c4807301f403a8037004e14bc09e81d902ea06346d6804f049e41fa001c8d109ca46b401a803308221fc41d38ebf1c363be48cd81ab094e025410e80031d3e1fb4090803903c61ef41bd867f0179003648080bf074a020403a8033004e243c419800d123234647008e23012a08748cd86250a5a37d42348df100420fac1fe81a106fe35ca68cc0bf001a345625384e524e9246627291ad006a00cc6fc8917894e222a006c037006a3af401b80331c2a240401b8ef7017e24044878833006e0034093852d1cd50036133890f043a025405f81ab001a422416180371e56244603f807d067d20ce1d28d511065000e20880270356129c3f68095043a099c3a286c10d5a000c01e483389ca46b401a803312223bfc76388331c4524461d2808100ea119c1f58037006a00cc01380151bb23bdc70a8ebd012a06ac10e826707ee0ff479e8dad23ae007435a86ad00b600f40ba812101d120ce253821d1065243e05f84e5006e00cc0188d551a3e129c93a43c7806e0f1c6ec83a71bb9234601b88d11e1a241e1d38f18920300dc480882d0c4e3d1c434c7f110d1240603f807521851fd619188188fe30e9c7ab40bf817e1fd43f848d7843640aa3fac6910fea235c01b882d1ded235e348807f074e2354293882d1df1235693c8f548feb1a441d2808100ea00d40198027012a1fd41d388d5043a235c7aa8e211ec2466c29684691d4639dc1f583fd004206741bf8db691af01fc03e80330a56149c7388e1b0f5a0b0c162833f1e61235676285271d7d1fd601b8f0d105221cc34780370fea42a43d64873806e00cc70a47f59e8a14ac73547f1817e00dc01888731aaa00c493b8d5b1ac610148cd8d33006a00c469c81e30066347c03f807d004e1a44347852b105a34b46a0819d0136099c10c88d51a9e0cfc16182070df241543f987f50fe2183c19d48d584ce067401382c5040e1fac81047db8fb64002468c0311a9121ce05f852724ed21b633482fa86ff099c0f1824f0dea01741bf86b90df2082241fc2190f7920b603f80750551201e194856182c6493a05fc82d017e0e94040807d10da21cc1d3856111fe0e244038517006a20fc9374561874a020403a8035070215844718ec71d7e49c423383f72402242431e85cf1d9217a4480487390da20b405f808100fa00d40188d611a72158447f88070a2d15862d389070ac2157c33887c723022422436c0bf0b4e241c46a873b8e7619da435c61f238907ae0f58e9e905b02fc416442f80fa01d4217483fa33618a441a482d905200dc0188d551e8e466c0f58e9c905300dc01a8ebc8e77464c3e441eb843620d20f4c1eb03d21a72361c6710d3a1f1a1e3c0311a29002639d90531f7a415400480fa817f146c1e380bf10d1157629c855881ff190c31e84bc81e7499469d40bf878e02fc1d28d50817f03fc0188d5a817b099c01386c30d921ef434c90250ac2157405e80bf040e1a7407987c70ce2202a1e3c0ff0dde0f1c07f83a50b4e020403a8035105211b475f919b1d3e086c41f4829878e03fc2d38035233620fc314c8290436087c75f86291d5d20a67408e9f043a18a474448058646206a1e3c0ff078e0e2440248078cce49c21c4c3a5010201d47ab8f6108ce0fac1fb83891ea12016040807d006e3d1428b86671b750f1e1e38591806e3d1a1e3c5a7074a020403a80ff1eae11b401a8ec7078e157c30f8f64878f1bbc4884389868a102c040807d0ab6145c28a84a109860f1c1c4458d8b2218f42c646ef9fa219da366c017205911de461926081ff00dc23b80ff1e19153633b843f8d4e3f3a217c13d03bd03fe07f808100fa145c41640ff8d4203fc090882903c301f403a81de81ff1a8423b8433087e0e9400b86cd01fe10bc0f08370885f02040198031105a05148a88fba83c300dc7a385470942155c01b8035006600c470a8ebd1bb2051474e801f016e078c10d904d0d5a1abc36786b70dde03ec0fb81a30482390491e81e11b5a05d402d40ff894211dc217843f0b4e00dc40586770f921f3c3e387d10f1a1e747bc87850a42153440280ff1e8d1ffe2ca866724b915362a688070ffe175c40688098c9a1a122a6c64f0a66159c2a6821b0ff11ffe01b80350cce164c29885488e8f0f5c2e746cd8d4211dc217843f074a169c3a3880b0cee1f243e387d10eba3de43c2852101aa126c36687fe8f6f0b1413990488d9b128401b80350066385475e9271101a192c33586cd0d111d1e2508037002e04f47a38e6b01fe0dc43a3836e81ff00cc01b8e15033a00d475e85470aae3a7410d8021209a078c35686af0d9e1bbc3db80ff03ee002405d82c504821f147208f2b04da3f6c76c4747a4e20dac33385ae8d4311dc23cc031006e) (ReplayFast.packedGroup 6 0x13560dd84d4922f06ec87445c98b923f82488c281046d243e0b184de9203058c47fc4dd0c8e0c62475c429050a022234bc21f0d2d23a621b851e91c70c6c43848d586422112468c05511d23dbc47a48738c820c4a353d2570d4e3dda435c1630d3521a615a82ec907f07cc2a548358f0e152a416d21f0df520a63a887b8903307c48bf480184f60852003c78d0e0100060038001001643c23fcc35121a51fde88086748fe319142c747ed8c8e0bc234bc129003e415a002c0050d2d1f9e21487dd838214523e1c31b127908161028d8d1c591dee68e8d488cb7196c32886571a051c4605880ad0a5d1c363778c710bb231da377c5e10bb631b236ac6690a721622367c0a905511b3618c82531f951af66b187f11e8d1ae606e9170807b007401e46af8aa21ab6906861289ab034426a46a1813e01b234dc48109b91a667d0801a871319341c44695868e1b52314c573248d00f604591a70079188e21084d70a29180e2a183d50b9d180605690bf03bd164606082d121c914a60de833e8a47180404386028a2308cc12d44798bc21a1c3f087250f1e0b1c31b856485e714cc8bf85e122f5055e83a815680bb0eec02640398c9e14cc91b86728007020403a803500660e9400184790072144400f83a71bf2386c71184770d3235cc700808b043a0bcc233920107d638942af919b1bea017435e924c85e700e423c8003074a00cc2888031074e386c23b8d7301aa148c0a28df102fe04a417945238a2200cc1d3852d1c35144601980311a3d12a60c4806c885f11c424a43898d561a121bfc1e3107d0df62f9858c8453135c0b741eb84521c348ef41c9811a07220f0c67701fb11d400640618922192201cc00308f200d401c83a7024a01844348ebf085e3be404a8711043a099c356903b23363a7c81581e305863d64104406180c2000c05b8039024a11e401880d5006607840a281eb0a4e03f2102c17f02ee360a07ec3a500060354488847701f907ae27284a7235a20020f0c52d00c103f623c83a70006007c03f80351ec23b146db8f4f11aa013c1a287110d5a1a548cd8ea280c311e468a80610b4e22b2030c3a5010201d4030846d0c4a11e407e81e100720e94040807500c211b41d38037006a0e2443588fe83c3139425391ad11c503f61d2808100ea018423383eb08f200e40018125074e035401a80270cee1f443c280fd1d8e244423b8f511b72102c1a282050a4903f623c80390cee1f443c283a5010201d4030846707d611b40018125074e035403e8035004e11dc0f091512266144407e8379094e0df47628db7040a148a0f0c035006600c436686290ff205140e1852480c3000c01c8479074e03541d28037006621a40f084bf09ca018437781ea80c300cc01b84bf010201f403041eb806a3afc36681ea83c311e401c83a7006a3afc434800301aa0e94040807d01fa129c2548f550ce214443e891510f0a1b3474f821b0a3e20d207ec0030072049423c83a701aa00cc01888e3100219dc0a287d103861e142924061a2a2145201cc00308f203541d28031007210142058d5b1222355a01cc1e10062000c06a803300c2051469680351a7211e401c80fc85e7065c3fb40fd8fce067401880b7074a009c07e8715013602346ad84771a1903f601a80311a72099c13a8d411aca188c1bf886880c30184179807d0062000c05b81e108f201844348d5b080a16446a7807f0d5e11e403088690062356c00180b703c21014294807d00ea077407e869b004e1c540d586a111291a6e01a80311a7201fc13382751a8241c46b24529806214a22c8c03100fa01d40ee80fd006a34e40138273058a06a438a8529813a10bc6a040fd809e014468681891a4901861d2808100ea000c23c81e10a52119c1f58031016e01fc03e81dd02ea164468680230d36128407e86d10d6e018402d8241011e0a8c6a040fd806200d469c807f00fa438c07e8d4f0d5f0b0c19f469b806211e403e800303c214a404087c3122e11e22c8c3a508ed14a605b807d00ea00c400a851b0a5246b46b081ab0822129c3ee88010db207543bd881909fe130c0b78d2502fa131c6868d5707f201b20f0c0310006048c696812100fa01d40ef8031000604840918d2d03c20bce23c80311ab6101443480351a72000c05b82f3085e19fc29586911a8246b46b08267013a06ac25388eb0fda23b4477860f20a20b1419d41e18a5a0782179c00300620bcc2c881251a9116460198e08840b008c02780b7033a20b404686b90d6a1b4c34d8745040a03e2179c03105e6352223bc08100ea0ff4480846685e73c8c23b8093012a022c23c83a7074a10bc7768d9d05e6395a23bc479074e00d42c884771d6a3c74826919b1d2111de001801f0b2200f47918699233611da34cc07f20ed164679188d10b2200cc704803108f2000c06a83a5006605246a88529235a3c8425388008b231ab436786af0006007c23c80d5074a00d40198031004e050c3f386991cc2382475b89110f76067405b8f1308160d142c846998062000c06a803302861f9c35686cf0d5e11e41d3801f006a009c72f8e071d6a1eec0ce80b701f60de41be85918b221a623eec1ab094e03ea2c8c2050e8911e601b8f0d006e243c77b800308f200dc04a8873024a1644414821d04ce466c74e87dd2055244600b83f71f1645441b642f38102)))) (q (q (ReplayFast.packedGroup 6 0x309c3478c42935711d44d58c449627122400d47f7825e0f341178fc5044e0f049448b130fee2d2c674913717f201a411385350b861e9c3d287750fc6469c3488bf6a34f13a490b911d1ede20248058471029e2fcc2f48329032a064c5fd92510cce1bec26051378c9a01a41e0908988ea4a42832c0db20c933a660183c122da2d4e2e18535186d2d2e3468c4b18020f048b68e3d0d1a0f045a2869119d12d1623a89aa8fef4a245a28c210c9a089c1e08c170a6a1fda5a2c68d183d2c4e09783cd18362ff43488475162600360068676962711d434683c119e2341c4d5c4e9242e1dc43b7875f0efe148424b81c301aa462a2e0c22f044e26ac94485c116262b945708069078211d48b685c30c5e4a445a9912d16ad2c4e5968b1316a22d3c59fc47525152c3e20b845b24e9170694491a71f8a0f048c2868f226e2d14572916d0b82170c81a8537169526ae11383c113562bb48448b3f22da2c3c58a921b16312cfe2e18535168644b459f516d88ea01a41e087a30f4e1d7c3ba928ea1132cac597921b1665363618886489a77073c04449ab844e422457086910d1a01a41e08d3b08ea36344d58fe9166a14d42e187a70eea38440a7819501aa45b24d5cb430a6a26ac2e14d8d96822d5c6c68b3a9a771a341e08b2b166234ec59947f78fee170a844d08916254a4633a87c90eba1dbc947c4971c2203540a78194a51b18bc338528b98e61252944c0690d220d84941928781020fa2942c35707d14a0e1b083e9003601ec042815f032a064c07081dea4f740dc27492798eea1f94342508987821a44844527582b602221e6c3cd1bf149be2168610a4cb199c25b52618a6e193c361524d8ec61e4a91ec285047d430e91c84ce937b08fc0438de8879b04bc11383c1079a430c4de8deca26f2c2c89b8b12937b42ec91b923d137a42a491fd12d0c9a1fda87ed0fd206d48f65768af3225a1e8c3af896d15c948de8e28af0a45344e475aceb50fc14806245801aa3c7043425f51df8c8618f425b51dd8bc20cea8ecc1b7019205ba8ebc639092d4756057846ca3a303c425f51c58646270285dd0bb15dd469e2118606a26f44dc58c4d8d9b1a40da8ced0a915e5464e194814f062946162cb853921d146060a783290f360ab418a517b8f4245de3d88610a27f10f43084b45966e2d345a88b13165a2d14274903720c244e632a85e10d0944de58a8d19161943ee29a883e995345fc30982190ac9328e6518ca8a18704bc1e690c2a1ef198c25b50f181620aa2861c3c10d1e438c8618ae715e62bbc68c8ae4a1d319842c450e59882178461c50e3937a2bb2861ce6b215242ec68c90bf864626d285dc323137d328e2f08ca2a1530c8c4e14c6f8bb617a46374ca58bb617a46524c9789d213b464b50358bb617a45a343cd825e0f3481a503788ea485a703cae515c22b9c5788af31b5b11d490b864d21f9354600d82b90d73122c32443cd88460f34226808500f602043488e0704a61a341178fc50782077400d8d51137a40dc1b380490c4e156431e853923ce36b4194833f20ae1af45ee89ad17a22f3435c8bcaa06f0c8c81b89c120eb270c4c285350c9a425a6a8c2530d1a089c6a8862715da156429c9074a1132cb459b8b511fd311d490b8fe90929330627a8cc0a0ff33946818c7d19aa0e042738f449b5b0ae418a8ad701920bd417d8daca0eb2b945738af115e62bac27490718bd20e2282bc48b022644fa828d14d0f91413606e80db123d412627487da9c0f0fec703903b83f6098281bc323137140d60978de8a05b0c8c4d1502b864626d48f189b29b5b050c3bd8953123e36b44ac50258eda1df2808c76d1c21363629a91370ee504be0978d8c9e7b404424d412f87a604bc81284dd091e3cf2812c12f07a63eea810c279047d3fb617d814a9b3b01fc11f412f80d20f4c1178163229246e40c984dd018e04bc31f8647062a06cc00d80351b3a03aa7f0cae106362e327dec08303bd3eee0b08f3c9b3b0cfc09e82f0994f17646534d8d9b3a36322e2c5370bd217127acc5db07113d062c9858b0b3e0e72639c7630fa24002377c6ef18e53cf611f807f00353c3e7bc8e9e9def167c2c54d8d89ba123c6c64eed8bb60cea355c64d0d56417a76cc7a50fc61a1a75ecae713262b8c8b8818122ed3ad63e590009d3f17848e94e9d835e0222748cae71cd70c8c4db492181b603744904e5f8f924002428c00310a1395e0b5801a9ca745742a54e418c9a3e1a6cecd9d1bf138b613c82a89c2b189c2ac4e0784c2155c3164df9934e34b26f8c1c512b522de00188b69bdb2b846ecc323136136b606e8d689b3b05ac6c6c3d30036205640a884c9b070a0411f4ad7818603b24d5d1390f45265e4cb8323063626aa4cbcad7063e265a6b9c5e91fd935a66e48ddd0a3a378240ac3231029269e191831b134d26f619189bc9aaf0a143034acf8c9a194c5674d5195e22bb45748af31a77400429a91010b8534b64c9831f15a117c620785f0845709941154d25834a40da1bdc65506f5348601691d49a3f195c8c24d1d8836477239ac0970e691f3604b87cc9a33176c9144d1584fa4742686c0bb233931c601190f689a311ec26846d781361b5a3e0c01d0f811cae347872a8c4706ec3114229837608a2097c1b1025d31b60e08708923306d485d46c7813e1b1a3ddc02b0f75) (q (ReplayFast.packedGroup 6 0x11349648b2b0782171460f90fd185517161e09037258a3054190864d1566397c29b84750ede1e8437e8e1125da1712962cdad167540de5728ae7206e13a46d6877516921f9472b4b41968204ba944c34907cd43f681b84e90eea1f9461e8e578bd219543424b41830a2d2c5a083e700324b125a0ce57030a4a22361c2af0d8504be0978185168142261908a8e968b0c845424b4187822cac7038b3b06422a146d68a8e96770c845414b2b95e616e61908a90825f061497b8b2b0b722cec61581850782395c097806904be07b461a8c1f206e1dc43c391b696772cec32681850782395c097806904be07b48e1864d2112335a59dc64d030a0f0472b812f00d2097c7f481ed2386305a2dcc3c1167630ac61a8c1f206e1dc43c385b9236d2cee59d8c1508ea308c9798be49677193487e92d1182d2cae97b818507822d0472b8b2b16622d1459d4b2b8c9a06141e08e57025e01a412f81ed16563fa48e18b349657470c5954b4187824be45a08b0525ea2cc297cd2f9166a2c0497a8b28a5f34be4968c53525a14be632690fd16554bde625818503c2308297ac47525e712543b087910e9e1e948db83f31c7a07b402b822704bd4bc63b69036a5db089c97652ef8cc61922976c14f25d70ab418c52e983e627ca973c4ed0d094b961c086750f9e1e742b14f878a66193c7c34ed3855e197434e4acb8c9e2b2a0c2d2e5030a3f2476992cca5cb06147e48ed313253f260b1890109ba191c7e48314a5c70ad433482f0a5c3136432452df951e4b761908af0a5b70c8454352d98cce0e5425b52d7a5b22bca96ac3f32446153a966c321131947d61aa91f4a59316542c6862d0daa274a95dc5370bd216f21ecc3d91f714ac61908a7ea54b0c845454ed3830a0c8c75ec32514b121ce2ac85a306d906163468185254a4b222dcc1f3145906160c292a5256216e434889b6817b487c05e45b98d22061496b40bd817a12dc19f8872830b4a9495890e325764a94958851b1da64b3495a8185138627044c9864d0cea1f1c7bc8ebd13460bec15785b9136602f419f831305724aba769c079053e46222dccf790c9a11cc276869d101216e476952cd8c8e136418c4ebd9382193415a831906261364194905f0d0e26cc2f492cd1375061695d92a5256a4ac496a832307822bcc56f8ebd158a3dcc0c287c89d7b3ad432682b506320c4c26c83291d7a1a1c96cc5e915d54b5e1918ae6a5ab0c8c57852d3814a01b2968c5491f0a4002967c65118253af615a831306523af4966c669096d4b2e8a68e5ea5934ac46f652af86924aba963c5390b2a156295dd2bb254a4ac49618815258b48448ab52c3891e05ac26e52c1882e0f8a0c2c74d0eba061295dd2bb044e4a9495883c121c60c8c4dc8e3d0f461e1c8db92bf83e6261295ec43307dd4aee1e092a52562089c6f68adf15d2264c5768e3d0f461e9c3af8751030b126c0c283f2a573199c2c452b7856a466295ac34f083e0f8a959c64706294ac60b184dd091e0d54957cfb907c54a9609789011caf4ac495783290d221a3472b92a517ee2fd4601904918014a961e092a4a5631a443468e570782381a957c12f1cae2d2c18982b90e1d02f695781b9037a02f418c52af86260c5c32081b709814ab60a784cca55706bc0d98316a54b4a9473552a9856a0cdc18952a783f6096a952c323215227046d689b4a5470c6418981b902dd4a8617d81429caf04bc1e98e5711fd21764d5885c905b20b425f529f8f921dbc7b7502b8cce164a696cd2d169640ac949cf71093e0d24072801aa0570dac696929320554a5627a84c8a05734b45a58f7120554a4e5a58f71093e4a541a483e9003601ec04280e303b140ae949822f1a5a089c81590e2a533038c84a502b96960f0424f83490036038c94c902b253b4a3c71e529b83e62862815cae9184640ac6f8cdf113714a667e280190572415c1f48315252f021419f52939a5a2d2c7b89292a52b0fdc29752939a5a2d2c93ac49f01861c3a7ddc01907d132de2768cb69a5b12041e984dd24ea3eec69652918d7a4a2e9458adc9a5b34b424084dd24ea269a696c48109ba49d4696528f8f461e1c804528b86362e22943c43d0a4949d61e981631caf205472b487b800621ea91fc66f0d25469e18d8b9aa2db006411f808707d144de1418ce983720cf24dec0ab00910f3600c80ea825f04bc1e689bc99cf0c6c5c94b5386362e724d5c31b173d1fde18d8b908b83021c11f43cd879a04bc11383c10fee26ac5a985c117fe48fc6014b0f8aae09822e0cb53135617041178b4b044e0f045879137234e339c8b68ce9225a170c317906512c933a603492751891339e60e8ce70f461f2c8008c2099cf44b46104b0f80d22d2c1e08ce922da38f4587912d186d2c3e1e08e3d1892339c3269065161e25fa674cc1d1842486c60b4ce799ce3fa467c4b5393560f045a98bff18022fd4601868f1a322fda5a9c9ab044e0f045a98ce9183e45b4625912d188d2d4e4d585c1044e0f04943916d16a644b471e8c32a50f307460b8c210a6a44b43d18787107e2882941c2af058126ae4d58bfca4eb193484449ab8b8226ac1178b4b0782306c93a8c27188a193483291a712bd49d67f48c4488af115c04451a780d22c3e0ea8193161e14ba89bc69319d301a45a5868f25052d2e00b92869357306c5fe83c11356) (ReplayFast.packedGroup 6 0x1a029c7c2d306254e361e19214a2cf0c648b38314a717058c9c4c2b51f954dde3cb87aea6334ddc98c5387950a0a4c51151918f621ebc3d08f790d0a1a2c317919096934bc45a49382a70b176c32c8684a707058c7e48fcb0c8e13849c0c34926ff10841f15319a2ae44d427052f1a6324bc4572537d8f9e1e742b2537b8a724daa986c14f26194bc65a4931910a62b9c5768ae115e625b456f875b07864bc29bccaf3266e2b7a9b4d3690ee14dde7e582b92421448e3339122a6eb4ae49b9c289041d4dc61ca83bea6d70e5495c52eb844e4baa891c3950b1d215e23a843326d625b41e1875d10ae448a9b6c47526d94dae219936aa6df1d744b6536d88660f0c9b5c49507de1d3c3b053698ebe25b298cd31921114d9e0c88195014201ba9b2c10d0fdd4d8e23a8f82a6c310dc99fc5db0c21465e29c9196a6332d2498c85b906422d149528a7d15064cb61e18dac8d6311d435841ab9e263c9420781aaa633214c958527fa5622b828a1c293264d1a5e34b8de088f3196423c50ad855e194c163509da372121c286909d0c8219ac8b38318a13b19246dd934c9ae704340a24ced98d233dc6788cc51ae633b2812c4210a2d3fd621580889e9b3d5c73c851d1ec12d469a68312969f0e742c64b4986ce21ec596c36126a52c8e7048eb71a923bbc6ea8f0704e60b14092809521392c867048eb71a923bbc730869f1e0d06ae7908f251c123c3475b8eef1da23c4c0d5822a96031934329864f17012bd608c82ea90a7214c1b18af524fe4d4a57ac36b06d2214c3468465267e450c2878b0116462cdc42c8f5490a74cfc429869290b310dc21e8af490a7450c1b4836306d6214c5908ae710b22b72590c7ff26a5216656f843310b22d3c5ab8b31169213a4996485990b2147c3c087cb201a2baa42ccaf309d22b9242bcb5109d22cb2429c36306d60f9c8a1850f15ce2c8459b934d1e9e215c42c83c310a52d360738ff500de0652590d14306d20dac5738b211673053c7e54b21966e2b7c56e8433169a2c6c59083c316712d36572906709ce42b25a3c5370bb216fa59cc51f204a1332591cb3716462ce43308fc526312ce65818b2f169a2bdc1e18f4c966f2cdc59984e7164d2c8e5918b03165e2d345aa8b4709ce4cb259bc4ed09d22c6a3dec4350f79081e03e8515040d2c065948b1d16022cdc59e8b39263b0f0c98e535f86060bac336535d9646417c5aa535b9dda2bca9acd343062a4d5e0d98190854f09e405182a6a6ab4d3418a5353a69a006c9a8c15f1f954d3e7348f310a3a3cd29a6c2b900354d2e0e98197013e051234bcea31ac239dc34b8efca6932dc45b7921516d94d1e33a93458ca619445b253438322065405081de96f719443298b7aa6830c4c2e48648a287450c99fc48102c613844358421267b0dac99dc34907c54ce62ed8808a66f0f0c68c5143a28616e2827c02b209d318621b843318c1499e32b9266a2870da41b5914316894cd63de9000a2874a948a18b3aa66714dc2f4919123a5450e274832114fa29ec1e1843307de450c28f53318b2e1a023ebc4ed0fae20227a6c4331e994cbe2768c04a65b0f0c8fd52498a724922995c8290c214ca627a8808a64f46d480053258bc21842991c58f0b164c86213839c8473020c0e08238a63314e42cb9318a63f13b41c4531d88f613d48c684c8a63713d43425319a30a163c21182890c0d4a5623d9294a38b199415a8313062a3f640ad815f23894c3e02b8194a61b070c0c852af87020dea87bc47f21ed1da63b4877096972d2c8718d2d8d1a34b265bc4e9196d471617a886905ee04624f7c1f503e627ba696cd2d15e247145a5d2af025e2d2c94951c59a5a471283ac4f509d23312838ca69064a2682696d2af1a5a4a2275ecfd9062534b60978ebd20e234b483a8547261d41d61b58ae89d7b04bc9578b4b25263af4838c691255e0c8c5a5812f20e24a4c83a5071a55e41c41918b4b025e4a4c98653178866147a986c3e50846105c7e283c1136e26e44e189b5259213a48fd89baa0e341c42a3812f064641d498a80691a5a4c3298ad1bd0c9a16e2989c32114f54bd61908a8893db07d44f650718d2204bc19192af20e24bd4696806906d64c3297ad2db07823e2c97a85b916762d14274832123f62a22838c9b51372270c4db84e91f164bd483889baa6230ad491a4cbf89ea32fa987c3fb261b07ec12f530b8c8a0c4a984c1f1140d4c1e1a4836ea55f4abc097836507a64b0c982c87b00354abe96192aea5cb14dc97253038cce1922522c1ef14894c0615a833506254bfe20b92fd884618b297dc6690d31464e27487710fc244740c2d193201504be097818517f94be62f492bb2046474a0c2c68d03094bde15a86650c914bce320858e830b04bc0c283c125e61a445fa8c0317ee13a497c8f8b25ea4bda97ccfc507820f9420b842325924bde8fd8bfaa5eb3f14964842306c20fa2979c12f25e6300c9688c009fa33f4480051bda37a4022979c12f17f147ee95d90231cad1e4e80491fb0f2537361018dcca5db4a7c75e52cd83ea07cc4f452c586aa12da75ecebd13254a7e19192cca1fb4a7c3385037841e164a097c68d0d2204ba5a0c0db092d2ab65568321165917165a88321158104be0c2812f0782306c6138c451b5a310a097c68d0d2206140978b411f8a0d241f4842307ce))) (q (ReplayFast.packedGroup 6 0x32ea9ebc0f71c114f563488238a7a7463c7a053d18ca646f29e7c47508e630127eec47b1fb94f3628091b88ecb036c3b251778f1a45da9dec33701114a968d892dea473195c3b5868496fb195c32c8b7ca3631a3c11c4c9d8cae13d423d91b10d092ce623a847b1939116e22d844b01111ad691c8f8284734ef411c92a515da08e635a8239056a2ce41908a6b0a6a194c9e4d09713d12ce652c8af30c9a2ce44fa46c38d862a829d3c5bd247213329cdc5db087a3f5a9cac54100354d461ca84e523c54c560b18314a5d313d40c2423984722d123b5c76b095908e697492a504714ba611c93150d693af619089e8848b176c1224eb588ea06163e487c70ede3de40c284ca967307c48e145b981361d4a11ccaed167216e47f992e90d6a4d4411c8af309d24e543358eb520160ca41818ebca72b21345628f730f921f1c3d08f7926662bac9a9c6670d3116e697486b50b72397c9b78ae096734ba435a8b2b15c64d4c59c9190a6a70ca418a814f21fd0926124854aa61309a404e901aa5d34d4c9db5207a40e1f1a7c2c163237214348b34a6f8786464a2e2c59d25d116e635a85c514de16e47c24a6f86424c247c246c3955e11d453486c314dd27ce503832113e54de619f828b050e1632844c2af0cb21e6a830c4890a824c0a399c4e90d6241847fd46b584721ad411c92dc8d6b422453344458e661ad2124c7910889091612287b10f1a1e848db82491e814da69478f409f0b3e1433b41eb84ca07aa361c6530d854c369868520a3fb139c9b44f859f0a46da3bbd1fd0f5d13fe039877709fd4ba61ca858c9d7b0ad475e8868a323195c23d84f523621a225a2cb4515cd08e611c8b4504722b9a4f6c1f313d945d6157865f0f3544fe0a781909ca745d43444ac78bb61a14531d045236d1e262dc8321261116e69748a68847308e49d38321272908e62dc823916564edc3c4935d06424de23c4ca7d266e2a2a2dcc5b925b61a343c4938890874a945314789965616e4563823910863fcc9db878926ba13a42ed8321048a1ebc8c88f79056a4e145624843965608e4729893915062a2c52c84e90a6a210c53f80db27923fbc535875b056a1db49cd8fca9087176c421836514f60d7c89f934d2321394e9ae823916564bac27485a71ca614d42ed93c906422b1415a919104894f2623a84e90cb24e143ef876f0dfa1ac41568b389ca7394c9aec32115d9394e2ed927f06ca0d7c9a69191227e0c8456e42458a6a184c122824d1ca63d02563cac7029e1a3411c8b2b26ba4e269e48aeea6bb4cbc9c48a8115064d745455389a65e4bac1908ae315da4d7632b90670bb649e2975c32115c9471627484ed19752b1e9de938904722cac563868d238a0ca418a82ad265e0c845358a81151a2a0c54586592799471611c8b2b158e1a348e24aa389d22a8a8e2d3c9254a4cbc29a85db0d161f7c3f087a11e82089c18c82ad064229ac5408a830cb211ec3cd4ac78d1a2cdc56391c506522bb4804878b1ef24d742ed868a958f2cdc34692eb06520c541568ac715ca2bb45628aef15c64f3629a938508f647a2975cb370d1a4bac5764ac78cae196456352eb8a6a2b945628aef15c619647fd85db08f61f7c3d086fd25d63d024b9c4e909da25ca997c4e9265d3b6676c8f40a78717a45444f418a6a16fa3c9c4f51d4508e60b1823902c63d043c985b9279a120424683708f27058c3c98239847246e4243850b2676138211cc5b90472120424683728473058c88f84e1047240929a9c1631f951e4e0b187931e83198c8dc84871b7613841e993528f271e4c2dc8a8706423d023c9d3cd06ca11c47a092b10f264a927a0c1632712058c7a086632372121c2868dbb09c2459c7ecc3d326993d062dc868d02c64f3431f86430c8e123418c831522ce3f6414180850c0e3d049e153cd82c6138488f83cf0472145a496c1f112594f261908a8c8f132a2c9e48a7e8dbf1b7c3c453cba41a185a9e4ca83150e11d43c953c78a6e19742ec93c5840615929e1c1ff158a296457589f515d2080c0f88e8088af04cc09b81908893112422b53c19c224efe91c85bca6d34da48e053bd8b724b6a3e9c1630fa54eee1e183eea5b74b6c57453b9a6262b729dbcb3b15c94ed69528aeca7672a0c0f88a20a7631db43c553af86a20e8a9d6c96d249a15429c1c4bb097a109428a5209886a0fba8aad1550ee53f260758190969311cc904485780f6145a2dcc5b916924e0c7e484e510ad4e0e9c185b8a7570f0490a50ff8ca243fa9d4c08508cd496692c851e90a702bc0ef808508d51da63b48f6e8b73214c2dc8aec90a7214c2dc8ae4a5e30a4c5104b2d8c261ec459687ae90a7214c2dc8ae690a7214c1b392f10b724de49d3c68d15dd4e9621083e490a7214c97853a38526184a9d0c4890c914e7e20b83e4a73b176c993539b829e1ac2596c7a11ef24cca429c5b915ce214c2dc8ae50b722bcc27488578b4e2cb2429c8530b722b7a429c5b910a6215a892d1251f9d215e5738ae515c2215c56e539988664e5e7fc896ca72713b489c47b98f0a1ee298cc43708662f6262cc437086631627efc47b09ce3f7a2dccb4910a616e40b18fc909ca169c59693188b732d145a483210b724a94541939314fa0f0c68c93958d1a2a329c9ca8309d2210c3468a8d0bb60d841b3934d14f6464489f539185ee) (q (ReplayFast.packedGroup 6 0x1cee29d84450b02156437b8231280a15c42cc85730bfa175c47f887b00360d841a58363177609841548077281a145498280d501d64504a059401071248ec39d831b1759502e5d78c4a977723fc37b82310a7611142ac94050bfa16642b9857110f6160400d83610696175c0c68bbb26094fa65b191f317192eee349887b27d2502ca0c852f09ca0e24a004baf8cee1f243ae8bbb09360c6c58c45818dee1114118853b0ab250142fe858100c616642e5887b0112006c1a58baf02ba13825d7c6f7088a08c429d8559280a17f42cc887b175e5044349541b9e420b3479a4af9983e13a461549ab93562be2a08d10f03212ebe47f86f7088a08c429d8559280a17f42c085990d2601a40318469031250440b94bad975a13d45d74bb7892a25b42398bb697772eec7e78bb4a83326ac57945818462098415480750b01504e1c4939918555006a008c46a60b0aec7d09304a80b18242d8808124214fee06280c70c913816065864896fb19345be4581832e443c34944459c0a1bdc12b853b0b02111415b8665283219229afc07b010a077a222ce05088a1bdc2c082570a7619ec17c80e126be03440ca535f85f20384a0286488b03381400c86f704ae23fc2e582310bae111417d8303056e04140708581010a17f420e8429084e446c108905705ea18fc32584db26be127c90e836ca6bf155c1df8fa70a5e48ec18d8b5327fe1f1c7bc8b9f26be1a122c0c0e1056e0054304919701a234ec0c744458dee095c47f91c90b9616d41208445083a109c0ba85571e2e4fec1a28f10888b381400a86f704ae23fc8e485cb046205d42da82410c124caca09863f0ae2160478b8da71de23c44047840b068a0f249fd83eb0889504e37b8e0504ae504ca0cc0d1282f031c0ca5415836a145aa09c6f70a76095c7028649018a501606781949a77074c69d532b8b323c8a702c6f711fe38142ab9405003600d403e925d2236198433482fb265550460dd852ea80b16d429d88ff0dee08c42e591c904ae38142fe8557002e0d741b0834b088a50142c1820f1f420b3c1a3834302ea09049fd4b33836a064257ccaf91665502ea03940ca80b0d1c1a181750482163c330866905f64fee78b8f111de2369c78e840b011e0fb41e44445a7d2119429384da87930f24222805ea7d3119423480772819381637b825711fe172c11881750482182403d8085083a10a47dc84270aae0d741a583630092136c0b98e0527d204849fb53918cca4e429fbc6bd27e3358c3e08db8a7d3021403d80eb03be063a9afd32f172548eea028af09c0b05cc91d819503aa03aa37bc8ff0a76175421183490dee17cc2fb82110d1a4fa41f0862104ba3814031801b0112058424784dd0a1a1bc40df81b524a6064432480e126bd3816702884ca7d31884909532b80663c2475c8e0d058a218237bc53b27d217541a486f708460f042eb88ff27e20f5c9fb8693282218247cb908727f601fc041828904ba006c02b816109ba145c3318649056e339ca09941526562d8450d8be928162e2aa0acb71187628ac5cd940b8656502aa09cc4926562fc2a08c53b0cc217fc92e86490036031492980cf032a13740da86e8a7f71bdc29d85d527e20f5c21183c10bae3e5c12e805727f62b9aa05c2031d754fee577932b15bd4fc61a4842307c21de4909827f055201d4056801b2316030c0c953e98aae096c30e93f0a7332fbc60f8c0127322f6a995c43726560fc2583cae715ba2b9456f8ae109d24e6257ccb3d15f22c1c58c8b3727311bde29d85d5084623fc34893f127f61bdca08834907c24fa433485ff24ba502a9f4c6910692108c1f093f70c1201fc03c801b02c21374280852b0a4e4a4c1d1819122ae03849f454118d22155c9f8540f806601f419e82eaa80330445f78bdb189610d432b9400a817443c00d940b02c2018c0c9540da21e0224031923aa81702240ae85050036502624784dca80f142408a84c0a80b2bcc1c4940395ca13d45715401983e13d47eb4af586062bd29ffc673200219449fec64f199949be0ea926f0a5d4fee034921307ae09fc154807703ae48ea9f8c25f04b6018c76ac27f05511bde47f83390d221a3c29d85d5084605d42da82fb0aae0d241f093f727e21bdc2ff820f04823ae476a8f091de2079c13982590d9e369c4a18d4ca7ef108c31f848f003601fc92e86088def0a3412e80630a76175421182410d1e155c1a483e105f616d49f8855b0bfe083c9fb86f6a7f30c6c50546f79d723b546a6821d0ded4fde0188f8f221e0224282852ea7eb2bcc9f9cac506562b429f8c6910846182403f801b02c21374280852b0cda494c32448ff8a7608cc2e893f102c623fc18b828b03823ec29f8d3f10a762c0e11985d10baa108c3a44af7960610cc57b4c4f887a318462753f18a7608cc2ea85d100d2484c1ea827f0c420aa403a80ad0036057c0c953ef86320c4c0ad8708a7a7447c487848d07c54f262ed8fd6848b08e43488244a54b4f4c8b44245a76a4a9412285351522296432693c8a7db0f041ff4245965609141908aee90a30c8442853eb8cce162a862c4bd218a12da9f4d039077d4f9e9d28d2ca7cb16cc79148478006211a9f1c16309c100161d380049997195466553e186060baa9efc07900ee0cfa9eec34707414f6e29a85bca7b30f0c6434fdd89ea3f7265dc47508e6) (ReplayFast.packedGroup 6 0xd403f80810c1606aa9f0cef51aa6087475d52d79776127c03e8081235a062c84f52718656282a772c28904210a6e002855704b21a4412b806300d244d414d8ba386063c8a14dc36d068e3f3414892d7260a136c14d8467083a021c042840104220cf40b9927108ae379c5d1422b9dfa3b947a78f4504563b125d1ceff1eca3b9c7a88f4704563b1a14dc62d0d7a175c5d1829b27334cbc5e853058a1e13840ae85170852106c31652d786da0d1c7e691ff08ce021c0428401083a106c10884db228205cc17d92719c723b447898eef1e1a3adc7908f25034e08aa8ffc36d068e3bae14892909a8b10a484f80830c152eae0c4818b028a053408682fa85370e244bd829b18d125ee342865518790a6e07a8bab06362c1207ac7e50f0a25ea002c06901ea00148ac8349267a0f9c210848109ba062c24f4005a3fe18ac8ff829f1a8a0d8c002829b052249c41d08eeb03160c0c5dd821100fa0cf413a5271a3fe35141b186270ab218f49388bba96672ccc9a151ff81ea096c6ce8d45204f0d8c5dd4ce799ce2b9a782cb9d06562dca781c50f085602240cc8eef1e323c4c75b8e931e1a3c947908407013a01548134e8d886614926a2c00501ea01a41b6853d0ab2189c348825b23ce08fc04180870506018c0ef806906da0d2c1a38fcd0522351408c83031641325e2768cbc92eb325c4ba4d45a83235140c5909f243e045c25f4d45a68605cc26d84e51d191f3675b8e930436352213acf191e263adc7838f0d1a923c9471c82750abe06943e64005800a096c6a280e71dd7189c2ac8643093d38560b084e09a8b001412d80690b830db429e8e14800b03d42e0800492f7147c219928a800b03d46ce800501ce3dc424f418d92f6500a002d1e704aa03d4034829b00c60a441b68fcd068e0d2c11f808304c60a0c34884672832001427084db0312062c28b818d1a8a3e82759cb6f0bd22db2746cb531ae70e246b9831b173217a45cb4d73a5ae2bb26a2c2911ae60aea0c6c4b50289001628a90b7196a0bec0c68d450d06105474680051e0532d68a0932f1969351678f86831e0900167758eb3000a351265ad14119da25d480087c90eba12544b68473196942de7b18ea31dfa3d3c7a28ec51ac23d5420780058abe086404a800481eb0a6c07a912aa04f157c1bf4d37843e086469b43ab88660eaa07ad1592526000c07a4d3f82ba073c0c8429b853648f4484c62104b50a6e29d86190ab1000600085f50dee08c429d82410536168c2ac82570d1a34fa47dc90911f6139c477500f85f63c8a756cd4d1de2087475c4dff82b203840e7818e9a7f168c7918d3f060600c4021813f1f4e48440448159031d3736335848b056e192269fcf2306060e940ba812127e1327e23d84f5200d0a6e14d8c9986c621ec5ddcf7127c2006a591d3f913e90a6e00086910bea17cc37b85cb046223fc29d85b504822c8c2ac825704220db41a38343239218340ba829a888b111461543c99b463bbc7898f19011e0fb420183c885373b1c6dc8eff1e8e3d440168267009e023c20583c907da3d5c7c784671ac601dc057821d223639e414d819f1e6d2c8e30c80008fdf1f9c28a850f037e1fba583c66b201d2b5603483fe9357043417549799a9200f46d146978c8e0bb233ec1d50a5d111657c9398831b504c57c93e920021f243ae896d16ce47cc5c840018dee172c11888ff0a7611142ac8bbb0002165c2d28609042201ec0428429084e0aa488d826128163ee40c6834b09b506362d28291010a1a3c7dc834b0cfa063433f8679096e1a5c85b8b208d2f02140b982c315a919f604286970cfa4d7c08b82f9164119f639d867d0cc6047c0a4469786c60d2c04281730b4a05d43328fa116464d7c90f89ab160e1a5a4bacc9909ea327a4b9c97312f213d44ba4b07960e25ee9978ce68d2f1a5ca0d497792f6139c4bb4b2385860bdc56ac40108ca409a2c0cead118634fa000c6f70b960004a0080010dee08c42c085cb088a14ec2ac8bbb11fe50142cc857115aa12048ff4ad586da1cee15d8fa08003160437b82310b96111429d855917761ceca058599075e1824214800101824fec25f866c80031bdc118853b088a15642e58bbb0e76502c2cc860900f60aa4214840107760da41d783b7074a160410785d711fe4c146ff8b230c92192c33684a1097e032400082fb187a2dcc5788a2d1802258c06d8dcc80030bec19c86730f921d74a078389067606b49f48eef04d2409c4b6800123e62b52000cdd51e323c346a480db012e00bc000540f95e62594601906518412c8e06880cd164537fe06580cf16470bec19c94111bfe3adc6a4821d16454c1629d85590b324c1408380cb019a19b4324540b9f9a12149f0c0e5093d160637b85cb27c21604a00c161091e13822c0d3e10dee08c42e584450a7615645dd85d711fe50142c085750b32500407583630606503c00d540181aa1a4c87080e706da0d2c26d84e528022d4e5a98af0a8030e245d753e18dee08c42e584450a7615645dd88ff0e7650042cc8609042201ec04284010552446ca0580e101824f82a05c3bb076e0b0ca05830305d60324a08c303204f3bbc7838f191d6e352471c8e93043a025c0f19026a81704149825401856e00542d88fcd1ee2465a982c3bb028a48ee0ea8692977701a4130907707fd2eb65c6832b16c5))))) (q (q (q (ReplayFast.packedGroup 6 0x9d429e855904b2095c14d862d1dca0db41a382910613353478e8eb91e223bc410e83a714310a6e17d82b51f420b5c1894275800a23fc2ab86250c32189c034836d06960d1c00b806322b21a44148825b045e479c9f182751f420a6c0f28f0309423adc7868f251e323524749855f00421cd214dc30305f60b5c9b292510a1e056c7fa4275a3ce0ad4188830b05f609d2002c69105360014151c1f9258d0a6e0028595258e0a44034806304b206342fc846705360d8c5dd803725210a6e0028595258e09640318069031a17e423391fe849b19a496b8648831b16543168467010e10642c686d5041d00160c6800504820934051806f05460d84043824120320e7c775424d831a001412090190c5a135412092ff00de0d8492390191dd506363138691031908ee05c8d24831b155c2a9800504820a4402b818d078245641a483fb00de01e412682fb042a079407a824125be40043e4874d063a08ea126c24100de01d496b9235048209349ff92de849b1f3c3a1832115ce2b745718adf1ed22baa11dc3f3141908ae9388a08831b063417d8557000a3bbc1268e9283cb0a6c69888c31cfd063600292dd04560d8c002824106d601bc03a92d70aa648d403b807b03ca01e407a823b21623dc426d818d1ae508ee1208aaf047508ae1158f7b000a090411587ef006a4b5c48885570aa64064148817506121d4c16d864908e24b7c9ff87c90eba12547f04309894219ac3248471090e0904488875301ea0c0c16c812110a220e496f8677108e1f243ae876f061120e67798e9904863b5a184c277107206a40288d0d01760c2476e8ee1234634f2428cdf51bf6090c70048398d06132c41c48478cee1f243ae8389108e21444bac96d18292146586831b1761211e2748839892a2fd23f7c361042201e4037463b85e20334324422b845600142a98557048217240378361203218ec80283a105221fbc3a9885106060b3416b8649003611c42478faf157a073c19e861904c642dc07a8975001a2be23f7caaf203d18ee42882b1a5ae0ac400d45c980f201dc19e422b800a08ac1b0855705222abc2e487530606214496b801b01c2041455e82f5031218fc06945c9848208f2115c0050aae09040378079046e42c4120806f25fe0db403c823706960d1c03d8077203217243a9822b1f4219ac28b8ced09b6111483f422b8c824bfc050807b00ee0b0c148830305a2048425e934b0a2e062c67684db1bce29449a7907f0d0608aa2e4c24100de4bfc1b68079046e0d2c1a3807b00ee3f3480c863b1f42192c33586730a2e2bd43e4875309b61d7416e81732696379c06a85c88c77090403792ff06da01e411b834b068e406431d87539dde3a4c1218ed08c77190403d807706060b4425e934b0a2e4ffc06a818b09b61f246f3875d0b9308ac5d7849b12e903d61208b2a800b001480c80f5014601bc1518361010e172431d46c39e9620e47ad463b873e0a4435e8a7a8b93189c07a42b18cd61ae207ac005203203d431682b107f6171c22b42b1800a211c07a90190d2218b414884d525fe01bc1b5836105620ce417d81f90c5a491c1f586910c1a156400d85c90c763c1c7898ed11a923bbc78c8f210d7a06b41378055081a00a404a87528c77351421481bb02c2145226ac53b08ad0ac642382b108af07e42ac42b1a0320a4432185310c8a18f429e853b248e006c772845709b612dc35e8a9514b62a4c54b8a730cb611ec15844579a8a10a40b087ee81eb00142a980f522b20fec037807b267a01bc03c8619046e1742209c31b14b108ae7b18f55081208aa07ac69101e909c626d817283cb145484f8161003503d630c8005108e34dc55785570aa60a44306854701ea0fac1fe836b06c2079426a863b074209c40c4818b028a0f1e064801a84e31b0c26f84571e1a3c8471c8ed11a923bbc78c8f25005e104c5518051034e09c404a83c68d872a8453c8473154d18ee1488bab21da18ec17d897b0d8518ee09082c3224204342388a6714f11356148863b0312062c26a8bab028a05348ca82dd05a219220f2c3031da235247778e931e263c941388021043e16ec0f2463b852218ec28784e108e229e44bd830308af0bec22b81210586299a4bdc97b1e49299e4bd8a519d4e3c046b28e4d1c4a008404a821f14a118ee148863b06062ccc0758a6727f619ac19c463b8e162a6c53b847114f225ec31d4a9b86720bec54d909f010e109410a82749537073c0df814a94ef19ac0869383097a02141cf40f58c3200144238aaf00de01ec865902701e9299e71c8ed120f23c1a07ac06f00f201dc19e80a122b60a441b68fcd0696084453384db02e63f2413a8b2b01ea32d417d4a6789ca03d659580f512f74f0c54540f587122a6c4bd80f5156918ee31d864d071219c43e4875d150a13a424a8a9c8c772afc55d8a7714ce2a7c29b865505630ac431d4abd820a0512361cac315822af429b86c2a5ff01e403d860a9a6f2abc002823c94f329e45618ac114d22af41589260956f0bec5904aaf8c3244aa2c0cab7155e139c553429b9a6e1602002c00504ae155c12c85550536456437b92ff26791bde37b85d0a7d33d9479b86831ec14b5e15b801a88ef106c233429b800a095c85882590aae0a6c1b192d7090a3dc47dc807f08ee4c16305862ca5af1a4496b83a1260a3fc41818bbb0066) (ReplayFast.packedGroup 6 0x2b5200bc00106da0d1c00b85950a723f341038f2284db18ac31092c8840f0bec33492fb059e163a000c1ab000a0004103826d0b821fa4348935f0536097437b825d0aae22dc30f83f722550a6e14f82530c0218ac54e807d036a2b54387836119960fa2136c1ab000a1a4414d826d0fd20d0c12e88b708ba077c0ad81b3032a0c5406280ea86870a7c12992ab0c0109b614d88ff0d2209842ac862b06c218f456a812f08423ed43118dbb08ae34549aa420780020c0c0d5800504da17043f48691040e09741a186f7847e0f2603c8fbc868706ac0028001060609b42e087e90d224d7c10387d5048205d42da915706da0d0c1e4461b835e05ca103c1ab009609040028175040d09b60008303035600140ba869111fe09b430d825d045e1fa42ab86f68fd3065c0c980c301d51bde9af87d52609186e0258241040f094c8f2862122ae081a136c69104be098411786271f9a1564075864526b2065c0ad8600840f3b447898eb71b463524792826d03ce16ec4a1403da0ea325c66e40018356001437b825d0002081c2e08557116e11640d580010dee001412e82070b82155c45b8f8f07ee113401e83610742479c09082410c36187c8958d9d047e006c041828301c2032428b814905f60b0c3f448b795aa18b412585cb211d1bde0d580050002081c2e0803d0242155c1b083a11f3a09040ba862b27ed00f60008207116e06ac37b80051172097411f8079009236748f38121048205d42ab83611186006c2458eeb1d72369c778803d1a9922e600281ab0002081c1b091e5053e348417d8df5117200dc96b46f78356001429d86f704620d8443d801b01c2462c69d88bb889a487245ccdf50c8e3baa45bc1ab000a1702103c12103560904002869111fe081c703825d23ce186c1b088b68c3705d40ca81930c36011c54d8978916f053c0b1815f003622dc00188b9117e47f445d4e078d2218ac6908ad5025e188c30d420783560014348829b040e23fc2aa8361161e097411791e71c0e2c1c76b887b1c99381e17d861b056a3b3a587c69104a618ac56a812f1f6a188c84e8316840f097c2ac91e70c86191431e853d1c0e006c103924900663e1477582f08537189c5874001824206ac1208005053617043488ef300023a9c12e8f9d0c5605d41b6834727ed3bce00281ab0536155c2e04df585f637d430d4eeb85f63b86335810d09793a9e8e4823f247a01e404384670c5900068ab80009d0b121c00d8d3b02c20384083925301a517062e085590a7636422e0c62704c10a6e0d580050b820a6c76e4d218c4e3c8a14dc1ab000a1a4475385c111fe048430d81631d0a143c14d403d843a00f214dc2fb056a0b0c2ab836d21aa0a6c1a382dd05b60b5c12987e99ea236e47638eff1e6e3d1c7b08e2300aa103404781ad1a42129c3f44ed786820cfc0d981929d4f3a9c76b8edd8aae3c8a76bc2fb056a19ac86a4ecf861e4d92753c1ab000a17062e082609d33156429e836c9d0b4e940974e4d8036057c9aa4e078c8a190c0af80e11bf7041c0694b07856a2c1a6facce926c9379e33593a09b3f038484a465b8cb64ff26cdcea51ac6086c7634b0d961a25b45944d9184be098414f823e800300048954d738366459a6a2c50122d534f6024814483571a440d54d3781ce4542698c96d15052eae2f985d0835732640d546b98cce1ae2209c1b30b92077a0d5c1ab25bd0a8e97f862c84a31454311823d83820c520d5c1ab047209441518005047a06ac11c8412847b3bfc6dc8247047a3b9a505c083010a2eac982424b889a4bf2121c2431d9e367c1258e888487282c121824f1b35282e6c882471d0909462ab8005054606ac11c82510826282c0f78d25863a2b42505c31d141509462098d9104a23a22676d2d7197921ce20d85168c37064c83681948357135400281ab10e644ac30d83fe90e706ac59583d7078221ca533c13f060521ce5338e06835721cc1a481aa8827104c53848738a7607e44394ac186362e3a533c32114cd115e00d816103250a8e1518456957f16349f58fb688af115c11c897b08ae2afc11c8ac10c4e4fa42728d72999f18ac1ff4ccb82c2502265ec48724652d3e9f58b4e996b09e413f85d088af14ec3138456975f14ec96385f3239217425d5c07727512b0e0db8118958317248644abfa5fe430255dc1b70192045a55accbd27b2333a557c76d22392a9e29d85d10baa17d43a44aa1850608fa54fc35507c12a7629d86f695373524777821d1d6d2a5632d8cca952736ec8d64a79a04a138253bc28b0c1529ce212839e8f5b39e46b18eff1c461eb4763415982b206440d880d294cf29fc5428dad150529461ef912a92f72a4418e8b9e840f3ee4103801a9187434c923862c90a33c1c79086831e49211e00d87ef891e05843f78839a6fe13823f7c4db09ba0f8c0b08fb88a1b14340c6c15d09b902f6320925d2699001664c80050d22456405e92c7031a095c11c87358be644aa0c6c5390b2a4b1c8ac8691216208e4034806304b20db489a818d068e4adc2fd93ef041e4bca13ace091a923bbc75b87ad1cc102f60028691017a08e48ac81aba256186426a40bd800a01a41b6834b22b21a4403182750a7a156412c825705360d1c7e6873508ce187c23b8087010a084405e8fa106260cfc17381aa817b0ad405e811f03551cd6002806906da)) (q (ReplayFast.packedGroup 6 0x22563ae92569123139c29048778cc61a0243ac47318e6125a433c64309ba13841ab937e90ab47a4344481d88420f8240dc6470c8212ea408c5db22ee46da406c611241a1522405c53f0b15201620381ad2611200e3ce87e28ff70f7c26d47f5835a0cb43f94563891612f2183ce9f208a45fa0f5c5db0c9a14dc800833b0712450c3e487cf035a1e843ce86a50b7e158c017830703d51fce04e840720351f0629a87910f4a325c2a546e1a2f616f21fcc3f922c50f1e01983c726a91b462af8f108d471e343ae85510d3f0afc24c45a78cb21a8c7fd44ad9fee1252105c235045e08e20f4c1af015e412a07cc2810111009e2e58d56803f14ec2e840159d6e0b1478340138a7e4432001c003010201f428b8895006e00d401988b10026193480087c71ef2222c276905f24ee3d147628e211bc23b4413984a51b4e02dc0d4812501f207a410540139162000c040807d0a2e222c44a8037006a00cc018802709da195c2d392771e8a3b147108de10fe6007c2528125016e202c0a281c3002a236c8a888f90a421dfc3be876f1ef207a47b7906720be0d140099068802b13b4290914b0efd000e040807d0a2e0054001885b095a207440680e90d3e24742d388e110d637ea34fc8ef010201f428b889500660c6c7bb88770fa221ac3c288e124ee37d471044ad800623bc42d80d5112a00cc018801511ba03b4075917d0ec61d743e8877f095a052c0e188910a4112b6477808100fa145c03f831b10ee3ddc48e85a705ee238419f911f08df058c959400381aa020403e8517112a00d4019801508de03b407581750242222c27692770b4e3b147108f21027a000c73b8093095a3b44139869f11ae3bf475181f9048209643e08db6895b13b43ed917111b511be040807d0a2e1ff43fa88e10b4e11bc42a88ed0fb612b47688866895b00d401987db06520bd415a8e0688df1fd4470808100fa145c426846f010201f428b92770b4e01d401984ad1016388409381df1ced12b62d3880488df21341918657006a3b140198e21006e3d1425288fb109a01f400a846f01d205bc0908e49034602ec81f86d10dc24332237c657112a00d476280331c4200dc7a284a511f649dc073846f024e024c0ce88030cae1f6c13984ac88df225432b846e8feb020403e851711ce1fd442692770b4e120426e87fd00661fec191881b1fe2061c710880b024e39da3fdd2770cae00dc01a80331e8a3b1471084a511f60c8c01a848109ba01f401980150ff63fc40b68811056a21d417a47fb8066388400a80e9223e061c73b81270ff51fd624087f491cf1204040807d0a2e225427687f590aa0c6c3fa47fd8ffa2202448c03700663c342538e089103225445685a70cc622c4276888a8ffb1ff4272863f1102213440a831b223e21ba440c4e5112a00dc019889109ce49ca3fec8950c9618f401386750f921f1c3e8876f1ef21e1447387fd058619a442687eb113e22c472b87db071222942eb82770bda173c1e08f6f11220f5c440851f0a4210e40cf872d80e61cb477544ad8cea1f443c287c70ece1f243b7847b21fe3dbc28f84ad00a2100c82747fd91ce1ff444a864b0c7e2bd44438ff110292bd633786750f921d74019803122fa11bc06a8af491cf1904040807d006e00cc473888b10c222c425f87db0a2a0cac4378f8510292bd60e192a091cf020403e866b1de6145c47347fd8cde01f401a801511621f6c19487fd0cd62bd23fece0b11621ff403a807d03be19bc01a82fd1a8e222c333889f1b4e3ada705c7fd00ea01f40ef866f010200cc01884a10a2e3c0417e8e0b24da352a780c4a1116201f43378035002a1f6c1948af49de719ac4774eeb86360cc276bc3c10b9d239e01b80351d8a3d146d388e70cd2219c76887da903b039c40e4ed1806a00cc76282c51c413b3e2e583e290eb0ca43ed47f58fea21d2742c15120cd381e18d8874903b0c8c40e4dfb863621da3fad11f0fe90ace15982c69beb049c2904da78abe0e2247dc7db058a481c7bb48e1912a23ec27684e911c1201607388049b3b13a475a4d21a36619ca66ec125024634ba654c2b5221132663c687a122fe325e7a081ed18e3089c12d4b4f887e4002587c5330fbe1f843f1878d0f1e1a94654440da21a08cc98541eb8bc2193c90a85370b7e4c94993840d0aca079c04e81ea8b0b161477242f38caa0bca54ac08d18e11ede01687b68e2b00ac38a4979833e43ca004c02b0011250e3c68550918708bc18b48bf9baa35240928e08917313a47fd48b7822603fa39ac1130def12f453984ba8b83044c178445785ae19221cdc39b0bf24ae21a1c63f0c82034a080c6e30da6040214dd34d003603840af848b1bf509b604f806e8497193454a42078b0619220d5c1c1067904be334858e8003326400040bd890212140b940179b06081c2c54005861e064a000c1ab000a00042ca8539002e0d8405e812f04ba081c316844d07ee2d3c39a8d82840f17cc2fd823e825f02f4000801706c24b1c0d58005053e2ebc667812f0fd20a6c0428600825f0a7c13680371f6e0e6c7428fc4817b000400b8361035614e42ca80050d2223fc103825d045e02f409783ff089a117430f8b4f006a083c9de8e4c825f0d842ca812f04960fdc1f4862309a618b418a919718d9081e0d588ff002e00041b092c70a7218ac1368b0f1f6e) (q (ReplayFast.packedGroup 6 0x1f9c21485191dd646ec019803700ea0c3c19485d70d1e03fc3e2804104ba4b7c19d88490642216a775c28b0382064c19e81630fce3bac8ddc69121653bae14581c103260cf4187815f1dd614fc38785d49dd70a2c0e08193067a058c3f384290d223baa840c2b724212c4606b80db1361235e2ba88d6931b1c6c90f8113237525ae840898c92830f341b84923924625ac06c80dd128125ae4b580d71621504e2ed8f40a823168c885540f8b461562a05c25303f150261958bdc9627031c58954058a0e14bc20c84bea54708cc84a88ff254550068478a7706254ffe0e28e8ca7fb030c0b75273818606bc0b751e1814201b2645c8ef03b63982630c4e923c2132a627cc4f18c2322a3bcc5d504be108c3bc4819807a33da0c6c50503191ab62f086ad103148e67e292730df1037e32b92e72472347c3f2812301bd4fe6119825ea4bf10dc308522f8f1a1c5c9174ecb9d9a3aac10d8d6a9d433b2c7288ea90a3a3a82765d25f27f2086c72a851d1d954fe6697851d1acd497e92f8ec2a7ef3ddc37c8f9524a942e62f980128bef17dc85c53f18c9a3082003c007236d4fbe244839909794fae3188496a3970e5492d49d5803203a24cec9d501b2036c4ce49d593aa035c58a4ce38842472a66cc4e719a532e665c84ed19b1336e66d91c519c54fa631f864705dd4f6677285d0a7970e042b453c587864634266480d8a6620329e1c0350d313b467688e60a77f0ad481252e988f64ba29dec3df0b9d4ea688588e6a74f30b45a78bf6a74b057c18c8257031d4e862ca8692a7033b1c1628e22a6b30f0456a5343a08a096c2eb920ea61300043495025a23e4f8c11e9024a60b070428b52fd84661752979c3d70ba94b8601e86849527191431e82ec8ffb1ff45494745880e06b43a251cf8516473a3bdc12101de1dea96ec94912ca0cac4a552b98a46182421185d49dab0f4487a46f387f601ba359c079041d18761a3839c83ef0fdc23440418c3a3b52010c21b03c6008402081f70de61aca314c3470c514ace13f9076870702c41c15299819e03442c35291862a08fa2c3c57f0b0e192293bc2b701920b9418a42078afa081a82ec40904ee41521c1c27f20b900260048382a4e714fc2e5858a870f129c1c3526d884e0e8a08fc1bd023d0e1601a82e30c923e840668f7109210d161a28384a4bb00c405480888c0306fc08c409784fa06cc3004041812e0102269c42109a537ee1fb8dfaa4a70334126456b8ae215aa314c3af0c51492603181969a4b48346925243843e3a92919ca6b14e20cac5484f059e0a312a5bfcf7316fd488e96b913ca43711ec890520d86420c6c53846bf97ea2f7c7de8bf284df1f0c4a5405981220fb4201844300b1022e029826e807f022c01f44438d7e110a405c30322791b062f9880a801f1b04004800f07053bce74a8eb904363532400c80105021be24ccc31903720c4a491c92313a2036c4cc4da19b423bcc6875207a48634ba8ffc4951ef218c434251fd9ba224c28f4c1ed0a21374651181c51309373e6e88d17043a373a0b6c0cf02d946ce10882f4a34702ac026517b93ea4b345125163815201328adc47f2605370e21b8524840b08146e1512187864efc264426f84de1c5288cc18f25d943ce107858aa19b190432285888fe319043f846cb8e7e1b2a861c48709c543062ed91429beb006424684e11bea136a85bc25504fa0c640dc8088a15f0ffc1e0921aa13b006c0b59354a12b14ec00c8233057244348588319084605ac1f050878466144483fc25f20f3028c036506985161742827c423210d2cd61c884bc9563422c2c54a5f86462732522c9ff166a07c452f49ef93de291455849d787ea488c2a8473d8e7a1522104c2670411267e033826092fb14cc769497793ae036c4cf497392e625dc4be5047a08e0f0c7c486352185411e1e193a694c7298c8b450458a7e174281fc65d2789409e03182608f830a343e044d386aa134c1f4501fa7f6006a713d14d223134d69e585508d530f5c48742b38656194c15986a92001346e214842121e908f60dd823c8567080c15940f39a3603cc69a4d1b9a36087410d8e8a9a373a0c10f8eb0834f068c0d38e26805300a4015802f1a35406624082b502d64a62802c47f1dc13fde27488089feb19442738fd28ed7195c3b586889fcf3f3c2398fe69f7b11ec8f74baba5c20c62114c233062e0c4c32280cf04521752389c4291dd51be629f8baa85331be438982989f6b178432a8fd69eef17cc87a46978c7e1a5a71bc05300a238da7b4cc3f172e0cac5b646cb833e026c3654f639d2a3bc410c8eb89e07181c85786089b8735b46e181791b9138be0bf817d1c5d3c0669086169de708746cb4eeb8516181a768cd49024e3822700cd41024e3802012c01d004a34d207dc0bb01f53a8e29d8ea29d8b4fec074415581760552751ccb5208d3926261816e8d2b0eb434a4e0b80ee02142344e07819a047a6fdc417267537d60dd816c9bc306fc08e4da780320dba39dc0190e75351e29c85970ab10a06140820e992f083c03c903898e702a413d82a895eb4d0c561c1b1032124760648ac291f7029c0ef48f9823a01dc02648ef985a25940e289c291db09fc8428f9691cf13849c084dc882b1054204851e91c300ac01682ca91bb0f5c27044f18bca13c434248db8182046a46bc2890429) (ReplayFast.packedGroup 6 0xa7409a8dbf1aea386404580231bd605f402c429d874a372c6c78e6f0116008c71780588213274c0228fc703f60d9c1ae81f904824794a40855b04b2502c1d283b10056091c202809b18e618342fc86f907c60a7422386d71c463d8428d810d0212145a14ec3a50eae1d5482986b7068a376c54a8db2848f385ca3f8f10805700ac73c8fa71e4502de21183e1210251ca045c35d24220344126402b808a0ec41d2803105d200ac161808b23ce52042be8de30f761b6439f8f470ab61bcc1c383490b9609342698f6081170e941d882e900560b0c0e180f1008a091c108855b29020a747e3812103f6051c1ae836720861b3ca3e85f9175e0f8c6f1809b033a02dc045429d853a07e2045c7bb1f7e022a14ec3a507620ba401582470422156c161809b033a070c078804500620a7481c8121028e410c6f180b70f761b6439f82db01171bcc76d8f2d1e7e100c04546f3880a522a14ec09f04b9091e1d283b105d200ac161809b033a070c0788045006201e414390391bc6048416d80b71ea23d1c7738f370816022a015c09b033a00ac14089d3041e405c109807904c60a242ad8eff1e8e3b9c79b8f65080a014c307905d053a414c120824729161bcc6dc42e99f1e3d5a16dc70f056e0d240fd81470aaa0d9c16d925524ee192400f848f251101167c78c972906006438a804505d204fc78e42e9818e0adc81c807905d2084238ac031024240e4791807903f6084416d947a808b520ca428045192e0ec47a380b5033a026c06182b7080a52248f38e370e29522e1a28f50a90700c4a415489818e0ba68cb81fa808b325c018804501820b8c1748698808b325c0188e0d008a07ec10882db059e14e49fd8698808b01e40228e22992f325ca43c13f1e4552163ec8e78a90748440fd548183f60ec436a547f82720b6464b547d80622d4418981fb00320ad490886b2a8f714e480f4cfba1e2021c67d497792ee4bea9f5c75d27d551e697e8423221947a614691e8a8ef08cc12e54758b4a21daa39c03500360844107848f232d49de2118ee50e92123c1034ecf88463b3a92ac28123ce19a496b92551b060f9c93b816b28e3123c069416d83720c340b6546f80ee02142364b3d8a6620fa58ecb3d09ea2c7265fccbf19d5317627484e718b944068069101168d3eb65a59112962f2c5c7d646b38d660122a36c48709753ae62d48f22928b3ca43688eb8924f06cc0ee40dd933a249c06e8944931f0c8c4c7546b86724d348b34457a5ae115a67dc0b108d90a6667d8298a8d308cc00f54678c8219142c5406b80d60ffaa32c3d721e9518e88583670b61518632a84e90d1151261a39448a8bf04dc0ed545d886e185aa2dd133200a0d1ca0d5459814e0122a2bc5990ab951567498eef04323ada7c5cf8b0b9d514e17d8146a4473ea40a2503d8462174a7c8c11301a51fb633587ec962f29cc07f49778bfe43d24b8c037077e21ea3f6c4bd27d20a1c3f64947a5ae19ac81e9222925311fc7c840d7925225dc06c80d7162d24a64b8892901ba251aa28c0d32729513e7bc91d2a89b372c66e8df2a897191478744b9890e12e2a24c2d10979511e5fd85e917f9511656f8323135d12e625c84daa887041c07f516b875e156225cc48722d643ac25c4f4f842e0854144801e9773144c07f411f8196047a58fcf4f1eaa36dc6b083ed007d12ae23d84f509552b4e58f831b177126a64d48ad3063e26524d4c323063626a232fcb7d0cbe2e1aa20c4f51859339601e8ce4991310f421a8c88a837038c00d4d05815e3412208c65528350e1e2088386a5cf195c9734df587a637d2153c255054d34961208d2487f3105c1fc40278846009a07cc03501f1196e337865aa4e7061c939501d836e4072419c0a51065501e018801a84a31084128463b856e18ea962c34f258925e604c89789fbb195c7ee465b8c9a196a696c66b280d31962da8d2c98b7316c63284ed18bd42ae1d690aa89530284254543f84f6473207dc1a301f51c5610982110586098c38a543d805606a436441f7882e07da3f6c63f0fd950ee22885f907264b22a1cc0e527294a3698b877f0f021e343e5928d0a9141468288676a86f13b493454358cbe0e0429982030acd50ce2749268a86319848c2937324b52246833817b112108961018224a85f010c03180b2a85b1b941df542b81aa4522a14c5d70711509e8f38312a27f083489f5425855a1bf2a11c5e1161e44e2a10d1d9062946d68da8672a27f10a43034d0988ea3fbc26580d5227d341e299903e9a0b10748e74d038b3e3eaa67fc6b5042e0c4a67dccfb19fe17a46824cfb8bb6178467d42999a0634242ec8d06849f0864127808f0531507e33384bca83b0504026541b8a6e17a42b253038342067c3ed46ad85261ab2401c36700010dee299913910060dea8bbc5db22ee402297dc5d50b9e0a1430447778eee1842406c5e1101920b624091330a02351487080c3235a0d246fd84b90a5e1bec875882d056a4bec8b051f98a724c0a8ddc0ad03bd404e25e80c121893c3e17782f19ef60bc235ac287042916f6787878a8b230f0c35a85bc869b11fc899836f00320d341a384b7097a06fc09981170b2248d27eac48722513bae1bb84bc8c5f14c431791f90ba1285e85085d490b70c6c50b48498d163f5490747e788e6194480947c58516070419e819302c6)))) (q (q (ReplayFast.packedGroup 6 0x325e0018ea296a3000c5a841e9800607a2423c003108d31660018e4c8537000c14d4c57800634ea5ddc00319d92ebe0018bba88b7000c22d4b2980064b5a58ec003281929560018fd88893000c2244a4580064d324f7c00326a9278e001927493bb000c949470f80061c3a34cc0030d3125c600192109163000c916473980061ce2456c003239922a600191a0914b000c68a46c580061b12374c0030dd1227e001910e9137000c52a46f180061bc2044c0030111222e0018f7e8037000c00d488780063dc2177c91d05dd2206379910c90f726b41928a7a90df26b4436c32315b921867db8592909b437426f48258c6a152240ac06904bd1f0635287c10c251ffe1e1915e8ffb316462b47fb97120c7453d47eb800623740b583d7061e285a3dec23326164bf23ddc4810f7511be23793e28f77000c0b193e307be4d523dcc64727c51d5e214909e8eab16c42ac473f8006069c3fd801a8e6f1bcc324471582d6219a379c00321411b663dc925e8daf01a41a580031c9a006c18794168d97000c0d3911e8c37186c0cb4171861e05c21c1c00328ee08cc97e85d30c8a26641c146b7800601a401a829f0542462c0ca8e9d089a2b541e8842116963642359c0ad1c5917763de8670816302c484544fd8182046223cd1eb2505117e3f9861088073c3475b855f1e49073601181c88397080c23c4071839a01c40e5407f9ca234bc10d8e5480fb481c0bf8da080eb0bd432384bc806f139c474403580d2098200ac0151c1100ce27e8e8e8063175c3bb400390f600dc03e807f00ea00d40188033115a000c2d28825055207ec0f240038d1e000a019c403113e00dc454807d00fe01d401a8033006219bc41282a908be16ac80681e50f9e1f1c0fc879d1ef2177443082eb06523a7c45845dd909a0c6c437803711524f1c45288ff1029100e201845e800721dc00144fb8ca646d222fc03700fa01fc03a8035006220941548eac880700dc03f80750b32209415481fb00fa00d401881e4806f21ec01b889f0b3a100c45886b303f60da43ff8887169e222a201c07d006a00c47798824806f01f401b803508be100c27d8e8f1cfe13f62af8e9689f721ec27d85a325022092201c87b080613ee03e845f006e00d44a2445f8d6600cc03e803508be0ca417588610bae193c43d84fb0b46209444d8203201a14cc9be44fb806601f401a845f06520bac430920b1049117e2eb86b3067622c21bfc5d90c2101f603e88b081031d1c321912880fb117c03e8003006e00cc8d680ff09ca36ec35b888080fb117c03e85dd111501f622f868f115a1834040807f006e00cc365807d0ab617843048f49094e389203ec4fb09fa193444f837f0bae01f21bfc03700660dfc71184a71e8d0dfe44f86750f9e1a9443d87eb006a00c42cc889b104a184c14b91bf06fe0b6e10f8d3880fb00d4018882500fa4c9c6b2821d1d9101f6272807f00fa00dc01a80330bb61a0c452853f0b2619a419f82db1c1d1b2e34788ad0c9a19d43e38f790cde117c01b8035071244e499c85d7113e229429f886d0b25177601b8033235a03fc27285dd0d6f1adc914889e8d6f00dc01a94292055177634788ac88bf22a42ee888b0ffa21ec34688ad0062117c4b885a30b3a226c01c889e8bbb177445446b38d1a22b22eec5dd0f921e34250887b109a000c22f887b006225c42d1859d104a226c59e889e8bbb1a3480088ac8b9708cc89783170c8a0ad40e087092219160e32286410b1e4dcc86644318bba10c4308457f81b245f22bec9ef148905f62be817d02f2371a2becd6d02ee362a223c9dd13b613d44f14385966e2c7459440598522002c130402b859e161a007c55d06e1002e018802b00921acc03c807b0422002c2bf834725ae0ac41ce400b80b200c401586b3009201e4108800b0afa15d40258669001e07e412082c328b20a4409f8e231cf236e487c8de280b300ac02480790422002c2ba8f22801f0b8c08682650709002e015804900f20844359919b00b10026007800b0011101602780551afd100e2d181fa870f398c6d281791c750d1633584bd01fe191c15842e986562e6a158cde705610b6e79a84a71e550a7632891c284cb19240d3c48f034d091e84884892401069e246801a83333c943078eee82130e3c94c801a816f190ca28408b86d207ea015c3bb0055016636a81fa808b0a044e9825c80573e3c01580451c3e3e3ca3f8f1c808b07ec0848289041e3b942be855b0b06016405b83a5076201140158247080a00c41ae8367033242049088dcd28e6022c1c28dbf1c32380c6f58345013a1cdc35b81a71aea095c13641a7804605f48d5419986ba0424144820f1dca15f402c80b7076200ac123803121024844929921106ba3b942be855b0512101401783a51c32380c6fe8dcd28e6022c02a8345013a09946f5905320aa06640d384290a3104260158031021252041088079207207ec90881051c45042605b83a5076200ac1238f230426156c1078263202e10140178fa728fe37cc70c8e1300aa1b2c1a240b7816e0a74140820f010e07ec1a48108853b0d24a4091e70422021c0fd810986ce007c1f140b7869200c43878289041e4b5c93b836703f5016601891e513a609ec0fd948106ba0d9c05b802b0212274c02281fb03f209048f294810afa096413d80590c1a1b3a02cc3a50062) (q (ReplayFast.packedGroup 6 0x236e32986710f921c5c4ad8ae9055e036c9aa82c0823b04748ca88db158550e66f18d63025239e247cd43911f24f5aa36d46d17fd50e69eb811d11b606c48af542395c64dee19189b29be337c46114ad995b24bb21dec3bd28712c5e29c8b169c770cdc71d44c18c82130232fc6510cbd12ae32b84aaa4a71954a1151cb8b324dea3f7c5992395127624e925282e306e40b8440580321fba170c0510809047e170811e849f099c12747798ef21742a18c59728614e9615c93a4a58b198c962489597fa257c44a8c0c9c13236c70454a3864229aaa50c993127a0714573549f923e0c9449c494b923e0c7c4a5549d94fe0c944d8549ba47a1632a4cc6491f4212741b65497824a388aa4ac3990b25502e00c83992815524e0ea94529d7b3af44fa52f5a5ea2baaa48c7390625046e08d93d6a91f498c0e18521291b139436549b993722e52a45cfef22a6428c3585489a34e2bbaa42cb9529070c6c574548184722982a3fcbff22fa303a4dcc31f137151f62ed92e6a8f7061c2975453a8a651ce8ca8190a8e3058c8b3546d95de1a9c607411b8236236c242849e8faf176c3eb4cbb99761252a35caeb064626ea9bac3950a724dd48e5545b829a03040a54a97952e26e2a28c41d0c0d50fe0dc87089d1f01b41304cbf9d1e127a65bccb7197d2e5e18d8b96a8730ecc005858ca85f0efc1c7837282d305a485b542782d2509c26f86470479509e0b484e0a8431b141298998a4bb00645a889ef045e059404451ef9696137a849c22b145d40c61ca90930c8e042c11e84be9597194c5654cc1a062497265cccb909d233024c1c47523dd26069a689810642260aa0dcff3282f199c1ca847f202644caa06c019281712248624ad98472502253ac1c1037a12fa530ca7515b20c745305409a41a349452c50938cce0e5484953d98cce0e5407f858ea397199c8e553959f420dca9bec0a104b921ee11c887aa6af14e433390ad86c633b23d5c7ab215920ce12c8832965f25b45975355857e3cf29a9c9f5064626129a6c32513d129d618d832114e918060608600a6170d8c5d753078a72496c96bc347264540ae815942ca533006c68a8de6a527122c39a52818bb63c9293bc1051cff038473f5275856a4cca432c53910c93dc64438f70947b25b47e78a3ca4ab036c79e51d78cea1f243ae871723ae0b02929c0c701d5216e42d8a02a48301e4043846aa45b1cd40745211977218b26dbc53b1b9905fe6db817f1ced48068f393d8a3d7044c4b851cf9b9a25c28e6d1e505e909ee10891e704f6096a8e1c2111dca48828d6c9712357038455e45fb8cd217ec106858a95832b0457151a18762002c92d47358cd61cd2419c8330c59445e3229116a2bf35246ea81291cc1445e31e8f0ea21f0d8400d4147829251640a34b178a7a2c5a87cc45d089a0222845c07b010a0772729cb290a720ac2432c36321151dae23984ed0ed645c472980d501e2219286ec35b175d42de0d384e294e30ad4a13936492d725ac18f832514e132fe65f8cd68a1b121c28649bd937a052a4f6c9ed13f9215e03b88569317262c1918a06a1431204324509d828a0b540a6508b910e0932840c45108c6022282ed14b0fbd41560fd8814a0a7315c04486c5285d412e2768c14a0570bb409c82f4a03f0434123501da7f603aa7dfc3351f7d403619b83149fb31d645764fbf866e0222260c64705c613027d3c887093e0d7c6e54f9f8a1e145c0dd84e09b67190c6d9849e9eff190c2a08f719b96127a7a4c1a709b50bbe15a82ee9db719342748fd29d9307040444ea382260d125e1cb4306362f0a74ed42105e93a5e0d384dc9d1f0d6c6e542ef85de0c5248ec2b5062a247417a4e7f82c251c2626c3290d552a5e1918ae88ffb13a44358a9689f70ca431744d183323c62237c7fd1899117e4378e7f17a62f745af86532516400423787c90ede2f6443e8879179e2b741908a7b1d1e0ca4197832d08be13445eb445f864240043e786a50f921e342ed8f5921f6117c27d44d184661ef418b83130782053c32384cd09a23fc42728bcd1576206a73fcbd317ba2d7c9458e7f08df058c32990010f921e845ec8add064229ec747832908de0c5c1e08227046638f45eb4e8fa0021f1c7bc833b1d3e45a42eb8bd500262f5a73fd0010f922f3c5e58add08ea1a8a737c50128d939a603481929cc703dc27a85a6957f0a0455f47c18bb61f0272ac1d5032240740a34e518bfa17fc0444b8996be50245c44e4d8bfa490420f90f49c1f383c6a781271cd1218643090f49c770ad40dd83149c6f0ae48624e2f8f161e7c7a0497d88f625f2716c887093d27de03c8f9e83b301ec04281d88c37186c0ca49eb93d627da70fd3070fa527ae0fa89ea9c3306f42604e1784b6097c709c0a305512bd648e8af49c132aec57a4dfd83724d5a001c003203d23ae00188ea9be7000c74e434580060d12132c00304c904260018108834f000c0d340b7800602da158c0030561091e00182469bd7000ca2d4ddb800650fa6e5c0032835115e0018456928f000c4a34dbb800651aa6d9c003287134160018d04942f000c50b4d9180064202671c00319c52c4e0018b129b17000c9ca4d7f80064d4a4c6c003131917de00185f69aeb000c8254d518006473a69dc003216d0936001824c9a73000c84e4d158006445a676c0031aa1) (ReplayFast.packedGroup 6 0x238433887d10f0a1f3c352886f064639ac4d9881709de26fa448c92310d6194c3388d3d15ce2b8c56e89930fa21e143e4876f063e22445688ae51f5a139498b836b15bd34f632986710fa21e1443783231cd6269c4d98d3d06d626ba69ec433262e3fd42728fad13692e5e4c289bf278e26ea588c43110fa0da4491c6530ce21f244918ae30a9a2b82491cdd922964dea44ac31913324ff243ec43110d7194c33887c90f1a402454b474593ea4f1c57546bf83aa462c9188ff0886310c408d86530ce61f243e387170eba1e847bc886b0d7e1d1449181d503221d7443e940924c6225243ed1950cde21f2491c65301aa3cf23a2c1d50cde514c06a917d15c60c6c9418b8f03da515c1ae8c13259a302a35fc6a70cde2fcc35f80010e8a2ffa43ed24900924a823a2cae106362e346018f5909ca13d43658bf48d7f075443c94528d4f07540738369032246549a58d3c88631d1432986710f921d742188bf71f9e301a218c6bf10d6194c3a286710fa21e143e387210f9e1a940ba811b024219bc43e8001001a18e423988e1111a2f346078431087a248c30845df8bbe1a9a491c6170bbe1494353c0990d4d21f60ba866f17e622244428bcb000213bc5ff46bf8e8a1afc5fb887d180d1afe435836710d61d1408d88790ca619c43e887850f921d7435f887d15c60c6c5c7948f112b4f3c24a487d8ca610fc33846bf8fa21e143e4876f17e62b8418d8b8d291e2fd427386be90f303844b8486b8ca61d148de8bf90a9a302241cc48110721a6a3a2c11b0dbb221c7f844ef886210f439386110c2e149427786dc8e5b21e443e8bd917924c646e1925f11d2185c0d084150dbb177c819457f86422b8a112cae306422a0208dc11b16de046c4af82250236438a112c6dd023619bc180857f18622bb432986710f9219bc3ac822517fa22548328c1b279a1a4a112c6530ce21f1c3b3866f247e38341128c45181a3f7460d46dd823619bc180857f27ae30c22bfc11b0ca619c45768a290f920cce0f989428307528c562411b8306046c193d02d1589089643587d30a064cf20c1c11b1412060c33b87c71ef21f3c3528b7110c6217c5628b751dda176c9ce933904d206b43088297080e1cb20c1c11b0cde0c040c193d716d5060e5048ac50a6a07cc124411b82360c9ca56411b844a0c9c08d866f0666194c33887d10dba1f3c3ce87c90eba19bc180935301de4f1ca35857f0e8a0c8c5708add01b200ec0968d110306492c6b64745936249544c9457f81de19bc180859926ae375ca118b110afd0cce180935306d21d14191833315b91d1619989ac865714e48ad4225844a42ec193c3270656177649c832112790cae193832b0ca619c43e7879d12624f1c4ae811b0cde0c044b285db273a0a347918599129e17744a8855700691a9e2928fd303421b9a195c327044a2582193c923209a08941939389065647f48268923064e27d4195c653064229fc353906528122a049e68a82864f2e5c810824102ea194c33887c71ef21f3c352884f13ea212c5798eed0bb64e7499c832b065a184414b8745064d40865cb822515dd2e5e33782250236248c82686530ce21f3c3ce8301172e40849e39417250249541998bcaa4ab194c92a546d80d21fa2940d357187e148c94054178ca619c43e38721055e238428d8f790f9e1a94a0b88f9179a2fcc4468c1308624194776939d267206b4196829709fd505e32986710f9e1e749e3932b17f61a9c60550218ca619c43e38f790f9e1a948104b978ca62ffca368b97279a52229ffc29315014f968c59375806a1acc40a53578b324dd2199c03b066547f652c90c115e54136985811aa043208c41389f5064220145174e0d86d24d5c2d88f229a5300ec6a44923844a48fa14ec5b31c19046e11286530ce21f3c3ce93d1186628949e38c2f053a256c33783011246046c6044923a82e4f9246dc25f20420982381d1fd1cc10a7646d8bf8844b529c14e94ab04490cce0258d48844b1a449768333009607b412086530ce21f2438b866f06024d4c3819283044a1eae8268dec8e07076c4c98ae7127a2b740e28d28844b183418d832310de247c01d836b1a9a1654112433383b6194c33887cf0f3a19bc18092c7066603bc6ea8e61124647f4101841111dd0cce6fc86530ce24d4c96382410c1a1f443c2830506d608944c98ae7127a2b749ff8ade844b194c33887d10f0a1f3c3ce870306465114a358e6b10de247c1018411262e3a3401d87ab0342071c1998224a95b247c191893ca9570a742d1866f29530c0479154a7853a19bc18093d6a94b080c57553d780024d562d18f22a57f1c3c56a429d8cde0c0414e86530ce21f243c68a97236e1a440ed920f132624f457381c51cc115fe4c9893d0afe2b82907c323257d0a7632986710f921e34907866f06020a749e888db17f24f5c9aa8be6a7af256c512836500d22f4c025803b1a9a189c81d5355a7a2194c3388691184630dc4ad8a250f9e1d0ca42935517a60eae01d83aaa6ab1f1c7bc87c90f42506c1ad8c2f259b2914999520fa5b646dc704d2cd22f607c452c429d8d2238244aa893d12b60a744984e098cde0c0470493d727a2302214ec1f305392676907825a900b176c9ce8eed26722014308496f97be0f0c5fa40dd81ba26744b7437f887a0dfa5cbc96120ca3072561cb9715d5))) (q (ReplayFast.packedGroup 6 0x46c193866f268a19cc3e4875d292603545b1917d16c910fe7f986a68873046c02281cd064e19bc7f984ee839b10e40e68045087e2b145b1831b06462d644d1886b03c22d9a21fcb650a9a2d8a21cc1cd06d605ea0e6c04516d20c9c02281cd02f6046c3378e0d02ea19dc3e887850f9e1a94090866f10be218c5b08ac516c609ac18d8b7116b2523c5b3936d13a22d7a0e6c17b008a0c9c022811b024219bc0ba83691fe6000433b87cf0fa2217c4318b6916c22d945b886a50f0a07320bdc04502362dac562902d20a22d8c7f99345237901160bd8045276905ee0bd804521c50cb60b1886682f701140bd832d02363fcc5fe865315da19cc3e487590eba4f344b68c1a8863439430844158f920cbe3c688250d4505ee0bd923e84d710dc92f8dc311d2185c20a826b034240ca196c045181a0cb4613811b0cde0cbc3538bfd188a21d406a9492865f0114606832d184e194c08d866f186213bc7138bfc865b01140bd8c41114e228c0ba86530236048433887cf0fa21a943c281cd17d610fc5fe804502f6310432986710fa21e1408d80e706ca462c5eb81c3250d07366e1843711d2497c0d0861709d609ac819417b8ca60114337811b02f63fcc5fe8e27039a30c20bdc045181a1a4402286530236309c338817b17d60cb421f8bfc865b194c33887d10f0a039c8c58c45038644ea0bdc045184e229c45181750236048462286530ce21f443c287c71ef213b482f92e71fa21484197832d082a10e4373404582f64bb40bd804502361cb443e417b886205ec022849706d616dc91f86530ce61f1c7bc87cf0d4a1f243d0875d217637b48ce85db270a45a48da91110c220cbc196809d080e177c4b688328bbf146c25084c309fe204c191884a8b6f046c218817b092e011443e806903aa065c06a836b0ca619cc4da85df279a16da2efc6530ce61f243ae8a550bbe3fbc6104a559fde30724dacbff0bbe300a43ec66f008a1a4a24bc045092e194c54b90bb0ce61f3c3e0919c8b6f52242ef9418892f046c218817b0ca6125c2db886b237a078460b486b890e4f8c52a8f848b6f194c8de9484892f3fcc8de8bf8808b01143488ad8808b1a4424b843102f6194c1b5866f10063a446f686710f921f1c7bc8df9008a46744198dad08ea3fdc6ce85b7284920ce85f8ae4808b121c8ce80450712139463284da808b175c2f4946b0cce4b1c29c85950b1620cc0224497823610c40bd886b0ca63fcc24b91bd182e07845fc44978a1a1bfc362803503da194c33987c90f1a1c5c3ae87a1236e2ba45fc94852856125a396c65316564e242ef867287eb14dc2f4903e82f70fd4218817b0ca651149e88a970e5a21bc33887cf0d4a1a44568472da6ae1a4432986730f9e1e7443e43f582f61cb42188653023619bc63883f5000219cc3e4875d0f4213144da85df180625b461049b597fe25b460e45df8f8e3de43e786a5136913168708501090e348495a926487eb194c34893570ce61f243e383f50f423de456f8bf117da2fa46909215270a0abc5f184c524c10fd634887c90f9e1f1c3d086a51ef234842ef8dd707ea26d62ed89b527090fd65778c1d07ea30ea6ebcc2118924e3461f4d21a79a4384a4493ab158531c60bd811b0ca61a448de8c37186619cc2ed87cf07121a944dac4e524dd1cb60bd843102363fcc3299445233a4f4454b836910de1a4485d8d2111c1177e3e487a11fe625bc638449ba102414a1fac53708ea3b4a0e6c9d1000105ee56c86530ce21f443c287c90eba1d3439682410bbe046c09094451bae21bc7488e8d02f637b40e6849a82f751144378e910866046c79e81c3288a046c33782fb1e3226f49cf91d91e2638e41e1817b1369073698b84331d1a0fd40c081cc9e7b4544780c0e306c6006a6ebc72d0ca619c43e7879d0862177c337935713a221f24bacadf10f30c6c5c547458fee2b92396c66f0862177c6eb86530ce2046c3e4874d0f421f443c288791e021d744ba86530ce21f243a687a10fa21e1443c875d0e5a25b45f1472d8ca619c43e887850f9e1a943e4875d0e9a05d412081210cde1d14000872c9adb1b1481380888e5b1cb498c8d6c839b06840e647458ca619c43e7879d0cde4d5c17d8f231baa168c3a282bf0aae3a4a6ebc4051bad3c0608d866f1c1b03846ebc6931a7b25c400048799fe62fdc5708bdf06362e3443c948f12de34f495e8bca9a7b4d5c638cbfb2576300a43ccff306362e345ef887917964c5c219836d09ca0fbc244911f12dd177e56c84310ca6046c69e85df152e389c6f645df8242194c33887d10f0a1f3c352817527a2308c44e889917f22f9c574948518e230cc92f8dc3086e3c0420a85de98e3194c33887d10f0a1f243d0875d0e2e125c06a948f182e4cb461b4497a506125c7f781ed08e218d460b850d23724f8c28583c10d8a31c42e14d6d9d1a4c5c1fa81a1039a126a69ec11b08623fcc43549d185f64d524e2c323139a27441c089c4972f19bc8074b118522439c1304923844e4402277c0e7292510c621884ef124521f65cb83230e8b1d1457744ef89de21f4218836910de0dac32986730f9e1a94a228ad1a33a42ec470c5db24050fce1e183f2912311ec5e744ef8d2213ba3ebc5350e7913be58884310236048444884ef15ce2b8c56e8aef087a1f5c57944ef8ca619c43e38721055e) (q (ReplayFast.packedGroup 6 0x1c3221fc7c914261d7418d86be831b01147d685710cde216c7d6866f0ae21a4421f818d141115c62b8804493ff0d7462c45718cde3eb42b88b2f0d2515c60c68fad0cde1a442b88a08831b0634022485ba09a1a4a35fcba5176506367d68bb111fe063435f86530cde19cc59789ff10b60c6c5064a138f921d745868aff0f522c524ffca0313f21ea44ff4a0d94261ea45064bb18d7e3af20c6c18d1f5a1afc02288ff067219bc17d8a2f24e23c1a0c6c0451f5a4c2c0c686530ce21f243ae8bb1064234c49584bb195ca25b493f418d9f5a50240b18dbf13de069c0c68dba97533aac10c8ecc974b1f243ae8bb10f522ea44b68ba497632ef44b68bb097672f044b68bb2965f14ec7b346bf8d7e011258acb2f162941361b480008d7f3eb43379111209a1a4c21fd10b06d20d8c29d86bf087e439c1528cb50552075c031921900354136888866f1f5a15c617d853b22161afc8a5904d11fe2c442d88fcd0576079454e8cb50d660a9c154819729321cc42b890f4a2970bec88586bf054a5152888c66f0a763d9c7d647a98f9e1a943e4874d0f51269619189a4a1872d2c8615101829a516c0764aff95f625b457f50e785fe012c0f250e18646262283fc0a904c141f67498d49043e3bba831c4292255272e21989ca9f5b19bc02292ed20c641fc83e836706d6442c8a78fad0d2541fe022910b0cde418c1b0853b20fa0f5c3a3801b034e138406782650ad619b283ec04525da14ec3bc8df8909b0f5c3a392fd25f610a4042884c8ef308cc3bc5063808a414e97690871bf14136120910b0a8e0e941db83bb05f61afc81fce931d6e3c640108d48974f2e947e78ba6a06706ec0444f978cce33b2035c3d70e8e4bec658841d00d51ea63d4925f07823e5a813d40514694086297842b113d3f762b98fd19f2a44aa7d6c6190c4e44ac8ac82609f2f175c8954f8584fa0aa27b5d23b032d3d9ea0780009ea732f429e8846947b28f450e4f3da3ce4e3a79ac5f30df23ddc1408f950b193cce29d80609e5b34541324f2ba14e3f1c12e4f11a2c2491c2e944a98d4212a40a248618a7e2182774c3d1011138be71791b69dcf2fbc62183c3183d3abe2ce862c977f17641e186e093b30a0482249cf84062efa4e6c9d9139a11ec4e740b78c8a02da41bc599106d276623a847313b1370e1b485b0973b16c48854755893e0da432187548db31b646e149c193820c7c5ce4dbd88b60ffa4e4c43d086a2722689cdbd1a2500fe73c8d631c4636e4093803e9627006c58980c1097501867d08060835733a40d584dc9d231bcc9de801a9d1b10a497d4c9b89923db423a8c9a9caf17cc6a7c53f26d5326672b85e919321f7a547cd4f151d34ce4b18d3313813a0637f83d725f539b61c684be9c732aec8b381bd062938666c1949a9c1b0c4c4cc833e957f458483e85ce90eb2afc43a8d169baf375c5474df582ce137267ac33919e9375e18e8b9c9b7f058c24683df09c132e60d988fa994f021c94b4ca589124bba651cca7194a328a658c07900f61822656c00b0d4d329e6588ca71959206665c88189aa7354c79983a71e59367665785db196535fe83f825a8973140425c4bad975a300a416c5d5105a173a6acc38d096d21f67b5887c9a9f0c944e04d33838a30aa691cf051e0d34867988d4f074e3caa67ad2dd0a1e25cc79a4cef8aea174266fd06319bd3396320864703823862666c50f199933861ea85d499bb10842e94a7994f21372666c03d1e4132e665c8ce109ce333240cccb919dd00f601e881919ca139c66a435186a212f266dc5db26d133661a3836e99870f548584c7b88ea1a7263bc52318e126d6539839f136a12ea638c4ef1e5131be1cc858298d3199c6c585928e5b1cb41b84c5d9bc6525c6b145bb9ea216ec77346df8dbe294a62dc3471f812c062638d5895a339d41d38e6c957f513409481271b7d295629f8a4680fb01f46e74a478d7235fa51ac74925f5274629f915a936b0214835490780320dc2451c8a3086610f451a48a3948e10d4518487d98f2314c21b8c6890eb3374691486b8be63ddc55f86f88f5b3cdc9c087ac90bf3a6c75d821b1aa51afe14088d7003d13be35f84ee90973c344838d4890734ae42e848379f6e15cc895482d850a08da412c8131f2e4ae42a18fb890271bcc2e847599cf2358c0938e2285b70b6c93e8d33043a3a2216dceaf05b63a02396c3470d7916ee2dd8f648e1b4e6462d8c5d18d51afe38686be8ddf3d9c77485bb1ea51bb62ed87768dcf3d9477f860f1ead1a9e6a68f1d074e3c42351c6a30d4d1b7e51b83c314851afe6378c7a8d7710cc64946a7998633d427a8cda8d47471466c8cda8c2f20dc78d446b815e11aa2efc27f0c0916de2769252825b149436f812c89df1bbc63b44eb8cd6043473744c59a2a2ca491a4497a26643846a28501105a37eca3d443981ce1afa193c48110720d2427041cd856a37d4594417ba332362c126411b82c2006a038c65125c9017e9098ad506921c3c62c8ccb22d901160228b6f008a060c0228327039a046c28d812103aa05ec03483eb02ea090433782fb1cc2368c046805f0d761bb4038417b808a13ac0bd8439092e4d5c5af86770f9e1a945b08b7111c22dd224bc04509d6073421c8b010ce61f243d084c5092e4d22275c6910399125e5b083c316cd10e621c81cd008a) (ReplayFast.packedGroup 6 0xd48c58193046243c406182a90e620ffa3abcaa30c861d5a76bce991b851cfe665873e9a7714fc69d4e9982be39be070819082e73eec0b94e57910e1cda6e1c603003534ee7288d2c95470f5c9f1497d954625f2696c5d10b9e082c774475787ae1d1c3548163284e1d5a567c7d10f0a1f3c35287c90e9a44141354aa99576045c15c83149387221c65f470b938601143858aa91bf1222e119851127f227945228b51194e222a554d19d25da42ec11989e5154a0cec1948aa8954b4bb42eb85e1002651aa385d2ed0d221c2c4e18aa51bf239ac0228ab3065246743ed84e9217d2ace11989e5155329148844aa5959e19cc3e38f791bf24674573804515ca10fc562470b808a270c97687eb1bf11bfe1eb84870dfe1c2c89481bb154a0ffc03380890bee40f2552c61f207a43e2536c2331c190206272808092fb2acc5368aa512fa2aa267ec5d7002533867fb8ed7242d1fae1eb92fd0f7a190c3f54cbb9fde1ac40bb9152978308cc00985ff1c192ec68bf944f0f15270e4e1832317622bca4e1c9c317632e740f69001174f250c3e44b9d82b22e7454b4ba589ea486a5cecdf925da421c87192d123392cbe29f824c94e317846834a5d89863e521f7c3ef20e1265629992ae864b2974192899494cb127c6d380e8947b10b445c4a1380324a4a504c59d1cad197e250865e93cb150c670476b8cae1daa4c8c3bb2341239e32b9436917313947a6488b814634ea403d009107a33f230dc535224113f611e8516887f22e47fb83290bae10321f7c321064626421d4c83d07510f2e2f0920287534c5c219900909d213b41f783cb07510ede0f98a6484e327941918b42831b0f745a54159831a001443283b7000a14e413894570ab24b1c0c681590cd2236c509836d1afe096c1a3806305520104106859282b319bc00292c7076e14e413894571f9a15640c686770f921d740ac8303009603ac40384fd153a10fc445861b04aa41f451e443f887e19da445cfdd1f9a186c8ac806323b644ac6968e5082b3001496386770f9e1a943e4875d076e14e4a2b8559031a201c7ee81590c8e222c65a82a900f61d2489585d71dc2239a445c18d000a09c41db92c70cee201c0ac86470a7215647ee87cf0d4a1f243ae945709fa09848ac80632256175c728888b11cf4a2ca449203174d222e33b8d2d087d0566a2b85391f9a156433492c71e66056421f4807800a0edca2b8fcd0e7e3a443aac4e50bae0e24a0c44fd9bf20ede0029457031a19a41a2c2b521a909d67f992ec84e309c40c68865000909c6002818d0cee1f243ae8fad08e2465c15a940882b304343348e6f1fba0d1202ec70f1e910086335811309164e0a002c66f000a1a4c597805d282205644b885a3281e063433782710c7a1914321827b00422e8a138c66f281e191432189710b46057c6cf8ba282b319bc0028693000a0174a088ad8821f044c787405d8cde00149848b2e800b00141b4866f165e1a44002805d0cde34c202ec0e70ea90086070810502b22ec2002c271000a19bc5ce805d031a09d401085591a2a156431e8303178209ec5048a93021e2e92010c241074a151c1dd83b706063a4c6a48f19004209ec75b4275973a0d745978271000a1a4433b87c90eba0174291818d03aa2ca413a84fd0ab23d94321863d1a2a328c20280e1020a46ac13d8cbb02b20bd41dc899b0dcd13f6597805d0d222e7400283b70cfa1394a4494191eb23f6213ac1d5021a09d42ac80ff1a2a0ec48d54275821a0ebc1a24271a8120016597805d031a1a445ce880711ce4a2412083a50a46151c4ff8337066a222c002852b20420ec41d78d631e463a947ab82d300423b1a002cb2f00ba063415a8b9d100e25c44ff815f06320cdc13880050cde064c0c8806304aa13f41618303207209ec13a427183aa25c415a815f01c204147c080d2800b2cbc0c682b5173a01743378271000a0d7433583031e46154c676400583aa0434a028a711f7e018c002825e973b1a4433785b11d31239e0b181a711cd201e15a8271965619dc3e38f790f921e849da933325e9017629d910b165e19bc7b38dc30cde2cbc7c5910b031a19dc3e4875d04e2075c02e90270a562e744b88303238636dc66587cd147909c6403866f165e14ec7b38f8b2216151c813824104e20e941db83bb0606470c81f42719f9a03ac1385027a812201e3378b2f0a763d9c0c688ff204e19dc3e4875d100d409e47f82b50cee1f243ae853b0cd619242388fad892a49fa5cecb2f0a7619bc7b38b9c9f172cbc337853b1ece06340ea8f8b1ee23eb488542719f9a14ec0cb819122b20db489592fb0696021421482709f5b19dc3e4875d0f9e1a943a6853b1f5a52245d3901525160eec8d64ba7974e0c6c56f5015a406482476bc5d71dad3eb633b87c90eba23fc403cb2b24fe4e2497a896d1f9e47744038c049ee30d8c7b84f8b8cd6043473790269a6316c45d14bc18606512a5d8cbb105e92ef63ed919c97670764283852f083a3e2a5d8caa1174b266c12d4b2f831a414c33b87c90f8e1e847bc90e3233a37e493a946a962b021c80a4b0d81da053239ac47f06c61cd4262c363098909b6136814c95ff4fec0764a138cd20db41a58347256e28366c1923d0b2528266c1855915422a4a4eac47f2266275491646bfa22e15622b8c50f1e423c3478c8d49074e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f432291cc815703e4055855881f314ec43340ab8c420d244f791c90156007c210832709ba455c247897081570f8c29d85d113de472203ecdfb082e1d24055846700fa03e4387863f09ba118c8858167049d03e629d8d9104c901f66fd807d0156105c3a4853b034e082426e407d88ce118c6fd84170e9202ac31f807d075a0df431f84170e921c3c26e80c9097e12d203ecf4f0e1e1be46fa80f880470d2469c8df88023481c03e8dcf1b42008c0088a94896b1a3433644679bf6105c3a49157090202ac4f1869a84131924067870e8157105c888869108ce02ac20b8749069214ec104869110e62eec8888def22ae454400186410656085434884170e9214ec888915722a20d24001868d0412325c3ea8873177612d46e582fd16414446104910b08c6093e84085f7244207e2104c4170e92135c0da861f0106442c1a4853b0ba227bc11b8257032637e2103c2890422081c2ba82cf0b0501d6335807483c7078c12782190411439e4be917b15d207bc54350c9897a12fc2438fb29e6b0eec0254cdf937e07146144739854a414c39c825e9993164c3138d83254d32de65b89eb8cee1f243c6855120122bb40f98a2883e307c44f54cb793ba3dda551c59d27ee19a479a484d99be32dc664406b909a01aa354d12f0c8a4bf2032c3d715461aa4a1386430a4e019285ec5351f061dc43c3854881bf13b423980de94db51a411989e516a229141458a6c96bb0c6c5ae508d8a66159a842c7c90f8e1dbc7bc8ce0a0ff03bc6e25071861a467a66fccb719bd24e68388938a0a7020c829507185262582829c077055140fe118825ea07b287c81ad3ff181d409e04390848487090c9195021a3ea4b027fcd1bb01063e626b9cd7306293fa68fa83e09fcb429c83f804c9fbb4d7c8ea4def80f242f2695cdc71a5604946f74fbb8c3a3c32366c6cd1335185e30b8d4a9f5b065c7c8c195035e23ea7c5c41d0c1139f615b8fe4800b0dac0024e7588524232256c6310959294e88d899b04b9293e73a8e7d0c1e396a51bca4f14a614dc51b4f5986ba251c4b84f33884214526e0c25f0d6609826c0c17d1c5605f46c08dc094af479c7bd8312821f14f43358b29021e006a4a3c1130b82251c1084a43a6fa4622520c4e91ff23fba2e0c66b0b8128de5208a57146e290c5d28a528d6b0adc35a47418e821eca78ec53b10713bc687c83fe9daf16949c84e9989da3a5628f8e81a2e644e2677c5e11fad244629f891119dd313e2748c4e94b70d845944a038b5e01247794825996a20924f8d3e9097924d623a8c60925b2b541e08fe883e307cc0f88a5a876f303c8b88c4883eb07d41db89f083eb07c40fa8a029257191c15b849f21ba03a23f9c21105d51ed6496892b03e624d2183c7b523a509ce8bf85e1060e0bcc3c5878d04e63de43d891390c22184c27987f28b830adc2e04e659e663a022dec5bd107938261af8bae98f34174973487d887a204235dc87d19e61aec63c4dff9f7e4972696d1290e8e4bcc46e8857037623aa52ac48114f124b60fa892c93e739442c549ed8c9a4b3a0bdc2b502f525f62a38e08915b39442e84801a06a2bb2396c8130baa108c6a846b589163e42301c4890035160682285d50bfa2a7a2bec083010a182a2b8c64705610f560b0839f81c24d9a105c0450e161cb41058069073e51dc14f862114da1914886439f8e16082c3968547073e18ac22c439f8e160114396820b0a8e19bc22c862710020a8456a83d507ae0f4417d857125160124353839f1f8248e22b8c66f05f6082c396870b008a151c22c86210c4e2b541e886c5053e2004150833900d20d9495f81fb1bfe40e4a368ef3115a2144517445983f600d2105c70b008a1cb42b884590cde115422e94090eae10b452a862b0c3e082c180804d1a9a3bc433783010a8e07fc74a857d043e27cc76d89ec8417180c22c875708ba113422a897d0b02082c109839f0c8a1ad41288f651e8e3d84763855f1031295639686250ae121ae29f886a8d6b1d5c322825123bd082e2e785d30416315c74c86f28b033b5c0e78d2c8ae31cb434894090cde1c2c022872d0a8e0bec2c086b5172e16bc2f986030eae316437c8f7727be0c2c0268a550ae139561af8c588d6b160438580450e5a50241ac8c5927be432435a85f31d5d1ad63858c590a8e07fc33782fb27be1ad481c90c912ed16062a381ff0cde0bec38580450e5a50243ab897d0b0216bc74a857d1caa31640ff8e950c06084c3108f6322f5395678e8ca727be1f748648f270c5a14746a88e648b031c2c022872d281216044bec6f90be63ddc76b820b07a2315a2c0c70b0b020d6414d45818e1601143ab866f05f619dc3e3850f0b023c822b8cfb70ae116061c2832112fa16026e1c1fb1dd11cb6022870b0e5a3ba42a381fa8e5b19bc3968301054a151c79185b3077607fc749907d22f525de0f28ebc8e5b19bc2a3872d06ca25da396d23f0cde151c396845312ef16cc807472d808a19bc2a3897707aa0d641ff845f0b660a4439649778e16011491f81d50a5e25dc337854705f607fc74986770f921d7472a8e991b85395619c8e551e0e03545d68fef2765370e62c8c6d1b8501961ff85cf0baa01944754f4982be0c624bbc3d70a0614141ff8065011225dc3218f338de6058446e4e8d9d1a173a787c3d500353ba60349375102a) (ReplayFast.packedGroup 6 0x32402185590aba043c10940c98192010c1b38159221600843f79039187a01e403d860507622512064c04306ce0564010940f06d20ec407f81351a2a22dc08380c101920bfc853818f01ae37521dcc04505f60ee2021c04312e10ee67828f088687193c72e404380161fbc01083b106ce15540218ea306860ee481c8301196225121dcc02100161fbc1b3855500860d0c1d88ea3020e12fc1dc8e8d0a460bec4a243b988421d24280869286870ec475183b9003230f40228343020e12fc746881d08421d246a28692868740e47e38cb10dce30ea13fcec31ebe157c7a140438aaa00840218dcd2951010e1d883670916006400587ef0042041c0218ee1097e158c320827f095e521c1a144af837620742fb912a84ff041c0228c3d05f6002c75b86d11e5210a4305857d211e09fc348905b03f239fc8c444a98bc2176c525424385f6008643b8663004225c42b1811304850e3668a85588487041c17c402180420e348f58242871b21dc17c80210486041c4b842438cc612ec245897080430e341c8868f0966090c01085150fba06ec254801b13de03846fc44a9836a0ec40a24021876212bc3318243004212cc1c6839106ce15544b881f90c9233b49fd80cf028a13841f184a9032a37e2254d1e120de2a72121c8770cc60e3425780210aaa192459482f8804312bc2598395071a0e4433183690d1a1a3c885916b06ce0ec432280210952076c4238fb30a2a1f740368739010606ec11e929111b6084417a82431295211e9d4801b02d637e2254d10b0d1e211c9d4801b15ae12a40b588db12d5211e7d985150fba01b404181bb047a4a4412f896a80430e341c88847004214540dd81b51cde006a010c3af10ee12c425983ad07624dc41a384251c2a39941b383691e9e45ac745801b05f219140104f4f8aaa4072745d10b108d399686e8e15075e21dc34684b1095e12cc1d683b126e20d1c2128373003603149fd82f91fc63994010c0210fba020c8d94e15896212bc2598347166606ec3118c7127052ac603c827f156133d62148a7688870c3c55043e989860fa20bcc1791a190246213862c80b70244221805a99bf01a4857842d22ed168e2d1800091bb09a4309474791ba1d1c322863d0d3124060b18233120131c60d38e15003523760b0848f11b9200e3ab82388bbf162c2c784271aad118e0ff82a51d150c26332853914b6099211fcecb0bbe03ca08dccdf12c1017e02f918b1cd2030c887405f80be2a7408d805f0a76443c9fd817301c208fc9af902b2222093c12991c706c20d9c1fb85571f821a4c33286611e9e0c2208dc361047e05cc08d8692847f017c034852d153a4874118889e823701a40ca805f11fe14ec3478367003603240688161019e516432486630cf619940a488bf19e9017e034805f039e08fc1ff836108c6065400d815f02c2046c8b68087242605cc7cc446380be0d84070801a847f0d8400d805f06c2118c03480e1032a03241b3868d047e051a231c361100608fc7c78462847f017c0ea8069027a065400d815f06ce475467d8087047e484a231c36100be01a400d80e1032a03240a4405fa09e017c00c841f8a5a4afa02fd04f0a5a01a41ff904f08c6107c2108423079e021c1b381d7009a07440b98fb92222155c2aa90272426017c8b6868f067e1b5c181824d0d7a31c2888c17326e93ee603483ff209e3ee4231cde90a56118a827c1730d2605cc9af902b06c2413a815cad5015e40aa827c01b26be0fa49af806902c2123c6658195282a06d40628663237619242aa803482e71a34401411b82e60d8408d502b95aa0d9c2364ad191fe2b427c2ccb5231124062e589009ecf08bc12e444988924afa79ec65909d24f2277cc44915a93b3e32b85db263507de1fb81f71b4e1cc2764c0a72839397632e8655170d383e75f8ef9043a356a6fdc4ed24cd207626b881c9beb106c7644def8c86191406942438672090c7074dcf8986143a6d0c1f91ecd34be1b0815898df31bc5234cc38782175c8958aec992f07044544bb18cc24cc2590c281003d2b4629d87eb0466443497e8cc316a22914827912f13322f047ba8b2e954f11ec27a90d0952b14ec47f82330ef24bcc84349b588fe198c24f8363136a404a144c5390b2e1984991820f010e0a241ce91848bbf409c2ef48678bd22ec23d6c2b51e7a247234bc32919510d1633488650689003e1b0836b03f2003a2e3c637107d12d69ef8f8488cf315c97643d58d1e076a17ecc33144a0a4c54342cd975e076a055c4830c7e11fc32183690b2e4c8c2428647278501f616682fc80df029c7cd402380fa0d2401183e707c2442c043807b08462a9c72e862c80470d2403e80230c5a108c2e383e30be6480403e80230d1a18b4037836900020d247678b511bf101be03e80230c5a171c2ac842306923b3c1f1836d0d1a01bca5483d5015607e21eaca9d07aa1c3a055ca43231225c417d804328b501be055807d004618b42e3834908460f8c2f9868d1d9e1a442338bbb16a20f8c03783030d2d119e1a48bbb16520f8c233869b14aa0da442b9415037e01243d6446796a20db4037863f205501be26e8857282a37e40c98a9d00dd02ae03e80230c5a0d2434886231d9e2d4400d8ccb1bf1008e05586910c460d2401184639996006a1bec97122ad093e17c86650605059e5688d2e81f3)) (q (ReplayFast.packedGroup 6 0x6a0d4c2af0cba1c843cb8ed30596159c23880f11dd5002610182af0cba14cc0f9883f0f161e5439087970e0a1c7c16382cb0aca42341108223250606a413b85e3052e04940044ced9fc633b24c7c66910c10c961928321131d277e27389de9cbb0a4c5454e519b1639d270aca1917b20a4c53d4a6f88fe404a501c53b0ba23c746588f848f73058c3dc497f86c207ea4b4c2d5235d25366e6866b0562006c3239448926f195421e8cee8f8710f48a69224863b397c18e87c18f1a402218ec31d0b6a146c3e0893704721f0a49bd49f0f83253449e895b126e16d433790010f961f04000896704de16d4022895712a20ad45374967880a25c24a6c95b00be52b249bc323123d1f0649b895b129a16d480087cf127a0c6c28d87c11405253649b893d0c9a25fc29a9097126124de2da851b127a40043e787c70d4a3de44b085db26c24ce4a3e8ff7063613941918a03123e017c4b4894d2372259a18ec31d0b6a090428d8a028f871f0c49b4dc18f2e42326cfc93d03e624c26cbc3d71f3e44a24daca1d20021f243e3878d0ede3de45708fe11bda20fc48085310c6a33845fa45ef887a3a622f6c3690e6a26d22dcc6510ce21f443c287c71ef244ec98f939309da4c0c2f785ed0b72147a6c9c4f522721f7c6c6c78d1079351619189f49a0f12043e9911f02c6341c1a4937f0b964d9a687cdc1032d341e8a48802903b019440e49919322515a678c65121f91d5e15b8d9e831b10840c641a3818a03b20aac1a302a90196032875698df06e48384bbd8bfa3b5239ac3690e692c461dd8b1086a312241a84bbb8a661cf25dcc5391f2e291c15a8c6e970b0ad4536c84725451fd629d92fd0e1e29b484a474f8a6e47c22a4c6a50e9e1e442a4853120291e263c487f497073efc654486b8b2a21aa0d5c6f904623ddc85c859522ae25c40d58aa2970311fc1af8b2e96930a7c7b34917922e36325a1c293145d2cc649c8930964b362c2ef4ab99f7e524255bc1f30aa247dc160482185961c843c547f5907a1e343d8878b1ef2178474f880d22721fd4309447981b611e44104a778bc24c9a178c30305e1299e3d5899294a342047574a4d8bb637ea363cb31164a1b1c58247698ed23f7a524c36b02b1280e49e8321126e08e4a4f49958bc226549bb86108043169401047f98d1a00023daccb51c251e26683917910791b1e7de8aec8abb07e42ae460b897e206c2b987f88b4716842d14579890244d22a2cfbf0089135e5509188891b279c1918b568437364c6cb821b1a1d117615a8e9c84b319ac12c41cd8d22073440192ec85db1e245248ab903de2d0a121c7b50485096617693650605073622e84d702d6443c2a2845d284e073436292a6839b1a4422e8a4d0af2096426b8627091a109487780870a8a01a4a1380670d1a182c0e68313065213945de92368c1705ac88781dd067e465470682fb1a72160c1ac835f1f52274c7ce8a032872182a2bcc48d0a8a1134214862d2336096a2a2c45d0d22293426b816b00d2123448b942700ce07743f5868d045e110c188825511d6006c87c808906c20d648778fa10c5a15148ca866d0d8e15e455b45458c5a46642d744d7834e138222ec45d07a6006a22eca5107ae123426983d3079e135c34682b91a7208f418c88a90d8a019c22e82610d2236ec53b9305177619ac08986b5016615542a28a6700164b8a53bc691057208f469c8dbb03b6505480c8bbb0cd615542a2901f2169294624683cf09ae017c73481b50d8a1162246c7eb16964b0c26d848d00352936a1383ff199e3d9c87c4a4b82c6176ca0993db044e0f043dcc7b90631112611784489297004c576493f8a1646e249dce510025023e5a49256811b02340478e5a926719bca318158925f0d9c0ac48b794a22eea423c53b25fa42541ef801a903b017c9c580448fdf146c91f473988ea4212373c05f27111b462ed93348d7f030c0c580e88357008c24781aa8c1700540a4892e8abf2e145c085d9170512a62548a4c895f0ebc9ee4249854a07fc873938904920c84744826d852627d2124d0e727124b6c96f826d095e04847c38a8914b22b6429f940906464a7c54288410cee0924567863514fa1d5c5419085165512be87381ff095d09b687381ff095e157c96f92db21ce3af47c38a590c664a7c06a940925ea49fc0ea9263032e2a0c23a86d104da1afc305426d85f6082c13646d1a1ce07fc2d98ea48d7f0ad4548900125d206149a890348c17439c0ff8605854a3a222afc1ff25be4b6c87384af14b24a7c7f989ed237d12be1818e92871b0d6462c4243927624fc0f78932831f063c2e08970831f063c11fc539239e4d5a0c7cf590425043e087940f258e090c0c786bf022634520c7c243031e043ca0792c7008608fc0798ee505b2484211fc10f258e503c8f2824300420d9c0ac8c3d047e010c8858691031e18f43228d1502262ee417a838d14ee229476585e919e212bc0e08ea0895f09f419e86c527aa2a3a1c6c10f281e190c121863d02262cd2121c043031e043c963821304863bca11fc36702b20084625418f86ce05640108a2c826b1884847825a821f00841b3815925be00841b380430ab214e413d8159221628b4064c299047d010e02180c90762043c09c80ff0ab1043e06483b10086008417f8ea30719032602180c90ab20ec4a218d148193) (q (ReplayFast.packedGroup 6 0x7641058547009a01142558da70e1e1bcc2e785d717c24c7c5f8443f83b21c2c337843e8957076410585470cde01345bd86730f9e1e746418b77095650d451844ab8e160764105866f191a10fe65b869286f30de41bd843f01ea4d1c3e484ab096e153453f44b78ede0114385854d09622e34480848b17e912c618d8ae089570dec9d3843e891743fc2458f6e887f0de4022870b01ea2a0421f8c0512022b0224bc31b15c510fe1bc8c0716ca03d454080451ee62b8c3e3831b1ef22e3c21f8c128917053c1e086a886f31c2c07a81d9008e506c01c8a8883b307648288c0283b3011407a905117ee26d453f4135a0021f443c284ed262e1f1c3b3931f0fb609dc32684ab19e2327c39383790be103d607a8d2501d20764120823909163fcc09a854326221c7c12090010f92363497a413583b204d40ec913309170764120823907da19bc19083850fb60ca42458497062a0ad41058b4d0601125e12081d906422b9c11c83ed029e2b8c87f8ae4891709040ec832104720fb41c2850f1e410fb62408dbf148a40920ecc24102a3414493f40e984824bb204fc247008e44cc026836b06c61a4404f853b0036425406280e30d7212e45d98a34813f01341b19133008e091c0bc847f02a203a429786fb013e372c0ec40e982a205e4026836b048e125c022869106c644cc02392d31c1624a49fe80c120d604cc1f680e913de348a1f6c36302f211fc28985e323f10546026817906d6091c24b869106c644cc02384e50a12149c9fe815114e612c429c800282a301140a880e913de27020a8c0450d4236ec4f78f051a422e846298c6317b2271c63e8c7502a24f12074cca727be29d445491a904b9027e25f8c5b097501360bc832b008f44cc0bc82471fe603a40c58047009a0c0404f8b8925ba352401d9092813f0ce41808f06809b11fc07280e91fe605e400d8347218a190418a8a7522cd011e023804d013e064a0c5cff3226605e423f866320260d1c09a40e99fe605e423f8abb226603940748663097a0d1c00d40e9a26603940bc80e91b16456c0c582ba85ff01145a9418b8cce3fcca058a4481d3062c074824726163ae20c5cff302f20bfa074d13301ca3fcc123817901d20a844e9804d0d1a0004310862703160114379870f0b9d062e17c8a2d03f63bca074d13303160984072868d048e3fcc07481fa87ab021c1078e50875b344c695437ba1ba1c2a123c17906d2091c86e832ba46e0bc63858a96848f091c0bc847f0cc644cc80983af05f21a0213ecf511b720fb47ab424788fe32fa049c0930132350a074c00101d1005e00b847f23f21cd20bccdeb002e19ac7d09133011604d6072801a8117022c07440b39886312c77391fa802f09f415b824700360d1c802835b06be1314051866b08fe005c89990f7097a1afc08a82e305a20c9c346905b18d216b4395401785e20adc123801b098a07ec13e835b068e4014925835f0e1e0ad432280a30cd60c0c0598179002e09ec61e8f171de6251436f90ef0269005e00b89090b110bc615b82470036131413e835b068e4014925835f056a1914051866b0cde0c0c0598f2302f316bc30c8cc8816711942d986a702f202ca13ec2b7048e006c1ad8347200a492c1af84c5014619ac23f84b714ca0d34283869100c61a3c234884b01663f0c0bc424781460ad412381fb11b5091e15b84c482f31fc4866913f098102ce2d48c768147028c15b870f0146191415b913302f2035415a82ad0cd611fc2e785d50462006c262834706b63b841a6921f097a03a4214811511d6018c13e824701663f944258bd314322adc56e40b38c8a173c2ea88eb04a602ca13ec501163902ce21482b5048e427c86f804b0165091e30f846482f30d7c00d40a3a266028c335847f0e6d028e072808b8146044c045868f0916424412380f982260adc33582f11015022e051824701f2022c07740f981f2070c05181130cd6158c1d783b106ee122c84884bb09ca091c077836506d22e746f88d330d1a046c477837b0eb2257207cc0a3022619ac2b183af07620eb424584bb048e030c0778369022619ac301848b21220adc0ed8dcd1cfa03e40e08f7b05e201fc34690b31456427c52785cd0632266a07cc1db1b9a19ac089848b2122158c15b82f5227a03e4181858523ce1a34527825b1cb60bf459881f51c9d028e051824701de05e400c8a13056e0cac1b7417986d607ea051c2470032277c1b8804b022619ac2b189d50b82006458984250916030c15b85770b0e0bd40e08179014609f41ea40a3822619ac15b8563091627542c382f50aee012c2e0808901460f560798759126105e61ea906c8147128404b80a306061a3c19e83050eb224c452d807f043637dc0bc8e3094b724f449881f31be201fa2e0c48b056e161c2e049df848e044c15b866b01de0dac58b9498848f00646e589df048e296c2aa8dcc94b707ec123c1130cd6158c1d78ea50032372c061848b02260adc33581ed0ac6277c12383af021e439c73e912f1bf1277e24582b7120e465c509479794b61554158479580be37e206bc1db01ae34cc6e2476586ba394a390c6471c6d180e1c885630c0612f238fc6672815197e5be865f19a9111e250844709da277a382c0ef214e1f643f446bd80f241ca2f1ca450575159e2438f74891307cc3b242c7a7ba1af2111c4890916) (ReplayFast.packedGroup 6 0xea6333925a850b1a3414283a917fd0a1634684870cca0f4c1ca859f25b23eac28582d90b1a3c0c14293011fc10f4e3468bff090e00842588397171a139488f8dec8753121c01090910e3613941cbcbf91806494c5fd4383a2fe080c4104353883640ca170c15f0d690a6e21b8a4c8413457487d41efa2aa4d8a0c5c0270f11058602f905482bb0c0c06bc0ef01ad024e1fa87990f3a1e843f19332811b4dbc496877f2229015601e926b1879014e049808d1b1d01461198ad11405009e42788d500a2062c455802700aa014c10487c90f8e1e847bc88b3225a229c0b08ca906520cec74f815c80a3213c46a8027008a014444e81ef0646205a0f7c8ff11c5014601388630ca6011402880550e1619cc3e4876f02c224044498e11099e222423d80471119062e34882e10316227414d884e831707b40c58817004e0564427805f104e07bc42242e185c2229c1a9889d04121f243b78161004e01140c588170cde014402a8239056a413402f88891c22224c7a981a720490d4e8db915d22050b8644b818b102e009c170889d03b203d4422884f063621c415a8901221222cc449832920910b86427818b102e0c6c43888ff11a90a6e0f98826841319dc013c027102e062e191884e82bb33f44504027915e1a3c0134119855e398a067c649062a47d40688490817f058c6df83ed0f7614346dd4027804e2354427404f8cc23bda013c16102ba033c08c868d0316013c7998026809f1a340c58051009e014c042815b1aee08cc6f44027819e057408c868d031601440278053041235dc6c28e69032a08cc11780271f8a361c6be86d705360cfc8b386fb1af602fc6b78683094e23c214dc051009e4bdc6bc9285027a4d7a104c15f019e057408c92bf0d1a0fdc0c5c05f00aa013c02983ff1b320b841c1822f02b6110ca288ef91b5236d47c98db10d062454486928f22050466067804f00aa0f4c0298d9904660b840ad815d0232139434685150a26106c4418daf086e22aa08cc3d300aa013c0678db100a6366411982e1088636a4188815b02320574346835303160a6c652839723bd062e0ae86a304120ea444b4119819e057408c818b25110466067811907b24d7c0cb43d9819e013c02a82e100a636641878da902b608cc0ae868d06a504660ae80cf00aa013c02983d31b320b84187823302b636a4346811906a7013c02a80531b32355c28a8db51b621a0c104891a8233033c170868d00aa013c0ae80531b320c3c0af815b045e08cc188807b18b2013c02a81191b160d4c45085231b5608446ca411980aa013c17092731b12329408c850f1ae236c44b981272072342a1e9c15d019e0f4c210818b07ce4b140ae868d112e0f8444143d387ca062e9fc88ff03f50576067816102c624040ae816305c20144029804f1aee08bc1e9914702c60b840c9805100a6013c6bb822f080a0f641e6937f03150f661ec8c5687a7058c0c9914700be0f3c1e98c5702ba062c2699415036a0224331873106e233b406090908317451c66580ea82bb062c0c9869b036a2952067c68d00d205744558209019e225c02a804f0a021d2c1f8420980a2015448588fd11a60824882818b0e96404446f40cf819e0574455806300d2225c0288053075244bc35482330c8a0ae41fc88131c660c5c39686f11c52147471a43a980aa16144658d19119d057644b88ab00d205740b0c8710636213a0aec9011106229c1d488b2819f1a3406784c1112e05740b0856302c601a4283456380c61bcc2e785d511d61cfa260c68d00d2015402784c1112e14043a588ab07e30fc4441450191261db40288055223a2172260c0cf0d1a01a402a815b02be142428084e50a2a10a4287818b0a26220c2b185810b0a244c47b88d926da47ec26088a10b3e4daa2c2c05100aa013c1f883a90e962abc47a458180a20154027891b11fa237c1f891072381158e02880531b1622842b1891b11fa24542ec90468ac701548fd8913086e3ed2289c051119a240c482890b278a23ca284c6f325f91406067868d00a2015402985011206241448588f3225a176c3d38c9d0eea2394708818b17ed1406034805100aa013c44183e10cc6062c280891b11fa237c1f891071c21140628088f5075223da280c05500a613a476f8311061e3e8462c420980a20154027891b11fa23c41f8910720cd033e34680690c46033c44b888304120f9c96283e1916622ac02a804f07e20ea43a5876d11a1082644181630a01033e311873f019e095c54e8069113a095c1f088a10cc214fc2c0820887c307b44418055009e14cc96a40cf8d1a142410b80cf112d085e031815b02be08cc288893b0de62092067c5090c461a341fc80690692033c12d873f204e0f82067c18904aa08c42e6801b19d23e0406786490cf21994330867b042e3d8c849934e8a131a340348897110614040b192888a0f220c280c8ab114e0ea442e44c19182232445a88c507522f62255c60f145510fe06c893c875301540278053224e0fc21bcc5751dc907662a3804504160de40ec8da7007212e421f8ac283b303d454284ab01ea07641bc81830ca60ea49468a7a8753139438583a925161ff454c43a98ce61f243e787d10f1a1d343a1878507522caa255c0f5041629f41bc820b008a151c6d384b909564a2a25cc70f096f08cc3de86a9287e174a255c66f06f2)))) (q (q (ReplayFast.packedGroup 6 0x13e0048bcb07ee06ec5ff403187ee2ffc0278bf900122f2c0188c0103772d8c329820b17be19cc3e785490089013e01880ff180100c693f804f17f21a3c5fb8c0303762ff45b1865900122f2c1fb8bff087a111c0188374888f013c5fc868f17ee300c0dd8bfd16c619640048bcb07ee2ffc21e8bf509d23f5c18fc5d700263f82018c7eb28ca2eb401841bb96c619640048bcb07ee2ffc21e85352736176c79e86e109ca13b45fa83c121da2fca027c00917960fdc5ff868f17ee10f42cb8b63180619640278bfd27921bb42768bad17722fca027c3f70b2e1984004804f26e6496c84d8ae1064229fc02f8ad113620c7c5c6404f8a722c842c5400987ee2ffc00481bb1802300c22385d70bb617845fe8bfb0a76007c140804e888f06ec600800900422fcc601868f17ee0fdc5ff92e70fc61a9492f836717bd06ee00480ff808a2b8418d8b8d088e49fa004cbf9001230040228c0301fe2fec1fb8bff16c6194c33987cf0d4a2b841908a7f06362e3411981fb268503fe1fb8bff16c6194c33987cf0f3a29c450e400996c6300c32c8bf907ee2ffc50e800917f61a3c5fb859f0cc203fc57084b103e62e3493f8ded03760e54818858326f251c48b38bc106262fd40af8bfd089225bc68c41bb98060fdc5ff8bf717e613b45638bfd0a7e393488689010bfe315c2eb850f1e9a10b47eb40ff98061a3c5fb859f16c6254c07f8bf309da03dc7b08de11c4503fe2cf868f072a06ec07f838386723cda07fc6610e4238e4a0f80ff097e121c874823d20b506ee3308329175a1c8471c8315062603fc25f90c9037623ac874400997f20e945b183f717fe2b8450e82af0cba080c00481f3167a40a41c1878b094a37022ddc01317f90fde93f869118062fdc1fb84e509d22fd4570831b171a1b2c6ec43f78d1a300460183f707121f6c2eb9447065210347f045b99fc2111e47f8dec87ef2b841fb8bfd1fc242e495843f79fc2300c570844717f214d434683f71c823002223c5b50b2a2ee43468c01001e01121fbc1f314390f4ea528ac485bf0f4c6b141098d220922067c00f0cee1f243ae80cf0cee1f2496d878d0642154490282ed259627ea007c00f0642042429c8669056a192444380610cee1f243ae80cf94fe3f3c54040618cd214e408482b504ca003c067805f056a192423886770f921d7403080d1249e0ca416f919d0fb613d485f42df892a297a15bc32313b508de1918446819f19a408482b5019e43520d3c23328f24bf45688bab1fd1042600788650cee1f243ae831b1fc23f3c5c740cf8a720d741b4800f0cee1f2418d875d049a069c6c88471092a2e345fa8bf325d2300a007c865001d008e3ca9408801f008c0078f228047033c33793a0801f008c1b3866f0606033c57385390cd219dc3e887850ab2003c4bf805f26462bfc16c800b059e05148cb81c3034e2cdc2904023819e2b9c29c86690cee1f243ae82b7046e2bbc2ca81091eee4fdc360802305be0992084c677019e2b9c3e4875d056e08dc57785390b2a17ec33487c71ef22bb41fb905f263e0ca42eb80230daa162c84d810924a216ea1fbc6770f921d743378b09092a11c432482b51b2200044d442378fa21e143e786a507ee2bf411b936115d90fde27688e90a9a2bea11bc7a915f9033e29c86690cee1f3c35287c90eba19bc34880cf06522bbc2dc85990b9a20dc11b85f105a60fdc48842378cee1f243ae8691019e0ca42e085cd0f8e3de45c28237056e500c80545cd8b9a2bba2e0c691019e2bbc19485c100be178c5768eed2339178e02f8ad11bf1170606783290d2216e42cc85c115de14e433486770f9e1a942f188370be3263c7be85d7140e4e8c53445e395de4d6c57645c1819e0b4c34885b90b322bbc33783290a7219a42e083f712222bb4776897a8b830b4c172869100be2bfc2e0800b052231cc13045c1829222fc49e45b9819e14e433485590b7217044bf932305a63c8a2e0c0cf0b7217022e6caed1dda0ada2e0c669260e0b7c86a45b9819e0ca429c86690cee1f243ae932b05a6162c2eb833b056d16a6181932a819f19dc3e4875d019e0adc3488aef0f8e3de43b785a9161225b458d45a98b522d3c58545a989ea4ca47678cc31ed90ade5938fcf1631033e29c80cf0cd2161411bc5390cd219dc3e786a504ca0adc594835d0d222bbc6fc82371d221d5439f423795da506494588e115bd033e29c8669019e08dc02f8df90b0b0ad41324237819e0836976881d2811033e067940315e5033e57983670d222bbc29c86690cee1f1c7bc933907122bb42eb912b003e218410680cf046e004c6fc42378cee1f1c7bc933915da0e242eb801f154a08da067c05f046e0ad406745818cde09222b1c72f0a01009e01385b884e7009c139451d804e2012135c02704d5144e013943c89ff009c27f450d804e1eda283c02712f101ce01380728a03009c36444d3804e406a260cc4916862a421fbc1f90b664b7c2b78d2f056a19a43248575277215ec00d80d127f60fdc148806f22310fde0ac82b51f9644ac1fb884a894f076c73b44999c023962248c85915ed106e0f9871d0c6e18e42a7924d09310fd624391f885d30ba462443f1994e4c121f6d123072a510c6c543e781b6475a1f0d2f115050f6643b868d0b590f4e77f821d1d8d0d5e1a783570b25032e16880cb2149) (q (ReplayFast.packedGroup 6 0xe945a58241014a1a541d8809d0cd2003c9958aff08ba00f40ae82d5028a04848f08b1e814b04bc04ec045013900fe008868d1696243c1ae8a4512e2057c18c822f13fe50ec348803f00ee0cdc2a2809d85f6333201fd43b093616a2008c02900aa0d742ac8691002225c44ff8a4502be0c641178257032606543ec81b301c242049af942c802300a402a835d06ce2d2c348809d0022329c9ef83a300da2d2419f8169148a1a340bf4011969625c401f868d002100fe0b590b68023015404e8335066e42044b882b50052156401f863b0c92034436680110c5900fe01480550ab20da4348836700120cd419b9081056a0e945a5824105ce029405982a1284241e4310810508560ec413e803e81670a8c8c440a585ae192c15a844304a6095c31685d725fe0c7c082838706460e1204ec02906ba15644f78b511a720f1c4b88a45045e094c34680d102ca1924840866d0c5a0bac008d2ff0021015631e853d00aa027429c8645062608bc10880a50d1a48da052c0451a72117204ec64500aa027418a405580aa021403d864316961a4434684db014a1074059800103ba00a43488f6111720e1411b82b68167190c26d80290d220d9c059803d1ec102ce2aa8158814b190c5a584db0d1a015404286450a7200a405293dd08320d9c4b8862d01661b340af923700e219da059c5390d22056461e803d01650296346807b085618ac228844d0002155474740558c8a14e431e8643169600a43489401275e1a3426d817f0d8a18b402a8fbf014a15541304055808a01520bfd40100ee0cdc2a2805599fe01520b3c21305f6011475b8c3d01a6059c5ae41718b92135a029c2fb008a014a014c5570051059e1018a2c81a72b341018a04818f07341288b4a80a73adc0298a2c80e31f1c7bc87c90f4251ac8ce933321c500a6014807101a6017c2d086910aa60d841b58b11148a04140b380ef01da031c56b80c1062a05c422b814a82e33fb4077416780e200a41b08a4516220dac2d080d3152a017c348810502ce0c0c0ae8c8b1baa2494730915f12a6528418e892082cf1a44014805f00e2034c1b08a45020a2c440e6816723b205120b3c6910052017c03880d306c229140828b110b420c6418a801b045e2af417d8529028504164fb908b1be607748068d7281a70a844cf40718f2a00a2029cc3d04062dca014c5a102b2168c91b40118bae0b0c34882410c3237e418282b502fe124c0bc8363110e1a34287801b232e0c0c05a810501c637fc772926d02420da41b580d3080217d4845841d0092462403681710052004450c8a3702ce354c3618a290a0e206402980711c061434758417f9bf21a3418182cb23122e140bf8dff211e25c41a2417f9bf218643468303059601b430f8691010a422c004817f12e205bc0768049213a493a0bfc429084e17e42eb869120ae3f341df813f02fe0c7c32d824b091905fe1918ae7070a05fc6b4431f939a12543ad87631ef21f4433b92e113cd0b2e30f82b50d22443c0828dff06ce422c211804907fe095c44a814482e705cc2028d3c850b4254119837d216102760af89710ff1013e29c82b505620182004cae107ee2ffc00481a7180219dc3e786a50586221418d8fe11806013c993861106760e24134809d080e06b407f404fa4fe013c5fd83f717fe175c2ed85ba834f37b493f81a707ee2ffc142836717f2300c66f8dc317f90a165ef8c0307ee2ffc0d3868f17ee10dc50e800905962ff4526933717e60a145fa42cb809e2fec0d3859f1f56002493f853f05962fcc89182cf05a612c48848b8c8597300c1fb8bff009e2fec3478bf7086e49fc18f8dfa834f28740048bcb034e0bdc4a9803b009606ee33f8d62834f1a3c0278bfb0012300c7f0927f056a0fdc5708bff143a2f2c3348bf7034e2fe40f9887d17fa14fc89792fd0c9203448fa801a834f013c5d88bfa809f49fc1fb8bff034e17645fe804f0b722fe20d3cfe124fe002415a81bb1802199460183f7009e2fe45ff82cb23a61f7c3f087a10f1e069c5fe83971659069e29d81a6872f0a340278bf90376300460183f70ab600245ff85b5168e148c113825d143a104410e8397052235921cbced70b4a3cac6b542cb80120ad4194910917fa0e5c13482ca872f0fdc5ff8009056a2cb460142cb80120b0c18283f717fe300c15a832922122ff429b8313044e16fc3d287e3227206b4198872f0f421ec44428611052b027420385008377300c00482c307ee2ffc442867706761f3c19486a51fc20c1415a81bb14fe4424189892317f906ee91481ad14ee4c941348295080e03fe2b18330809f300c1fb8bff0a8e156c07f804f072e287207fc3f717fe19542f091d3161e2872027c3f717fe178402780ff0c21013e1fb8bff0bc2013c30980ff8f621e345708b3d1439013e20381ad00120b0c4428269013a140439784b1066100260278c010d1e0fdc5ff8b6300622fec32e800917962fdc21e8fe101fe2fcc0dd84e519de300a07fc00917960fdc5ff8bf7087a03fc5fc803117f6265460141bb9bda00245e583f717fe2fdc21e803117f646e45fa8c0309d23ed207fc03117f62d8c07f8203143903fe07f8bdf00622fec0048bcb07ee2ffc60183cb0f661e3c3928b630cba10d467784e50bc24f2c2b2856917e618dc1bb91d1059503fe93f805f1bd9013e02780ff17f1) (ReplayFast.packedGroup 6 0x8cc0b38ca904ba2f642eb820786522122097c15d17aa051c01885972722051c5d8894f028e00c42cb82090cca012c10393070e1a143c2ae82d91c4235840978127094d081e0188539129907c65e981f10c1a3854231412f828e14e402f909b226a4614103812e8413051c104803102de0c241a2928a841321b45e98a1915ba2f744d693b92516240413e820917ad00c6018886e817f14e43308363215a0a22018c16f047a00c405f930b17a502fe945816f047a00c45af8add055e2f7432c8bd1028e1a345ec80bf17ae08e429a85db008e2f34276947d24561f7c1e086fd0fa6224205fc16f047a00c456e8b5f17a214fc05f8bcf2626011c5e092fd179a191c1e08ff10ed2253a11ecadd16be2f445ee816f251608f45e99313055e196412982510f4609f45e784750d3a1e2c94d854e84fb051c346890117b2292c5eb42538cb24c4c128878721124a6c91342518a6214d45eb890100264bf45e785d7078249ea125ccdf17ad08f6945849315ba2f7498981470d1a2f6402f88ff044644d48ab93e282ff4a6c5e9416f97aa0576437816902de05740bf8bd682bb051c347815c84771e8c11bc4752111088e5eb8bcf17a24cdc5e4415d82d211945ec815d028e05bc2ad816909de148c78f867f1ebd05fe5ec8bdd2772017c66f8bd282df05bc5ee417191fe01420b7c16917b217849dc816f1d3e1f7c945886f0f1a23fc5e9917f23d20c1a0b7d3b906524a2c88487bd05721c3a0b4c68d028d05765e4843717a1051e5ed86770f8e3de43e4878d27722f74437815d251608cc47f8bd3028e32a40b3832927f218bc0f6854a828f21bc0ae93b9251623fc5ed814708bd059e0318ca9056a3efc0b0d12f28f2057c379415d97b6057433b87c90f1a40245eb415d97ae21bc9458bdb0cee1f3c352816717b605740b08bd300222f64635805f18aa10dc463861109de05a45e6800f268a3fd47e9948d184105a629c8175008e088c7cb8667009e00641cc8677218a0484567416797b605740b08bd300222f6402f815903da28640ba9001273a176c0f587c90f9e0a5c19d83890e2e1dbc3d086a50652139499f8c590d96101c386804708de059462788bd18a2319c62f90611f124d8c156823b058105962488ae682c321ec3fd415d97a62f6c022886f17b619dc3e38f7917ae1a445ec8a1917ba4a2c326916903d60ad41948bd518b2418400741498bb605220a6c23302c105263d187e12549014e3fa8052828f2f4c0a1c69103b1044e1528e86821f07e4499410586362d6206bcad114d903463ad869e819b228c50c40c59ea23d842638e4a8167194c32789a51595029684d83a880ab335c9b78bf680a7004417f403f802200a401f80530106070402a868d07720ac412c8539042101760088df880a71a44029803f00521a4402e853907360fd428a405d8d2200a4008803f0d1a02cc28a8173014a01746c18aa104b102ce0438b15042209641dc40a5807e00a402e80a50422479477280790c5a4a648c4845514250296348805d0cd600fc008802904b22c542e4899b19ea1f748c4862d1e5a0d8422a90d31d4501760088166807f00fc02ac69100a7143c008868d02e637e201fc0110d1a00fc17d8d91000237e201fc029007e1a34322855900221a44029800100aa0aec88784c501da0434753805d05d607044cd817080bb002c0a1908b1bb6290a02ac107018a051a029c02912e2010c08380c502910046008803f80521a345d140118022014c01f8055014a191415c897100b90296348823d09fa21cc21284292592295a02ac02917720292029c68d00a63e340b9891880a700a4029868d036a1a4402a8fb30a2a0774212800100860efa02ac053036a00a4348850b02e61b140ee862d17724bfa029c1b50d22215c28781dd0d1a05ca01fc0110d2200fc287805312e20ae4247816b047a29e2029c0110d2200fc28781cd10ae11dc014857900a6063421493e30c5a13847ce816b00aa191431e8f2c80ab05ac00d83631f52488c0a6919505ba1612029c6910a1e15e499d8f9e807f0044014868d007e010c1488f9d00aa014c12e82fb084a12cc5dc908f137a18b2029c02907520044346804300aa011417d8049187a4bfc4a2403f807e00a4346801100aa0bec756945b0296053414f805306c634f47d440558052015201fc0290d1a004401f82fb00ab0ad43358e3b26ca0ac45dc8cf5066a04343218029162e2cd40879081284218b201fcb07008a28b2008c011007e0ad415886430a7a006c089871a807f0044014803f1772084a029c529078d00fe014801117721a34029401180520154008805d007e4c1c3308669201d00fe014803f0d1a403a01fc011005201545a582b5007e02cc7d082d71e4502ce15a80290036033418c80d101650336014855900360cd419b82571de23f3444380b388ae3c8a01fc2b50052004402a855916961a44927868d06260004117825304ae00fc059801b018605947788e2d1f9902ce00c897f141605ba02ec05d014b084c04ec2b514ad0176014805d202e0a041898b51068e160a02ec0290ab2002c34882b50cd2003c8cb8865068a1a649fd80d1019a017c18a90430d1a052406b401186ba004402e89ef16a225c452280d123ce465c140405d9ef6410c9954011802200fe961805c802300fc014805500221a34348836906ce))) (q (ReplayFast.packedGroup 6 0x47411193450ce21f243c680fc844733641b7940d0cce1a4475c411d81ee1c2c71680e70cde0c0407280450972221c07286f3008e0aec324866d0e1e3c8c2b585ce81fb25f42a840f781fa2dac0f880f71812011c96d40f796d6194c01880f7184619d43e387670f921dbc0f880fd008a04744ad80e7044602ac68394848447139c23d8f6f200e1c9c1e08c2f1eee30ca08ec4a10cde048418088f881ef4b6c07e8b6b03e219bc02384390d22302408e830112b603dc14e40fd8cde01145fc832b25b65214480822301fa02aa128c9010155088e8008b7e840f05c40fc41fd87ba418a0bfc7eb108d04369b989d881eb00c40528465213632b2055c0f5054620cc0bf851b015603d4346810d08ca017c9db410d815600c407a817f0d1a307421e810d16ce28847ab85971832080c1098ebe82ff07f407a80ab006205fc60e843d054507f607a82b3182e30848bb8c1b0c1a288457281f3063634d45c8828d040e069e0fd8510821b07f460c8ae501ea2884086895704a2305416581a70912305c1118c20859704340fe8ae510660b2c51080ab0062255c01d8c19180a0e040258d55095e358a165c0471675088e07a868d183a02ac018883306422a0c02f8be307961d041d5410d81ea1a3c60a82f703fa306433280ab00621a3460e843d0596088c0868c21126e178478c84e50c163c92111c0f50d1e30543468c1d03fa3064055822300610b2e055803101ea21dc111c223180907f607a81fd182e165c9c880f50596069c0fe8c17015600c451085390b2e2b9433289570076036c025901d1a2d0b2e07a81fd182e1a3460e80ab006228842cb836b0d1e4e442328c8912ae00ec0258d5e83fb03d415980f503fa0a8e3478c1483fb03d4610851b03fa4cbc28782a305ee3c82151ca21015600c44ab803b009635820feca210c1a03d4610854701562b94018883303e621f460d82a3034e11fc02381fd13a22e0466c941f054a081c1688e86854702ac0188c2115ca07cc43e8c1b0c1a20cc3e1831b051a081c5c8818b82ce51da055c0f510660a8c055818b1832167c1ca90dd27222b9475181a712ae036c0758de2831703d4151868d183a0b9c60b8a211842223c25086550bc2494c58791d3035a062c5f1883d101a1e34203843b086e1ec446e84fe831720cc07a82e7182e02ac5108c210d1a30743568a830bc2195458791d30652337c1658c1a815703d43468c1d05ce305c610888f16ce4edc12080ab183217840c540aba76e20cc175806901ea0a8c1738c1718421a3460e859f19be306c29f91230156083a175c0f505461a3460e82e7182e094460a8be3086e30844068c190b3e45dc60d853f1a9e448c2ff820e85cf03d401082a381ea0a8c1b48c21180a069c1288c1518f203d43468c1d1842175c2f085db1832306c1b38fd123090a8e12882a285671a3460e42a3982e3084151904b18090a8e610850f01ea1a3460e8a2124a63d842cf8c18838f0cc40e3872f0a25094634780f48357417482f417f8d1a03d20a1c16727f103d66108143106605fc60f80f5008a06ac1208251182d06ae0a18c1705660a8c0bf8c1f01ea0114419805f209a23fc29d82fb03562d6c5089201139e3ada159c2a30286307c07a804502fe20cc60b8b6700be413451081ab05663062151c143183e03d4022817f106609445554143983e03d40a1817e81eb4bac3a2817f150603d42da801105450b760348b49056a333c778921302b60cdc94842a3982e03d460f86770f821f2207ac2a3155a20cc1518c1f02fe1a441288a8301ea305a151c2a3183e05fc4198047183630143488c150d560ca4165cae519521fda151c2a3183e305c15bd05100110a8e0bf88330e8a09f647f801082ff05fc60d8c21183a307c0bf80450cee1f1c7bc87cf0d4a0b0c326939d267245a499f8ae5063609a40d6888f06621cbc14a417f8546307460b82cb040e307c13e93f10ce630843e7879d16ce288453882b70bae0cec8f98329172207ec0bf42cb983e4fc48da85d70492308453b82b79832004c3a2427d84fa305c151c833276e23fc3a2427d8a8e092413e82a30a8e0adc2d986931066151c21c8ba2856f09f441990dd0547307c33b87c9054607cc57242a393fa0cbc51c427d95ca151c1248c1f0cee1f1c7bc87c90f1a1fdc2a58233195213ec610425382ce07ec9fc42518a763682125c2b51f7e0c4c18a823502b60222122c435006108f6288823327f2222c9808e12844717bc6104209877e50b41c58372840f0f8460e41f185860bc20bfc04504660c5c44593f9042e2e720b7ccdf048905a65fb892115cd05766ce8caa828f212c0184007800e0882097c0ad03b902ae1188cb504b900c60a3868f15ba05745ea803102de081c055812f02fe05a45ec822303e105fe5e88031028e2f745e784e9025e0c8453d8179179a1a340bf416f97a204bc01881470b362f741048bcf09d205fc0b793b8844721bc9458179277d05fe0558bd317b205fc0188bdd0cae2b1c5eb93b910de08f49454207910e04ba055c12f028e00c429c8363015609320bfc14703da351c0bf416f82f22f32097cbd117ba08245e7886f02de05a45ec812f27710236274808c825f04bc5e982090496088a0b7c1470d1a21bc27493b902de081c2eb80132515081e018928b17b208cc6548167040e097211ec53f221a) (q (ReplayFast.packedGroup 6 0x8f62409024845700344ba41498c9a0522040d083214e0982006c2b70102003433b87c90f1a40241998e0921c1082e15a93011332116c87c8692810319dc3e4837d010205447748151010208f46fc4081810205442a3822b04160cac4a086b6841719bc11583030102082c0a881791c120d7c025835d053e0dfc0a390771e450dfe1d08fb71eed0d7634881db20fa1c0a115c081041605441ae82a106fe37e485c8233170608ac4f28f1107a217d4226842a86ff1adc31580e1257d0d760a880350a2237e2056c23305e1020633b87c9001a250c90780810cee1f240a8866f015a0d741bec1ed12850d7603486b71ed502b60a880810cde0384056869308a64afa056c455257d02061b2800d041619dc3e4875d02a20d7404080ad01aa48bc0f68815006a08bc1b7924f1cd20cdc45280091df20f3c7f780aa86df057c07540ad856a0d9403486770f921dbc8c581952292053c0ad80ab06de02b40048ab903be384422593ec86df056c0af8449242502061b2800d0cee1f241378081245e0d6606d800881030d741b2800d06360dbc32691bd04de07cc0408a0f20ca0d64055436f801a19dc3e4835d063609bc1b2875d176a036c9f58fef237a02ac5e2835986b20f5c638435d86ca0cae00687ab01de19bc1818dd4810307cc50a400d84160034195815106ba2b9c040919c868b02ac57386770f921dbc1a2808181020ca46548df8868b2c9c245834486571a44006835d04160cac6fc400d86ba19dc3e4878d02a200343488ee903da1542006c15106ba01a410586770f9219bc573836f01021a4c19488bb195238247f0800d26de11c405586ff1b2d0dbe0a8835d0cee1f241b780ab26de382458c436f8cde0f5c03483ff0d26187c3a3435d8cee1f243c6900915d90d164d08adb1d0a2c9a195caef0cee1f3c35287c90f1a054411982b526024aa418c87eb13ca3dd459788390a62152c0f6825b051a184c552919c810319dc3e38f790676402c82485d701010c9626d80aa863f1a6c05541098cde04220a8c1511656400497685470cde1f243c6883d25ea32dc124431d8d224e22184c1ed237d020604080aa860f46e4055415d995632040ae861a8603498c05542ff818e0b72064c15f0a11005e5ff80c906d20bac00b8f710d1e34c200bc887056a005c349866525ee0dac38a8f2c802f0ad41758a57110e005c17f855525ed0bfe351850f0a4616c49ee926b1875032617582b51456295c064826106d20a4416d40c985e208bc1b182eb110e005c87890270d9e0e8c064836906d600c41f1868f1f3e444c35186170cfe1b0a064c2eb05e208bc36782b514ae0dac515815906d216c406442f1a602385a175c2b5110e465a165c68d08c909467f892ec844b04fc02540bf9f420dba032c16f0d1a508c571831b171e02fc6048225181a303c0328be1143e43ec3c5879f1826176c52587ff01550896112816f0d1e301c24b8b8f04662b8c05f8c09181e08940328be1143e4a9c128828d0f62517205fc225017e508c47f8ac0817f508c6068c0f00ca2f841658c07017e259c0559337182502fe560806517c2303c1658c07086e30340b78031017e302c29b837f0bb22efc3d886e101561e841e085bf05cf089c3dc40bf868a02fc84d943080cb08940328c0900be508a032ca1f15c6304c0b7831b06420c8c1288b8f150226cc3d880690d1e1a346038c0f19be0194606932f046651dc929828d1816184c2eb904485971a3c0b7cc1102de2554a1186dd18220b2c6048ae30012304c20a90008597304c50f857f15020aee5718c1106360c8c5c789b304fa23fc6078c0d008a07ac0078c0a84a31e341288b3d181505be1658c0905760ada032c1cd00ca303c0b78c0c85770b2c15d8c0885970b9c571942306362e3c0078c0b15c619dc3e38f790f921e841908a8111fe0b2c60642e785d630241738ae285d74d1415d8e2700110aee33782ba85cf01ac49781ed16ca0da423c800885770aec57142cba4ea304a15dcc110596303433b87c90f1a0aec8db42cb9822221ca1183211502127c06a80e50c660c6c37981ed171e24043bc42518596301c0f9831b171e1dbc3c691b70642303454082330a7e1754609883f078218d4191921704a226ca165c2cb0d1e3042165c1f306362e3c3c68547236e0c846068a81217208cc0098c0f13da175c8da828d254d0aee0f98a1e85674c3426542a3859e1fc214ec6430ae108ae654823317061bc466e42238e7202aa0f0c0db023b4fac8eb40b38062059419189c913962782035c0fd000a155c5cb4005808a01ac05580fd02b22924002805f03c249fa035c0fd0a760564002805f00ca0f5c416400581fa00140228df90a7629240ac836115a252741f7854d20020c943e48f970eba01ac08e4005808a03f433780050052403a002c0fd000a08ac2ca866f000202cc33887c90eba088c055896d2939088e07e82230cde00040e6896a8457135407e422381fa19bc002815903f200041428df8800b03f4002886b0089001607e822303f20012111c0fd0cde00040298df8823b25b405540fd81ee1c2c07e811d0416387ca0c866f006203dc38580fd03b2047469b820b1c3e0ce41808fc300963c246a692dd007608aa08ec0f704160dd207ec0ab01fa00244b687630fa240047b98b7481fb03dc0ec870b0cde38b407383010416) (ReplayFast.packedGroup 6 0x343379485152e004c654823302ce227c3e2820b0a5d003e1388ce119cd001600b853f000a003c6db80711bce006a038c005001e1d9432382b516520e647708061806200e4337804b04de0c0c69440458cd203d486a82cf0149001633782fb1dba515c00240438032251a00bc0430cde005c04d804515b2004402f941912ea339c7ec904d1fc24cb40b980aa808b010c00b809b00ba2b62021d23f002f010c02280170136013e02f919c808b005c04d804500860184027941880c3018400b86910cee1f243d08c45189230fc90a8b47233a50641e082e680c3011404d80170d2201840078bf1015619dc3e487a1189230fc9c68c4480c3010c00b919d002e026c3379419056a013c94c80f901c20b82021cb2b002f010c00b92ec8087005c6fc80450136005c80082b5009e01c200bc64d01361a4401c80ff02b207b40a98045008600c40308aef2912005c1f3804520021f243ae896d1f9e02ac4b084eb00c90186022806120021f3c35281eb11c22fa456f804f10f1018602290010f9e1a94576831b17d60f2c61c8b99009f0bac027404381361a4402280ff02b219bc030842d0086003c04b86d120021f3c3528430812f19bc04d80ff02b2011404b80438aae010a04bc09b01fe05640f6869102a62bbc18d806108c2113c02290010f9219bc0078b9b0a46005c15a8fbf0a4e0474189885101aa095c7b5830280c3054c04d869106d2011407f815903da1934030809715de0c6c0c78b9b002e0f9c4b0418f95de40043e4876f0eba19f40ea84e50712328c08e8d0901aa02ac9319488812f026c0a980450d220da4030818f0136054c022869106d2018429184e5012d063e80087c71ef20e2499c90e4812f19bc33e852f0606214404b84d08087063c6c88043060607548d5929880c301842cc866913224dc20a9c09b0d2200e418e8153034a450c2eb8045035a472c00741ada18243948a141a59516054c18e809b20021f3c352803903d64cfc21680451512003c2cc804326e1054e07f831d20021f3c35280390062054c54588e114f903fe01c81a501fe054e860935c81ff069404d805f02a600e480087c71ef203fc99c93b481ff06b402282c3015613e427b8843273a210452c8297051e0c6c07f41ada0021f1c7bc864d22d2210a0d2c09b0d221b9a0a9c20d013704d40068c370c9a026c02286770f8e3de43e786a50586003401c8c31113230cc9ce933f22d24ce414781ad052a1cbc198800d2905026e348809a82a3003496d409b808a054c04d8151034a19dc15a87c71ef2087c0ec80ab0ac2058c194913123dd087e0068c3683b31f2c00684e925d2464c75a81d9008e32141e18cc683b332841e18c7e834b011415a82fe82a70034a404151801a308a09ac00d152d026e006948480733af409a8b23007223fc04d898a826b2c8c01c80110fde04d204dc039164604d40a882410136054c0bf8011200228ac3e787c70d4a3de40d2925f03b2087c28e882b06ca20ba10fca3b06ca28ca0ecc13503b213b40a88b230072054c0bf80111456026c018843d0da228ec51f817900d506960a88b230072054c0bf80111456026c25485db03490766591803902a2054c0bf90010f8e3de40088a2b01360e2499c84a9034b28ec1b482eb00d5054e04d803902a219345918135015613a40a98011071228ac2ed872703b228ea0a9c0ab09d250a4a34409b8072054459181352002026c29d817f0445026e0a98039013605640f6813520021f443c287cf0d4a05443268b23002228ac0d2883b15da28cc1f3826a834b193409a90010f8e3de40a88b230072004451584f101361f3c352824126c24ce499f9169273a20ac279844104d2134a0a9c039013604d480087cf0d4a0544591832302a627e4055884700222bb49b08a2a813704d480087c71ef21f3c352815104822c8c04d8323103e054c05581cd0fd628ac28e8aec82a740043e887850f921dbc3ae8cba813700e40a8805f026a40043e887850f8e3de43e4876f0eba2c8c182880f02a602ac2748dad29161ac476d8ff722a6402c2079041034a09dc04d807282a700e40a8805f101e40043e38f790f9e1a941208b23039a1fac515851d1311054659181350a3605440a980ab100626020a9cb3f026a13a40a8934d00722c8c182851b20023b6c3ed83890f921f4420483290bae09dc3b7878522a6026c0cf821f07821324266847d02a64104039882f1caa203a10fc36b225608e44c341d986d200c20a8c03903f205620a4cfd5015504d66a28985001a2894511869114563af41208b2311fe19dc3e38f790f9e1a944118a2f0a3a28a201cca25001b0adc44382b70a8e00341bd80fc804f096c3da825e801b27ac15b849f026a05440a4800d173a050c15b86770f9e1a9401385470cde039c18180391e46076479a8ce71a922c8c56181f3043e32dca2e8aee83b343747e141498cee0df43e44135974e19da013c22b001a009c09a80450cee0ad43e581d902922fc20ecc00d17d604d600682b70a8e19bc0a8804d17c2054415b8651026a1c2c4ee84b6826b05442a38253001a0c245ce4027856e00340a8822b004e1c2c5ce867702f207b43e4878d236e2fb43488bf117c22fac5f28c4d1951009e0068bed056e0544023822b001a1a4465b81d917ca01945f88be9056a4c7c11e85e917ca21fc0558135004d))))) (q (q (q (ReplayFast.packedGroup 6 0x17412c853501ee041407e8065055e0574055820d154d05760b1832680e308c402e80ff04b214d40ae8047056a08f4055803d08f601c407b811d041a195c7de90d10ee20af441a4071815603fc125807102a21dcc3ba865707861e943f28689231e170a0aec04702dd0176826805c800b00140ae4259800a30d2069c00501a5095e002896284a7001432f424b800a1b1a124c005187908d60028a36846300145a9422b800a375a111c0051801087e0028a8e841b0014773420b800a1aea01ec005007907f6002829883e3001455a41eb800a2ce20f0c00515f107660028444835b001496f41a5800a41d20c7c005246d06160028cc482ff00146154173800a311a0acc0051901054e0028b7882a300145824135800a321a08ec00517dd043e0028c92821300146474105800a2bc207fc005188503f60028b7281f3001467940f7800a312a07ac0051929033e0028cd4814b001467b409b800a2e1a04bc005196501c60028b5680d700145164061800a32ba028c8c3011100e61879136802f38fc79c84c71e5d003e66580aa801b12040554005800a0034028800e800b00140288fe0801f0da47b88060800b026c03886770f8e3de43e786a5001a01ac007805f002e0144002803915be2b0ca0c922909ca1cfca01829d012d00e633b87c9001a003c035805f02b207b4028803903c209ba01cc05100e219dc3e48717001e0034035805f02b207b400b8a9d04ae026c30680390cde3dac06a80e105821f9ca0c82ad25320aea04dc05101361a44a44409b80e219dc3e4875d002e003429d800f0cde026c57780010b4636444b8842f0c9225b479180ab24ee093a04dc06b001a01c433b87c900a2003c02f815903da1d7400b853b0cde0c6c0f0826f01362f1c0008d9112e20ac493b8bb6813701c433b87c900d60034028800f00be05640f68ce7023a03540f0826f002e14ec39c80ab1a7e1cfc27281fd0712145c2eb88b680e3005c006853b000a480433782fb1d6e00e4038820300a204141e9407180d60034002800f00be056433782fb00a20ce47b485571e1100360068051290901aea048051801e005c028806b125e23fc0fc406b82a201ac0078017046601c40d3829f1c1a24040a68645160501c63378005001a16ac035821300720bec617920b16d501ae00b8005001e054415a823302ce44bc98092a928ee057c03586c50bea220202ac4e917ed0146007801700a203f4129805480d71bcc41c405580a203f415a866f000a16bc01c81ff00d618f452b80551526096417a891d0272366a02ac05101fa0014007801700d6190c33785af00aa3f6c37987571745015602a801700d6150c321800f00a203f433782490d2219dc3e4876f056a001400685d31e220c641e0814f02c6188c90f80ab109a133202ac06b0c7a190c02880fd056a175c9a0832900a901ae007801700a203f433782490d2219dc3e4876f056a00142d7800d00d6173c2e883c1056201c47ed80a5175e006c5d1809b073d029602880fd056a19bc00285af001e005c0068dbf07b647d43ee884d05ae3c9a038d315062a02ac42692ac80d7003c00b805101fa19bc124869103fe0ad400285af001a175c2fa824b00aa0ca498a8c591f66379c426838905da3aa202ac00d067630da028c00f000a005c33788ff0002043a007c005002e19bc9768135001e01445c2807080a3269c02a400f826a0d9c09a92ed000a19bc00780290b61003e00b813525da0014007869100a1003e00b8135221601ac3cb8017026a0dac00286770f921d7429d8abf00aa003c4e28f4680ab01540068ae8812f44e41e584e5131a00c202ac01725da015404b86910052442c6fc8b8502fe1e5c1a24097802e4bb4002805180a237e202ac00d00aa37e400b92ed000a19bc038c05300a101560f88ac8801f25b424a80ab08e234b2002c00500aa042402a8005001a003c07b801700e228242c0407180aa00140ff8005001a015404b800f01ee005c5ce80710df217cc551859d05021b04a33863f204a2982038c05500e1026e1e083d70156213464d4097801a001404b805514c1025e00b8097177a0154002800d001e03dc01c866f03fe0bec12486f90be6167422a82810c5a330477940978a7e01e404182351159015600b80a50a7e42e41198055000a07ea02ac027002d003e00782b50149003e002800f0b02003c04d8005002e1a44334853f0c923ddc1e084710cee1f243b7800d019e428402a80aa80e300142c0400f800a005c00780f5012e01c207ac0170a7e19a4052864928f24bf407f8a9e814b00340029484801f005c04d853f0cd219242388677000a003c07a80a501fe03e467340ffa5fa08cc5d540f98136001400680f909da2b4a07cc005001a2f0a052c017001e001433b853f0cd21924238809b001a03d405284d9225e5212052c7d10f0a1f1c7bc800d014903d63e887850f8e3de43e4876f001a02ac42684c9078202967bb90f50bae20246758c9111d233e202ac84d0991003e00b809b0a7e19a43248005001e121472b400f8a7e19a432484710cee1f443c287c90ede00340078fa1014a02ac42680551f5e0aca052c53f04c9003e006853f0cd219242388677001e1fac4dc400f801a09c4055884d030a003a04dc0170a7e0ac2007c7c71ef21f243b7800d001d025e29f8079010608c44564071977a) (ReplayFast.packedGroup 6 0x89c1898105007a0ad4111823701f907c6274800121721ef42068ca904920f042eb834324f244720c2c3c3223a4a549b18185008e2fda0e6c0f5039a025a07cc233006618442eb8880814b01c4349408991fe017c13e8089046a216c07b80ff014a09240fe80550239029608e80ff04460f0c07c80a502e646344c140f9878608fc105820d03e213a407c4235811209f447f80ff00be08f411a424b82e6176c07b423d823a05cc07b931d00ca08fc12281f0846b022413e88ff01fe017c026c24903fa047429b80f7174a0134032809f0011080618c831703820aaa044c27d11fe03fc097820109ca1a4c09d81430a56064c0318089045e00cc18c83170036191c3208713050e05841e08357049247ec07b420da19e441c9dd40558786013402a91fa841311d41114201825e054e063800f01560d5400d40c7825e058a038c68d00022acc03880691692054c0638b4b0572188c95f889b1cd1054e0348b4900be3bc41ff808502b611540ca8e6918ae2502038c68d00022acc038415180d204bc0ca8e6903aa14ac24e80aa823305440a980f5023204d20f8d3bb10524cfa0f7c1090649078608785db01e9077e6b38b011a4d000e001913283b30be443b41a5801a127a093ce7b1c4a049c6b240a5834a029427380ce83a705740b141cd88ea42f2018c3a7006100ee01d8030835710f4018418d870200c20c5c4c30a3105be261851482d7130c1f240ab89ba02aa0b1c4df0155058627080aa82bb0f5c055414d87be02aa0a1c503015504ee28280aa826305ac055412f82c602aa086c48f0155042624380aa81a7020c55840a7821a084a051c66727dd028609b896881231eb4177406b954a37e202ec6b727c9016e216935880a723a43bf877d0eba47fa026c5370caa1d3c1e184750f464f048c092f8807b1a4402e402989ca13a41834011858e00c2003c291009604c40cb40018002001c3488070800f0004003804d01461fd2003c691000e004437c824900520cdc15a831914da053c12c853300a651dc9fc82a10d8a07b42fb85d307820f74055803d099a20d43b84053802200a40b39087056a29b40fd40298022329c9ef802900da24043a484b68053014c9fc4011829a063a000c05b031e2404003805b0df209240088a9504b214cc12d829f00021a4419480330286285c70691a91f2a3394014405b800e004412d825f00ae0a7c150800101fe016c03580ab01220cdc7d8814f044604741e181ee812338348d48ce5068e2912035c06b1c1a46a418681c12185016e003801104b60a7c150869100b601ac70683f10c8e0c345a584e280d73efc0c7818d0f71016e348803d000e000407f801104b6143c9f386210c4e1bba014c2ad056a00a407b403f886600c2008c001000e1a441948011050a03dc37c824904b214cc0f686550a9e063c3c589011ef20784344403385723d22008c01103f500a6055803d03d6094c42a4001839a001c3488001031e39a49098c6f0c56029a003c00704aa0c3c0008032800f00041878029000e063c11980110d2201741ba40338326063a014ce69031d001e0c78007046603fc0088259061e0a0c1138691065207ec130806300520cdc7df90810c5a175c37885f91e823a5c12487a30f4a05fc05587870fc651844034029a02e0bec7b1806a800f08cc00881fb031e16748f382490466004412c830f05061a4400383370afa0bec75b80d300d607cc0f283b50065001e008825901fe42046b68619041a139474b8b4b08560e4401e4001836600048d481050366000414f82a10462022414683290d2204bc00382b502c1001e13e825901fe017409d82dd01ee05fc0358009035607cc003816f10ce080449f824903b217e42e240018462016c181805b0002097418791a5031d000601483350d22016c16a82d7031e000412c81b300c61ba40b3818900d2077c07f805d028200fc1ba86030122186410684e51d2e00f201fd08106e900a617d805a800306cc348800104fa0774050947700210006348802900b606cc08480af03be077409e813700be3414000833d06722c545298971050e488416b81890032101435a8def007e162c1d1803d24d6092202dc05b04610426817862c80b7016c0c74091a85e082202dc05b05060cd412d805380a607ea02dc15d0d2206cc048810903be4d7c050947704ba0c2c9ef827d00ba029c02d8fb310ae0cb465e405b81fe05d43068b4b27a602ac1ba83a500b600f4335939480b73c5478d8d4b1b4a0f141e1801d00b5042662b8ca703161a440ae81b303a609f462b8ca7056a029c048832901fe017409d8235121e02ac1ba823d007a3c541e181f102b204243b580f4847b0e448f1423584b213943788375041b29441248c9901ed04ee6718c648123057434881b311f6315c65382b50122029e0a680c715a902460d98691014e23ec62b8ca704fa04ec0ae8e2d06ea0244106859d0492186481d81891f62479c201420d812218b41b9834b0bae1bc42fb85f903f608448a0911f1ec608d2048c3b5012105760d98691015e07740ae827d041a0a0c953420d83661a4405781dd02ba09f4682908121f235d41ba805d0466174a0aec15d03660cf414386251d5a01aa0aec1b30d2202bc0ee8d05067a446c58a82872426096c3ea8fa5077a0ecc4a2824880e3063c02ece090462011c038825301fe)) (q (ReplayFast.packedGroup 6 0xd240b0406d82ba074c0b086431d19018e27280aa801f003c0c74061838205ba028c4e509d20522026c4731775011e0868971226900160028160807b08cc18982b90f7a00f4787806c807b08cc18982b9062e1ef403b8e49029a2912001c12f01550006001818f0006011c1158001000744cc0018663007a01340288a6f19b200f4331805114de1a34026800308fe0d7c17c804b10ee07ec2d6856d0aee15ec7628a45008e0ce415281e500b7424c7834057836a05ba028c68f04ea038c23f8ff10006198c01e805100ae4994a0f810b03f60f5402d870f213d016e6c5866321d6245c00d835f1afd015e02883991b95014623f8ff1009a000c331805106be1bdc86383d880a301340018663069a0f62026c47f048e0944331803d14de0ebc0ec4003800601342f64003809a198c01e85390e3e000a026cf01226500f60bc803d226619ac23f8deb01160394a048ad9056a1cda01ec68f02f208ac0bc8001043d003e0008230800b4dfc0554001835a0004348800502b6057c007803d01fe013419a816728ee3e6415488810f8a1c42026c709110100f60028001001e00e4194812f02b6053c0448259007a46a49098051009a027c129811d078603dc2ed916920464f6a026c53500990146000869102e500f62da8005001e0c340008039025e056c3488335007a027c335805b00ae018423a805080b71a4403492131f4236f481383e880af000401e809f0112096429a8005025e053c026c1cd0bb604741e193c1044500f6032800f06520014097814f232203da007c001001e027c002812f00ae0004007809f000a04bc0a78691011209640268313055a0ad41298e0900b603fc0fd803c80b714d43cd87711f060472026c001013e0014097814f0d22022412c8227046603fc29a8e09019e1e9c3d287750fc63e0c09a80f51d9e043a007c005025e003c884831301fe08bc02680518112096429a8005025e056c0a780010d22088c1258591278204741e0845b15a9013623a8008801f0014097820900020014188812f029e1a440078771009a03fc06483c11c220022026c7b30ee23e0c08e9213051a05cc12584cf00b61852007c089020a0ad412c804d01fe14d4007404d8f0e1c640008089020a0ab4002815b0d22096401e81ed0582035411180db22fe095c12481d5249224ea01ec21727f1003e07b908901f900160008691011209640078005062e493c18a822704660ab415c80ff0a6a00f406787a30ebe018c04f8051009a0642031c2530f36015e23d806480a307440ea8117055a14ac40d81eb04a61e6a026c0d500e100f620f8e68800b000401e80050a5639a2002c001007a022412c85cb01fe14d434884e5001e013423886470632089c06788870f4e00143ba898302390136000803d011209642e580ff0a6a1a440e084e50652003c02680190066015c6dd8105044e1d5c06782570f461e943af87e300a218c423a8689012d01465a08004809b00043488089007a172c0e08713001e096400d805122ce329c19f86410c8a062c1439495009a03fa028c0ff0a6a0ad40bd83190492089c06787a30f0e20f201ec089014a0144704805700c600f407f4063846622041458fb0807b0004348803d00a23fc40448e0900ae095c04f80a50652003c2da8063056a01f4653811902d60f0c78940638b6a096418c9167044e05ec0fe936880af43746d340518002022412c805100d239a4296819503aa0f341ff80eb07822914019912f044e4a7407f405180020224007869104b2014415a8319225e089c07f8535019e1e8c3c3875f236e05fc7f7800880a3000402881d503ae029401e800f011209648b38ca7055a190432282b9061635442e8811701fe12ec12981eb0fad014600086910326064403180d500ae329c028809a80af015c0008089001e1a4412c82b502ce0c6407f82270a6a033c3d187a70ebe1d447f783f302b1033e2df91ed03c101460c880d5014a00f419491671b76190415c8d5900a102961948001011201dc04281d1066e06f46fe8e69014a006c0728372814b00047348089014a027c7368374814b006406a80011cd21a4402890dd013711a4297405184a6003c02888810bae03dc34387df0eba01c67f7822280a3003c0f5825300021a44044825901fe14d402882ad0dfa1f7c0b9916901ed0146044825901fe14d400781eb04a600043488319044e041402885bf1db21e8c06791750135014612580fe807b0d2c01e80890036221c84c403d8c8e1b5c18c400f800201440c9819503aa00f4007831f01d500f60008051032601c40eb803c80e30c5c18a822f0c8e227c0a180aa80a300040318153028601c409d805080e3054c031803d800200f42e58143192e061407b403d82a20006052808904b201c407f803d025e03dc3498001062e493c18a8227045e191c320864502c202ac1e092b509ca47ec71e82490f4a03f481b87e30cb245120c2c32901fe04bc18c86470c82191415a816101560f0495a820118da4be41438593049101c601e812f04660c5c0008692807b01c40c2803d04660c5c0008172807b029403880f70112096407f81f1000200f410583c30239082e0828317044e493c29a8e3d01fa08ec00441f182e60616306869282ff0afc08240718d26053c038811d000203dc044825902fe07c407f8535030a1dc43b987a523da) (q (ReplayFast.packedGroup 6 0x7c77780411e3251bc2328f8f10e63c841fe806d145628bc81d819c80db07ec83e4041824a03040b780f7033228ac017818f153615ec786402f9dde0a440fd8e9304c207d417e401f802a049406080f7204e33ec78c8f9d031e3eea00ec015024a03042b98f0d003a4acc0208f190152063a00ec015024a15cc786802f0aea3adc060816f01ee156c7778267003e352454d818f012a28ac5178f19083a51bc23291d503ee21cc1f583fd1cc23c4c7908da30342102c0ce801d0169007e14881fb1b46078c749401581ee007c7908857012e06541548f25002a1344624801f1e42215c04b82a9032a3c9400a84d11b9e30ec2f48c412712522485d8233025e080200ac857012e373c4398d1d1bea0d4c0df806d0fe6085400a8eb30abd007e00f8c0b184a13b461f418b80922a6a00fcf23003e0de44768cb103163c8c00f818d00ca13b4511419da07a13b49c3418d86f232c44768a2f03173e6c54d401f89ca06747868403003e3dec428401fa3ce3c9479181a3003e02ec0c6818b19a5068e8f3815323ca4a9a0cec4af1e45066e08090c91f4612fa0cac09722c9063e0188d4880af040425e84bf00ae04220c5c5d919a1061e6a4803120f63c320c2d3df21b105a6a37887308da105c19241439e32440406e8143035605a20c0cf551ac200c47a2417d89ce51020bcc0010dc9003e8d8800e82ef06ec00740218042003a0b9c289001d05be5d8800e82db51d40074167a862003a0abcd03001d05566a3800e826721dc007412ba30e003a092cfab001d048e17b800e823f199400741018cc6003a07dc661001d03062cf800e8177169400740b98d02003a03dc00f068e3e6c03d90cb0c3a165c0008370816b090437a40a3801e3c6433f8f5681430ad418a8073829e1ac4097406180e6018405087830d4a003c562868d15de386c162933f1d7e029c57640a1801e0284331815f00e6147c27284e9021212ea050c15f00124494032409995de2bac4068ae880c30184798407380c23c64039813703622aa40b9407380e6018405a815f0012026479893f3272e0c0204cc4e509d20c049f9934e80e702d40af89931e32146ca2f8e7103023772030c0b502be3c6403082d5037a14a48d4828700e62aec09c8e0f13e901ce78c82d527be028419c83050a520a2c1438263194e06f445491a901e20ca403980a3013213948b382ad0b4e2b12051c11f0631026608480aa80e7146c274816f1c8e39cc6ef8efb1d823b8c7ae819b013205dc85180b9005a079c11690410bd601ca030c15f016a028c0308009001e053c1948f1901760bdc19c812f0e662b1205dc51b127a02ec9af8413018204ba05dc93d1ce2059c70d406181460ca405a815f0a362b844738061127a076c080899280c3003c28d8f1905ee4f7c4938ae3028a003c0dc8f1905ee0ce4653816d0cc6159c1a884bb00c204c4a0340a3865202d40af80bb01f6239c007851b1e320bdc9ef8927001e3c6417b8339065227d45628065132636040a282910d1a2bbc0e58aeb2062028c6dd40fb817602d40af851b03b603ea080c1c501b2371a07dc93d075a146ca5090a71b8e38ac0be8a6681770ca405a815f0a3602ec49e88e701f603040808b33015504060848ae28183146c2748061018103ee9af90d7075903066ef8e1d024604947398cb91ab902ee0078175065202d40af851b1e32048417b8339194e0c1405d84e900c2387472388e71a1902ee00782f70672146c6fe91670c8e02ac0078ca707e2070484f8663021212f41a78dba816b003c05a8f19018224f417b8339060a04f482c832901aa057c47381791c3639c40ce80bb1c8a030c09780ec817703ec05d815681833c6405a812105f20b0c0af832911ce03bc0ba905901aa386c0048a41030e39140808154816b03540af8179026606140c3812101de0b0c0ba80d502be146c7988e45016a070c9af85250f021b6c09580bb02aa1b8c3698707094213b4a0a8f54816b048473880ef02ea3f2438280b50182356c3758e1a830f0484077815f0a361afc07e87e8830b04cc09082f91e3105e652080088267003c06a815f1e3224f417b813302f23cc40048e1b14822b141628ebf050205fc0d1831282ff04bc18b417b8e6604ba0bcc00f1e320bdc0b9d3f31e6105ae33f800e82cf048c6ee415f81922b9a089c0ab02c2108498240a5814a467205fc00f0d1a130408940a5834a2cac007800d014a4c2c064868d1fe2000470490dd13ba07ec0258cd908ca026c0b0815f00223e7c09786611c9a3862052c00f0cf24c2c007800d01921a347f8800103f6057c70490dd175e277466c85ad017e15040b080a5062228320afce1704be025c35f80aa82b3053c833812e82a707fc17684c10c09054623281651ce104164ae85b712b1037606e8104829b4eb421b812f261e275a0a4c4e509d2000a0a1cd110062374a09dc03b1abd04d60d58e94823b06ac1228a30823704bc18a411984664fe42068511062e188410b410f8b8e1c72082c1db023641fa07fc2cb001d03f60c381da81ef1a3400740f5801e167c9ec40e588ca3d5401fc03f03562fb2071c00f06d20b2a040c13f0101033e112801081931a3c00740a5801a000404d8d1b1f3d027e7038e048137003419240978106400a045c657230645f2044c51f095a49a203ec4730cae1a72038c047000a) (ReplayFast.packedGroup 6 0x6149af81db1656502400381c301060c5432380cb0292015ca0a883100c9020e0a78935025d01ee0648b44803f03245a2800701ee03240a08079003e4dc41df837701060e4ca0a807a8107130481e865709da3f9c004407b81ee0a9404180f700f6054a041c06509da3bf200fc0f7019202bc00f808313ee4904042940880af0e5402b40859a7608e200fc0790056007c1c98466803f03dc07d820f003d01e601580c901ee01e48ea86bd083a1064107858c80f303dc00382a51d923bfc7ab80c900f228ac003817703f2490a03cc1ab270d00ae00380c901ee048c15281db002a00ac77f8b3100f23af2015c0070192048c0ed801526be00ac1ca937100ae02bc86d402b800e03ec064812303b6005401582a3077e02bc7d090d918b25022015c0070192048c0ed80070192048c00a80f7054a01ec0ff8085005603cc75e4085800e01ec0ff80f7054a048c04289311272090c7444085800e048c064849d15ea005462e407b83f2055203cc03b1ac501de00381230192076c70480070192048c9af800103b636cc03ace2d000e047ca4c861d054501ce003812300df0364533406d886e25d2021c04315bd019e16d84990956049a02dc2f9000d016602c90e2809b0abc32c8b3d0a66080c026878b00ca04040d440599bf24bb411980f7002642ec2eb92a7051a1aba024c0c900922d12027c001001a05a40514049a5da039c0248fa726cd0126003851b009200047f8800d1b9e039c0919195009e48cc19c80bd039e05147c7934e809f001c28d8ff10906190c091823902b6316419f834120d10126000851b1fe200346e79389054a01942738efd05263af2021c43715dd01060328d1f001100c60ef80311e7e3d2c2638e42807304bc002402f92b206ac4b04029809e2caa00ec2810039007e2c68f030bfa514200ad0a70e0a3eb2005c7ab14ce10fc0044007812e001c00a82810016084c0b7801d93a64a9a005c00701ee0a9400a8281001607e43a9400b8266001c00a88d71e4a03dc1528eef0502002c4f48a8d0bc2176c54490451cb90056003801f002a055c1084015802a007c1088006802b005400e80070266032407b85750ade00a478c819b05c6291a014c2a50081005600f8007026603dc10880c1002a1b3c02c401581ee007400a80070052409c05881468053007400080f7000e04cc8cd827b02de0dd475180150192098401a806701da0ff40ee8142803f0074751800702021fb417193c2803b001c099800b06f2007417284b310a1007609980070af63dec3f980872195005600381330106491400e8015020229d44f8401d8106083c00340158106001c08a820e800f001c03b81331f36005407b800720a604cc064801d018251bc00f8f18803b0074003808501ee020c304802f0072010c3f98029036a06bc40d831521263c2a021c0c90002042c0d881b7022224c47e48dd11ccd00e600a800b0bc2289a017c1b3037a00a6768814b1261007600380f720a600740f2816d03f5005607b800720a628ac54d800701ee28ac00e81571d6e04cc1da801514ea045403a401d81ee001c8298077031500560148a2a800f04cc00383bb002a2a6c00e402d985e080c5b5402996e2080c61d401d800e055c51380f714560074120800702da0054064800b144a00a451181ed05e600b41394029a6a600d46c68a230bc21ec492f8a1a803b001c0b6801503fe25da003c0f7019204cc080801d052201ec7c78049009601bc78c90c9000e041c38783ff0165007609980c9002a466c0f280f71456007c00e8f1907fa098475e401f8266063c78686290331005606480f70002409c00f8cfb1e323e740c3816f120e0dd4017802903560052017c0f7054a4afc06480f700021efc5864015802a03dc064801f19f63c647ce8001204e061c0b78375120e0a947fc811728da1dec4ac4015805e03dc064801f19f63c647ce8001204e061c0b78375120e04cc8cd82a50202005417888691ff200a4075946d054e00e40d58205136d00be07b80c9003e33ec78c8f9d0002409c0c3816f06ea0a944cd802f002a3fe4014946d0356265a017c13323361f3402d402981ee032467d8f19054a409c00091631ff203740c3946d02de0dd200fc06d005e00a400f8eb7040605b40ab80f7019200040058c3316e200245778b3d008600543c58ff901ba3f24a44876d00e501b601780f7019230a2017c01f01ee055c476800b0bc23c92014c01f051a03dc064800b1456178430987af1ef22c8c9a98a23005244e200fc157144e05b40ab8c2f02ae2bac0b6801e802b26ac583899a8017005407b800b02ae23b479180bb034630fc1d78402802b002c51780f7019233ec6168f1903562d5400a816f19f2007e0f981fb1d2500560648c2d01ee002c67d8f190356409c47681871a0241ec6398402801728bc005816f024a03040648c2d002a06ac78c8f8f00d900560058125018205bc07b8a2f005e01b2005cc3f001603240998014801728bc005801f017607eca2a401f8016025403c818b145d002e07b809523ce021c03c80c9003e11b47778f190982061c005827a803f02ec953801e812b08445178eb70406025405c811f16e9025604a83bb052202a41308b2a815303dc2ab85ac812f032400a4095953628ba00fc1ff05da02fa00ec11d08ca3c6200ac01501ee05bc09280c1003a)))) (q (q (ReplayFast.packedGroup 6 0x176c02f931d011604bc0238062805f00ec6a04029800200bc0648009189230b4517802917e2106c21b8c37007f028c0108464805328bc01480d3186d00de1768462805f0004060800916ea31240328a2f019230b418d917d173e1d843ad875d056a1e443b6877f021e30dc8ce802902b22fc418a8037008e044a015c12f0325004e27284e9018d004623a817e801b0b0c02d4007807e2f941228c288003003402d89c3001a01ec09580f70002016c024800701963dfc009801d25ad001e008800100f6001c716401381ee003402d804900f604ac0658f7f003a163a008c0f7001a016c0648fa708c9003603d80c901ee0004054800d06ca012c00980171fba0042009c00100ca003405483650096004c51780b900762592009ce2d001a0dac00981ff21ce00ac3c9800d06be2ca4095831f01861a62015c0a9001a0d9402580c901ee00046e788570c02013c727802e802702a40068365009601ec06480f70002004c6e788570c02013c3ac802e8027004c04280f7019200341b2835f00262ca41b581fb0152012c00084f50056409c67d80d900f100ae025807b019203dc01a8261016a0fec35f83fd0056004405193210b0e019c017401381521272006c0a90136004c02b804b01ee0034577832321ba26fa04dc00d01ee00046074057801a03dc624809b00ae03dc00680c901ce30a204dc00d058603dc0674085863e278c04d4057815201ec06480011b9e06943008758802702a4064935f00ad003605280bb019203dc0068a1b144627d427684370646004c4c290dd01c9003606e80db00f603dc006808501a6010a042c00d01ba038c06d80a901922b9c5f281f3048a02148538fc7207601ec06480f7270e118a042c0c915ce02a403d812b000202f418d87591726021c059891c801b038c054807b019203dc009800d08ca012c09d4013819203dc0008d1d0145003606e80bb014a195c06d807b0192039c57381f31022309c00684f51b263f5c7548c2519ce175c00981fe801b02a4095800d034a0c7c061808481cf01ec2768f60814b02ec03d80c901ee00046168bf1086e3d5c68e80a509ce3d82071c0a912ca037405489311b3e02ec064865712b2254408284ed086e3f5c563826f0bba175c009895e81bb036c0008c09186e03246118be7086e0a6c47392db290a1a5c61840db815201ec064800106d2012c07188650021015e03d80c901ee000400b941508d6076c0bc805700ea0efc03c40d980020d941af839c819700041b4836302e5031611980cb081901f603d807c812313a40ae407d80fa1784062407d812201f42f080f716e2033c054803b0096358a067cb7101522582048c5e1019e03dc577809106d20362048c0c91852156c00480910042036661980d383e607ec75240918152258406d811f076e0c6c1948091173503463b680a0819f01f42f080f716e101f603e85e101ee2bba065c4b5254d01f619085e90bc2175c0698321019e17a42f085d701b21c8c3ef8655055e0b24078853305863fec27280dd001201f40328101019611c425d40cb8caa032c814407d8a660abc32a847300fa034481440dd9ff60b24000806509461cf206cc0cf0f1a0c842f485e10bae0b0c8bf80cb83da03dc6208a8d01965222069c0f706523104546840d05d1033e19085e90bc2175c2ad80cf01ee31045468171234d033e1618c3318622a1ca42840d221a08cc0658ca70c8a508495340cb8a2210348868233235219144cc40c581ee28aa060c2c3017f048402d40bd86b6032416640bb80020192003c0cf000d02060408006817305dc00340b7849e001a05ad0c7000d02ce16c8006816304e400340af827e001a054c123000d029e1698006812f0b3c003409585a2001a043c2d5000d0216495873680f705ac0034079819205f40c04017800e05ac00b4075a14e1f647c840318bb63b2a015c0311eb5007e1198316802f03dc064801f0056005c3df908b13ee01ec042860700f201d2042d47704664aac3744075800e032403a802b003e03dc00e80170f7e050416f935280f303ec03c407b802e37e203cc53921e5005e003801f01f603dc03a813d026e005c8138f9901a614e405b818903f6343a00bc00700ea04dc09e934b003e050401580c900f606240348017003a029c7b8816700e24ad410790ab2136021c9b894150189005e0038075027a007c07d813700f6062405b8069039e4d2c0a0802b019201e42c5858f256a109c6a8909f01f603dc05b858f0bbe0c5c95a8163002e0b7c849407b800e01d40e780fb026e04f49a5801f01ee00ac12e828100f2177c29c903b003d01e607d853f13e501d6003802b05f1011602f81fb26e900ae003801f019203dc0918ff903b601dc00380450192048c0ed802b002a4d7c07b885326e25054a17800701f603240918015077e0e3c29c8971049a3fac0868a5d01890116003802b01f60324091935f03b603dc7fc801f00ee01d40aa80450c3a0a8c86a4075800e007c09180c901ee3fe40ed807706ea00ae00380c902464d7c0ed80f71ff2007c015807500ef017c22c40759b66000403a402b800e03ec064812303b636cc03c401f81f6032407b801f0092076c6d9802b00ee01e64958e2d093a192203bc02b00ee007a02bc1a501fa0c7a015c00701ee007c02482f8803f49fc0648079003e00ac03d85dd0306) (q (ReplayFast.packedGroup 6 0x2a46fc801521c64fe428884b5007900562ed900926d21e3411387b11339003e01b8007000a02a400780150046007401d8a96804752140118974803b003c00a8037000e0014054802d17ce017401a8ee9102a007404090271862355c018402da216055402f855917d62fa40168b60801f4b6ca0492ed2216003a00ac037000e00140548015152e37e401dd10b02aa156429190e3042651ac32285db17522cb200ac005000e02a400a94850672442c0aa85590a463f6468a85db01c23cec7558de5057e4fd200ac015006e001c00280a90192308c5b4910b02aa15646138c25005b1914049401580020fac01b8007000a10dc00a8375000a001c01b80150a3602a401d801d004230bc016807d007f3b3476192411f1500ee28d800700ca13b47b08d1d1ead00560008009224a005403240378002001c9a98ebd164600dc512910b00be03245148a1b14464cdc0978070806f0324511800113ea002459193531d7a001c01b8a1b065e10dc3d8917701f228a201bcebd26a6001c66f8ee9145100be2eb85db129500861f68004802b02a40aa855900422c5c10980b11b35001e0038af2801b2ee400d800b02e5001e0008009189203240068007055e001451780a9005e30fc07d8017006e00ec00a8c2d21525064020803f2316222c40a801d01c22c92020c00d03f500fe5f88ab701aa053201dc00d186d00de517800d006d00be0068007145e0054017803783e630da017ca2f040600bc380879904424f1c1468c45034e5062017c78d22fe30da00ac4c1006d003600280a9001a084c0038a2f187e080c763400d800a02a407d80170a72059c1a3801b1fd64fec0c8919c801714e407d93fb002e02a40108991028a040c04f4007800a02a45ba4005801a001c001800512c209bc4b2894912620ad406b895f0bb603244ac800b00ca2ee4010809d12ba148c0258ecd165a08746b5400b8002176c63c8008800f000c2ee400580061774000800b000a000c00380451cd20dbc137400b8002000c0058005127a00244b2895b12a20cbc3d8826f0bba00540648958802b10dc9b080f912bd002e0018960800f07ec02e4005800624f4191891f0007000400183590009000e090805b000a048400a800302520324017400380020024577803b0006001c00b8e78800f2bb42ed85231ec9000e577803b00160324573800501aa000c04a8097000e00fc57540078242005c07a81ab0146468c43a40038006002c0648ae7002a040400280d50076001c08486490a7e2b0c01fc07d0db200fc0288ade807f3a04290400781922b9c23a84e922a631843be814f1ef244e4003819080775064001c0c915ce00540018329056a0c540418af2802b0004002807315c1002e00080090006032457380050016019408f8aef15e613b406f86570bae01f42ed8aeb15da14fc2c483771fcd002e00083290242002c9fa802915de2b140328ae708e62bcc276925903560e34021400395de00040028121000601bc570400380060a9452c826d1dfd000e579800501922b9c06a8121000600fc00a943324d2028c08484e501560c941fc8197079207a200ac001019200fc5738121085a06ac010801526e22ba42de803b09ca13a41838ac2807f00045738121007e010ca368ff900ed00fe47380648007195c0328655007619540648ae702421394274810903de000c01f80171ff20f24209807504224f84500403f800a032457380d52316065c1fc806d014500ee000800501922b9c06a803b0386462c0048043011100ee57385210efa3de434585d70bb62bb457580171a9e462c0a8402980020022003c01715d500160038001000a04840648ae700b62bcc4fa80291bc600bc00a803b004207ec9218d9b1dfe02cc7fc875880770004004812100ca037c073807d0c022bac00b8758805f000400a8d628053000409080ef03b652846e44007800a001c01489f500760324000812115ce06ac051812d08ca3f74a3694a0805300a4024402ba1ce3a92014c0bf000e00a406482a5000a048457381ab0146468c52c89f5052600ba014c001000a03240108ae70012019452c8af322e203a419480571a49001e5778005819200040278047001200a409080b700b600fc85d9489056a010402b8329010e029c0028fef22de001a002c12f005644bc0024007800200240468a4128c2001c07a8c3a80af0ad408d8ffd014101060008009076e51fc19480d10eb500fe000831b008e002401480c1007e0194020865709da45c42f385e51ffe023c0cf81c6807f013c0238057007e018c6fc80231b85018e090805b15a2018a01fc12100b600fc5c2806383f602b201fc0010636002401f8b2280af000418d83230242016c05b8047001200a402b806300ce01a403c803f9716106c21b803f290901e615a800480d300041918009135e106c21b803f152d019e00080091fde29043b081ab086e1e44010810f17cd0016084812f02c247d400240639452261450d8b23266e10dc15a8109025e028c810816080af013c18d802900c60004090804f0012011c01480570057023403480450055018e6fc80231732337c5ca4057800203bc6f1404f95b21354024d0e703fe3a92023cb450002002451180470836308a023c001005230a40608b691cd6002418d8b93056a017c06b8be5184e011c0328021000e119405140478002) (ReplayFast.packedGroup 5 0x40b4871946b01264d4a00ac15f0006003c0f68007000a02a400f92ed1bf24d4c5628659002a0084a35802f0d0e1f7c3c6800d0aa22a5a006c0050152059c1a3800c802b000400280a9003e37e428d80070652009400d801513dd00961948007000a02a400f8ac50cb237e4976851b0006003c0f68a97004a009c216802b21c6176c5638e2f147a089c014402b8a3608a41198f4d00531efc95340279bf24bb440890e300d61ef40488fd6804b007c0018a97000e003c0f680431022016404c401b8002007c194800501522b14003851b0006006c00ac01906c2010c4b8801480370004976814f1bf237b400d8b51026208cc27486b121c61dd43f29384803f003c00f81f88043072c562401f800a02a400f93f50705007e0038003000a02a4014801f029e04bc35884e90eea1f9489c8aeb005e1a1432c8ac4803f0084194851b0006003c00380050152007418b8315003e00640fd83610a7a0a0432386410bbe25c40a48aeb02ca3ed2010c00501522b1428d800f000e001432c801d0006003c0038005003207ec1b088ff001625c440081650eed0076054801b18b203849d2803327be329c4584017829e05ea001d3890006151c008c1fb001d000e00180cf002242ec61980050152002c1098a2b000e522447f8c3b0a4601f41018ecc801700040548167068e0db4005801a8023007485d400f801e4e2485d80170022007602f8c328023000400b800f21764e24a448011000e30cc0aa8559019231045f68c3b0c8614f403e80550071005e000800f21764e24a448011000a28ac5ff8007015200740f98b71188219641578535009a106c8db8c3b01aa1e2c00b8c7b060100760078aee802b11940304011800a02a428884b50231003e00785470056001400a801100ba00d440a80e104f243c495f4011802a003c01b8007000a02a400e801100423f640649177086e339a010c0010012003c00280a9000e00dc00a801d0a8e00941138281004e336c5b78aed03e6106c741804d06ea0b1406a8c39004237dc00b9472804f0094117800501520a0401b8015004e3a6c75d885f04321b3c77a4027800a02a414093df096a329c1a088b101e602bc0c84025801e00140548007006e005400e8011004a12d412d4025800200240bf831708ea053c85e80c915da309c0f984e909964ec42a840118002002456f897516c22fac0f990fb0cb20abc2ed85351c5e1e445318729044e0ca4008401d8002005401b800f0a8e0014054801d0a2204ac39d8372803b05d412080050152000c25a801d13a6097c81f86b30d9e01fc42f821b033e00940e4401d80020a9c013854306e500560078007000a))) (q (ReplayFast.packedGroup 3 0x2a24612817118720c8c4dd801700be2fa499b807080370084009800b019200540038003001e0014054807d1d3e1f8c5b486a52746497c5358b6102e225fc02f8a450035004e194801f0046001405480c916d2002c00a800700060c8c4d18c5900320d244b880130269008e00f8021800a02a45b6401f80020ca400580c9002a001c00183210012007c6128a8902e230e42ed83231376316402f834917d2004c029401f800a02a400782130016001c03e82031d9a081c291400b819200540038003000a02a419c831b134e48345918ce716b23cdc008854700be002c01182131ed210dc03e8203007d002e02f800a8037) (q (ReplayFast.packedGroup 2 0x1c0fd4001801e07ec00080050152003c0648003001a4d4c00580090a46084c02f801d003225c406680ff213609fc513400d8006002c00681711d790036005800f000a02a40ff8233018a23b495340038022001c001400983f2003a003c00d0015000e000800b0192005400380030026006c19081cb0012) (ReplayFast.packedGroup 0 0x3dc03d8001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36873 : (runProg 6 (evenMask 217) (s36873,get4 s36873 0) p36873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h52 h64 h66 h69 h81 h84 h90 h96 h98 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s36873 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4014,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R (R Z5083 u84 84) u90 90),Z917,Z917⟩,⟨Z1977,(R (R Z5615 u32 32) u96 96),Z1977,Z1977⟩,⟨(R Z2872 u127 127),(R (R Z7244 u44 44) u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4426 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R (R Z5238 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7497 u44 44) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z519,Z4658,Z519,Z519⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5366 u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2428,(R Z5867 u127 127),Z2428,Z2428⟩,⟨Z3509,(R (R Z7729 u44 44) u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u30 Z664 30),(R Z4904 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1773,(R Z5502 u127 127),Z1773,Z1773⟩,⟨Z2656,Z6927,Z2656,Z2656⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4130 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5119 u32 32) u84 84) u96 96),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),(R (R (R Z5631 u32 32) u96 96) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u128 Z2913 128),(R (R Z7287 u44 44) u108 108),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4451 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,(R Z5276 u127 127),Z1224,Z1224⟩,⟨Z2189,Z5775,Z2189,Z2189⟩,⟨Z3328,(R Z7559 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z546,Z4744,Z546,Z546⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5386 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6761,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3572,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4951 u90 90) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1815,Z5530,Z1815,Z1815⟩,⟨Z2703,(R Z6990 u52 52),Z2703,Z2703⟩,Z3803⟩⟩,⟨⟨⟨Z164,(R (R Z4201 u32 32) u96 96),Z164,Z164⟩,⟨Z1076,(R Z5163 u84 84),Z1076,Z1076⟩,⟨Z2050,(R (R Z5647 u32 32) u96 96),Z2050,Z2050⟩,⟨(R u121 Z2957 121),(R (R Z7379 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4487,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5309 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2241,Z5797,Z2241,Z2241⟩,⟨Z3382,Z7624,Z3382,Z3382⟩⟩,⟨⟨Z589,(R Z4794 u90 90),Z589,Z589⟩,⟨(R Z1605 u127 127),(R Z5406 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2547 121),(R (R Z6835 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3654,(R (R Z7823 u44 44) u108 108),Z3654,Z3654⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4989 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z5563,Z1871,Z1871⟩,⟨(R (R Z2743 u54 54) u61 61),Z7063,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3839⟩⟩,⟨⟨⟨Z272,(R (R Z4318 u32 32) u96 96),Z272,Z272⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5202 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2074,Z5684,Z2074,Z2074⟩,⟨(R u121 Z3046 121),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z467,Z4590,Z467,Z467⟩,⟨Z1379,(R (R (R Z5342 u32 32) u90 90) u96 96),Z1379,Z1379⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5831 u127 127),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3443,(R (R Z7678 u44 44) u108 108),Z3443,Z3443⟩⟩,⟨⟨Z632,(R (R Z4835 u32 32) u96 96),Z632,Z632⟩,⟨(R u98 Z1744 98),(R (R Z5432 u32 32) u96 96),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2633,(R (R Z6878 u44 44) u108 108),Z2633,Z2633⟩,⟨Z3712,(R (R (R Z7849 u44 44) u52 52) u108 108),Z3712,Z3712⟩⟩,⟨⟨(R Z810 u96 96),Z5039,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1919 u69 69),(R (R Z5599 u32 32) u96 96),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2830,(R (R Z7167 u44 44) u108 108),Z2830,Z2830⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4038,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R (R (R Z5089 u32 32) u84 84) u96 96),Z940,Z940⟩,⟨(R u7 Z1987 7),(R (R Z5619 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2876 u127 127),(R (R (R Z7253 u28 28) u44 44) u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4431 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5242 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z5725,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7518 u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z525,(R Z4670 u127 127),Z525,Z525⟩,⟨Z1461,(R Z5373 u90 90),Z1461,Z1461⟩,⟨Z2434,(R Z5872 u127 127),Z2434,Z2434⟩,⟨Z3521,(R (R Z7739 u28 28) u52 52),Z3521,Z3521⟩⟩,⟨⟨Z680,(R Z4917 u84 84),Z680,Z680⟩,⟨Z1791,(R (R Z5509 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2660,Z6940,Z2660,Z2660⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R (R Z5123 u32 32) u84 84) u96 96),Z1044,Z1044⟩,⟨(R u71 Z2023 71),(R (R Z5635 u32 32) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2923,Z7295,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4458 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5285,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2209,Z5783,Z2209,Z2209⟩,⟨Z3339,(R Z7564 u52 52),Z3339,Z3339⟩⟩,⟨⟨Z557,Z4749,Z557,Z557⟩,⟨Z1553,(R Z5390 u90 90),Z1553,Z1553⟩,⟨Z2489,(R Z6783 u28 28),Z2489,Z2489⟩,⟨Z3598,(R (R Z7768 u28 28) u52 52),Z3598,Z3598⟩⟩,⟨⟨(R u7 Z722 7),Z4970,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),Z5534,(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨Z2713,Z7003,Z2713,Z2713⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4250 u127 127),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u30 Z1081 30),(R (R Z5182 u84 84) u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2057,(R (R (R Z5651 u32 32) u96 96) u127 127),Z2057,Z2057⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7392 u44 44) u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4511 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R Z5321 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5806 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3388,(R (R Z7629 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4800 u32 32) u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5410 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R Z6844 u28 28) u44 44) u108 108),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3668,(R (R Z7829 u44 44) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R Z779 u32 32),Z5005,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1894,(R (R Z5587 u32 32) u96 96),Z1894,Z1894⟩,⟨Z2758,(R (R Z7078 u44 44) u108 108),Z2758,Z2758⟩,Z3859⟩⟩,⟨⟨⟨Z293,Z4342,Z293,Z293⟩,⟨(R u7 Z1137 7),(R (R Z5207 u90 90) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2079,Z5691,Z2079,Z2079⟩,⟨(R u121 Z3059 121),(R (R Z7457 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z4607,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨Z1387,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1387,Z1387⟩,⟨Z2404,Z5841,Z2404,Z2404⟩,⟨Z3470,(R Z7685 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z641,Z4851,Z641,Z641⟩,⟨(R u98 Z1752 98),(R (R Z5436 u32 32) u96 96),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2638 u52 52),Z6882,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3719⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1923 u69 69),(R (R Z5603 u32 32) u96 96),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2836,Z7185,Z2836,Z2836⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4062,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5107 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z5623 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7262,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4438 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1194,(R (R (R Z5246 u32 32) u96 96) u127 127),Z1194,Z1194⟩,⟨Z2131,(R Z5742 u127 127),Z2131,Z2131⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7526 u28 28),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z532,Z4702,Z532,Z532⟩,⟨Z1490,(R Z5377 u90 90),Z1490,Z1490⟩,⟨Z2449,(R Z6738 u28 28),Z2449,Z2449⟩,⟨Z3545,(R (R Z7752 u28 28) u52 52),Z3545,Z3545⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4936 u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1796,(R (R Z5513 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2664,(R (R Z6955 u44 44) u108 108),Z2664,Z2664⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,(R Z5141 u84 84),Z1053,Z1053⟩,⟨Z2036,(R (R Z5639 u32 32) u96 96),Z2036,Z2036⟩,⟨(R u57 Z2940 57),(R Z7318 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),Z5292,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2232,(R Z5787 u127 127),Z2232,Z2232⟩,⟨Z3353,(R Z7586 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z574,(R (R (R Z4755 u32 32) u84 84) u96 96),Z574,Z574⟩,⟨(R Z1574 u32 32),(R Z5395 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2507,(R Z6796 u28 28),Z2507,Z2507⟩,⟨Z3613,(R (R Z7787 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4981 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1848 98),Z5544,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2717 u84 84),Z7024,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4266 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1090 30),(R Z5187 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2062,Z5656,Z2062,Z2062⟩,⟨(R u57 Z3021 57),(R Z7409 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4542,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1370,Z1370⟩,⟨(R Z2321 u61 61),(R Z5813 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3424,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z609,(R (R Z4827 u32 32) u96 96),Z609,Z609⟩,⟨(R u65 Z1700 65),(R (R Z5414 u90 90) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z6853,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3677,(R (R (R Z7838 u44 44) u52 52) u108 108),Z3677,Z3677⟩⟩,⟨⟨Z788,Z5016,Z788,Z788⟩,⟨Z1900,(R (R Z5591 u32 32) u96 96),Z1900,Z1900⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7126 u52 52),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4371 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R (R Z5222 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z5701 u127 127),Z2083,Z2083⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7479 u44 44) u108 108),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R Z4619 u127 127),Z493,Z493⟩,⟨Z1391,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1391,Z1391⟩,⟨Z2409,Z5848,Z2409,Z2409⟩,⟨Z3491,(R (R Z7695 u28 28) u52 52),Z3491,Z3491⟩⟩,⟨⟨(R Z649 u69 69),Z4866,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u98 (R Z1762 u66 66) 98),(R (R Z5440 u32 32) u96 96),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨Z2644,Z6911,Z2644,Z2644⟩,Z3737⟩,⟨⟨Z877,(R Z5070 u84 84),Z877,Z877⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5607 u32 32) u96 96) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2848,(R (R Z7198 u44 44) u108 108),Z2848,Z2848⟩,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,(R (R (R Z5115 u32 32) u84 84) u96 96),Z971,Z971⟩,⟨(R u71 Z2010 71),(R (R Z5627 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u128 Z2909 128),(R Z7281 u52 52),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4445 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u32 32),(R Z5257 u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z5754,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3319,(R (R Z7535 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z541,(R Z4726 u127 127),Z541,Z541⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5381 u90 90) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2453 u127 127),Z6751,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3566,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z705,(R Z4947 u90 90),Z705,Z705⟩,⟨Z1805,(R (R Z5517 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2695,Z6976,Z2695,Z2695⟩,Z3786⟩⟩,⟨⟨⟨Z156,(R Z4170 u84 84),Z156,Z156⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z5149 u84 84),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2045,(R (R Z5643 u32 32) u96 96),Z2045,Z2045⟩,⟨(R u57 Z2947 57),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4478,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z5302 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2237 u108 108),Z5791,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3375,(R (R Z7595 u28 28) u52 52),Z3375,Z3375⟩⟩,⟨⟨Z580,(R (R Z4771 u32 32) u96 96),Z580,Z580⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5400 u90 90),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2535 121),(R (R Z6814 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,(R Z7794 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4985 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1857 98),Z5553,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2732,(R (R (R Z7032 u44 44) u52 52) u108 108),Z2732,Z2732⟩,Z3831⟩⟩,⟨⟨⟨Z268,(R Z4298 u90 90),Z268,Z268⟩,⟨Z1114,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1114,Z1114⟩,⟨Z2070,Z5669,Z2070,Z2070⟩,⟨(R u57 Z3031 57),(R (R Z7440 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z453,Z4579,Z453,Z453⟩,⟨Z1375,(R Z5334 u90 90),Z1375,Z1375⟩,⟨Z2339,Z5818,Z2339,Z2339⟩,⟨Z3430,(R (R Z7669 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z626,(R (R Z4831 u32 32) u96 96),Z626,Z626⟩,⟨(R u98 Z1739 98),(R (R Z5418 u32 32) u96 96),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6872 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3696,(R (R Z7845 u44 44) u108 108),Z3696,Z3696⟩⟩,⟨⟨(R Z805 u96 96),Z5021,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1908,(R (R Z5595 u32 32) u96 96),Z1908,Z1908⟩,⟨Z2826,(R (R Z7154 u44 44) u108 108),Z2826,Z2826⟩,Z3875⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4421 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5234 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2093 57),Z5705,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 Z3102 128),(R (R (R Z7484 u44 44) u52 52) u108 108),(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z514,Z4642,Z514,Z514⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5362 u90 90) u127 127),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2417,(R Z5861 u127 127),Z2417,Z2417⟩,⟨Z3501,(R (R Z7723 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z654,Z4876,Z654,Z654⟩,⟨Z1767,Z5462,Z1767,Z1767⟩,⟨Z2648,(R Z6922 u28 28),Z2648,Z2648⟩,Z3756⟩,⟨⟨(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90),(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90)⟩,⟨Z1954,(R (R Z5611 u32 32) u96 96),Z1954,Z1954⟩,⟨Z2857,(R (R Z7223 u44 44) u108 108),Z2857,Z2857⟩,(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4018,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R (R Z5085 u84 84) u90 90),Z926,Z926⟩,⟨(R u7 Z1981 7),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2873 u127 127),(R Z7246 u52 52),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4427 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R (R Z5239 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z5718,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,(R Z7499 u52 52),Z3231,Z3231⟩⟩,⟨⟨Z520,Z4659,Z520,Z520⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5370 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2429,(R Z5868 u127 127),Z2429,Z2429⟩,⟨Z3512,(R Z7734 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4905 u84 84) u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1787,(R Z5505 u127 127),Z1787,Z1787⟩,⟨Z2657,(R (R Z6928 u44 44) u108 108),Z2657,Z2657⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4137 u32 32) u84 84) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5120 u32 32) u84 84) u96 96),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),(R (R Z5632 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2914,(R (R (R Z7288 u44 44) u52 52) u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4453 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5277,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2202,Z5779,Z2202,Z2202⟩,⟨Z3333,(R (R Z7561 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z547,Z4746,Z547,Z547⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5387 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6762 u52 52),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3574,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4953 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1817,(R Z5531 u127 127),Z1817,Z1817⟩,⟨Z2704,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2704,Z2704⟩,Z3805⟩⟩,⟨⟨⟨Z185,(R (R Z4202 u32 32) u96 96),Z185,Z185⟩,⟨Z1077,(R Z5170 u84 84),Z1077,Z1077⟩,⟨Z2053,(R (R Z5648 u32 32) u96 96),Z2053,Z2053⟩,⟨(R u121 Z2961 121),(R Z7381 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4494,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z5312 u127 127),Z1341,Z1341⟩,⟨Z2295,Z5799,Z2295,Z2295⟩,⟨Z3384,(R Z7625 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z593,(R Z4795 u90 90),Z593,Z593⟩,⟨Z1659,(R (R Z5407 u90 90) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z6837 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3656,(R Z7825 u52 52),Z3656,Z3656⟩⟩,⟨⟨Z758,(R (R (R Z4990 u32 32) u96 96) u127 127),Z758,Z758⟩,⟨Z1879,(R Z5576 u127 127),Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7064 u44 44) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3840⟩⟩,⟨⟨⟨Z287,(R (R Z4319 u32 32) u96 96),Z287,Z287⟩,⟨Z1129,(R Z5204 u90 90),Z1129,Z1129⟩,⟨Z2075,Z5685,Z2075,Z2075⟩,⟨(R u121 Z3047 121),(R Z7450 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z470,Z4594,Z470,Z470⟩,⟨Z1381,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1381,Z1381⟩,⟨(R Z2347 u125 125),(R Z5836 u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3445,Z7679,Z3445,Z3445⟩⟩,⟨⟨Z635,(R (R Z4836 u32 32) u96 96),Z635,Z635⟩,⟨(R u98 Z1746 98),(R (R Z5433 u32 32) u96 96),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R Z2634 u52 52),(R (R (R Z6879 u44 44) u52 52) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3713,(R (R Z7850 u44 44) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z814 1),(R Z5041 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u69 69),(R (R Z5600 u32 32) u96 96),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2831,(R (R (R Z7168 u44 44) u52 52) u108 108),Z2831,Z2831⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4042,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R (R (R Z5102 u32 32) u84 84) u96 96),Z943,Z943⟩,⟨(R u7 Z1990 7),(R (R Z5620 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2877 u127 127),(R Z7254 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4434 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R (R Z5243 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z5729,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7520 u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z526,(R Z4671 u127 127),Z526,Z526⟩,⟨Z1484,(R Z5374 u90 90),Z1484,Z1484⟩,⟨Z2438,Z6725,Z2438,Z2438⟩,⟨Z3522,(R Z7740 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z683,(R (R Z4920 u84 84) u127 127),Z683,Z683⟩,⟨Z1792,(R (R Z5510 u32 32) u96 96),Z1792,Z1792⟩,⟨Z2661,Z6941,Z2661,Z2661⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4145 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R (R Z5124 u32 32) u84 84) u96 96),Z1046,Z1046⟩,⟨Z2024,(R (R Z5636 u32 32) u96 96),Z2024,Z2024⟩,⟨(R u128 Z2924 128),Z7302,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4459 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5286,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R Z2210 u44 44),Z5784,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3341,(R Z7566 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4751 u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1566,(R Z5391 u90 90),Z1566,Z1566⟩,⟨(R u128 Z2490 128),Z6788,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3606,(R (R Z7778 u44 44) u108 108),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z723 7),Z4972,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),Z5540,(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨(R Z2714 u84 84),Z7016,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R (R Z4261 u32 32) u90 90) u96 96),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z1082,(R Z5183 u84 84),Z1082,Z1082⟩,⟨Z2058,(R (R (R Z5652 u32 32) u96 96) u127 127),Z2058,Z2058⟩,⟨Z3018,(R (R (R Z7393 u44 44) u52 52) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),Z4523,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R Z5322 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5809,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3390,(R Z7630 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4813 u32 32) u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5411 u90 90) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6845 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3671,(R Z7830 u52 52),Z3671,Z3671⟩⟩,⟨⟨(R Z781 u32 32),Z5009,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1897,(R (R Z5588 u32 32) u96 96),Z1897,Z1897⟩,⟨Z2761,(R Z7080 u52 52),Z2761,Z2761⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4350,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u7 Z1139 7),(R (R Z5209 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2080,(R Z5692 u127 127),Z2080,Z2080⟩,⟨(R u121 Z3060 121),(R (R Z7470 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z4610,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1388,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1388,Z1388⟩,⟨Z2406,(R Z5842 u127 127),Z2406,Z2406⟩,⟨Z3471,(R Z7688 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z644,Z4863,Z644,Z644⟩,⟨(R u98 Z1755 98),(R (R Z5437 u32 32) u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2640,(R Z6883 u52 52),Z2640,Z2640⟩,Z3722⟩,⟨⟨(R u1 Z827 1),(R Z5061 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1924,(R (R Z5604 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2839,(R Z7186 u52 52),Z2839,Z2839⟩,(R (R Z3923 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4069 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5108 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u7 Z1996 7),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7263 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4439 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1195,Z5248,Z1195,Z1195⟩,⟨Z2136,Z5750,Z2136,Z2136⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨Z535,Z4711,Z535,Z535⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5378 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2450 u127 127),Z6743,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3547,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4939 u32 32) u90 90) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1797,(R (R Z5514 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2665,(R Z6957 u52 52),Z2665,Z2665⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4154 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,(R Z5144 u84 84),Z1058,Z1058⟩,⟨Z2041,(R (R Z5640 u32 32) u96 96),Z2041,Z2041⟩,⟨(R u57 Z2941 57),Z7338,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z386,(R (R (R Z4467 u32 32) u96 96) u127 127),Z386,Z386⟩,⟨(R u57 Z1248 57),Z5293,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,(R Z5788 u127 127),Z2233,Z2233⟩,⟨Z3357,(R Z7588 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z575,(R Z4762 u84 84),Z575,Z575⟩,⟨(R Z1577 u32 32),(R (R Z5396 u90 90) u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u57 Z2509 57),(R (R Z6802 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z7789 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4982 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1851,Z5548,Z1851,Z1851⟩,⟨(R Z2718 u84 84),(R Z7025 u52 52),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4270 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5188 u84 84),Z1103,Z1103⟩,⟨Z2067,Z5661,Z2067,Z2067⟩,⟨(R u57 Z3022 57),(R (R Z7419 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,(R Z4551 u127 127),Z436,Z436⟩,⟨Z1372,(R Z5331 u90 90),Z1372,Z1372⟩,⟨Z2332,(R Z5815 u127 127),Z2332,Z2332⟩,⟨Z3425,(R Z7649 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z620,(R (R Z4828 u32 32) u96 96),Z620,Z620⟩,⟨(R u65 Z1701 65),(R Z5415 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u98 Z2589 98),(R Z6854 u52 52),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3689,(R Z7840 u52 52),Z3689,Z3689⟩⟩,⟨⟨Z795,Z5017,Z795,Z795⟩,⟨Z1902,(R (R Z5592 u32 32) u96 96),Z1902,Z1902⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7130 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4374,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5223,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z5702,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7480,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z496,Z4623,Z496,Z496⟩,⟨Z1392,(R (R (R (R Z5351 u32 32) u90 90) u96 96) u127 127),Z1392,Z1392⟩,⟨Z2411,Z5850,Z2411,Z2411⟩,⟨Z3495,(R (R Z7701 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z651 u69 69),Z4868,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R (R Z5441 u32 32) u96 96),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2645,(R (R Z6913 u44 44) u108 108),Z2645,Z2645⟩,Z3738⟩,⟨⟨Z879,(R (R Z5072 u84 84) u127 127),Z879,Z879⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R Z5608 u32 32) u96 96),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2852,(R Z7200 u52 52),Z2852,Z2852⟩,Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4114,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z973,(R (R (R Z5116 u32 32) u84 84) u96 96),Z973,Z973⟩,⟨(R u71 Z2012 71),(R (R Z5628 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2910,(R (R Z7283 u44 44) u108 108),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4446 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1205,Z5266,Z1205,Z1205⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z5755,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3321,(R Z7537 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z543,(R Z4727 u127 127),Z543,Z543⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5382 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2454,Z6757,Z2454,Z2454⟩,⟨Z3568,(R Z7760 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),(R Z4948 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1808,(R (R Z5518 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2697,(R (R Z6978 u44 44) u108 108),Z2697,Z2697⟩,Z3787⟩⟩,⟨⟨⟨Z161,(R Z4173 u84 84),Z161,Z161⟩,⟨(R Z1073 u69 69),(R Z5153 u84 84),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2046,(R (R Z5644 u32 32) u96 96),Z2046,Z2046⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7359 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4482,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5305,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2238 u108 108),Z5793,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3376,(R Z7603 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z583,Z4778,Z583,Z583⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5401 u90 90),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2538 121),(R Z6816 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3647,(R Z7796 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4986 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1860 98),(R Z5558 u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2735,(R Z7043 u28 28),Z2735,Z2735⟩,Z3833⟩⟩,⟨⟨⟨Z269,(R (R Z4310 u90 90) u127 127),Z269,Z269⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5196 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2071,Z5672,Z2071,Z2071⟩,⟨(R u57 Z3032 57),(R Z7442 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z456,Z4582,Z456,Z456⟩,⟨Z1376,(R (R Z5339 u90 90) u127 127),Z1376,Z1376⟩,⟨(R (R Z2342 u110 110) u125 125),Z5820,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3434,(R Z7671 u52 52),Z3434,Z3434⟩⟩,⟨⟨Z628,(R (R Z4832 u32 32) u96 96),Z628,Z628⟩,⟨(R u98 Z1740 98),Z5423,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2613,(R (R Z6874 u44 44) u108 108),Z2613,Z2613⟩,⟨Z3707,(R Z7846 u52 52),Z3707,Z3707⟩⟩,⟨⟨(R Z807 u96 96),Z5022,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1909,(R (R Z5596 u32 32) u96 96),Z1909,Z1909⟩,⟨Z2827,(R Z7161 u52 52),Z2827,Z2827⟩,Z3880⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4422 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R (R Z5235 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z5706 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z3104 128),(R (R Z7485 u44 44) u108 108),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z515,(R Z4646 u127 127),Z515,Z515⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5363 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2418,Z5864,Z2418,Z2418⟩,⟨Z3503,Z7724,Z3503,Z3503⟩⟩,⟨⟨(R u30 Z655 30),(R Z4882 u127 127),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1768,Z5474,Z1768,Z1768⟩,⟨Z2649,Z6923,Z2649,Z2649⟩,Z3757⟩,⟨⟨(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90),(R (R Z5078 u84 84) u90 90),(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90),(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90)⟩,⟨(R u98 Z1957 98),(R (R Z5612 u32 32) u96 96),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2858,(R (R Z7234 u44 44) u108 108),Z2858,Z2858⟩,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4026,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z928,(R (R Z5086 u84 84) u90 90),Z928,Z928⟩,⟨(R u7 Z1984 7),(R (R Z5617 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2874,(R Z7250 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4429 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R (R Z5240 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z5719,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7508 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4663,Z522,Z522⟩,⟨Z1447,(R Z5371 u90 90),Z1447,Z1447⟩,⟨Z2431,Z5869,Z2431,Z2431⟩,⟨Z3515,(R Z7736 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u30 Z669 30),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1788,(R Z5507 u127 127),Z1788,Z1788⟩,⟨Z2658,Z6929,Z2658,Z2658⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5121 u32 32) u84 84) u96 96),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2021 71),(R (R Z5633 u32 32) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u128 Z2921 128),(R (R Z7289 u44 44) u108 108),(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4454 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5278,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2204,Z5780,Z2204,Z2204⟩,⟨Z3335,(R (R (R Z7562 u44 44) u52 52) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z548,Z4747,Z548,Z548⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5388 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6775 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3575,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),Z4961,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,Z5532,Z1818,Z1818⟩,⟨Z2706,(R Z6998 u28 28),Z2706,Z2706⟩,Z3806⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z4203 u32 32) u96 96),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R u30 Z1078 30),(R Z5172 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2054,(R (R (R Z5649 u32 32) u96 96) u127 127),Z2054,Z2054⟩,⟨(R u121 Z2962 121),(R (R Z7388 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4499,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1358,Z1358⟩,⟨Z2306,Z5800,Z2306,Z2306⟩,⟨Z3385,(R (R Z7627 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z594 u108 108),(R Z4796 u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u1 Z1672 1),(R Z5408 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2556 u81 81),(R Z6839 u28 28),(R Z2556 u81 81),(R Z2556 u81 81)⟩,⟨Z3661,(R (R Z7827 u44 44) u108 108),Z3661,Z3661⟩⟩,⟨⟨Z771,Z4992,Z771,Z771⟩,⟨Z1885,(R Z5583 u127 127),Z1885,Z1885⟩,⟨(R Z2745 u61 61),(R Z7072 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3854⟩⟩,⟨⟨⟨Z288,Z4322,Z288,Z288⟩,⟨(R u7 Z1132 7),(R Z5205 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2077,(R Z5686 u127 127),Z2077,Z2077⟩,⟨(R u121 Z3048 121),(R (R Z7451 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,Z4595,Z473,Z473⟩,⟨Z1384,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1384,Z1384⟩,⟨Z2401,(R Z5837 u127 127),Z2401,Z2401⟩,⟨Z3446,(R (R Z7682 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z637,(R (R (R Z4837 u32 32) u96 96) u127 127),Z637,Z637⟩,⟨(R u98 Z1749 98),(R (R Z5434 u32 32) u96 96),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2635 u52 52),(R (R Z6880 u44 44) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3715,(R (R (R Z7851 u44 44) u52 52) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u1 Z817 1),(R Z5046 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u69 69),(R (R Z5601 u32 32) u96 96),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2833,(R Z7172 u52 52),Z2833,Z2833⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4046 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,(R Z5104 u84 84),Z961,Z961⟩,⟨(R u7 Z1992 7),(R (R Z5621 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,(R (R Z7255 u28 28) u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4435 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R (R Z5244 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5733,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7522 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z529,(R Z4691 u127 127),Z529,Z529⟩,⟨Z1485,(R Z5375 u90 90),Z1485,Z1485⟩,⟨Z2440,(R (R Z6727 u44 44) u108 108),Z2440,Z2440⟩,⟨Z3524,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z689,(R (R Z4924 u32 32) u96 96),Z689,Z689⟩,⟨Z1793,(R (R Z5511 u32 32) u96 96),Z1793,Z1793⟩,⟨Z2662,(R (R Z6942 u44 44) u108 108),Z2662,Z2662⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4146 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R (R Z5125 u32 32) u84 84) u96 96),Z1049,Z1049⟩,⟨Z2030,(R (R (R Z5637 u32 32) u96 96) u127 127),Z2030,Z2030⟩,⟨(R Z2927 u118 118),(R (R Z7303 u44 44) u108 108),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4462 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,Z5288,Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R Z5785 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3351,(R Z7578 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4752 u84 84) u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1571,(R Z5393 u90 90),Z1571,Z1571⟩,⟨(R u128 Z2500 128),(R (R Z6789 u44 44) u108 108),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3610,(R Z7780 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4979 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1845 98),Z5542,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2715 u84 84),(R (R Z7018 u44 44) u108 108),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3825⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R (R Z4262 u32 32) u90 90) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u30 Z1087 30),(R Z5184 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2059,Z5653,Z2059,Z2059⟩,⟨(R u57 Z3019 57),(R (R Z7394 u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4527,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,(R Z5325 u90 90),Z1368,Z1368⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5810 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,(R Z7632 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R Z598 u108 108),Z4815,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5412 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R Z6846 u28 28) u52 52),(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,⟨Z3672,Z7834,Z3672,Z3672⟩⟩,⟨⟨(R Z784 u32 32),Z5012,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1898,(R (R Z5589 u32 32) u96 96),Z1898,Z1898⟩,⟨Z2764,(R Z7097 u28 28),Z2764,Z2764⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4358,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u7 Z1141 7),Z5215,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2081,Z5698,Z2081,Z2081⟩,⟨(R Z3069 u127 127),(R Z7472 u52 52),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z4614,(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1389,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1389,Z1389⟩,⟨Z2407,Z5845,Z2407,Z2407⟩,⟨Z3472,(R Z7692 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z646 u69 69),Z4864,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R Z5438 u32 32) u96 96),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨Z2642,(R (R Z6897 u44 44) u108 108),Z2642,Z2642⟩,Z3733⟩,⟨⟨Z864,(R Z5065 u84 84),Z864,Z864⟩,⟨Z1928,(R (R Z5605 u32 32) u96 96),Z1928,Z1928⟩,⟨Z2842,(R Z7192 u28 28),Z2842,Z2842⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4070 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R Z5111 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1997 7),(R (R Z5625 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7274 u44 44) u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4442 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1198,Z5249,Z1198,Z1198⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R Z5752 u127 127),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3317,(R (R Z7529 u28 28) u52 52),Z3317,Z3317⟩⟩,⟨⟨Z538,(R Z4719 u127 127),Z538,Z538⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5379 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2451 u127 127),(R (R Z6744 u44 44) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3550,(R Z7756 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4943 u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1799,(R (R Z5515 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2693,Z6965,Z2693,Z2693⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1064,(R Z5145 u84 84),Z1064,Z1064⟩,⟨Z2042,(R (R Z5641 u32 32) u96 96),Z2042,Z2042⟩,⟨(R u57 Z2945 57),Z7340,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,Z4471,Z387,Z387⟩,⟨(R u121 Z1274 121),Z5296,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2234,Z5789,Z2234,Z2234⟩,⟨Z3372,(R Z7592 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z577,(R Z4768 u90 90),Z577,Z577⟩,⟨Z1590,(R Z5397 u90 90),Z1590,Z1590⟩,⟨(R u57 Z2512 57),(R Z6804 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,(R (R Z7791 u44 44) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4983 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1854,(R Z5550 u127 127),Z1854,Z1854⟩,⟨Z2719,Z7026,Z2719,Z2719⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4278 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z5191 u84 84) u127 127),Z1105,Z1105⟩,⟨Z2068,(R Z5662 u127 127),Z2068,Z2068⟩,⟨(R u57 Z3029 57),(R Z7421 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,Z4562,Z440,Z440⟩,⟨Z1373,(R Z5332 u90 90),Z1373,Z1373⟩,⟨Z2334,(R Z5816 u127 127),Z2334,Z2334⟩,⟨Z3427,(R (R Z7650 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨Z621,(R (R Z4829 u32 32) u96 96),Z621,Z621⟩,⟨(R u65 Z1703 65),(R (R Z5416 u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u98 Z2596 98),(R (R Z6865 u44 44) u108 108),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3690,(R (R Z7843 u44 44) u108 108),Z3690,Z3690⟩⟩,⟨⟨Z797,Z5018,Z797,Z797⟩,⟨Z1903,(R (R Z5593 u32 32) u96 96),Z1903,Z1903⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R (R Z7133 u28 28) u44 44) u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4386,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z5229,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z5703,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7481 u52 52),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z499,Z4635,Z499,Z499⟩,⟨Z1393,(R Z5352 u90 90),Z1393,Z1393⟩,⟨Z2413,(R Z5851 u127 127),Z2413,Z2413⟩,⟨Z3498,(R Z7703 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z652,Z4869,Z652,Z652⟩,⟨(R u98 (R Z1764 u66 66) 98),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2646,(R Z6915 u52 52),Z2646,Z2646⟩,Z3739⟩,⟨⟨Z882,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),Z882,Z882⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R Z5609 u32 32) u96 96),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨Z2854,(R (R Z7211 u44 44) u108 108),Z2854,Z2854⟩,(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4118 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R (R (R Z5117 u32 32) u84 84) u96 96),Z976,Z976⟩,⟨(R u71 Z2013 71),(R (R Z5629 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2911,Z7284,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4447 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1206 u32 32),Z5269,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u98 Z2171 98),Z5759,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3323,(R (R Z7548 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z544,(R Z4730 u127 127),Z544,Z544⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5383 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2463,Z6759,Z2463,Z2463⟩,⟨Z3569,(R (R Z7761 u28 28) u52 52),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z710 7),(R Z4949 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1813,(R (R Z5519 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2698,(R Z6982 u28 28),Z2698,Z2698⟩,Z3789⟩⟩,⟨⟨⟨Z162,(R Z4178 u84 84),Z162,Z162⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z5157 u84 84),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z2047,(R (R Z5645 u32 32) u96 96),Z2047,Z2047⟩,⟨(R u121 Z2955 121),Z7367,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4485,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u30 Z1293 30),(R Z5306 u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2239 u108 108),Z5794,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3378,(R (R Z7614 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z584,(R (R (R Z4786 u32 32) u90 90) u96 96),Z584,Z584⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5402 u90 90) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),(R (R Z6825 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,(R (R Z7819 u44 44) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4987 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1863,Z5559,Z1863,Z1863⟩,⟨(R (R Z2740 u54 54) u61 61),Z7048,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3835⟩⟩,⟨⟨⟨Z270,(R (R Z4311 u90 90) u127 127),Z270,Z270⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5199 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2072,(R Z5679 u127 127),Z2072,Z2072⟩,⟨(R u57 Z3033 57),(R Z7446 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z459,(R Z4586 u127 127),Z459,Z459⟩,⟨Z1377,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1377,Z1377⟩,⟨(R (R Z2344 u110 110) u125 125),Z5821,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3437,(R (R Z7674 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z629,(R (R Z4833 u32 32) u96 96),Z629,Z629⟩,⟨(R u98 Z1741 98),Z5429,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2629,Z6875,Z2629,Z2629⟩,⟨Z3708,Z7847,Z3708,Z3708⟩⟩,⟨⟨(R Z808 u96 96),Z5029,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1911,(R (R (R Z5597 u32 32) u96 96) u127 127),Z1911,Z1911⟩,⟨Z2828,(R (R Z7163 u44 44) u108 108),Z2828,Z2828⟩,Z3881⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z4423 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R (R Z5236 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2102 57),(R Z5707 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3106,(R Z7488 u52 52),Z3106,Z3106⟩⟩,⟨⟨Z517,(R Z4647 u127 127),Z517,Z517⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5364 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2420,(R Z5865 u127 127),Z2420,Z2420⟩,⟨Z3505,(R (R Z7727 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z657,(R Z4888 u127 127),Z657,Z657⟩,⟨Z1770,Z5479,Z1770,Z1770⟩,⟨Z2652,Z6925,Z2652,Z2652⟩,Z3758⟩,⟨⟨(R (R (R Z915 u66 66) u81 81) u90 90),(R (R Z5080 u84 84) u90 90),(R (R (R Z915 u66 66) u81 81) u90 90),(R (R (R Z915 u66 66) u81 81) u90 90)⟩,⟨(R u98 Z1963 98),(R (R Z5613 u32 32) u96 96),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2863,(R Z7236 u52 52),Z2863,Z2863⟩,(R (R Z3998 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4030,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,(R (R (R Z5087 u84 84) u90 90) u127 127),Z938,Z938⟩,⟨(R u7 Z1986 7),(R (R Z5618 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2875 u127 127),(R Z7252 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4430 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R Z5241 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z5723,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7512 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z523,Z4666,Z523,Z523⟩,⟨(R u30 Z1449 30),(R (R Z5372 u90 90) u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2432,(R Z5871 u127 127),Z2432,Z2432⟩,⟨Z3519,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z679,(R Z4911 u84 84),Z679,Z679⟩,⟨Z1790,(R Z5508 u127 127),Z1790,Z1790⟩,⟨Z2659,Z6931,Z2659,Z2659⟩,Z3763⟩⟩,⟨⟨⟨Z88,(R (R (R Z4139 u32 32) u84 84) u96 96),Z88,Z88⟩,⟨Z1023,(R (R (R Z5122 u32 32) u84 84) u96 96),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R (R Z5634 u32 32) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u128 Z2922 128),(R Z7290 u52 52),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4455 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1231 u84 84),(R Z5284 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2207,(R Z5782 u127 127),Z2207,Z2207⟩,⟨Z3337,(R (R Z7563 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z551,Z4748,Z551,Z551⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R Z5389 u90 90) u127 127),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R u128 Z2488 128),(R Z6777 u52 52),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3579,(R (R Z7766 u28 28) u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4966 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,Z5533,Z1825,Z1825⟩,⟨Z2709,(R (R Z6999 u28 28) u52 52),Z2709,Z2709⟩,Z3808⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4206,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1079,(R Z5175 u84 84),Z1079,Z1079⟩,⟨Z2055,(R (R Z5650 u32 32) u96 96),Z2055,Z2055⟩,⟨(R u121 Z2963 121),Z7389,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4509 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R Z5318 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z5803,Z2310,Z2310⟩,⟨Z3386,(R (R (R Z7628 u44 44) u52 52) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R Z595 u108 108),(R Z4797 u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5409 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2560,(R Z6841 u28 28),Z2560,Z2560⟩,⟨Z3663,(R (R (R Z7828 u44 44) u52 52) u108 108),Z3663,Z3663⟩⟩,⟨⟨Z776,Z5000,Z776,Z776⟩,⟨Z1893,(R Z5585 u127 127),Z1893,Z1893⟩,⟨Z2757,Z7077,Z2757,Z2757⟩,Z3858⟩⟩,⟨⟨⟨Z289,Z4334,Z289,Z289⟩,⟨(R u7 Z1135 7),(R Z5206 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2078,Z5688,Z2078,Z2078⟩,⟨(R u121 Z3058 121),(R Z7452 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z479,Z4602,Z479,Z479⟩,⟨Z1386,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1386,Z1386⟩,⟨Z2402,Z5840,Z2402,Z2402⟩,⟨Z3469,(R (R (R Z7683 u44 44) u52 52) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z638,Z4850,Z638,Z638⟩,⟨(R u98 Z1750 98),(R (R Z5435 u32 32) u96 96),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2637 u52 52),(R Z6881 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3716,(R Z7852 u52 52),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z823 1),(R Z5056 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u69 69),(R (R Z5602 u32 32) u96 96),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2834,Z7179,Z2834,Z2834⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4049 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5105 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z5622 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,(R (R Z7261 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4437 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1189,(R (R Z5245 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u121 Z2128 121),Z5736,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7524 u28 28),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z531,Z4698,Z531,Z531⟩,⟨Z1487,(R Z5376 u90 90),Z1487,Z1487⟩,⟨(R Z2448 u127 127),(R Z6729 u52 52),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3525,(R Z7751 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R Z699 u94 94),Z4928,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1794,(R (R Z5512 u32 32) u96 96),Z1794,Z1794⟩,⟨Z2663,(R Z6944 u52 52),Z2663,Z2663⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4149 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),Z1051,Z1051⟩,⟨Z2035,(R (R Z5638 u32 32) u96 96),Z2035,Z2035⟩,⟨(R u57 Z2939 57),(R Z7305 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4463 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R Z5291 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2226,Z5786,Z2226,Z2226⟩,⟨Z3352,(R (R Z7584 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z573,(R Z4753 u84 84),Z573,Z573⟩,⟨Z1572,(R Z5394 u90 90),Z1572,Z1572⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6791 u52 52),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3611,(R Z7785 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4980 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1847 98),Z5543,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2716 u84 84),Z7022,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5185 u84 84),Z1088,Z1088⟩,⟨Z2061,Z5655,Z2061,Z2061⟩,⟨(R u57 Z3020 57),(R (R Z7407 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4539,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R (R Z5326 u90 90) u127 127),Z1369,Z1369⟩,⟨(R (R Z2320 u46 46) u61 61),Z5812,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,(R (R Z7639 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z599,(R (R Z4826 u32 32) u96 96),Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z5413 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R Z6852 u44 44) u108 108),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3675,(R (R Z7837 u44 44) u108 108),Z3675,Z3675⟩⟩,⟨⟨Z785,Z5013,Z785,Z785⟩,⟨Z1899,(R (R Z5590 u32 32) u96 96),Z1899,Z1899⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7105 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4370 u32 32) u96 96),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u7 Z1143 7),(R Z5221 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2082,Z5699,Z2082,Z2082⟩,⟨Z3071,(R Z7477 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R Z4618 u127 127),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1390,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1390,Z1390⟩,⟨Z2408,(R Z5846 u127 127),Z2408,Z2408⟩,⟨Z3489,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R Z647 u69 69),Z4865,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R (R Z5439 u32 32) u96 96),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨Z2643,Z6901,Z2643,Z2643⟩,Z3735⟩,⟨⟨Z875,(R Z5066 u84 84),Z875,Z875⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R Z5606 u32 32) u96 96),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2843,Z7197,Z2843,Z2843⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4071 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z969 u81 81),(R Z5112 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u71 Z2007 71),(R (R Z5626 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7276 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4443 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1201,Z5250,Z1201,Z1201⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5753,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3318,(R Z7530 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z540,Z4722,Z540,Z540⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5380 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2452 u127 127),(R Z6746 u52 52),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3564,(R (R Z7757 u28 28) u52 52),Z3564,Z3564⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4945 u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1802,(R (R Z5516 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2694,(R Z6969 u52 52),Z2694,Z2694⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4166 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z5146 u84 84),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2044,(R (R (R Z5642 u32 32) u96 96) u127 127),Z2044,Z2044⟩,⟨(R u57 Z2946 57),(R Z7341 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4474,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5297 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2236 u108 108),Z5790,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3373,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z578,Z4770,Z578,Z578⟩,⟨Z1591,(R Z5399 u90 90),Z1591,Z1591⟩,⟨(R u57 Z2518 57),(R Z6808 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R (R (R Z7792 u44 44) u52 52) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4984 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1856 98),Z5551,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2731,(R (R Z7031 u44 44) u108 108),Z2731,Z2731⟩,Z3830⟩⟩,⟨⟨⟨Z247,(R Z4282 u90 90),Z247,Z247⟩,⟨Z1108,(R (R Z5192 u84 84) u127 127),Z1108,Z1108⟩,⟨Z2069,Z5665,Z2069,Z2069⟩,⟨(R u57 Z3030 57),(R Z7434 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z452,Z4578,Z452,Z452⟩,⟨Z1374,(R Z5333 u90 90),Z1374,Z1374⟩,⟨Z2336,Z5817,Z2336,Z2336⟩,⟨Z3428,(R (R Z7656 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z625,(R (R Z4830 u32 32) u96 96),Z625,Z625⟩,⟨(R u65 Z1704 65),(R (R Z5417 u90 90) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u98 Z2602 98),(R (R Z6870 u44 44) u108 108),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3691,(R (R (R Z7844 u44 44) u52 52) u108 108),Z3691,Z3691⟩⟩,⟨⟨Z799,Z5019,Z799,Z799⟩,⟨Z1905,(R (R Z5594 u32 32) u96 96),Z1905,Z1905⟩,⟨Z2825,(R (R Z7135 u28 28) u52 52),Z2825,Z2825⟩,Z3868⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4418 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z5233,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),(R Z5704 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7483 u44 44) u108 108),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z503,Z4639,Z503,Z503⟩,⟨Z1430,(R Z5360 u90 90),Z1430,Z1430⟩,⟨Z2415,(R Z5852 u127 127),Z2415,Z2415⟩,⟨Z3500,(R (R Z7714 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z653,(R Z4875 u127 127),Z653,Z653⟩,⟨Z1765,Z5457,Z1765,Z1765⟩,⟨Z2647,Z6920,Z2647,Z2647⟩,Z3754⟩,⟨⟨Z887,(R (R Z5076 u84 84) u90 90),Z887,Z887⟩,⟨(R u98 Z1951 98),(R (R Z5610 u32 32) u96 96),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2855,(R Z7213 u52 52),Z2855,Z2855⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4125 u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R (R (R Z5118 u32 32) u84 84) u96 96),Z982,Z982⟩,⟨(R u71 Z2016 71),(R (R Z5630 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u128 Z2912 128),(R Z7285 u52 52),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4450 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,Z5275,Z1212,Z1212⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5761,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3326,(R (R Z7557 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z545,(R (R Z4738 u32 32) u96 96),Z545,Z545⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5384 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6760 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3570,(R Z7762 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),(R Z4950 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1814,Z1814⟩,⟨Z2700,(R (R Z6988 u44 44) u108 108),Z2700,Z2700⟩,Z3801⟩⟩,⟨⟨⟨Z163,(R Z4182 u84 84),Z163,Z163⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z5161 u84 84),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z2048,(R (R (R Z5646 u32 32) u96 96) u127 127),Z2048,Z2048⟩,⟨(R u121 Z2956 121),(R Z7368 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4486,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u30 Z1305 30),Z5308,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2240 u108 108),Z5796,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3380,(R (R Z7623 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z586,(R Z4793 u90 90),Z586,Z586⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5405 u90 90),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2544 121),(R Z6829 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3651,(R Z7821 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4988 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1869 u108 108),Z5561,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7051 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3837⟩⟩,⟨⟨⟨Z271,(R (R Z4317 u32 32) u96 96),Z271,Z271⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5201 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2073,Z5680,Z2073,Z2073⟩,⟨(R u57 Z3034 57),(R Z7448 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z462,(R Z4587 u127 127),Z462,Z462⟩,⟨Z1378,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1378,Z1378⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5827 u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3439,Z7675,Z3439,Z3439⟩⟩,⟨⟨Z631,(R (R Z4834 u32 32) u96 96),Z631,Z631⟩,⟨(R u98 Z1743 98),(R (R Z5431 u32 32) u96 96),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2632,(R Z6876 u52 52),Z2632,Z2632⟩,⟨Z3710,(R Z7848 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R Z809 u96 96),(R Z5035 u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1914,(R (R Z5598 u32 32) u96 96),Z1914,Z1914⟩,⟨Z2829,Z7164,Z2829,Z2829⟩,Z3882⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z4425 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R (R Z5237 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),Z5711,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 Z3115 128),(R Z7491 u28 28),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z518,Z4654,Z518,Z518⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5365 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2423,Z5866,Z2423,Z2423⟩,⟨Z3506,(R (R (R Z7728 u44 44) u52 52) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z663,Z4891,Z663,Z663⟩,⟨Z1771,(R Z5498 u127 127),Z1771,Z1771⟩,⟨Z2655,Z6926,Z2655,Z2655⟩,Z3759⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5614 u32 32) u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2864,(R Z7238 u28 28),Z2864,Z2864⟩,Z4010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36873 ok36873)
