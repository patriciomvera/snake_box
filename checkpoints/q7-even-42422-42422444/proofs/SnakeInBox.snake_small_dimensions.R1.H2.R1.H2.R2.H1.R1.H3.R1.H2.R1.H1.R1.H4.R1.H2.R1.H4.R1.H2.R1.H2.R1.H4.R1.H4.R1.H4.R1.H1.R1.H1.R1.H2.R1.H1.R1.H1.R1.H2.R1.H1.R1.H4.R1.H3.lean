import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s29395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 1080987063388209192) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 7305577260705321746440) (lf 112713566560397) (lf 112713566560397)) (lf 7584194637)) (node (node (lf 79174032212100) (lf 1080990363466727526) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446957) (lf 8855473077860397006892) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 666609717644263436) (lf 117112149942421) (lf 117112149942421)) (lf 2040055)) (node (node (lf 1450129) (lf 1080989262411497496) (lf 1450129) (lf 1450129)) (node (lf 175926223028272) (lf 9150503904843137646664) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245001371) (lf 882787995705966614) (lf 122610245001371) (lf 122610245001371)) (lf 3277079)) (node (node (lf 10478164998020038557708) (lf 8855392004271011168284) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 15503794375) (lf 8855464092651374805076) (lf 15503794375) (lf 15503794375)) (node (lf 1035953273856082082) (lf 108864000032838) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490133))) (node (node (node (lf 1335429) (lf 1105960) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 16643981352) (lf 11745468587) (lf 11745468587)) (node (lf 5302214727) (lf 7969741112153366380552) (lf 5302214727) (lf 5302214727)) (lf 110620845065368920025317422)) (node (node (lf 81000833945388945089052676) (lf 918820090991050776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080961229026328720) (lf 8412634131997808754742) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564253847) (lf 747674510937079820) (lf 14564253847) (lf 14564253847)) (lf 1007723)) (node (node (lf 83418980732527781374738436) (lf 1026906483658653724) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13356277955) (lf 9150620998433449492552) (lf 13356277955) (lf 13356277955)) (node (lf 6241755165) (lf 909811792493494298) (lf 6241755165) (lf 6241755165)) (lf 3260711)) (node (node (lf 6375596055) (lf 1116978477548781596) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852101) (lf 131956025983066) (lf 48933703852101) (lf 48933703852101)) (node (lf 65427854647335) (lf 972885277557784644) (lf 65427854647335) (lf 65427854647335)) (lf 3440993))) (node (node (node (lf 1409392645) (lf 900825483422728203) (lf 1409392645) (lf 1409392645)) (node (lf 15906218155) (lf 7527172396562072010796) (lf 15906218155) (lf 15906218155)) (node (lf 53331750395977) (lf 855758702970912776) (lf 53331750395977) (lf 53331750395977)) (lf 13577312605488510992432)) (node (node (lf 253963) (lf 954857684640038936) (lf 253963) (lf 253963)) (node (lf 1107989974287310998) (lf 8265042170506912530496) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 53332287332377) (lf 882782498147827724) (lf 53332287332377) (lf 53332287332377)) (lf 17248952513)) (node (node (lf 10256632915856673923078) (lf 94568469331996) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 97926681079912863791333380) (lf 981896876067078220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12913153249393756454942) (lf 101166210678822) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277119)) (node (node (lf 15100780689) (lf 1008911876090232872) (lf 15100780689) (lf 15100780689)) (node (lf 118760746303684) (lf 15301689444) (lf 118760746303684) (lf 118760746303684)) (node (lf 66527500755045) (lf 1071975465952804952) (lf 66527500755045) (lf 66527500755045)) (lf 3441003))) (node (node (node (lf 319495) (lf 13690830859) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 8412670155297269645356) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 972852293282758664) (lf 14295916739) (lf 14295916739)) (lf 1007715)) (node (node (lf 1433759) (lf 981896874993221656) (lf 1433759) (lf 1433759)) (node (lf 1423172670715166748) (lf 8855446067257749012544) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 16711885001) (lf 7969876226739257507860) (lf 16711885001) (lf 16711885001)) (lf 3178765)) (node (node (lf 10671595675) (lf 7822320292945868685340) (lf 10671595675) (lf 10671595675)) (node (lf 125908377182341) (lf 1117004865827848268) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401323098192) (lf 855780693203468336) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3342663)) (node (node (lf 11476983971) (lf 1035940071326973992) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 96764875636784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 66528037642281) (lf 3252619)))) (node (node (node (node (lf 548869) (lf 2684551179) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 125351439925288) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886822541) (lf 6493929528659879837704) (lf 130305886822541) (lf 130305886822541)) (lf 7315497005)) (node (node (lf 106507) (lf 1106026) (lf 106507) (lf 106507)) (node (lf 91882494582086001678942224) (lf 11543593004) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510330671253) (lf 7453160222693544607756) (lf 121510330671253) (lf 121510330671253)) (lf 2023607)) (node (node (lf 1812127763) (lf 136347495776280) (lf 1812127763) (lf 1812127763)) (node (lf 141300197744825) (lf 9150539933640156676168) (lf 141300197744825) (lf 141300197744825)) (node (lf 999920078253801626) (lf 891795196571336726) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162395)) (node (node (lf 86322065875085) (lf 981870487788011548) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486430125394151096454) (lf 1117009263874359380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134604255219359170628) (lf 118759604551760) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3342681))) (node (node (node (lf 1597575) (lf 900814488306286603) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 819749697295401004) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7010555456314998652936) (lf 7449862223) (lf 7449862223)) (lf 132507192058031)) (node (node (lf 112711552868493) (lf 1080949679992307736) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515669) (lf 9150566945342316298294) (lf 1515669) (lf 1515669)) (node (lf 16577716423) (lf 765688907835981836) (lf 16577716423) (lf 16577716423)) (lf 893021)) (node (node (lf 117108525670547) (lf 10469310492) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624729795) (lf 9150666034429723279432) (lf 13624729795) (lf 13624729795)) (node (lf 14832853149) (lf 828755801064947750) (lf 14832853149) (lf 14832853149)) (lf 3457321)) (node (node (lf 1564831) (lf 819749693805658152) (lf 1564831) (lf 1564831)) (node (lf 48933166948361) (lf 126458870415456) (lf 48933166948361) (lf 48933166948361)) (node (lf 127008828350631) (lf 999906876395864132) (lf 127008828350631) (lf 127008828350631)) (lf 3375461))) (node (node (node (lf 10000343173) (lf 12886040640) (lf 10000343173) (lf 10000343173)) (node (lf 15906218125) (lf 900814490588217388) (lf 15906218125) (lf 15906218125)) (node (lf 62128917192777) (lf 7969876220142187741192) (lf 62128917192777) (lf 62128917192777)) (lf 141303419363505)) (node (node (lf 81605370723245044590002182) (lf 1080958476085461016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711622839) (lf 8265060184905422045248) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769417) (lf 909804097522712588) (lf 66526963769417) (lf 66526963769417)) (lf 3195139)) (node (node (lf 12282224791) (lf 8412535038512355262492) (lf 12282224791) (lf 12282224791)) (node (lf 117111747289283) (lf 8412724216084984234060) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025195727) (lf 882796793409601574) (lf 123710025195727) (lf 123710025195727)) (lf 3440961)) (node (node (lf 123155906789520) (lf 1116998268757737512) (lf 123155906789520) (lf 123155906789520)) (node (lf 118760746303624) (lf 15435907174) (lf 118760746303624) (lf 118760746303624)) (lf 62129454243913) (lf 3211631))) (node (node (node (lf 1368199) (lf 14227767307) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 116559775957036) (lf 16040468655) (lf 16040468655)) (node (lf 1728659) (lf 5682263784414951669772) (lf 1728659) (lf 1728659)) (lf 2023651)) (node (node (lf 1187857) (lf 1117004865827602456) (lf 1187857) (lf 1187857)) (node (lf 1432179319744348190) (lf 8855464081656258527296) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 136904298930377) (lf 81370840432660) (lf 136904298930377) (lf 136904298930377)) (lf 3326221)) (node (node (lf 10671579283) (lf 8855337961075482624028) (lf 10671579283) (lf 10671579283)) (node (lf 8412670170696942895236) (lf 136353133035596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305049) (lf 972874282441506864) (lf 15101305049) (lf 15101305049)) (lf 3375437)) (node (node (lf 1876131) (lf 13690830888) (lf 1876131) (lf 1876131)) (node (lf 981897982089117834) (lf 1071953476190060592) (lf 981897982089117834) (lf 981897982089117834)) (lf 61030076604459) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 123154631229464) (lf 548875) (lf 548875)) (node (lf 57727112241161) (lf 1080990361923141672) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464460) (lf 8781325793804024987656) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 15906676941)) (node (node (lf 1155211) (lf 16107266160) (lf 1155211) (lf 1155211)) (node (lf 132503030849709) (lf 7379562420672666271798) (lf 132503030849709) (lf 132503030849709)) (node (lf 990909030104334484) (lf 7231817308207136849932) (lf 990909030104334484) (lf 990909030104334484)) (lf 1693419988264583256)) (node (node (lf 10403111059) (lf 16643981336) (lf 10403111059) (lf 10403111059)) (node (lf 12953526449) (lf 9150593976835685220424) (lf 12953526449) (lf 12953526449)) (node (lf 6241869909) (lf 7231889373497756303386) (lf 6241869909) (lf 6241869909)) (lf 3293467)) (node (node (lf 14832345237) (lf 1008892085552283676) (lf 14832345237) (lf 14832345237)) (node (lf 57729259987013) (lf 123159932829786) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369789637) (lf 1071975470918910040) (lf 15369789637) (lf 15369789637)) (lf 3473755))) (node (node (node (lf 1335443) (lf 1080958477897957420) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786292748) (lf 7527136367765052981292) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972615) (lf 792708308187611144) (lf 14966972615) (lf 14966972615)) (lf 1080995317645164718)) (node (node (lf 6346382602072256233604) (lf 109955994943512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091751) (lf 123157516910646) (lf 105015777091751) (lf 105015777091751)) (node (lf 999917878626533526) (lf 7305703363693911605260) (lf 999917878626533526) (lf 999917878626533526)) (lf 2105581)) (node (node (lf 14295474325) (lf 7822194192156302082076) (lf 14295474325) (lf 14295474325)) (node (lf 15235375299) (lf 8265096220299510841420) (lf 15235375299) (lf 15235375299)) (node (lf 14832804045) (lf 792724800862027814) (lf 14832804045) (lf 14832804045)) (lf 3391789)) (node (node (lf 14966579355) (lf 1116987273641295912) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874249) (lf 9150666047623862812768) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805189808295) (lf 108858631127110) (lf 135805189808295) (lf 135805189808295)) (lf 3506533))) (node (node (node (lf 1155205) (lf 13422878792) (lf 1155205) (lf 1155205)) (node (lf 3288719399) (lf 8265060173910305767468) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298487312) (lf 891787498379329544) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1153054011731837104)) (node (node (lf 1433745) (lf 918839882200645656) (lf 1433745) (lf 1433745)) (node (lf 12819194011) (lf 8412670166292385923136) (lf 12819194011) (lf 12819194011)) (node (lf 12691792317210304249880) (lf 6272586620770541846548) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3482023)) (node (node (lf 48929945346057) (lf 8265006121918684200988) (lf 48929945346057) (lf 48929945346057)) (node (lf 125907840344261) (lf 9150593979034708475980) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070879) (lf 972868785957175334) (lf 14967070879) (lf 14967070879)) (lf 3547567)) (node (node (lf 123158188490896) (lf 1026930672914726952) (lf 123158188490896) (lf 123158188490896)) (node (lf 58829979639883) (lf 1117024657037197418) (lf 58829979639883) (lf 58829979639883)) (lf 57731273269289) (lf 3309935))) (node (node (node (lf 22541666230281) (lf 14630469643) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819226791) (lf 1008900881645305900) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 828743704692031500) (lf 48933972254741) (lf 48933972254741)) (lf 991349)) (node (node (lf 3288473609) (lf 116555346771992) (lf 3288473609) (lf 3288473609)) (node (lf 106115691372719) (lf 12885770304) (lf 106115691372719) (lf 106115691372719)) (node (lf 104576584825608357357961290) (lf 828753600967917590) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260687)) (node (node (lf 1286173) (lf 8265060165114212745244) (lf 1286173) (lf 1286173)) (node (lf 12027628456416746422278) (lf 9150566961834990714964) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 6913040483) (lf 999895881279586352) (lf 6913040483) (lf 6913040483)) (lf 3178833)) (node (node (lf 125355869618308) (lf 1080980466318344232) (lf 125355869618308) (lf 125355869618308)) (node (lf 42336231399437) (lf 6493884492663606050824) (lf 42336231399437) (lf 42336231399437)) (lf 109412288167125515646877738) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035913685262712860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122667527872520) (lf 136347495776296) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 5436465227) (lf 828753600028393480) (lf 5436465227) (lf 5436465227)) (lf 1957999)) (node (node (lf 1155085) (lf 16644137080) (lf 1155085) (lf 1155085)) (node (lf 132503030833297) (lf 8265042165009354391606) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967054535) (lf 828753600296828940) (lf 14967054535) (lf 14967054535)) (lf 140754200477880)) (node (node (lf 1220629) (lf 918820090991149084) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 8855464086054305038408) (lf 1597507) (lf 1597507)) (node (lf 6510321741) (lf 882806692369694746) (lf 6510321741) (lf 6510321741)) (lf 3522845)) (node (node (lf 2080595991) (lf 125354795368476) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 126458467762266) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029942616135) (lf 891817186803892286) (lf 61029942616135) (lf 61029942616135)) (lf 3318163))) (node (node (node (lf 1089541) (lf 11543863340) (lf 1089541) (lf 1089541)) (node (lf 11879686315) (lf 864785693569187884) (lf 11879686315) (lf 11879686315)) (node (lf 53331750412365) (lf 972878683709308936) (lf 53331750412365) (lf 53331750412365)) (lf 62129856913457)) (node (node (lf 7527046286980775231620) (lf 131948911853592) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669479) (lf 12214681654) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568218308758) (lf 909828289194442764) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 17249018097)) (node (node (lf 30238650343447) (lf 8486276978811053899804) (lf 30238650343447) (lf 30238650343447)) (node (lf 55530505183301) (lf 9150539935839179931724) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826911) (lf 909828290939273254) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 12953313437) (lf 1026920777309929512) (lf 12953313437) (lf 12953313437)) (node (lf 119310502125765) (lf 9150621013826612281444) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108012517094375590) (lf 118754235842640) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457383))) (node (node (node (lf 1613957) (lf 1008918476045942860) (lf 1613957) (lf 1613957)) (node (lf 4228243499) (lf 9150503889449974857772) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 909801896888844296) (lf 6107603027) (lf 6107603027)) (lf 958547)) (node (node (lf 1695883) (lf 1008916274136809496) (lf 1695883) (lf 1695883)) (node (lf 1392794) (lf 8412697187890150195264) (lf 1392794) (lf 1392794)) (node (lf 14564368585) (lf 7969741118750436147220) (lf 14564368585) (lf 14564368585)) (lf 3227913)) (node (node (lf 1269787) (lf 8855301932278463594524) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 9150611993433217990732) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332555800657) (lf 909820590197129258) (lf 53332555800657) (lf 53332555800657)) (lf 3211591)) (node (node (lf 6644097059) (lf 13422362664) (lf 6644097059) (lf 6644097059)) (node (lf 113813212455107) (lf 666609718516678668) (lf 113813212455107) (lf 113813212455107)) (lf 66527500738633) (lf 3441009))) (node (node (node (lf 79791760533807327459983364) (lf 15033171979) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 1026915280154820652) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400518164) (lf 7453151215494289850380) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8121147495)) (node (node (lf 1187981) (lf 1026943867054456856) (lf 1187981) (lf 1187981)) (node (lf 864796144030826654) (lf 8043699260418551283784) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610379350219) (lf 7969786155846221561878) (lf 122610379350219) (lf 122610379350219)) (lf 3326229)) (node (node (lf 51129237020685) (lf 8043735265026314502172) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490512067) (lf 1008922871877861460) (lf 13490512067) (lf 13490512067)) (node (lf 15369789635) (lf 972885284000301124) (lf 15369789635) (lf 15369789635)) (lf 3375445)) (node (node (lf 88859811084653856798556166) (lf 1080983764853276712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939107644646129676) (lf 630578719991365640) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315742821) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 1117015860944044072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849485) (lf 666607517010395144) (lf 121509793849485) (lf 121509793849485)) (lf 7584194605)) (node (node (lf 900799099506311300) (lf 1117019160485757030) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416572945) (lf 126455380754476) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510599237829) (lf 8781316788803793485836) (lf 121510599237829) (lf 121510599237829)) (lf 16712130743)) (node (node (lf 1204243) (lf 15301640216) (lf 1204243) (lf 1204243)) (node (lf 175926223011888) (lf 112163608428616) (lf 175926223011888) (lf 175926223011888)) (node (lf 120410684874907) (lf 7969876227838769135638) (lf 120410684874907) (lf 120410684874907)) (lf 3293463)) (node (node (lf 10537361557) (lf 116558702215196) (lf 10537361557) (lf 10537361557)) (node (lf 13893165251) (lf 9150611997831264501844) (lf 13893165251) (lf 13893165251)) (node (lf 1876069) (lf 1071965575314260038) (lf 1876069) (lf 1876069)) (lf 3539285))) (node (node (node (lf 1597573) (lf 327691) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 7379517379178834346028) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 747672311913824264) (lf 6375989323) (lf 6375989323)) (lf 13503521126143666798638)) (node (node (lf 81000834017446539126980612) (lf 954848888546885656) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8855301943827497320592) (lf 112162400469046) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967005383) (lf 7231889365801174908940) (lf 14967005383) (lf 14967005383)) (lf 1007707)) (node (node (lf 10182981044251920580612) (lf 1035913683047612444) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13624713411) (lf 126457259802696) (lf 13624713411) (lf 13624713411)) (node (lf 15101305051) (lf 7969903251635556663322) (lf 15101305051) (lf 15101305051)) (lf 3309863)) (node (node (lf 6375858207) (lf 10469851164) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874309) (lf 136354072559706) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798886) (lf 107759119499332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473761))) (node (node (node (lf 4630618117) (lf 1026926277485690944) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 7822320301741961707564) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 7305793433487435923464) (lf 62127843418185) (lf 62127843418185)) (lf 13577312605488510795824)) (node (node (lf 647179) (lf 1008900880973791256) (lf 647179) (lf 647179)) (node (lf 1107986675685179542) (lf 8855337980866691924032) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 66526426865737) (lf 882782499758440460) (lf 66526426865737) (lf 66526426865737)) (lf 17248821441)) (node (node (lf 10256632915856606773254) (lf 7379517370382741323804) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 112713432342723) (lf 8855419052257054507084) (lf 112713432342723) (lf 112713432342723)) (node (lf 1576312652513787934) (lf 1071957877524906022) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3309887)) (node (node (lf 15101075613) (lf 1026926274868150312) (lf 15101075613) (lf 15101075613)) (node (lf 972888033719779464) (lf 9150666049822886068324) (lf 972888033719779464) (lf 972888033719779464)) (lf 57731273498697) (lf 3457387))) (node (node (node (lf 581639) (lf 1035944471588290644) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 954857686116761644) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 999873891047030792) (lf 14295916691) (lf 14295916691)) (lf 1007699)) (node (node (lf 1695903) (lf 1008918473160097816) (lf 1695903) (lf 1695903)) (node (lf 1564735) (lf 9150593972437638709312) (lf 1564735) (lf 1564735)) (node (lf 123709622493385) (lf 882786897804951572) (lf 123709622493385) (lf 123709622493385)) (lf 3195149)) (node (node (lf 10537361555) (lf 8043681221830785957916) (lf 10537361555) (lf 10537361555)) (node (lf 8412670172896167502018) (lf 13691076684) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321437) (lf 891809488611885104) (lf 15101321437) (lf 15101321437)) (lf 3490121)) (node (node (lf 15235080355) (lf 112157300195368) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 972874284387729456) (lf 927853687049044106) (lf 927853687049044106)) (lf 62129453998121) (lf 3375481)))) (node (node (node (node (lf 286727) (lf 94560952975371) (lf 286727) (lf 286727)) (node (lf 8486322024707295297670) (lf 1080989262411497512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097464516) (lf 7305586267904576503816) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16175177957)) (node (node (lf 221195) (lf 868363) (lf 221195) (lf 221195)) (node (lf 91882494649641645491159056) (lf 9150666019036560490540) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 990910679573217476) (lf 6125012663782550487052) (lf 990910679573217476) (lf 990910679573217476)) (lf 2039929)) (node (node (lf 10134659219) (lf 868376) (lf 10134659219) (lf 10134659219)) (node (lf 12953575601) (lf 116561655005256) (lf 12953575601) (lf 12953575601)) (node (lf 990912328639266970) (lf 82470352060438) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195163)) (node (node (lf 121506572230805) (lf 8855419025868775440412) (lf 121506572230805) (lf 121506572230805)) (node (lf 1646665) (lf 14227947604) (lf 1646665) (lf 1646665)) (node (lf 13134604257418382426180) (lf 12348883024) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3359067))) (node (node (node (lf 1204363) (lf 981879282806915083) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 8855256905078282829868) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 7305703361494888349704) (lf 13893198023) (lf 13893198023)) (lf 131957436235982)) (node (node (lf 112710479093893) (lf 1116978477548142616) (lf 112710479093893) (lf 112710479093893)) (node (lf 1507476) (lf 119858981978166) (lf 1507476) (lf 1507476)) (node (lf 14966907031) (lf 7969759128750899150860) (lf 14966907031) (lf 14966907031)) (lf 892989)) (node (node (lf 14295408787) (lf 6715389547731715719196) (lf 14295408787) (lf 14295408787)) (node (lf 14161600707) (lf 131954818023496) (lf 14161600707) (lf 14161600707)) (node (lf 15101305045) (lf 828759099599880230) (lf 15101305045) (lf 15101305045)) (lf 3522857)) (node (node (lf 1826975) (lf 864785690750451752) (lf 1826975) (lf 1826975)) (node (lf 57729259970569) (lf 1080987063388291168) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941383) (lf 1071964470836527172) (lf 135805726941383) (lf 135805726941383)) (lf 3391845))) (node (node (node (lf 1122437) (lf 918844280247222283) (lf 1122437) (lf 1122437)) (node (lf 1062946280693907596) (lf 109962706092076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192721) (lf 882780300735184904) (lf 62128917192721) (lf 62128917192721)) (lf 140753663541484)) (node (node (lf 1187979) (lf 1116987273641295896) (lf 1187979) (lf 1187979)) (node (lf 136902151184567) (lf 8412634137495366893632) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287234073) (lf 76972793921548) (lf 53332287234073) (lf 53332287234073)) (lf 3252619)) (node (node (lf 819742003734659206) (lf 100066027552796) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125907840311491) (lf 8486511192379956658252) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321423) (lf 891803991053746214) (lf 15101321423) (lf 15101321423)) (lf 3473729)) (node (node (lf 123158188507292) (lf 12885426216) (lf 123158188507292) (lf 123158188507292)) (node (lf 118760746287240) (lf 9150666050922397696102) (lf 118760746287240) (lf 118760746287240)) (lf 62129454243881) (lf 3244399))) (node (node (node (lf 1630343) (lf 14228217940) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 981879283881033772) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 6124985642184786214924) (lf 14698569923) (lf 14698569923)) (lf 2023635)) (node (node (lf 1140957193) (lf 13690830872) (lf 1140957193) (lf 1140957193)) (node (lf 12953575607) (lf 125357211287616) (lf 12953575607) (lf 12953575607)) (node (lf 1117015867454554312) (lf 972858890352525332) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3162383)) (node (node (lf 14698143899) (lf 9150485866255372320796) (lf 14698143899) (lf 14698143899)) (node (lf 8412670172895966150788) (lf 8265123246295321624660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248821465) (lf 96764003221552) (lf 17248821465) (lf 17248821465)) (lf 3440973)) (node (node (lf 1417349) (lf 1008922871206674472) (lf 1417349) (lf 1417349)) (node (lf 1679437) (lf 5460866824533992112136) (lf 1679437) (lf 1679437)) (lf 109412288176133265261609034) (lf 3473785)))) (node (node (node (node (lf 286739) (lf 1105944) (lf 286739) (lf 286739)) (node (lf 57727649128457) (lf 1117019159478976552) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854107422429315212) (lf 6272586614173472079880) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906676909)) (node (node (lf 1269899) (lf 16643981319) (lf 1269899) (lf 1269899)) (node (lf 132504104607919) (lf 8265006136212335362102) (lf 132504104607919) (lf 132504104607919)) (node (lf 990910679573102740) (lf 7305604284502109274124) (lf 990910679573102740) (lf 990910679573102740)) (lf 1693419988130267224)) (node (node (lf 14161207443) (lf 819740897712603164) (lf 14161207443) (lf 14161207443)) (node (lf 17248559289) (lf 123158724870216) (lf 17248559289) (lf 17248559289)) (node (lf 6241869901) (lf 765696604417376282) (lf 6241869901) (lf 6241869901)) (lf 3375389)) (node (node (lf 14832345229) (lf 123155772080156) (lf 14832345229) (lf 14832345229)) (node (lf 40136939708425) (lf 1026940568922259546) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 122058139566174) (lf 15906676933) (lf 15906676933)) (lf 3490139))) (node (node (node (lf 1597587) (lf 11543085063) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 8265006130714777223212) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714439) (lf 882806691161735176) (lf 16040714439) (lf 16040714439)) (lf 131407076245678)) (node (node (lf 7526974222789667537028) (lf 116553870016536) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091735) (lf 1026920777712959542) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568621060246) (lf 7453277316283856453644) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 2105565)) (node (node (lf 14295408773) (lf 8043555121041219354652) (lf 14295408773) (lf 14295408773)) (node (lf 8338874188302428700867) (lf 8412670172889455689804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832803997) (lf 855785095410728998) (lf 14832803997) (lf 14832803997)) (lf 3457325)) (node (node (lf 12819095703) (lf 11543085096) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745161) (lf 131956428636256) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720846534) (lf 972886378143219782) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539301))) (node (node (node (lf 13221601413) (lf 13422362635) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 8412634126500250615852) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298454544) (lf 7969885227341442498568) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140753663541424)) (node (node (lf 1695889) (lf 1026926274868150296) (lf 1695889) (lf 1695889)) (node (lf 1556650) (lf 8855392024062220468288) (lf 1556650) (lf 1556650)) (node (lf 12691900407449987383320) (lf 7453178241490100633620) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3514795)) (node (node (lf 48929945329673) (lf 8412580074508629049372) (lf 48929945329673) (lf 48929945329673)) (node (lf 112713432342661) (lf 123158993305676) (lf 112713432342661) (lf 112713432342661)) (node (lf 1008928926708908190) (lf 1071947978162110502) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178821)) (node (node (lf 1335331) (lf 1035937872303685672) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 16107044970) (lf 58829979607107) (lf 58829979607107)) (lf 66528037642341) (lf 3342703))) (node (node (node (lf 40134926016521) (lf 14630871130) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452263) (lf 8855446056262632734764) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 7010429357724455305228) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 958565)) (node (node (lf 5435957257) (lf 14227767320) (lf 5435957257) (lf 5435957257)) (node (lf 106115691372703) (lf 9150666030031676768320) (lf 106115691372703) (lf 106115691372703)) (node (lf 104576584825608357357961242) (lf 7969741119849947774998) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293455)) (node (node (lf 15944730714125) (lf 8412634117704157593628) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 119860995244116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181475939) (lf 1071953475720249392) (lf 7181475939) (lf 7181475939)) (lf 3211601)) (node (node (lf 1368103) (lf 14227767336) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 7231754255613330292744) (lf 44535388872717) (lf 44535388872717)) (lf 109412288176132714901618730) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 10469212171) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 868392) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 7010510420318724866056) (lf 5436465223) (lf 5436465223)) (lf 62129856929895)) (node (node (lf 42333143965709) (lf 774704900767711256) (lf 42333143965709) (lf 42333143965709)) (node (lf 132504104607889) (lf 9150485880549023481910) (lf 132504104607889) (lf 132504104607889)) (node (lf 16577716441) (lf 7231871351402665394188) (lf 16577716441) (lf 16577716441)) (lf 1153058410315055288)) (node (node (lf 46730922074131) (lf 954848888546983964) (lf 46730922074131) (lf 46730922074131)) (node (lf 4765294659) (lf 9150611991234194735176) (lf 4765294659) (lf 4765294659)) (node (lf 6510321693) (lf 909828290133966874) (lf 6510321693) (lf 6510321693)) (lf 3162407)) (node (node (lf 4228112411) (lf 9150620974244193681436) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745223) (lf 1080983764853407834) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616103) (lf 891820483728162884) (lf 61029942616103) (lf 61029942616103)) (lf 3342687))) (node (node (node (lf 872488965) (lf 12214919222) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 8855301941074556616748) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 101164197412872) (lf 53331750412361) (lf 53331750412361)) (lf 62129856716849)) (node (node (lf 139275) (lf 327704) (lf 139275) (lf 139275)) (node (lf 105015642742935) (lf 131953610063926) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 101164465651724) (lf 1777753) (lf 1777753)) (lf 17249018081)) (node (node (lf 84022336846697872777953286) (lf 774704904928591900) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55531042054213) (lf 116561923440716) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690034767) (lf 101166210482214) (lf 53332690034767) (lf 53332690034767)) (lf 3195197)) (node (node (lf 15100797085) (lf 12214255656) (lf 15100797085) (lf 15100797085)) (node (lf 110514274869385) (lf 126459138850916) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108016365720617126) (lf 1071975465952673872) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3228009))) (node (node (node (lf 1105927) (lf 112157300195335) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 112161729380396) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 972852292208951304) (lf 5704933443) (lf 5704933443)) (lf 1007735)) (node (node (lf 1302663) (lf 109958276907032) (lf 1302663) (lf 1302663)) (node (lf 4362575917) (lf 119859653066816) (lf 4362575917) (lf 4362575917)) (node (lf 16711885013) (lf 747678908983590932) (lf 16711885013) (lf 16711885013)) (lf 3260681)) (node (node (lf 10404098780955983101962) (lf 9150449837458353291292) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 125908377247941) (lf 125358016593996) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 93465468338218) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227975)) (node (node (lf 1368227) (lf 954875276826345512) (lf 1368227) (lf 1368227)) (node (lf 120410416455883) (lf 666609718919331852) (lf 120410416455883) (lf 120410416455883)) (lf 66527500738601) (lf 3457393))) (node (node (node (lf 79791760605864921497911300) (lf 15301640199) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695688745) (lf 8855464070661142249516) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510599237843) (lf 666609716033650700) (lf 121510599237843) (lf 121510599237843)) (lf 8121147447)) (node (node (lf 11879456909) (lf 1035951066443415576) (lf 11879456909) (lf 11879456909)) (node (lf 1581121) (lf 8265060189303468556360) (lf 1581121) (lf 1581121)) (node (lf 122610379350171) (lf 792716004769005590) (lf 122610379350171) (lf 122610379350171)) (lf 3162391)) (node (node (lf 10478164998020038606868) (lf 8265096193911231774748) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 127007083520195) (lf 8855446078252865290324) (lf 127007083520195) (lf 127007083520195)) (node (lf 15369789603) (lf 999906881764573252) (lf 15369789603) (lf 15369789603)) (lf 3391829)) (node (node (lf 88859811120685952419553286) (lf 1117012562409111592) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939109294114897932) (lf 630578721601978376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7315742797) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 9059893259) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 15033172008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871693) (lf 666607518621007880) (lf 130305886871693) (lf 130305886871693)) (lf 7315693645)) (node (node (lf 900799099506311300) (lf 15436144742) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446953) (lf 1080958476085968940) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510599237781) (lf 5682272791614206427148) (lf 121510599237781) (lf 121510599237781)) (lf 2023655)) (node (node (lf 1543675923) (lf 15435874328) (lf 1543675923) (lf 1543675923)) (node (lf 106115691389105) (lf 8486457146985404858440) (lf 106115691389105) (lf 106115691389105)) (node (lf 999920078253867210) (lf 882787997316579350) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326231)) (node (node (lf 10537361549) (lf 8265123215508996046876) (lf 10537361549) (lf 10537361549)) (node (lf 15503777987) (lf 125358553464916) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076773038304280644) (lf 111063023091786) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178841))) (node (node (node (lf 1204359) (lf 819749699509993516) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 7527091331768779194412) (lf 11745452195) (lf 11745452195)) (node (lf 6375989319) (lf 7231889363602151653384) (lf 6375989319) (lf 6375989319)) (lf 13503521126143398363182)) (node (node (lf 95118293082253) (lf 981870486713761816) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080969475564880016) (lf 8412670160794827784246) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14967005335) (lf 7305676342096147333132) (lf 14967005335) (lf 14967005335)) (lf 1007725)) (node (node (lf 10182981046451145187332) (lf 85769020833820) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 14161584323) (lf 1117002666804592712) (lf 14161584323) (lf 14161584323)) (node (lf 14832853205) (lf 84669375315994) (lf 14832853205) (lf 14832853205)) (lf 3326247)) (node (node (lf 1302683) (lf 131951865233436) (lf 1302683) (lf 1302683)) (node (lf 44535120437257) (lf 1026943867457142880) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526599) (lf 1071964470836330564) (lf 131407143526599) (lf 131407143526599)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 12886007872) (lf 4630683653) (lf 4630683653)) (node (lf 11879686285) (lf 8265042159511796252716) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192781) (lf 7453367386077380771848) (lf 62128917192781) (lf 62128917192781)) (lf 13577312604388730732592)) (node (node (lf 647199) (lf 1026915279751708696) (lf 647199) (lf 647199)) (node (lf 1107989974220062870) (lf 9150485886046581620800) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48933972287513) (lf 7969885229540465754124) (lf 48933972287513) (lf 48933972287513)) (lf 1157561459784024256)) (node (node (lf 10671546515) (lf 7527091322972686172188) (lf 10671546515) (lf 10671546515)) (node (lf 117111478853827) (lf 9150566957436944203852) (lf 117111478853827) (lf 117111478853827)) (node (lf 1576312102422429726) (lf 855775195645329446) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3350935)) (node (node (lf 15101075601) (lf 1035933474257109032) (lf 15101075601) (lf 15101075601)) (node (lf 110514207752328) (lf 131956697071716) (lf 110514207752328) (lf 110514207752328)) (lf 57731273498665) (lf 3506539))) (node (node (node (lf 1122439) (lf 116555346771979) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 8855392013067104190508) (lf 11879702695) (lf 11879702695)) (node (lf 1794259) (lf 1071931485487693832) (lf 1794259) (lf 1794259)) (lf 811091)) (node (node (lf 1695919) (lf 1026932871938015256) (lf 1695919) (lf 1695919)) (node (lf 35738356211759) (lf 123158187999296) (lf 35738356211759) (lf 35738356211759)) (node (lf 136904298930389) (lf 891794095449096212) (lf 136904298930389) (lf 136904298930389)) (lf 3244301)) (node (node (lf 120407060603027) (lf 8265042150715703230492) (lf 120407060603027) (lf 120407060603027)) (node (lf 7822338331541218279556) (lf 9150666036628746534988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321433) (lf 891809490222497840) (lf 15101321433) (lf 15101321433)) (lf 3162443)) (node (node (lf 15235113123) (lf 1080976068271767592) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300426) (lf 972874284790382640) (lf 981897982156300426) (lf 981897982156300426)) (lf 66527500509225) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 100059182202891) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 1117018059967332392) (lf 26940786663433) (lf 26940786663433)) (node (lf 990904631520952460) (lf 675614716265152520) (lf 990904631520952460) (lf 990904631520952460)) (lf 16175177933)) (node (node (lf 352267) (lf 1138794) (lf 352267) (lf 352267)) (node (lf 91882494649641645356941328) (lf 131952938975276) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 990910679573217428) (lf 6272586616372495335436) (lf 990910679573217428) (lf 990910679573217428)) (lf 13872496543863466164312)) (node (node (lf 10403094675) (lf 1117024657037197336) (lf 10403094675) (lf 10403094675)) (node (lf 141300197744817) (lf 9150566955237920948296) (lf 141300197744817) (lf 141300197744817)) (node (lf 1810525) (lf 972859989864153110) (lf 1810525) (lf 1810525)) (lf 3244315)) (node (node (lf 121506572230797) (lf 119857237147676) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120453701) (lf 131955623329876) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604257418583777348) (lf 130854232637520) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3391835))) (node (node (node (lf 1335435) (lf 94565113888775) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 100067101294636) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966972619) (lf 792708306576998408) (lf 14966972619) (lf 14966972619)) (lf 131957436235950)) (node (node (lf 112711552835717) (lf 10469212184) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 8412724203990356328502) (lf 1499191) (lf 1499191)) (node (lf 16577716375) (lf 765688909446594572) (lf 16577716375) (lf 16577716375)) (lf 761917)) (node (node (lf 10537312389) (lf 7379472334386467536924) (lf 10537312389) (lf 10537312389)) (node (lf 15235342531) (lf 136352864600136) (lf 15235342531) (lf 15235342531)) (node (lf 15101305037) (lf 7010555472807673069606) (lf 15101305037) (lf 15101305037)) (lf 3195179)) (node (node (lf 10671579287) (lf 1035922479140667432) (lf 10671579287) (lf 10671579287)) (node (lf 57730333810761) (lf 1117015860944126048) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805726941351) (lf 972886377069412422) (lf 135805726941351) (lf 135805726941351)) (lf 3424613))) (node (node (node (lf 13221568645) (lf 954873077803057163) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 7822338316140471222316) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 8781532959386884407304) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1153054011731837104)) (node (node (lf 1187975) (lf 11543085080) (lf 1187975) (lf 1187975)) (node (lf 16711688377) (lf 8855355995265201438784) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769369) (lf 8781623033578455236620) (lf 66526963769369) (lf 66526963769369)) (lf 3318163)) (node (node (lf 13745439023113) (lf 7379562406379015110684) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182403) (lf 1008918473831350348) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321375) (lf 891803992664358950) (lf 15101321375) (lf 15101321375)) (lf 3506497)) (node (node (lf 1008911880251736208) (lf 918844280247222312) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1663051) (lf 131956831289446) (lf 1663051) (lf 1663051)) (lf 66527500755017) (lf 3260783))) (node (node (node (lf 1122313) (lf 1008926172627337306) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 8855419034664868462636) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 6272559594774731063308) (lf 14698569875) (lf 14698569875)) (lf 1859795)) (node (node (lf 3288473613) (lf 1026937269984591896) (lf 3288473613) (lf 3288473613)) (node (lf 12953575599) (lf 126456722931776) (lf 12953575599) (lf 12953575599)) (node (lf 1794139) (lf 999880488116797460) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 14698111123) (lf 109961632350236) (lf 14698111123) (lf 14698111123)) (node (lf 8412670172896167501956) (lf 981901274113589332) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1153045214564942040) (lf 972874283515314224) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457357)) (node (node (lf 1876141) (lf 1026937269984591912) (lf 1876141) (lf 1876141)) (node (lf 44535388921925) (lf 5682227753418909384712) (lf 44535388921925) (lf 44535388921925)) (lf 109412288176133265261609002) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 1138712) (lf 548883) (lf 548883)) (node (lf 1333122667527872550) (lf 15435874344) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 1062970472097415308) (lf 7305604282303086018568) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 15906480301)) (node (node (lf 1400971) (lf 16644104312) (lf 1400971) (lf 1400971)) (node (lf 106114751766673) (lf 105565330604086) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967054547) (lf 7453178237092054122508) (lf 14967054547) (lf 14967054547)) (lf 141303956054201)) (node (node (lf 14161240211) (lf 864776894657396764) (lf 14161240211) (lf 14161240211)) (node (lf 17248559281) (lf 8486529204579442917448) (lf 17248559281) (lf 17248559281)) (node (lf 6241869853) (lf 7969759136447480545306) (lf 6241869853) (lf 6241869853)) (lf 3391773)) (node (node (lf 990878240020267148) (lf 1026906484061798428) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933703852103) (lf 125358956118106) (lf 48933703852103) (lf 48933703852103)) (node (lf 129757741859012) (lf 130854232637544) (lf 129757741859012) (lf 129757741859012)) (lf 3162463))) (node (node (node (lf 1597603) (lf 11543830572) (lf 1597603) (lf 1597603)) (node (lf 11068532865973856059404) (lf 8412580083304722071596) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040845519) (lf 891813890416492552) (lf 16040845519) (lf 16040845519)) (lf 1974385)) (node (node (lf 7527046280383705464964) (lf 123151745089560) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802505339063) (lf 125356540198966) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108004269683425430) (lf 792710505600253964) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1941725)) (node (node (lf 954848892909928580) (lf 8264916049926136627228) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 8486457149184428113996) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 882806693175001126) (lf 14832738461) (lf 14832738461)) (lf 3522861)) (node (node (lf 14966579351) (lf 954863182198259752) (lf 14966579351) (lf 14966579351)) (node (lf 99135754527523827993837576) (lf 136354475212896) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1108016365720846502) (lf 999907975907491910) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359079))) (node (node (node (lf 1220741) (lf 13422911560) (lf 1220741) (lf 1220741)) (node (lf 7449485359) (lf 918828889097732140) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461164236816) (lf 8191246156226359771144) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 140753663525040)) (node (node (lf 1302667) (lf 1080969471201902616) (lf 1302667) (lf 1302667)) (node (lf 1556634) (lf 116561118134336) (lf 1556634) (lf 1556634)) (node (lf 103972048137830297449857048) (lf 6494001592850987663380) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3178761)) (node (node (lf 1261056275853262868) (lf 8486367050803601473564) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 125908377215173) (lf 1026932872340865100) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 101166478917674) (lf 1843297) (lf 1843297)) (lf 3195205)) (node (node (lf 2886000675) (lf 1080973869248479272) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 16643981418) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129454227529) (lf 3375473))) (node (node (node (lf 40134926082057) (lf 1080987064931844192) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040583343) (lf 9150593961442522431532) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632852) (lf 7231790286609372577804) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 958549)) (node (node (lf 5436219409) (lf 1008926169741606936) (lf 5436219409) (lf 5436219409)) (node (lf 12819292335) (lf 131954281152576) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357895706) (lf 747680008495218710) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326223)) (node (node (lf 33537051025421) (lf 918820093004709916) (lf 33537051025421) (lf 33537051025421)) (node (lf 12027736546106405347334) (lf 8412724220483030745172) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7181492323) (lf 909834889216999492) (lf 7181492323) (lf 7181492323)) (lf 3244369)) (node (node (lf 56628540153895) (lf 1008926169741606952) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939109294114947140) (lf 7305541231908302716936) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1941613) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 105562444922920) (lf 1138821) (lf 1138821)) (node (lf 10994466657705893576714) (lf 1117024657037197352) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6376005711) (lf 7305658325498614562824) (lf 6376005711) (lf 6376005711)) (lf 62129856929839)) (node (node (lf 42334217805837) (lf 819740897712504856) (lf 42334217805837) (lf 42334217805837)) (node (lf 864788446912544912) (lf 109963377180726) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967054487) (lf 7453232280287582666764) (lf 14967054487) (lf 14967054487)) (lf 136905708208312)) (node (node (lf 46731190542357) (lf 981870486713860124) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033730115) (lf 125357748158536) (lf 5033730115) (lf 5033730115)) (node (lf 6241820749) (lf 101165405372442) (lf 6241820749) (lf 6241820749)) (lf 3211559)) (node (node (lf 6375596059) (lf 126454307012636) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 1117012562409242714) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273252903) (lf 7969885260326791331908) (lf 57731273252903) (lf 57731273252903)) (lf 3375457))) (node (node (node (lf 1409359877) (lf 12214255627) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 9150449846254446313516) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843434569) (lf 7305766411889671651336) (lf 62127843434569) (lf 62127843434569)) (lf 62129454063665)) (node (node (lf 253969) (lf 864785690750451736) (lf 253969) (lf 253969)) (node (lf 855785096552431766) (lf 136351656640566) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53332287332425) (lf 101164465848332) (lf 53332287332425) (lf 53332287332425)) (lf 17249018049)) (node (node (lf 10256524826167014998022) (lf 8855211860285916020764) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55531042086981) (lf 8265123241897275113548) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690034719) (lf 972878685722574886) (lf 53332690034719) (lf 53332690034719)) (lf 3309885)) (node (node (lf 15101075615) (lf 918839882200645672) (lf 15101075615) (lf 15101075615)) (node (lf 119310502125705) (lf 1080989262411546724) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870067985174806694) (lf 122052770775120) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083))) (node (node (node (lf 73735) (lf 112157300195339) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 8043735273822407524396) (lf 4228243495) (lf 4228243495)) (node (lf 1745107) (lf 74773770665992) (lf 1745107) (lf 1745107)) (lf 974947)) (node (node (lf 1433735) (lf 1117002666804314136) (lf 1433735) (lf 1433735)) (node (lf 4362575901) (lf 8412724209487914467392) (lf 4362575901) (lf 4362575901)) (node (lf 15101272265) (lf 7969786154746709934100) (lf 15101272265) (lf 15101272265)) (lf 3293449)) (node (node (lf 85232590831888008332066826) (lf 105563585773596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747289221) (lf 126457528238156) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348696) (lf 972878686393663536) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260743)) (node (node (lf 1400995) (lf 1008918473160097832) (lf 1400995) (lf 1400995)) (node (lf 120410282221763) (lf 91267720347686) (lf 120410282221763) (lf 120410282221763)) (lf 57731139051561) (lf 3482023))) (node (node (node (lf 79791760605869320014209030) (lf 15301640203) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 35737416605737) (lf 9150611975841031946284) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530437) (lf 7969660049559096819724) (lf 119311307530437) (lf 119311307530437)) (lf 7986798647)) (node (node (lf 1187977) (lf 15033171992) (lf 1187977) (lf 1187977)) (node (lf 1441187619047702576) (lf 8486421118188385828936) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122610245066955) (lf 101165136740374) (lf 122610245066955) (lf 122610245066955)) (lf 3211543)) (node (node (lf 10478164998020038606860) (lf 8412670146501176623132) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13893181639) (lf 123159530176596) (lf 13893181639) (lf 13893181639)) (node (lf 15504007363) (lf 107764488405060) (lf 15504007363) (lf 15504007363)) (lf 3424597)) (node (node (lf 88859811120685952352403462) (lf 14630469672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849541) (lf 6124985639985762959368) (lf 121509793849541) (lf 121509793849541)) (lf 7315742765) (lf 3473789))))) (node (node (node (node (node (lf 286725) (lf 100064618266635) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 1035953265466703912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 6124994647185017716744) (lf 121509793800333) (lf 121509793800333)) (lf 7315693613)) (node (node (lf 1138699) (lf 15435874315) (lf 1138699) (lf 1138699)) (node (lf 62125695639569) (lf 1116987273641803820) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311307415701) (lf 7231799293808627335180) (lf 119311307415701) (lf 119311307415701)) (lf 16577781943)) (node (node (lf 1812111379) (lf 131948912394264) (lf 1812111379) (lf 1812111379)) (node (lf 12953575609) (lf 954873079279550536) (lf 12953575609) (lf 12953575609)) (node (lf 999920078253867162) (lf 891795194960723990) (lf 999920078253867162) (lf 999920078253867162)) (lf 3490073)) (node (node (lf 14832345243) (lf 8412697168098940895260) (lf 14832345243) (lf 14832345243)) (node (lf 15503843527) (lf 126458065109076) (lf 15503843527) (lf 15503843527)) (node (lf 13134604257418583777378) (lf 111063023288394) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3227993))) (node (node (node (lf 1335431) (lf 864785695783780396) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 8412535047308448284716) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 828759097586614280) (lf 7449731143) (lf 7449731143)) (lf 132507192058063)) (node (node (lf 112710479126669) (lf 1026906483658555416) (lf 112710479126669) (lf 112710479126669)) (node (lf 1080969475564863632) (lf 116560447045686) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14161600663) (lf 7453250294686092181516) (lf 14161600663) (lf 14161600663)) (lf 1007677)) (node (node (lf 10537312403) (lf 1116978477548240924) (lf 10537312403) (lf 10537312403)) (node (lf 15235326147) (lf 13422641224) (lf 15235326147) (lf 15235326147)) (node (lf 14832853197) (lf 1071941381092147226) (lf 14832853197) (lf 14832853197)) (lf 3408169)) (node (node (lf 1302679) (lf 136349911810076) (lf 1302679) (lf 1302679)) (node (lf 57730333745221) (lf 125359358771296) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143526567) (lf 972885278631592004) (lf 131407143526567) (lf 131407143526567)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 12885426187) (lf 9463472261) (lf 9463472261)) (node (lf 15906250925) (lf 8412616112101741101100) (lf 15906250925) (lf 15906250925)) (node (lf 62127843418129) (lf 882780299124572168) (lf 62127843418129) (lf 62127843418129)) (lf 132507192107185)) (node (node (lf 647215) (lf 94565113888792) (lf 647215) (lf 647215)) (node (lf 12953526455) (lf 109964048269376) (lf 12953526455) (lf 12953526455)) (node (lf 66526426865689) (lf 7969903243938975268876) (lf 66526426865689) (lf 66526426865689)) (lf 3187075)) (node (node (lf 12282159251) (lf 8264961085922410414108) (lf 12282159251) (lf 12282159251)) (node (lf 125907571876035) (lf 119860458373196) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321435) (lf 882796791798988838) (lf 15101321435) (lf 15101321435)) (lf 3408193)) (node (node (lf 105563720745104) (lf 1080969471201902632) (lf 105563720745104) (lf 105563720745104)) (node (lf 972888033719779464) (lf 136354743648356) (lf 972888033719779464) (lf 972888033719779464)) (lf 66528037642343) (lf 3162479))) (node (node (node (lf 1237127) (lf 14228185172) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 9150539918246993887276) (lf 12819243183) (lf 12819243183)) (node (lf 1728707) (lf 5534689831825006821388) (lf 1728707) (lf 1728707)) (lf 111830139851395718072385586)) (node (node (lf 7600842271574581133446) (lf 1035940071326973976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35738356211743) (lf 8486529200181396406336) (lf 35738356211743) (lf 35738356211743)) (node (lf 136903762026697) (lf 891794097059708948) (lf 136903762026697) (lf 136903762026697)) (lf 3260685)) (node (node (lf 14698127515) (lf 8486403079600620503068) (lf 14698127515) (lf 14698127515)) (node (lf 8412634141899923931268) (lf 131955086458956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17248821471) (lf 7969903263730184568880) (lf 17248821471) (lf 17248821471)) (lf 3195211)) (node (node (lf 1417379) (lf 1117004865827602472) (lf 1417379) (lf 1417379)) (node (lf 981896882577490058) (lf 96765278486576) (lf 981896882577490058) (lf 981896882577490058)) (lf 108807456308923179341512744) (lf 3424633)))) (node (node (node (node (lf 286731) (lf 105557411430411) (lf 286731) (lf 286731)) (node (lf 57727649128487) (lf 15301640232) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062962225558880396) (lf 675614717875765256) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175177901)) (node (node (lf 614411) (lf 16107044875) (lf 614411) (lf 614411)) (node (lf 106114751783085) (lf 136350985551916) (lf 106114751783085) (lf 106114751783085)) (node (lf 972894631594852500) (lf 6493947545257412608012) (lf 972894631594852500) (lf 972894631594852500)) (lf 1693419988264583272)) (node (node (lf 14161191059) (lf 16107044888) (lf 14161191059) (lf 14161191059)) (node (lf 17248559295) (lf 119860189937736) (lf 17248559295) (lf 17248559295)) (node (lf 6510321755) (lf 828753601236353050) (lf 6510321755) (lf 6510321755)) (lf 3277083)) (node (node (lf 10537312397) (lf 8412724189696705167388) (lf 10537312397) (lf 10537312397)) (node (lf 48933166964805) (lf 136353669906516) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676963) (lf 118759604682840) (lf 15906676963) (lf 15906676963)) (lf 3440987))) (node (node (node (lf 1597579) (lf 94565113888779) (lf 1597579) (lf 1597579)) (node (lf 11068532865974057410602) (lf 7379562415175108132908) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 16040714443) (lf 7969786148149640167432) (lf 16040714443) (lf 16040714443)) (lf 131957436039342)) (node (node (lf 112711552966797) (lf 94560953106456) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 8486511180285328752694) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621060294) (lf 7231916387398939181068) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 14020074998952721350716)) (node (node (lf 117108525670533) (lf 7527046286976412385308) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161633475) (lf 8043735291414593568844) (lf 14161633475) (lf 14161633475)) (node (lf 15101304989) (lf 7969786164642314584102) (lf 15101304989) (lf 15101304989)) (lf 3244331)) (node (node (lf 12819095707) (lf 1080958476085461032) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 15033253984) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143297191) (lf 999907975236288582) (lf 131407143297191) (lf 131407143297191)) (lf 3457381))) (node (node (node (lf 10000375941) (lf 1026930672914726923) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 8043699245025388494892) (lf 3288719403) (lf 3288719403)) (node (lf 101553901283135817486237712) (lf 7453376393276635529224) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507124990128)) (node (node (lf 1302673) (lf 12214255640) (lf 1302673) (lf 1302673)) (node (lf 136352328261814) (lf 112163071557696) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426767385) (lf 675621314945531924) (lf 66526426767385) (lf 66526426767385)) (lf 3449251)) (node (node (lf 48929945346069) (lf 8043645193033766928412) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111747322053) (lf 8855446073854818779212) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 91266445082662) (lf 14967070927) (lf 14967070927)) (lf 3522881)) (node (node (lf 123158188507280) (lf 954873077803057192) (lf 123158188507280) (lf 123158188507280)) (node (lf 58829979623499) (lf 136354877866086) (lf 58829979623499) (lf 58829979623499)) (lf 66527500754985) (lf 3285391))) (node (node (node (lf 22541666164741) (lf 14630838362) (lf 22541666164741) (lf 22541666164741)) (node (lf 16040452267) (lf 119858310889516) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 6493920523659648335884) (lf 1744981) (lf 1744981)) (lf 16510632146)) (node (node (lf 5435957261) (lf 1035944469373550616) (lf 5435957261) (lf 5435957261)) (node (lf 12953575583) (lf 1116998268758081600) (lf 12953575583) (lf 12953575583)) (node (lf 52232909840411) (lf 1071938082557460500) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 8043492070650799079562) (lf 7822338307344378200092) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1630279) (lf 8855419056655101018196) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 8781623053369664536624) (lf 1859683) (lf 1859683)) (lf 3490125)) (node (node (lf 1876101) (lf 116555346772008) (lf 1876101) (lf 1876101)) (node (lf 44535388921869) (lf 6272523563778688778248) (lf 44535388921869) (lf 44535388921869)) (lf 109412288176133265261412394) (lf 3539321)))) (node (node (node (node (lf 548899) (lf 85764591550475) (lf 548899) (lf 548899)) (node (lf 1333122667058085896) (lf 131948912394280) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1695823) (lf 7453178234893030866952) (lf 1695823) (lf 1695823)) (lf 1080994217999302828)) (node (node (lf 1663115) (lf 16643981323) (lf 1663115) (lf 1663115)) (node (lf 132504104607917) (lf 7822320307239519846454) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564352199) (lf 7969687071156861091852) (lf 14564352199) (lf 14564352199)) (lf 140754200477912)) (node (node (lf 945840594210685075) (lf 900805692213231644) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1153027620231119024) (lf 1026930673317609544) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510321749) (lf 792718202181648410) (lf 6510321749) (lf 6510321749)) (lf 3490077)) (node (node (lf 1302559) (lf 8855464061865049227292) (lf 1302559) (lf 1302559)) (node (lf 57729796874311) (lf 9150621008329054142554) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 891817185193279550) (lf 1892455) (lf 1892455)) (lf 3277151))) (node (node (node (lf 7158066364012550996100) (lf 11543085067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865974057410572) (lf 8486367059599694495788) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1071978770998051014) (lf 101164197216264) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 62129856913489)) (node (node (lf 7527046286980976582794) (lf 125351036780568) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101717107859607) (lf 126456051843126) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568620961942) (lf 882806691430170636) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 17181802716)) (node (node (lf 1237015) (lf 8412490002516081475612) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 954875278302806092) (lf 46734412161093) (lf 46734412161093)) (node (lf 8265136760400524181660) (lf 891813892429758502) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3178801)) (node (node (lf 14966841503) (lf 1008906378532012072) (lf 14966841503) (lf 14966841503)) (node (lf 99135754527527676485861384) (lf 8855473108646722584676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1071983720075411622) (lf 111057654382666) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424615))) (node (node (node (lf 13221666949) (lf 981896878281670732) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 8855355984270085161004) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 891787499989942280) (lf 1728595) (lf 1728595)) (lf 958563)) (node (node (lf 1433739) (lf 12885426200) (lf 1433739) (lf 1433739)) (node (lf 12752076954) (lf 8265123235300205346880) (lf 12752076954) (lf 12752076954)) (node (lf 15101272277) (lf 828753600833699860) (lf 15101272277) (lf 15101272277)) (lf 3211529)) (node (node (lf 1261056275853246472) (lf 864776897476165660) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 117111478853765) (lf 8855464088253328293964) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690018385) (lf 101166479114282) (lf 53332690018385) (lf 53332690018385)) (lf 3162439)) (node (node (lf 3422871587) (lf 1117002666804314152) (lf 3422871587) (lf 3422871587)) (node (lf 99740291179273090748661770) (lf 136355548954736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129454227497) (lf 3408241))) (node (node (node (lf 79790579942186610048679940) (lf 15033491552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8781505959783715651750) (lf 123156845821996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726246480931749908) (lf 7305577262904345001996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023543)) (node (node (lf 9731940489) (lf 14630469656) (lf 9731940489) (lf 9731940489)) (node (lf 12819292319) (lf 136352327729216) (lf 12819292319) (lf 12819292319)) (node (lf 104576584816600607743361050) (lf 828759098526138390) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195157)) (node (node (lf 33537050976269) (lf 112160655638556) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736546106338197510) (lf 8486511196778003169364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504023779) (lf 107764488208452) (lf 15504023779) (lf 15504023779)) (lf 3342673)) (node (node (lf 88858040197222780681601030) (lf 119853881704488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947084) (lf 7453115184498247565320) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584194667) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 126452897726504) (lf 1204357) (lf 1204357)) (node (lf 10994736874783047434250) (lf 16107044904) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449747535) (lf 747672310303211528) (lf 7449747535) (lf 7449747535)) (lf 13503521126143666995246)) (node (node (lf 80999653353768227677749252) (lf 864776894657298456) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080969475564880044) (lf 8265060179407863906358) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16577667271) (lf 7969741114352389636108) (lf 16577667271) (lf 16577667271)) (lf 140754200232120)) (node (node (lf 46730922074117) (lf 1008892084880736284) (lf 46730922074117) (lf 46730922074117)) (node (lf 5033746499) (lf 8855473093253559795784) (lf 5033746499) (lf 5033746499)) (node (lf 6241820701) (lf 7453367395972985421850) (lf 6241820701) (lf 6241820701)) (lf 3227943)) (node (node (lf 4228112407) (lf 1080949679992946716) (lf 4228112407) (lf 4228112407)) (node (lf 57729259986953) (lf 14630600794) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029808136231) (lf 891820485338775620) (lf 61029808136231) (lf 61029808136231)) (lf 3408225))) (node (node (node (lf 4630585349) (lf 12214951990) (lf 4630585349) (lf 4630585349)) (node (lf 11611234445) (lf 105564659515436) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192783) (lf 855758701360300040) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488510992464)) (node (node (lf 647185) (lf 918828887084204056) (lf 647185) (lf 647185)) (node (lf 1107989974287311014) (lf 7822320312737077985344) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 66526963769429) (lf 7453367388276404027404) (lf 66526963769429) (lf 66526963769429)) (lf 17248952545)) (node (node (lf 10256632912558071889926) (lf 9150359765465805717532) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 97926090784102505085681668) (lf 8412697194487219961932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12913153249393756454942) (lf 999900283486847014) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244351)) (node (node (lf 12953297041) (lf 981890277923356712) (lf 12953297041) (lf 12953297041)) (node (lf 119310502109321) (lf 1117018059967381604) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454243941) (lf 130849266532432) (lf 62129454243941) (lf 62129454243941)) (lf 3391851))) (node (node (node (lf 188423) (lf 13691314252) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 8265096202707324796972) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1071931485487497224) (lf 14698586323) (lf 14698586323)) (lf 974931)) (node (node (lf 1695879) (lf 13422362648) (lf 1695879) (lf 1695879)) (node (lf 4094009373) (lf 8486511185782886891584) (lf 4094009373) (lf 4094009373)) (node (lf 16711950553) (lf 792714905257377812) (lf 16711950553) (lf 16711950553)) (lf 3326217)) (node (node (lf 10404368998033136959498) (lf 7527172387765978988572) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125907840311429) (lf 1080976068272013388) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457348688) (lf 101166881767472) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293511)) (node (node (lf 1859747) (lf 1026932871938015272) (lf 1859747) (lf 1859747)) (node (lf 120410416439491) (lf 101166881873968) (lf 120410416439491) (lf 120410416439491)) (lf 66528037642313) (lf 3359091))) (node (node (node (lf 110510650499205) (lf 15301959780) (lf 110510650499205) (lf 110510650499205)) (node (lf 62125695672361) (lf 125355869110316) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510330785989) (lf 8191020978444014092300) (lf 121510330785989) (lf 121510330785989)) (lf 16712130791)) (node (node (lf 11879456905) (lf 125351439925272) (lf 11879456905) (lf 11879456905)) (node (lf 175926223028284) (lf 918844282260521032) (lf 175926223028284) (lf 175926223028284)) (node (lf 122610245066907) (lf 101165136936982) (lf 122610245066907) (lf 122610245066907)) (lf 3227927)) (node (node (lf 85837127663780156267462668) (lf 954848890023739420) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127007486189767) (lf 1026937270387376212) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007331) (lf 108863999836230) (lf 15504007331) (lf 15504007331)) (lf 3473749)) (node (node (lf 127005875298467) (lf 1035951066443415592) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871749) (lf 6493920521460625080328) (lf 130305886871749) (lf 130305886871749)) (lf 7584194661) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p29395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0434b4f258d863782791c2291ce13c8630a840a9e3f1d0c1744f1d8ad23c6e2b586b69e3306ac2b281c89e2f154c78ac4650a151d0e3cc87429e271acc18b4f118dc21c263f887089e1f00cc1b54f0d834e039a785c1db03e13c261c084b49e0f09bc3194f0580ca012c04245418f9e1e5c2a046f1973e186c5cc40c98de20322040c04700ca0202737c0cf01b639ba716c04b1c593c0e38d80a29e0318ec2274eff8c36287a77ec56509693bee04686ca9df31d5c36a47418e82032273ac2571ce93bde3ac87678fe61d9a77ac09504c6039a1f2c09707c93bce03a88f68dd7017406486eb0fe21b5403d80071cf13bc614c80e69ddf04040e44e978622071a3adc0c91d2e04f2377c0c90dd61bbc3f887e10daa1d6c03c800906e10fa604b83e89ddb01a413280e69dd70e942264ee58336022c7724ee98202039a773c2af02753b9608482af0d953b8e06982a49db33b641f44ee18076028a76ec41900ba0c7c76e4edf80ba3b761cc83729daf3b5c0644edb8ee2113a76cc02901cd3b5e37786d900f51bd637a80c89d4f1b643ba4e9580ba3a9a744c27f0502272a741c6eb019139e673c81f88e4704c4248413b80ba04ec3cc872303ee004c0038e828277017436e870302751d0674a81fa8e1b1f3c3a046c99d321c3200cc01901923a243644ed584d218ca3b0c7450ec11c6e38d80c88ddb1bb40644e8b81923a2c0ad4ed384d2192a768cebd06053b3e07d829c9d9b0d1c6f74ecb8db21b92735c0691cd50876046821c9d93085439487ea9d8f0b6c13e83029ccb01940248e649d8b0b1c1604ec38eee1d143744ec181f6091414e4ea1812203ec1228ea09d7f012c7044ebd8fce1d2275dc2c705553ae613282029d6f1a3c75ac6af0fca1fe43fb47298fba1ca2759c0cf01b63a72348c67108b2131c28886908da71b4c3c04e6b84ca39aa758ce390ab91e363fc878c8fcf1fa43f346f38de603223bdc7f90ef53abe2e08de89ce303e473846f78dee1fcc36b4eab886a154a366c0f70d9939ee03381b31cf51c7e3f0871e8db31f8436c46ff80c2083475546238c76188a040c0f701011b2e02f80c90dde1b2c37f81429d5b01240414eab807a01da371c7f30dc539ce73982889d430144058472d8fe61cb274ace950e3d3a460308ea08e371bac3f886e08d9b024402380b08d8f1c6c39186c70d9a1b543af8e909d531bbc0644ea781921bac37786c70d961b543ad8e919d2201ea752c0c906e61bbc751c7e10eb53a860ea81f89d3f063c0e3413b80ee001409d4e9d8092020274dc27100d20ac47354e939d26032274cc7e10dfd3a5e37f8e958fc21bba749c6f11c3a04ea39cc6cd0e713a4600483729ce302440c78e708df71fc437d470f8f9e1c3a740ce810e353a3e3f8871a8e171fcc38547578fe21d5a746c0c91d171c2c744c7f30dd93a1e067829c9d0b042c0a547018e021f3c3904e83827601dc37d8e818fe21b5273fc7f30ded384e04b8e129cfb1b3439147bf8ff21efa73dc2b3029539e639180c90d9a1bca73bc01f006207c273ac1d503ed39ce06487370fe21baa738c04f016139be02580809cdb01a41388e6b83b6080a734c2c90d31399e034827103b608123edc6410da31b443ed4e6581fa0202731c34f1cc314c424541e383c619ba348c4750f021a44369c6d30fd9397e28d855c814f029c20a4e4f8cf21734346455f8d5e157c72787f69cbb1a0c164869a9cb71ae434b4e599c2a00da72bc1dd00a207c272ac45d09b63942729c45d0a663946098848c9c9f1fe43cf4e4d8ce21a42725c5270d6d1df63f4877c8f171e2c40187128e0f1b4c3834e498ef2391e401878a9c8b040414e4e4385360a4c0734e4183ca09bc11346cf8d5e1fec36787ad0b0d38fe13582269c7b139471dc6bb0d2d38e63f387e90f4138de2ca86b5091538d600f803306c938ce0ee82d89c630b5416c809503ba09b41134e2f8956128c08b4e2d80ca03fc0404e2b8d6614b40e581c903520c5a6fbc3291bed38a604b842b06520fa2713c9db1672176c599439b8736316c1cb8c528737388462e839b18a1389606780d30aa5388e06980e3039138861d6839518ad387e03586850711020e03280fd0105000600480050002106c1ca8371027a1d7470ec7cf0e01386e06c80df006d3866339858d1c2f1abc3d687e90ff538560ef866e89631a14258806b08560e22709c42d07d1384621a80e69c1f14b42084e0d8cd219b42594e0b8cfe1a72704c0fd1c0f01940404e0581fa01941df80828f2b1fc43ca4e03821604d20e8c52d0829072e0e880cf0395380630a86b69bff019407f80849bfb040418882a49bf711343ab87f10ee137e613486309bef025c21583e0896f12dc33584b09beb06ac0e381c90d86158c35b4df388ce11a46f74df18d5e0bf43fb87f90e8d37be0f781e9006d37b633d84cd0d2137ae29a86b69bd319c434785871bcf1f943d5c7f90f5537961178de38d5e1ccc3ee87fc9bc318546efc52d0d6d377633581ad035e0b026edc6a30a260f3c27b4dd9825a0aaa6ebc50f09e5375608a816e9ba719b433585b90b6609cc1014dd18ce2179426486929b9f19c433d86909b9b0b7416f8a3a9b97256416d893c9b9311842318036942f17f450b4dc78c0214641fa4dc58502180c1174dc383ea0852346c6710d192d46221844916a1) (ReplayFast.packedGroup 6 0x40ce16d82811be140c6320902f8da21faa71dc1a91c753e2e7c58370a05b31f40a88c669c771a040e784df1c7540ae03584b6a05303e463d502780760fbc050502584ce0be2811cea7089d40863d287faa03f03cc20c875aa03b025413680e682430ea4238812100f11bde082810918d1048637b81208eb7017c3ad501b80b200da80cc57d1fff1a1c33742a788563ffa14fc2a701a20a7a80bc1910d6d405617582d2a02715c42c350118a561ada807c52b1f3d4036295848aa0171ae434c500988ca141a803c48b200b19b42ca500384da0be2800c45f09153ffe19483889ffb1eb43e04ffb8d721ada1b6c60b0ca90d8e1b1802306d93fe63ef86d10c893fde029840106460d927fac7810ff53fce35d86b69fe3149422f848c9f5b17e47d64fef82ce0b627f6c77b0f56161433284729fd7117c2484fe98a4e02bc7f3c16703293f961ad84909fc71a2425c4fe18d120b027efc3551fbb11742474fdb86aa124a7ecc7df0f7a17c27ebc45d09193f5635f86b69fa714a47e64fd18e2e1fea7e7c79f0ab53f360b385069f970d5471b4fc98efa11d27e3c6c10d6d3f16222860107ed3f0e19a85849f8304bc2484fbf8af615e401b4fa78a363e9a7dec4bf08e60cd420a4fbb88be1412778c2911de13e762888f9c9d7b3af417f4fb9838206ec0734fb78fce373a7dac28104653ece75a868c9f631db43c84faf83ba089a7d4c08f01123ea27d6c08f011a3e827d5c7e70f813ea622283f69f4f022c0448fa585ba05f27d1c7e71c993e862b985f09f3f1b0c35b4f9d88b213da7cdc0610ebe3a8c73e8ea9001e07e27ccc09101f2039a7cbc5270a153e5602980b29f270f941f4832303a13e463718758996b03cc07580f119693e3e1b98ef900f53e3601f80f104260eac03d4f8b9df201e27c4c04701653e1e2a784650a093e1630a841289ff13fc6ea4f8381a603443174f81835a052a7bfc4650a46151c2824f7d81de010c1f980a29ef7069c18581ce9ef316942d5866e9eef16043374f75812206527b9c5330d6d0cae196832b0cdd3dc63b083709d17023412c8e8a9d033a040fc4f6f848a39c27b6c3150d6d3dae22c84f09d2f040474b43bd877a02127b4c6d5083a1e9a7b3c03b074a0fcc03c8f659d9602827b1c6df0eee114a74bc1a71d2d3d860da814a9ebf007c7034f5d84d20a72786c0671e193d6e07081c69eb314c435b4f5785de039a708c1b71c21398e26c845d1cc53d5618d83709ea701641b24f519c420da27a7c51d0d5d384613a8e109e9b0fcc050424984921ada7a5c32106c93d2601a83669e8b1e9c37a86d50ec23d127a3ce1503e13d1603d8f4380120dc276dc7a71db53d0636c807a9e7f10cc79ec32107113cee0258e069e5f0c6c1b94f038e9e1aba775c2751dcb10cc0734ee18bfe1f0a76fc71f0ee93a7670b858a9d0718446f54e7986420da2715c6af0e9e0bfa710c327064a19ba6ebc0510492102405a4dcd84ea0be234fc6b90d3d372e0248e069b8f1dbc3fd4dc5809e063c79748038d120afa400c0891e051ffe0308e788e8301843a046c780c61b1a258c4b109651ff60798eea8ff3097477247f78a6a38aa3f9c41b1dbd1fc60448ee08fd30ebc710407b80ba01ea03bc05d00ed01e602e807880fb017403e45f38d4217ca2f7c6a10bdd17c635085f08bdb1a842f645eb8d4217aa27ac6a309e913c635184f08b1319cc2c4458b8ce6162a0adc08b02b507de03081f681470224051415d811605720afc08b02bd0dce0318372813f022404f43d7811e0f5a1b8c06306e10dde031837686eb018c1ba41fd80c207f20fcc06103f107ee03081fa8287017c0a1413d80be04f209fc05f027d050602f814087ab023c1ea40a1811202823f0c4451b8d11e633a847888ef19d423b44758cea11d210fc08d043d1a3e338868e89ef1a8c27b44f38d4613ca3eec6a31bad1a4e338869288e719d423947d39b9a372a3e8c2db1b891636339858c8b0b19cc2c245878ce6161a3e3c0671d391ede3f487b68f5b1fa43d647c38ff21fda398c7f90e611c563fc87148f771f843dd47878fc21e1a3d3c7f11d051d963f887c68ea31fc43b2474f8ea21d3a39ac7510e691cae3a8872a8e331d4438c47a58f4e1e923c9c7a70f251e063d387808edf1e9c3b747638f4e1d8a38bc7a70e2d1ef63ee87c28f731f743dc476d8fba1db23d7c7dd0f5d199e40186668f6b200c3de479b90061ed23a2c7450fa51e663a2879a8f131d143c447778e8a1dda170c79905c11f3e3cc87d08f2f1f3c3cb473b8fe61cea3aac7f30ea91abe40086ae8ff71ffc35747f78fee1aba3fac7f50d5d1f7e3fe86ae8e7b1fec35746678fbe199a170c73d05c11cee39d82e09ceb018473a4eb980d23ae272ac5331ca9390604a8e409c7f025471f43e1812e0f8205cc091017102d604880b4840701a410143e3812e0f8a1f3c09707cd082e034820a840f01a4103420580d20812104c0690411089e04a8226871301ac1c4414b80ce052a059c091016502c604880b0816f024405b408580ca02126eac0931ba905be049816e9e7319fc72d4dff809637fa702c04d1c093cde30886b69e6b069c742c0671d091cce3ee87328dff03c437f4f338d7e1952798c3130d6e18440f84f2f81f2024405980b103923c940e34f2d8d86377a795c067034e052a794c4e11e4f)) (q (ReplayFast.packedGroup 6 0xa8c0358069100e05340828805183a0c1c886856500b60ec46a58d631b5e1bfc0d086d50df604f202dc14d00d601a402d8d4d1b6235946da825101e61bfc0d08f68983b201c0358069183a35346d88d651b320944079820d2279307603580690762441c6a58d631b2e0944078913c900f01ac0338806982b0a04601c2db06050a8e6018311071601ac1518c0b98160e941d58db09817366c1d88d9e8547037406680290036449c15186150c260d9a601c06b03b20c44886856906223c6c88648759e3a4432403cd07076234223fcc06b03b110f62938410887701ac03285bb186a01ac032914b18a6019c60581051e6e3144886806500d6019c6058307187a067c0348c1d062230ac12882af100e03d421d86cb0ff2022460a818517e910ee032806b01be036c20e843b083210f462a8c4f10ea154c27c912518053cde03580652296314c0338c0b0ad60414403852f0716135c79b9144900f01a40358065183a019c60580db019a3c640e38c5506220c1c0d08c2b187a314412880f5055e10743658667100d452e03580650fd231420b9c04502e545262758531228f1174248514580d601947ea8c4318a20e8c62b4fd58722312c1c68c5c99cf0e8c6284ce580d601a434285b887230e5c1c84c039faa44b2600c7eb0d2516ee03b82a9180233942dd806518053396600806507320e5c6024c0180d601948a28ce518020ec46735145855201da89cc06b00ce19b433484b8a23b1adc34a84ea80ef019489c911d00ee30da88ed1390732447289cc06b1afe01940359139186901de1cf8d8a800b03c410682510f4e1d6c36a800500ed450e035806522820e6c8a1839518b945061ce9140a28701ac032839b18c145061cc839f1b7144fe0ea87fe9d23095c748513d833e3b9a89dc60f0d6d41fe288907ea27301ac1cc83b11b0144de014801b06d218441b24f378052006c1b48f3706c9199e34482c483b307641d783b11b6507666d683b31b61075e0ec81d70ccd0e461c88c46a26b15cc2fc8586a26719b433484b4a26315c42c2512f8726368a896cfc7221916ee1cf8ce88b6f16ec33485b6a25714c47eb4fe588ba14c47f251298c2a02bc20a51278052006c306860b06cd449606f8029223d448e18f83d4a0bf066482f51218a4a1ada88fc60d07c544760358065186a0e5c61d455d8a2e15727c7c017000e3e3a88dc06b00ce01946078397181544663058594a22f181c2c650a58daa1d5c1b84f919f220282165c6830596429288ac6130d6d444e34082cd2149444635e82cd0d35440634182c92201443e1428302a21b036c06681cea21707f43808142903337ac40c5109873e342a883c06b00d20e7c1088d4aa20b08e414e4bff99be2ffc1088cd4a20707b4150510180d2019c16150ff8aee16e2876c6db0eba0e641b8800900f13c4612887fe8d8f1b1c0fc417381de06740b984ef1e9a3c4487650fd86360e3c1b850fb84be07e27a0cf410ee943e670d8388a1ef10cc1c450f581c6034c0e750f381a6034431950f1880243be19183e0a1db041c0b9815ca1d702c46f580b4a1d313bc0af50e78346098417450e5833204240a150e380be068437950e1860e0b4a86fc467066219ba86ec5011bed436e12b81fc8ca7015c1b3836b090e0f22327c64f0d62194a86cc19f02853e1e29383db1f0d3af675e8692a1af13742b650d58f7a1e42869c069040a00b407350d18fca1eac2c2478b8f1605f2867c45d219b1a2433750c58c0a4312865c46106cd432619d90c78ae61612862c3390bb21612861c1a92039430619d8feca17f15dc2ca50bd87ea42ee3b787b09b8f1a2425747e18a32371c3f050b98c3615d42f543598c2a02bc1254347868e0d6401b4f0f803e3c3a85bc60705b642d613e8236a1671eb43ec50b183ea3502857c67f21493a06740807aa15b046423a50ab8d7a1a0434c50a989c21a6a853c0970122184420850a58d7a1a62851c4df0d3542863c08472a13f182c35b509d8a6a104284dc0d50196072284cc5db1bd1425e271848aa12b19ec6f450938122024c299813103293c263428f08a12314ac26b8fd6a11f18943e786f2a11b3e8c39e508b812e024420850898ae6161a843c5e10d1d42162eb8586a1070f3c2785081898241fe22c8474a0f3025c049852520f141f6015801d026941ee1e785f0a0f3117c28550778c1e092a3edc7db0fbd41d63de85eca0e7092c06b80cb05493c5604b80931e293b2e01d80791d961fc2369c6d308e91a6e340869aa0e3035c06582a0a0df1b443ef4fc99f921cf27facff508e53ae613581e1040911fe080906d03b63ae4343826503e20a74150860b0aee16541858f6d0cde0aac160847f0322380a836c26520c541ae4f689db0672273a0f2c1e50cdd41a633781e505b1419e3c6879f0ab94196046824f0de5418e0ed8204a0c3167c1ba505f82121d6a82ec3e307d2149c804505b811e108c3d350598426350282bc25d03463aa282ac5570a85414e08081a901cd414629683ff0d6d413e080904d8356039a825cd79074a3622824c263044d411e01990191b9204d2822c5ff2025410e342857d0b6941062e9858d207f379c347503d85b60bfa81dc46709520cb4337502b80ce40aa7e6c4651f9940e629784d71ca3117472850378ae6162a81ac0591ea138ee71d82ce9d6b19c46e782db1d69) (ReplayFast.packedGroup 6 0x36647354a538bf2294a8e2c7ad1c7d470e17582d4a3834704303860514a9470653c860916a9294e2fe85fb14a546fe04e87fb0ede0fe24b8c971237e25bc28c897aa37f146c2908b3092e3147428b851f12e146f602880b2a37717ec2fc8b48a37317ec2fc8b58a36f17ec2fc8972a36b1e0423c4581866216028d9c2e305f946c6236816d0a0d46be30285baa35b1a142d951ab865210ac1f151a9878201341e451a7885e18ca8d2c5f90f85468e17b82d2a3431a842b985f90d9d434686884b6a33f17942e68a069f83038c17c435d8a620d747e0519d803621427e7c78d1f9d46162ff91849f7b12fc7de8692a33711242f1863ea32700a48c9519988ce00da768ced11c993e862fc8fa0a32f05647ce51958bb6286a8c9c0df07d1464619883e89f7b14d43f2877b1f79463e34284aea23b137c34084ae8cb31e043d84657a23a195c32c85f121aa13da88ec7f51fb2391c88e4f378cf23cdc85c518d86a242fa8c5c3350b29462616081ad835a04440b751878f4a15828c2c5d323071f0c8c0c7e50d2545ee2bb917aa2ff1efc3eb863ea2fb1a0427084aea2f719fc2d95179806e1fa6234866e83b307643f44e4988b23e747248472a2ef11a40a38fe2a2eb3fb43f251738d6619528b8c0f51db5412e8258c388f3b391c3ce516f823a1a428b6ce471f3945ae07081cea2d3158471cce390d25459e274856ca2cb1fb46e8516380b210528b0c3530829457e1a883c4a2bb06940734c3f852e30fa1afc35f08293f663508fd8a2b717dc5e15159897a12fc5925157867641028aac33b206d454e3f2868ca2a309bc327514b8ce6452a8a7c5d5219145360d281cca2971a842fc85731fb145165e885ff177d450e137862ea283133475e4e8b83363a2a82ec42f20b916ee2e085baa1db03cc876513d81fa3c1289bc5cf2161415e0309056a0ab107482a512d84b20ba271fc5f91c7d3dee0808f7a87230e7c1c850818a224202874c19d21d143262fc90c8a0c3109c8304f4d81de3d32829c26720a53ea63008fa8a253183432a4f6781de3d9a84bc52b212d446e294911a987b106461e480583622012893c535225140de2fc9036a17317dc85c50458b7e41126e6c1b71b993f362948fcc9f0304447c047f181d61fc26f6c6711bd9428e35d90a289ff06c427f4243880a090c88680b50042008c11380e507c544962cf86c6a23b199427b511b82ce1422886c0d101a6089c01a83e2a21310d413780e6a20f138c2b650fd8fce1a3a87dc1db0405213e27484e5109e0cf442650db8f5a161a868cdc71e69414626c848a9fab138c7ea5021866a0f127eac45f20193eae2e2860720253e3e13282089f17085c80987ab0e4d1bbe377800300223e2a7c4c1db040d3da62ff85849e6f3eac7264f1d8c8a40bc3494f1b81e21b1a71dc3071c753a7e18888828d8f3e3c3634e7f886a06dc2a94e7b83aa436a6c3cd871b2a17a46ab4e3f867a40da5abcb571c7e18042ff8b549c7f2d5c5de860516bd2d5e2fb85fb0bf22d5a6dac52b0919358e2ea8d629b5f0e646054d9f9646186c5934d998d0e15dc2d9439b8736171c2f089d28737275c2e58b2083b307641cd4d9785b208e471847e983b231743f48c6083b345040ec4d659ac62c6c2f089d09ac7178c2ef8a0c939b0cf419d89cc9a9b17fc2c690b30c81352e07b8f889a1301247014d0783ba07c2672c91100ea288262ac66f1c42313e2bf8036987f1b043284c3d863a0fb41ea4c2b83c238fa60ec1a701f23a7a606c1111cf52fee14e860f0549220e08081c7039e0a7415288818a5e18b635f913a8c5718ac072862c90eb014c058475587420fcc02180ef08360c6c87e87591d461d543ba833f0982113240cc1c91f3e071a37fc6050b0916ee33c857121a21a3a151c6051bd1016e2cf90fa8037019c032801b00b6446c606405b80b6006c03383992211006e02d82a307260e641cf801b1b450a8e02d801b00ca3f52091ce7f024501de288845908e5006e151838b0dfe01dc02d85bb0232204c0a68bfb0036136c40c8483071601a40328c1f0b3a220c2ef8881224e42448964819829a0e2c00d8105023201942cb88631032307462c8421063e42440348065183e44341838377187e1d740cf82af1c3a050a431c56b185520660a6838b0036120c35b401b8052006c1b48365226e218c40c857719c9218e34a856b09d52066034806517f621d4431811d10312fee0328c5c90eb167460f43fd860a1952151c05b072e0e641c586ff00ee0ff415180db019a0194014801b221a0724615887506ca0d9c24186b70c2602d45fd48758036009c29a8c3d0d6d0a8e1fe805b072e0e6437f8065189e2fec1518409038621d2627c6ff0716016c1cb839900ca00a400d836717f6033400d82a3016a070c309887487fb1bfc2dd807702320ff48488483071600a400d8027221a30ac35b859306ce30f630a8f3098570c4c8864c1d81be00a41ff83e287fb0e2c89b80290132307400d836507fa30ac2b5905098570e2c88e4c1d871644dc014801b06ca036c0668c1d1c1e14d40e44c1d8052006c1b291370821201e8108560900b14040b747f9860a0be23b2c7650c491bfe8a1805a8877068409e405b887601ac02d8d81076235fa02dc05b0ff210ea02dc5bb00b610ea151c0db019a006c0e381c9016615a42048f9e80b7))) (q (q (ReplayFast.packedGroup 6 0x3edc95e86c10c161adc0c38e30a57b132495e929713e629a495d8b8ca57b13244f48a5b16ce179493ac44924e93ede9208b0b14962c0c4ec84bf25762cac360860b0d6e38c40c5815905562dac163878f1f6e2a7295dc445250b178493ac27f1e3942d61b08bb5165a22545c792750a1e4a5c92e8b68906b0f342054473906a11cc9428b12906b20d42398361250a2c2a41ac473106a4a145934ff982b20b5241ad29308e63a0c3629249106a4a1458748359ff217f441a925c9ff3145c7fc84bf250a42d2948c077066a102c71883cd232d4a1600d925d8c2238c40b181ef156e4a0c2ca834b1bdd42d633a92b50e7a47bc7d183350cf2484c5914ff98a2e19d4308853515ee2cb454784bd05b647bc35783350e6a105404c90b5144111ce1b0847316fa11cc5289293176a29dc57282db25091fee0ac8e3088e70d845979293249211cc9488b3b171e29a45858ad5088219c416d925d11e511ce33a8361165e49242399259168e2b6c5878a6f08820b6c92e88f688e70d8494981ef1c623fe43058159165e2adc92492410ff612f42398acf14b6217c16d9283231647ba7fcca550cea38c40ac8b2f24924aec5a38ba315b62c3c5378ba10882177c7fc52bb94aa19d43fd8473159e2da45b38a5b0bbe11247fcc28105b63fe23fdc675256a1fec58152b985920aaa279ce4709e54a4e88981ef1c6205840b18ab7252649b66f780272203440493652b5958e0b6c525529388ce4ad2936cab7006e49b406e82f905a51fee94987f51c8e2daa239c4590cea0fac19b84bd08e639243c09241079e1fec95bcaf105b62a2295ac68124de19ba949d293164d4ace94692b180a60652957c44124b94ab60d4900385b2400c16a47d5850219023cdc79b0fa94aae0ed85b8a5532d4c5b58b90a54f1a845ea52a5885a0f8a951c6a10f854a861c0861923592cf62bb8b3ca53f09cc101529d87020f2294dc65f21194a660ee9048967b0e048d64b2f967a2cba94bc459079e12f419b844108e60fd43b6877ea52b0a041815293897a0cdc8f75291a52218242fd8a62a5232cdc2fe8a4ca51f11643ee528d832a03e405a528b9f3a2da41e78bd496d711646ed4b31804200d41b24b2f966214642878b2e96632cc42898b6aa51315dc7ff52498d424922942cb3d16262e4494284c323dd4a1e50285e51625496692c85fb0bfa293a528d2870bf617f45285287969a1824538528596a60cdc58952838af615e4935528185b61cf293fc4bf0986131c46c435f8a6a1844055835ea4fb2df42648b0aa4f72df426688f2a4df058c0b08167012615ec2bc8e1b24de49aa93cc57b245149de13e82fca4eb2f542fe8a8e9c931444724526da4da49aa55bc093005a48a2431c67b0cf22ada1b0c72306c20d34299813105563dd42c981e90d6e49ac4318fd6a4e719c484652718a1e156c3ce84f48e4714cc22e8722a4df154c89c526d81ba089a933d26703520b5216bc093012a0b5a935c03702c648a27bac0931ee9407e047901ea4d3039406982a0a4cf065407c81cea4cb1a8c3508b9c9c830b4c720866ea4c70c8c1f152618af619ba920d2410bf6497e2fe8a5aa4832a243048b6294af49042fe85f71519295652a85fb0bfa17dc52b525d8996201a921d2430bfa17dc545525ba4b617ec2fe8a58a4b72a1c3048b60a4b329ac3048b40a4af15ec2bb90f8a4ab117426d848aa4a718448c6525182b213da927c65d0bd549363e8821b249746cc16952498d462e7a923cbc1067a2d8a8f7c6a323dd49163e187470605490e5e88603150d49065e98603151148fe28b850f16d9295652a8b5f0c122a1291ec51b0a3225d291cc32307cd2956300860314a929e691c86030bfe29e291dc67b157148e65de8607150948de02780b0a46b2a243038bc0a467146c0bd52318d0e15fc337522f809e03ec058522d98560b4a911c66d0cd6488a915c2db100d48a616c82d5244f09b41135225a44a143c28c8b46a44b2d4c2898b909bcf17642648de70b0d2476287891c929f253c2878950a44707fc2de4fb38ce23eca758ceb11c99488619a8490a43f0cd481f521d8bb624a26f3cde70d19486e2ed89e8a4330c8c90bc05706cd485633d82a295c72b8c28d895aa427182c85f52118cf22d72907c6850cdd483617a82d2a41710bc3274b499692146428d8972a413176c4e552078a42247a5a4cb490a42263a902c68718a9480e9018b530a42264a901c5190a3625da900c52508be47fe02c80550921472630591c8a3fb2dcc2898b3aa3f717ec2fc8b32987f1a0c337496f8a2625ba4bdc60f187d25e64bc850f0a2a25ea4bccb6b0a3625e281fc5f9207e431a8fcc6070f8547ce28891f2a3ef0cec8fad0c7214342843d849858a3e2612053c535014d47ce19e8e489feb0cf47fa49858a22145c4c251f18a2214745a351ef88b23fd28f6c33d1fd947ae2ed89fca3d30b6c3fd4b3d8a22147428b8b3ca3cf1a2486f51e581f202c28f1c6810cdd478676991a6a3bf10bc32551dd8a5a15b27d0c21b1f4146d68da87b0a3b714743ef51d98f361f8a757c5710cf23aba8ebc5db13e53b4e76986549dab3b5432a51d58e9e3b1a6e3c4651b8d474e0808f5b05393fd633a8ff4a3a303ec32751cf85c60b4a8e6c685070212ba05cc0510171472e2fd8675238b471439e51c98d72192a8e3c5b70c9e) (ReplayFast.packedGroup 6 0x5640b181610ae6395456a8e0b14a614e44e5928f0bae3e82705c50f0ce646842eb89ca94a7116446b84c10a1e28fc70582c902960a7c4e5908504fe175c3d887b314a61e0439592b5210208642708cf9829a33e2705c2ab023242043bf87af229e411495a8aed09c2382a842d14f208a4ad4576838109c212da53dc8d721b62b6c014853522b229e4933811915e215cc72a8ad521021dfc4e587af210929e653c85f70bfa17e453d51598c1a3fea2f6c5730bd93f3e5758a7f172a3f3c5075101a0ea422286dc1670d021194834d0692451385e3508e17218d41d639a87b2a0874ab416a4ff9a16619127e7c50f1f6d3e8686d878e9e6f07d46a74f1d8fbe15cc83a4ee5850a2a12724c5750cfa186c0fa85a297c301ac7724b4f879e0fd21dbc7b10ec60eda3dec3cf067a01dc724877f02b21ef47d082d894e738841b34a53897a47da475c33d23dd222652991c0910b391c3d4485f8caa38b41e248458ce64682419c6590b19208619e91f48ff723ac94b88de8fc31a842fe91e8805300a43bec1671c610d8633a8517230508be1718361045d1cee2338dee8c8717841428f1c8ab71f845bd44f18cea3eda239c2e306c3086c1694333850a28ba13dc7471d8d00a623983330a6a0d44308910106661844239918d04f600a41b08baf14ae29dc5be8bb31752281447e85c70cf2186c13f84c709e10cce13d8473066621dc2ad433386c209ec0148baf16fa2ecc50288fd0bc2131c34987e50f1a1fec954427b84f611cc1a8833289e33e8c3ec86408667184429a840b23264972143c46706f20cca13dc02908e609ec4448a5515122d8c5e98a1b050e242a13dc361005211cc13d855b1c620564437885f10ce0f3c25f8b6b1c921e3c19a8fa3242619e4442427b8052295413d8ba114de2d1c4fe828711ed09ee52a8361165e00a4239924904f62cec5348b8d13e623cc143c4cd257509ee52a81ef156e12fc42282fb0c8609ec42f8a5b13d209fc2f086930fd61ca436886410c32186c5ae81e9042a49ac0f9904284f712fc22c83cf088a3cdc278853b0a7a456422284bf0ce205c43be85e125763c743498837106609ec14387e50dda1cec3e1477d956e20845a78a148c8711645b3890f0efa1e3c321477d897e1f9c3be8ded08ea2aec08c8eba908b29543388a731ace0f3c2229159097e3cdc338884524562a0c1c08561235a1e7c3d086190f7e493c7d14845956e21145768b4f8d0a37cc3374a7394aa2d9c5468af505b61fd472386438ff62daa014c029175e00a4239864306a23a0c1af861114e62f52321c02917aa11cc32188899112156a321ca5508e60d8491f924917162a245b18bd3121619d422284c124564594578402980522e4401484730c860d44741835f0c2229cc5d1464380522e8c2398361165e190c437855a8c8749649248b7314de2d1c47b8ba10cea1114260922b22ca2b6a014c4730052190c1af8bb50c223a0c1a88a738d7a2f82321c029176a0d845be847314a20d845979249140a21dc53b8b530ab62ecc13f864322ca2b92321c67505b6190a3f0c675169e2b845008a7305b609f4321c7f51be2391c1718ff916d500a623983610052190c74186bd171e3a0c35e86c1248618448c68a8f144224445e78bd704fe15d42e5861b0c821f5c3bd87bf210217b408c821b05560c24169464386c2462c5c7918b03de2adc92d847316d222545478a2125061f84321855b17ad190e1e7844504fe190a3f0c7910fc1190e3de86d12172190c9508bce89e3143c7e784f0a31700a423991658d7a3ca2014c473005214d41a88e8306be18445f086c52203102c8c9855a97c338c42ca809302c605842bc926c8053143c9248361248200a457b8a8f171e0b6c33a87f51c8e1f863fd928a80534904287847324920d840148b3b15aa29a443382db0ab62e3414f89f3088a0a04763874717c21f0a014c47303de1f842ad8027004a00a406d91008fc3492428792410cea359c239829f216a45643f04d67959e27a47db8a5a8fc349249208675079e359c26088d7119a0b6c79487e10d62462a8acc1ef24de49e26b3d1591366272c1408d66a2b3456451f82851acd456613f8d678d0213843378d6708ce0f9a85acaf5143e2a347dbc2db1d9b4754357455b956e07bc9418e310ab644626e8c42d07c9156e0b18ecc88e737445cf8fb71ba24a4c239924906c22ebc5c58b271436156c8ac8b63066e01dc3c091649f6f37449498bd49ba311cc1b08fb7216a2c3c5378b9113fa13242fe85e51ba23a0c3609275174137464fe8b0f1ba21fb43d28b730a2e13245a39287888215828cdc27f0c8142d67db929317453ede949847324920d8485a8fb71d061b0452b855b250e281453b8b1316fa2ecc13f84c30d263c743f287eb0ef61ca403b83a50431156e74186c114ae184417d836102e24a448cd89f30ab62e328cdd19b1042497295ec4670cdd466e22c83610c223a0c36092910a1e4af22adc4490bca132428786710d263c743f287eb0fda09ec13f82870f861b443d2883710660b848cd855b085214f437952bd8bca132434987e50ef611d408c831305554a4629a8b0b13b22cac25f85e10d261f943bd878d25213ede9498473216a0d847db8b5316262df41e78337098601dc724878102b21fb48e18dcf9b9e2ac27dbd24106c22cbc9498473216a)) (q (ReplayFast.packedGroup 6 0x152488d435d86ba14442898b3886bb2dc428e8b44845f0cec58041d797122bbc5b082db1fe9047e8d982d4823714cc2464029a1aa376a00cc02906c22e9c014836117823f3c00c802902620aac299845d23ae0d740f881dd21c100661b0802924ba3f3c4e0836100522ad4117867b00520d847e7877d14fe17f433886a110fa21ec5c28b95120612fc22c8fa31bda1a443c787d90fd61f8c08f811b0e5238c450781590fba13dc6ed853d0a760f4c5ad91cb178a178413f9285042a1904225825f03ae00627e7c22f06c200a40f286a114fe17f47e7526b897e13344764fcf8ce23f3a0f2c16708ca16f491482d90d12079292ec517170908be1b0822f00522f1a92dc63d1ce54966342866f189f15f4627524f8c1a0d3c20551eba46200da728c16705a922d626388b486c347ac1b08d678a6612ec7284361a3d6359c1b08b7d11fb131c47e52358cf630028f5c361175e47ac2b985f91ace14cc1b081311fae136441a85d9162547ae8f586a309da359c1b0916514ee48d457289c1156219ec6008a04a46b17e433982db0f861f9434992098bb628128fbc5d3106947ae1b0877d1721475e22e8fd7092213648a7c05906ce426601a81f09acf0d841178bb4980315cc2fc9098906b30042c345bd82ce3f342a8900286c30d8401481310b7a20d42998d6708ba3f5c26c8491066a01642dd81f1006a38541b386770d0a472c8208bcca16b17e48a7483582620aac299822f00520b3c22e8834a0cf13647eb45bd826214cc11780290b7a2a3c510891108ba3f5c24884bb09b20cd402c8b2d03e2419c01a844906ce472c5eb45bd845e38c40b385bd0a1e2e8a41ac4910d121de602c8f468b7b08bc718816724ca47a43398af714423edc54743618052359c41a83610ef21df42de4d678bf248d22dec9c1097e359c5448b9f157248ec4858fa31bda1f643f287eb0f561dec39480770676491c59391cb14362f4c2ed8fab04fe19046f48bc9042a18642b78685070207cc2de4d67897e40f425f85d30bb647ac3de89e92396287a41ac3610ef2464c5c589c111e62a9c266867b23ae453a1b0c77900521df48fb90db249219c4904836115122bc491a8fb714350d8625f92490ce217e43fa83611c8e174c2ed919713fa47bc19a8e311ace42d40ac85350c1a20d47ce5209a56e47dc35584bf24120b6c81e923f8bb626ca904c6ab097e482481e522d85f209d413885b6a3ef2b5433891932492436c5348fb713e51de6014822f0ef22f1a8e2c38107811de611787791769462e30684148ef347148fb877d045e00a43bc508584fe0862840c4670afa483a3bcc51717aa2e8c4888459210a2da429a91cb17ae462c5968e310ef20b4c0ee822701ca07c401180ab06a61fee1f4840c8ef324448428b690ef20c1c155477982b214d40c490810efe1de43d78e47206e1fec7ce51f7a38a08bc547822f23d219cc8fb522b88ce40628fbc517254e2bdc7db8a20a3d3181c2fc8a86a1030464840891093830bac16386891381472e3608b7aa38b08bc5c751c18c0e44026f8c6731be144062e991010fa1196632c80768ea31d443704c018f5e300284ac573212940f681e8692a343176c8a751978ce61a848e251938c0e17e4531514f8d1a40f63f287ab21112dee3068dea965f0b3c155472785b63c0c81e455b8cb240da117c72700522e9c1178727175d08be117877d0e4e39548899193165e17e45c88b7d16f6156c8a788e315f60cec26291eea29f1a848e5455b8d42396c2ad4b7b8ce61a842fc87df0f5e38fc8d085d713b915062a080c8938348b415f422f8efa1c9c889919314ee395429a91590bf21a843398b9113822b845bd85110fbe1ccc500827d045e453a4e0cb911caa14d48b286730d4217e43ef87330fea391c8d085d713821e0c3e8821b05b2465c5be519394ee0b6c572518b8bf2175419d84c523e945965c8851116f9453e16d8df1206609f45004ed9812e3b6288bc5f51bd6470286dc5170a1e2dca833c5dd00ea0edc88b504589b63f5a7d0c3ed0dfd382e29a91588e4f1c9c16691651c611fee19a83cd08191c9e01490db0e4e1fec44490668ff7382c01487271112436c9249045229e395428786731ace3e84487890b11e6396c3fd4fa19caa3e848c58a889f433954287867305b63e8472d92af164e472c585518d8d7239a63418e68a29f411433980290e4e222486d9249244a29bc7db89fca08b1c9c86d914e9cb71a042708e5a9c1700a4393888921b6453c72a8b2f1caa19cc9248e0b208a296c54488cd23174214534514f9caa2b3c56d8af111ae2b54842c4c10f791c9e39380290a6a456453c90db20cf492472a8b850cea3f3a393d0db0a6a45640148a790e4e19cc9248ba11f43143c85a4a5389c21a723c1c3cd05020b6c33986af0e6a08dc04c87df0f5e40dc19a840c8e4f436c29a802922b229e45298fa10a1e492472a908515122334534857309821e0c0ac816302c21c9c29c9067251d1c9e39387ab0b0e175c4d94727919a395453484c10e4e1e7c2b084491496453c8b2c1830555453e27082c9029628b44d984b7050a175c6e1838115051e0e466926705aa046417190810f0626cc3a78285060142162878673208b0b6c53d4fa18ce64924705ca6f05b639545b9851714f71f0c3a3929494a7436c56d8af1005214d48ac8a7914f6) (ReplayFast.packedGroup 6 0x1ada97dc1a102854be6078807aa5ef1b6c03c52f586aa4462758c517097e3ac2817d02f0d1d4b2633482c28da71b4c34650bf8c160d5485f52a19f8e37328d9c5af236548ce16e9232a2cf14b48b350ed883643b2896c19b2259493e29492a0963f02bc58f4a878bf22a1a5b8c52916e117b62fc85ec930b14c49274979930a25e2863c5f9218d3ea628c8fa8a08f148c96450018a4a4002749c035208d103e02f8e92881b103c35a840ca5e70e9401f8078a0bf022c82f51f98096396214ac67323f10a3e14a828f01cd4bc6289873c9c6b015c71a8134a5df012404252ed8f561632975c05706c94ba6134904e9dab3b543254bd1a5d22f443008b60a5d317dc2fd8b64a5cf024404b8412a5cb0a9c20552e3828e44ca970c14725bf12d493a84b2a5bb051c16142b5856a19ba8d6c62723594b6e314864e81ef03dc05a52d98af20d342ca45ad8b5a19ba96bc6870b714b560878194a2d703448b552d3893e0caa968c03702c60b52967c163022d4af634492bca59b060c82152cb8c160d82964c54720114b1e30587e2a58b118c6f752c3869a118424852c18d0a1fa295fc093012a0b6295dc0cb01aa073a88bd11716fa14745a95283812e4a0a95bc1b705a94ad60b1812703294aa608081cea543049c0b28194a53717942e68a14a52f1194866429d81ca0a7294ac04d01054a4e13e82189d0f038474350f3a1e63d72948c0590b290a76069829c9e9b010c7a6528f8c164a2e3608654a50b0c1c16a5283864600da93fd0cd0e77435439d527785b649da93ec271040949e613a8632a4eb10c41c4526f8ce2460a936c3dd081549962fe8a1aa4bb13ac25b524b88d2045a923c60b23fb0d848fbc1ed003147d66f78127055547be879864ea39f182411b51659646173c4ec50dba1b6459261ac397076230d28e0c127006d4236338886321193586319864e9a8b3584620820d1a8946ce1398204a32f10d4327400580c200128c2c5cf1435446e5a983cf1721445e28b85191675440661d8d5f041a350286ac6890fd142b62998dc9006e04a424644bd897a49fc93e50899cfe154c0da8666897b2cb45c784bd17691bbe03186eea07302bc84e4fe382923f8a7fac52f1fe53f3e087866e99ef33dc1578d2a9db33b646958211184d2c7e29a8f8487370e6c4ea8b1f0b9e2ca27abc67915d93b66107821318312e761768f5694f714bc7cf44c591ee131458747fba3e247f2225c2690541009e5a280191f9e006481c811f08963b64013444b8ff629e408f80271f4629ec263844b2492243c26388d7173a144447b4a7b971a2b5414082db0ba6422488087b304361d3c92540278ff629e408f84bb00323fd40138a8e87b30f64707444b82ce112a013c4bb00323fd4953867315ee2f5c5c782db004e2e8c2888a7a9feb1aec72e43d99f260f647094fa394d2131c4664b07960e130c26388da960f2c1c26788f09ec33d8426184c711bd3d8658584cf11e53b665c584c712152d9e2b98de88ff700645b382ab0ff60b3a71fcfaf05a537c625a8f61095d2e6e1e491a91c0d2aee33d8aba96e3059c2854b678376060c8014b4381a2033c17c4a878ae617aa1aec42f1db1047e1ae811e94db17642ed85d313a91f860988b2e86bb40e400c411f968a0d7408f8b8b00321afc5bd911715122bc416d877d23e22e7c92391ee823f0d7408f87e100321afc5bd8a6d0efa37c42fc86a10ce60b6c5438b430a2247bc39e833506763e8c90887dd16052d0e16d8b47150f17e428e919694db006435f8b7b0efa2a1c56d48eb8f5638fa3f0c35d023e006456a877d16e629a435f8b7b23fa0b6c35f8b7b0ae617e435086730fc21e4c59d83cf1fb2086c16c8159253613da3eec4dd23891ef634385b48b771a845c5435d94f2047c3be87dd0b7647c45b8835d0f7a2d7c54288eb17351ef653687bd16cd29b65a18a6d05b6465a1aed24906ba2e746f8ca6f0f7a296a5b8cadb15e22a1e3de8ace8b7749243ee91fd0b751f765b88df10a222e8454387dc9be337c47fa8bd31be23fd45468df11fea19cc00c87e105b61e4c5d090ad23dd3fd67fa835d951249241ae4ff58ba6492400c8b9d14de11648fa83350d261f943c68ff49be32bd45438af0973b0b6c8e082810436473c6f84b7197162e34543c57323ed16ee5348ad5171a0d7616d8673230908be19a85ba83af0cf4117411f8032047c44487f5171243545b88a87173a11645a28b8924ca0d740eb4b71823e1fd486a801917122dc286ac7f5171d2e262a38fcc8feb00640f2c6bb09be3c9a08fcb89168a4a9c8f48673003207945c7811f150e2bbc5ce82db0a221fd48f78e47215b0cd47face310a5e05647ce83cd030a103208fc0191f9e047a2adc55b00ed047e5c781e51746116408f4fcf8d7e2dea5c4d1130032428c16487fb83ca00642978b8905aa0b4c0c281dd03e2089c011805901ca1fea5c4c0192146070471d4b7197461ef45b448eb85b623aa279c4f30fe92d160e18018956f1dec85647e380320d8635f852f0d6d047e5478af705b64a9c8f48673003214bc5eb8281004e2e8c28887e10f861e4c3a3811f02b20d82013c01902ce0b5416c826d0376009a3eecb9f0a222e2a3c1c7670ee50f4e33f83d288970b5417a82f7004d0f4e35d84e90d2d0d863c184f6804f2adc00c81672452070401380e707b6)))) (q (q (q (ReplayFast.packedGroup 6 0xab48968c6c9bfb038431a8dfd18de3c4631d8c7a8023004463683770b2e3ae2775c2ad0405187e03592bf01ce4074138826718da31ac637808d03aa3bac078861f1e214fa612f84170c494f9e0798ed6a7cb381c5f543d782023c3218ec419063a0f5a9f1c32b07114f861c583ab07120c8463a4eeba57e16742cd8c771dd6320a3b2c59718f609ac636808d04ca31bc1398c8300be093407a841f0c76423a1c2cc830c76107c07a8597049a03941c0838518ce017c0cf910b18d609ac636876520c9442e0cf805f055e1e5c75486cb0e3e004c0fe4797801a003c8854385870a1e5a8b8c63b22e14f7e0a58c66a7bb09c401893dd0cde4354342820aa7bb00c413885a7278a082a9edc41f18f53a6e6358e9b18e14f662ce8c8081ff019407f80e6a7af0e6463d53d5811a0964754501b9c42406a9e9c63d19014f460d48882a79f03cc03d53cd81ea18f422953cb87320e541c68beb18fa381463a51a784de469a9e4c2b718e144161319104a78f10b427e53c5856231c289fc08d227d4f0e82a8c7aa783167c2138ea30e3e0dcc00b805aa77f03d412f820d073244929dec41b18f54eee07a8c7aa7631404714461f8b36083c74887250e8a187c2f493b118f1187e31c859b04a2187a9dcc6390b36083c3ff93b7811a022c913cc6d1ce70b4463447ff84a201843ff8e7303a60754114922718d944062cd8e8122014ec663d85e718ee38a49db93b118e54ede0d1819b18fe140463453b198f6179c63b93b118d206640ce93b598ce4ece2558c7ea763140463f81a118ce30366068c709d03000c0078e80a75f023c20c86eaa75b0eec0424ee798ce40b477350558bce32023e5c7cd18e1179e2f382130f773afc5f545e78b320e5c12a863b0836179c1b9875f0ecb1f3c31245e78c7609542cc841b0bce1f2c31245e7863631d400b80090c76095407a8765051208a42cc83970db21c7c3dd807b03f2179c5f58c6b0b06013478547658b32095431d841b0eca1cda3e6cf2b022231a40cd8c73060e2d0c71d479784c2107c1c484ab0942165c63f8c7d0346189482a87970f993bf677e84b8a7574eac62483991b414eae1c6839318b54ea615593a780aa04d29d2c8c52747182447253a18c0a22fa5bac4c7099a2dd29cfc49f092e19ba9cec4a30952078a465c9b30b9e2a0a460c8c111954e6e29a840a9e8303cc7a0931ea35b0dfc8d6440f820a103a9ccc05906d53b2e0758ecaa63f0fb498f510184be08443754cdb85b206bc1694cd59db244025ffc5531e2a039a5fecbff17fa30141068cda97fb33541078bfc925b0b6c16e892ca72f0e641c68c4aa72b117490753938e6608ca9c8c6a111194e3e22285609fb718447ed538d88b2047423a50118d7e4042802c355200a425a7edc53106b64b9a436c35520a1216629584e31fb5215e43688590a1e215a436c5130a3221b29c5c4e31b694e26306864a99ab08441098cd4a15f0b3485753878196073a9c2c6151bd540ce3019032a0ef024404a907698170e7c60553838dca4e067519300a6ff0a9c208537d8c2216527fdc60f1ff54dee35085fb0a421f0a56bc98d0a362e424a7c94f0a36145456b5377a6ee4de611182d2a6ef00dc0b682d4a6eb0d241ee8f84a6e703ec059537185be146c3e150758d6a192a2c5c607046e41d42c5536f89ba4db62a3856ca1770c1c6e650418bfe41021fdc60507f642ec2c6536b82ce470a77ccef92601157e29c855ea6d31d5c3a94dfb9bf64c027c8c0ef26020fbc7c852f381e64bca9b3c1dd2619385e2fc8e1691df2ddc26688ee91f712fc26388faa6cb4ba4325464d8c5219329b1c68705894c9e9938f8f0c994d860d28eeea62b186c98a90b889fb0cbc27e83e8a6bf3fb48a9535d84460b627a4c0211e914d6e16d82fca6b303f40e45357888619129aac53106b6122a999d0d5006d4ba621a92e89ff33fe42c652b783624ada988c0f1042618f499940f78a664c42023c04701ed4d4e848852b09ae015c24553518cf6421a9a7c10d021e141a9a6c5330921414622e9050a24b109c892534b81d601ea817c3390dfd2f2e33a851f0f85281e5038bcb141a28742df8a12976f40bc3224a07976e4d2c50585c7140d4d2e2e085d314212ede2e785db0bc22eda5e5cbcb1786172c5dc4bcb8b8a175c5e553498bba2f0a9a3c21300f94d160178366813f00ec04f5343821204f29a0c10902b94cfe216850121dd4cf6276816ea6770c9c1b35339807601e299ac01f26694cde046808b19194cd60198366a667093c145533183c209ac1014eb382163acc0a5532f9e164cb6163805505554cae00880170ffd4ca619192a4a64f09cc10453258a9215b2991cb9d05a63bd418b5321898e147c939531f8832113a529c68114a54c7629586bf220d4c6e28f811d08f14c662be83850b714c5e09882aa94cf19b4283850b06624a92461c5291ff50f8621683e091834c5c46184bf1181232e5338a750982232a98bc4cd098e297a98ac3ed0c7d4c4e2988414a6233724245497b8c3225ea987c5730f5e161a8c1c6710a420b748c1517fa2fe17aa986c05925053c763398f1ca617019c16a8111006d4c262cf859b1b013c6e1288f1aa60f2efc3028b60a60b088400c53038c1a185414f4f0181ea3c0276bc05d1dad4c06210831f06e14bfe0888804824300f409052fd861e) (ReplayFast.packedGroup 6 0x1b7436f87390eee4c441448453089e18242ac872683fb050c2d88c7f0932016c75f8beb205a4fb46338257020607f480f84fd18f116c69f6805b18ce068420e87bb03fb00cc0a183890716016c6338257020607f409e875b1c3a000c97b41fd8066050c1c4838b08d204fc156805b18ce095c81683b918ea320401f81fd18d60abc1088c731dae023408b84f985a231b20fec031040d050e09f82ad00b6319c01880e501a6082c63582af18e638ec638413f80b6319c12b8103027e105c218842b18fe31e463d81a1011e4fb4365413f98f600cc0a183890b2e016c12b93ed0b6231fc24c8c7d1d7e2fac3a0813f205a0ebc63787031c3a13e473e86db18d601e400381fc8e8316c463f849918fa016c09f8e1d205a0ebc36d871c8b634fb401981430712165c234805b18ce095c08181a1083a1b2c3cb85b118d5050e02d838b0286387436d8ebf17d61d0463584f918de1c7481683b90f97032463a471da7764d1c64044fd80b6107463f93b109fa045a27cc03109f2099438e47419d7e2fac0a18e1d0db61c0c73e838b04ae1d0c3a08c6f017e13e23a0c38b04ae4f143a0807a8e87083497c8741800e07da0a1c05b18ce050c0d08c7f1d7e2fac09fc05b18ce040c24c902d027d050e02d8c670206050a39fc2111d021d0227cc05b18ce017c12b81030e7e099c1318c7318da067c04684f927f63aa2380c7011cf51cfe012802b0c663ba238ed3db190616bc10243738e86439a174c11318d20454018871d18d616c41b9805b18ce067c12b810305d11c7602d8c67033e095c08182af05d313e439f82e889f33a640a1411382b2044a211c10300621b2c1b9c2ad040d044e02d924a81933e34640405b84ae040c019811118d2022c064837300b6320c134827318de31ac9dd8061022631dc2558c7f20ba31e487484231d19044e064805b190609cc635811304de31b40ea8257003e03441348c6f09f24f640fc44f9841a4f92089c0c900b6320c1398c6b00c20444634826918de4eec1b980e50116095c08180330e3a1c7c38594071d51016e064805b18de0994635806106e60444634808b04ae044c71793fb0dd9044e0888c690192016c637826318da099463581d506e6039412b810300661cb4385821f02be17a4a02405b822600c402d8c6b09f231dc2d88147040d13e602d8c6b277613e45f5861f18e20444634811304ae00c415b87cb040d187e1098c8089f303240688f5e80b7016c1078c8080b74eec27c8c7f08521eec1b98061022231a404582571d523a8c3798e7d0c3e31dc2cf805b002e0dda30fc3730c3e3204250862f876631f230fd101190113e69ed93bb0f760dcc030811118d2022c12b8ea9095631dc9e0839d093a31f21b9c0c901ca03440888c69004a00ac062819d033631fc6398e111d7e414c1388c8317d631bc635820d06e631dc9df8c7a86e718cc0fdc61f190103260888c6909f231dc064819d2765032601580250c660324073902903f6320c1eb8c6f0c76107c1b980e9281631cc74a8c6b022231a404587ff03f6320c74a93f718d513e60fd8c8306e600ac01286330192039c74a8c6b04ae03a475f9029279644945f541fb86e600ac01286330192039c074940b18e63a5463581130222095c01992790c5e165c7bc863518ee32043e68c7927fe0fa41f1911f09f20fac9508c7b055a106c1cb844f1dbe07ea3e6c3730056009431980c901ce03a474a8c6b04ae108475f902927961b1c5f543738056032474a8c6b063f500c64040c982224fec16c940b18e6032463882b30f99032620b8e9518d601840888c690116095c064870f2802320c18f842b18ee4f0c637803127d50c7e0888c690116095c20b8e9518d60184064870f2802320c7548ea301a6040c00f8c7921d231fc2188c7718f6167c18f8edd06e62fac1c58084a803040c21a842f280231faa05c11128130b8c16a540782be1084a02c4ed07d231e2a01c633041e084463780ff17d550068748c78a7ff0fa41f185270a0d4ff620e8c7aa7f74fb463d53d7a7ae2faa9fbc59b190138be0888429084e31fc7178c769d2b4f249fb45b18b5216c433747cb8b5a320c2138597011632041cf87cb1d294fe60188204a7ef00c4101425784ae0934018820304ae4fdc64182611bf94fde1268257006211a410285ad8b4e16b212bcc6b04ae31b41288c6f04ba31cc1688d96981b06840ce81a318ce31a46068c72a7eb076c63553e98b36097c10881f90e4a1d149f453f38bd231b2911d22324614fc620f82611d514be610692f8a7df4f346404e6f8c661fe237bd06d18d518ce737863318f60ec4640463398f618cc20e81ab18fd1bae3bb844c8c6731ec9f686330dee31ac0cb8ebf034a06a45f58c6918e6022c12e93c50dd54fb607987ba8c67165c37b8c6b01c60384640859b0c654fae11c82268c6718cc64153c5842232027aac38d1ea94406108825f220146ce1d893eaa25b1ad432a46f7a25a3afc37b4dfda78a31ca37bc6f71906319c6fe8bea8def319c06780e103b6080c1568f3b17d606940d586f718fe46cc97d53eb883a3b5a8d9c7050ec2076c10291b30b2e31dc6408425073e0dd2896c0e118e20adc87d4e6f9cde2faa6fecc7100be37f40798c7a9bfb06a46398261035631fc21481a518d2022c0cb80e101921bd438687451bfa18942cb82091d72)) (q (ReplayFast.packedGroup 6 0x10ac63c808f0dea1e64106843118fe416c39b8c7b0866320c31d828b05f6150c2aa90f4884731ec13c826b18ee009401c8c6b04a23afc5f5820d27760174046913f20ca3aa42cb87cf0db20ca463a832106ee0a9c87b8c79190617a431143779d7e2fac012803918d6083463d86d9065231d41358c7707160ee405e4329807e0e949e7427998f64ff463f8025007231ac12893bb1d7e2fac10682790652016c639826b18ee01ac20f8419190631e404b8e10865313f4135849918ed09e61358c77095613f209cc2ad002218cc09c93de84d731ec012803918d6094475f8beb041a4eec1cc841b27b21b1a105c4fb02dd00e601c832904e6320c0128c7b0c7609e475f8beb1902193c10983b113a900e619482731906009463d863b083e09ac636808d04e231cc12680d700d24eec75f8beb03b60ddc82a8c77190200e463f8381022500e675f8beb00ba00440d191b30f4e00e43b8820a86ef3afc5f5861f00490ca663d80690c664afc07390631d7e2fac64083b1004a18f41098279065231dc2d7837f0c9e2752194c597082e3afc5f583b1004a18f410993bb0c66179c641842f18f23b743af8ea30e721dd49e68555039e0bec988828d18da08a4615402598de009464042e998e60abc9ef426587324f3a0a0c3af0aae3d8c9e740dd9dfe286a012c0250b2e1bdc01292bf0c66166c2ce8c8318ee09a45f040259d7e2fac012806918d6084440f802500d2019c0a08687058603743198e9e828331c4012814101ba39ba0a0cebf17d601a4635821100d631dc9fd8c7304ba4ef419440259d7e2fac3198025042231ac63882651d3d00961748c83257e3afc5f586330846050463585b704be0ddc77a80e718da4fec133808d1d2231cc390871f0e1a16940128c67033e0abc9ed873e8b4b3afc5f583b318fa12649ed905718fd050621192bf0c663bb41c38c7718f63afc5f5839f257e004473581db0d0e406c63a8141007e1d8436f93ce8847108c37b41e383c60812211c2e919064afc75f8beb0c66097c1bb8ef501ce31b49fd82671d2231cc3908e8f0e1a1b542118c77084e0ca2211cebf17d64f8475f8beb00fa01ec01f802518ea40b419083b907110dde12f8ebf17d6105c9fd832918ee10c42158c7b18fe31e431b83b1275e4fa40ce81a303aa31a427c8c7286530e7c36342e98c6609a474f8c7084eb0c2c17c4257809a381a105c03703fb0c841948c7518f20e8c98f41438d7e41d207fc42f04d203fa0a0c41b071a3cba089c6330862044c132810121a5044e24c8c7d075e31bc255939d18ce40b438e86d50df6081c10282ad04e205040cf8c72817b083412893bb002218cc36c871f00fa1d0c81682ad0295016e633819f1dcd00960088633029612ac15690e718fd004605e8c77277a31ec05e8c77022631ac9e5802b004a016c641801118fe4ba463781431d7e2fac9ec8f1a8287016c641811318d6004463f802500563afc9748beb041a31ba02dc143002231fc012837718de31ec02d8c67022631ac9fd8257017a31dc2cf910b18e600ac827830b02024f2c216829d054a418463c86350ebe1f3c11c93f30c41050e0898c6b017a31dc02d8c6704ae4fec0fe8c830b3e442c6398267028507f60898c6b00b6319c12b810304ea09bc6398c6d033e0abc77d4113822607f402d8c6704e231cc0cf876483fb044c1358c6d011a095c1328c6f2776016c633827118e6067c2114113822631a408a805b18ce095c081803127f607f464185ad05d2082c15686cb033e4f7463941fd98f602f463b805b18ce040c01881fd17d60e649fc859706ea1d7470e8203055a43646fe41fd817a31dc6408e2d0bce31ba008c03103fa31ac00882711dd6004402d8c670342044c634825702064fec365808d09f1004663980bd18ee040c02d8c670b4a4bec38287611d3207f463581a100be095c9fd86cb27aa00422d2c1fd18d60ab402d8c67034200c41038765040507f602d8c670b4a0abc0fe8c728b4b02f463b85a51906167c02d8c670342095c08193fb0f2e1b2a0fec1fd18de02f463b85a51906167c2d88633055a1fe463845b180b6319c081826304ce31b463982af0e024bea2d2c1fd18de016c63381a1022631a412b81030c664fec17486cb055e31cc185810102c6071a174c11318d200cc04782e918f107f60fe87ba86ef02f49e18c7683fb4eec02d8c67034202f463b8257041a4f640fe42e9885e05b41f441fd9f364cac1bb4143a78631ba09fc66d022d02f675f8beb0286165c09f805b18ce095c012802b05d231ac1578c7303fa02f40d08199027231fc634843105a2414c6368c6f03aa08340fc8e8f0daa01f424c862f190107f602d8c67027e0ba46358c71055e31cc75f8beb03fa050c2cb82ad04ae18cc2d885a50ff231ba2d2c1430e0616942d587e88e07095c9dd81fd0286165c75f8beb041a44fc636805b18ce04fc1578c730e061ffc0458e728e073c4464145b184ce09b46378c6d2776083489f42e9827e0ab4018820304e20ba463944fd98f6107463f41fd828600cc00f8025005600c49ed8c830b5616948bc414398f600cc0a1838900b6319c12b8025005616c463f84991d7e2fac81681fd018a067c0cc8c7318d2414c63782d109fa31b22acc03f27da3d042278c7907d6437227ecbeb18fa4fb41c58bd917b632049a3863d0426) (ReplayFast.packedGroup 6 0x17ac2f8825b0c4a1f243a2872d0dea002c10e46338bf619c433383f70d8e197c319868c8d8f17ec40381750ac21e746ed46678eda1e8c2b0463f8c7e13644b6463f89b6269c295853112ee264c28684bb088224a42f291688c67461c3f6462f8bb20ce42b990bd205d188e16d8237050209f450f462188da11ac6f7461f8bfe455a2f3c4bf1f6516c630686bf1bbd16be2fc8f1c842b1ca410a45a58d82183c14b86548ab30cf437f45438cc237a227ec6b3082913ee7f081eb028e00da27cc2ff0e9e1484357447f8cbe196c28f8fc882ab1a4c0aa87070fd9108e2ed86070b0e47543d943bd89ba4a721c2c31f17210dde1c090fe863f0c7c4398679173219ec555886f13fa176c1948b94863f19ec55588730cf22e644378677173e23dc18f8b73098e1a4c3f287ab06522e5486390c9066a1f7458743298aee49fa18fc4d708ba42449a9900d02563152174c3812352381c94e42b9858e3aec18b82bf00aa11fa135c51f04d50a2e140935a84f3137425b426b823a3f22128c8fb11dd081604b842d209907f614b831683f74eac1d28c5283ef06940e441e18bfe16fc2b8863f2166161205ec0690179074e22e935482770b7c30491be82730d54247866d2231044e16d8294819348245d340c5a57e4dd40f581e7006d01ee01b8dc906924d3202dc615003100fe35986b10815009630a9038802f10740d187a6802703ec02880b51d4214d47608fc70541004602483bc801f103430a8e290a4e1052003c239053d0016012810118de00141298c7304a23a6a002c017004a03a475f8beb000a4ef463b8011000e40a420e841f001e31fc6418c6b0932016c63890bb18e5001e03d8c6f1d7e2fac1068c6b000e0012008c02502020014156800718d631ec20e8c7f277a31dc062801718ce00940748ebf17d631bc106813b093240b2007d3bd18ee3afc5f5841d083e31fc64185af0225001e0ed802501a208149ed8c7b1906106c2d78c76800b003c74d8013004a033475f8beb00220014814803f0daa0ca463a80070e4a39f43b080c9011a023c636936718f1032675f8beb004a005c6339029205a03a48718c7f093231dc1cc8f4304c9001e0098025002e3afc5f58005205200fc36a832918ea01640038771020231bc007902d01d207e40fb8597027207ec6408c77277218f40fe83b921ee320a003cebf17d60ca463a8025019a032c00881d3000e00dc132832118ed00fe0078ebf17d6005c633800500260094074805d1d1e4edc3d38139033239d49134005801e00141838c70800b01ec6378013001e005c63380251d7e2fac9db8005033206846348c7f2052032436a86df1d1e1ddc01f8c77277e320c6e682ad1cea13e201fc025002e319c81481a118fe06646348013019a032c75f8beb0022128c01f81e118ea4f4c2ac41e180b20c8401b84a91c2900fe012801718ce40a40d08c7f1d7e2fac1d7803e8193009400b8c672052068463f80e91d7e2fac03e93cb075e31dc01fc49918f9001603d8c6f002e319c75f800517d5004e01280d301a2032c18f400f804a09e401f8ebf17d6003c10693f503c1003e01280e91d7e2fac02e801718ce31cc0cf800f1d521c7c74c80c918d60abc135801321b1032601f802501a243ea007c03f18e6005c633802501a20334008808d011e003c6368c7903ba4c3463a81e101921b54747826b21f631aa135c2af03ed078601280d11d7e2fac106820318d503260128ebf17d60ca4814403f98e600fc635826b019231d4008808d18da07840478c79004a033498640c9804a032413cc10118dd0326135808f18f202346368025205200940748ebf17d60e9406486dd0dbe1ce43bb8c81042618f4227828907d608a488640c99d7e03245f5426b802e319c0cf802501d23afc5f5805d0f4e1b5403d826b0f9631ba135c025019a032c0088c71057202f60ed901a80f70404012403f802e07cc3334017804a040400b8c77094231f475f8beb007e0ebc63d403f802e31dc2558c7f094231f475f8beb18de09ac63580bd0eea31ec20e855727dd005e01f86d50eae01ec637826b18d6094475f8beb041a3a3c0088c7b08360dc400b81f7055a3caa03dcebf27ad00fe008863302963afc5f58c6f04d631ac106802501d203340658011055a1a2413c8c7f094a127463e839d00f600fc70a901b18e909e61288ebf17d60834012842520524f2c132874300123dc439241fb804a03a475f8beb00ba31ec1cc81fa84d7004431993c9029507ee7a2800304c900e62cb8374804b09ac63b828b004a10c46068c7e804b0ba4639828b04f209ac63b806b1d7e2fac012803918d60834319837718ce06640d08c6918fe024c70881fb19050dde63d827904d631dc01c8c6b004a3afc5f584a1095631f463f83af0aae02f43ba93ee85d30a2c1358c77033e068c9da428b98f609e41358c7700d6009401c8c6b04a23afc5f5820d27760044319842318da0a2c63a803f074a0ca476b86d5011e003c7478c7903ee10ac156901d05d10a2e2118c6d012a31ec13c826b18ee01ac012803918d6094475f8beb27760174319832105163aa40478c79085640740738c7304de320c1c2803918d64fdc443428b884631b404a8c7b04d631dc03580250c660ddc1458389203a039c639826f07090a2e012803918d609449dd8ebf17d6017413c826b18ee))) (q (q (ReplayFast.packedGroup 6 0x124274ad2bd26653a4e03184271d493a46337846d88da11ac01b4e8f865e4062746c61503a13a060d5856c9cfb14649034e198c0a3862616cc2d186218ec62e4c2d8c6e18e46164e7b8ce23ada739c16d1cdf11b408b4e5f812a442272cc3991e35266e4cd89270b82248a4cdc5c50bb6266a6cecd9d1c1933d602f806119e918ce3198d7c809b01341b54e579b2a4c246a04e4f88be11b409a4dbb883e45c26b4cdbb0c7235a2724cb8f09822ed271dc34317b132960468089194910862108ef7260138e635f852d0caa104407d88749c5f48cc28d8fd09c2f147419e91b50ab122164428dda90eb104443a840a94b329645ac860914f92966303860514b1384e8f48a7d0bfa2efa6fec42f21dd379e3398e169bc717fc3ae4645888a19126efc4bf20fd373e00e93449b9b48744cc4dad828e045a6ced2752265366e22e900c99cb146c71548019306146c5be40ed808203b44004ce18bf22d8a641cc83120217e44834c838bfe17dc47f425984ba096469447d58c061f523cbc6050f2d3206288938c801714cc0054397872e4e5a63fc0f1268d31f6291932498f7107c78040278b06009a08fc583023d31e628d8fa498ef083482c44218842448a18ec3ed063931d620d8f5498e718547254c71847e395a07fc09701fd31be075933898db00ec9a54c6b8d0a4c62634c42f2285319e26c8fde98b31aec8b34c538a4a3eea059c18f0165096e0c1825a98a3022499b4c0d88ba4d4a5f5c02f1d252f8603291f88caf1a8c32b4bdb886a4222410c5f910412f66293926c96a714647e249df8af2495a4eac5d9233d27363608ed291f7015472c48ef83324d0a009c2450025027e115809e8417014c191840106cd062e0d8810d0316082a186c30d0d6d207e2808e1284df09bc7d748078cd60b0a3ffc1a3211d0e3e313837f238d07ee0fd93ab073a0e541c78c4683f707ec3ff83a9074231423ffcd9b075e310a0fdc1fb1b3909c635f91dc841309c410447f98a320cf425f935e8fd3133471c8e5e8f9f45d434947cd8a324e3a0dac4db03691f2e34084db0d2d1f263078f728f771b0414d836c8f4711041db47a18a6641421dbd02f06720eda3cec67f22f643fc139c27321f513fe27f84b48abb13042ae4799a0621a3a3cbc51d23d909ae33a826a8ed70e04342845d095d1d9608e86d28ebf0b7c301873c8ebb0b7439e475b86c633823a2c35b242507ee0fd8dac8e87117c9008f4683fb1b040fe4741979e2f5c30d8bd48e7f1a1425a47379006052a11bc2df013a14846f182368e4f0d4488c4725a6ca1952258c45f20f2424426b8547208e3dfc9a9810d20560c8c2588f3521a2481415347218aee483a38ec4b5021637c2386c5cb1c911c1616082c304e2078a381d33105a60b641388701835e0be237bc2851abd1bd623092c480530f3c01485ea836b11747eb848b00ae0d9c0198327064212bc25a81b5219e052a324c5d50ba62cb2323c6490c8e1ada31fc2df05ba28ca319c6330c7e277a363c021006204d2333c0d11eb518fe8358633066e2742319c9cd20d5189620a852707d21032092c47102490996132841b2149173602a8051032914ee0879198890b3c1c93c82d288f740648f543f78c0a17ec5e043f5821a05ba12dc10d034a05ba059c0f90137013c059400b8a4a14c4005809b04b60fd41e784db17450fd6298800b04b6149429583f5176a136459684411c460f9489e8ce518b10fd6242852b03960b34155425b89b62da204dc00b09b62f52005c47b0a6214ac28684bb00162ebc5b1890b01361e7c3d084d90f561f9c5938ded1c9e2ae45e490cf251215bc8628bc0813712ec94384d9164d002e338863f0a4a492424184850a62143435a84bb00160fd41fb84d91606026c34987e704b62d6c2fc853a87ef12ec726852b0a4a14c488d924907ea19c43f384d91606096c5ad85730bf2379a12dc5310a4a4924286825b0e7a07b4920409b8bb2026c5ad43f58a4a0f3c47b83cf0bf614ac2928531223619c4242850d097627f41fa8aab1d762b6c16e92af0b990fd629283cf0a1a17ec2958531223619ec6f692730fca1fb41fa87ab0f4a2e542b085730bb63e82005c5250c7e002c924853107ee136425d847b090a17ec312867b0cf22a745918ebb219a2b1c2bb91830c5f27642ed8b1c8c4b143493982df149607b458e91a113b1173626c8b0e87ef1364581400b8a4a4924298800b07ee17e492081ed16b50fde295853116a6120c242850d09760fdc5ad85730bb2379c29dc4bb0cf62a8c93782dd1d762b3a1fbc5310a1a1ad404d825b1f6619ec9088aa30aee433a12dc53105be07b452d409b8b9a16542bb8b5c801719c429292490906121428684bb0bf6026c220800b04b62e5440383f58a4a0b7c0bac1ed14dd026e2fd852b0a1a1acc35a809b08862ecc0ba8ba70ae6176419c902f0f521ec43da876f0bd60fe430c809d0ca229dc14b918315c905d6295809b08862ecc2fd9213175217340ba86790a1a0b7c7d9409b8bf6026a12dc5fb0c5d026e295850d01360fd41fb8339013a2e9c0bac1ed14ed026e338876b0eda1f9c3ef82dd15ca3aec6e7400b8a4a4924241850d0d6a12ec22086330bca002c2ec856f0b2a283a005c4410c6617342ef85fb0ce2002c33383f6801717ec04e809b100e02240ba856124e21e7c29e853b0f7e) (ReplayFast.packedGroup 6 0x3940698bfb053a07ac70d8e07078a3b04787404d8bb2013415d807f07021a1c2d981ff257e16b474a8495235101fe02682bb0d0e407c95f866d0afa169c327807f056206dc1558ef11cee23ea03fd01f009a169c32782bb257e4adc1698ef11855013615d804d203e1a1c2ec92bf070216dc96b862917b6415c2bf80e720aa0b0c03f8c4f02da0aa4737407fa57e007c03f8fb9078941561c092bf028e12748d48c4e9d833b042084fe39d7e0f226ecc2f505ee039a15dd01f0576176227dd23f14fd0aee34392bf1bb246b431390530c9e15fc2be9061053a0aec15b84fa9bb30e048bb92bf24563f8c0ff80371bb20ac416981eb18553f8e1c09177257e16dc96b86290cda313c7f180e700fe4152026c5d9009a407a5f5c02317d5408681093a8a05f416c5cd404da57e0e0426e83c9078246a4392804d1e1e3f12317c133205d176631785e50bb2283a6eccdd9275111fe16e847ea0c319b42d484b8a0bb1afc9c45059981a416282dc6bf020244b42b647258d7e4afc306872504e141661b38d9a894f19b425392d6a0af15342a88bdaa0ab01641e250538c4e0dfc2db447f823a11fa827c345006d41361759189238540e61639316a03f407c2e985db143d40c69d486c71dcf051c7734dc78a8e371a11bc609046d40be0958036a05b07fc96b502b88da11ea814c6a11781408608582c2a03f2f142f08a0e9faf0b745e54fc588ce3eea57cc10d0269258e57c8fc512c522565ce82d28ecb131c3b24649963a2cac3248fd70fd62254593501d867a1632403c1671ca2201c80dc1b720053fae2958feaa01b0cd4803c4d71b353fae26b856c9fc3148c7cf4fdf85be0a52758c5351d61192658e864916553f5e347867b15393f4e99a801a9fa3146c73d4fcd80b237227e5c16f1c612c562e78b148f171e2c27b4fc988ba3eea57cc5150a422be27e2c51312bd3efe248846308c23dd60f58e9b83ce00da6dac0d301c6071a65bc4ef08410fc61f88db507de0fb465b4db59aea0fcc65c43f1997636141f88d7680f714cc057819502c63dd40f581e700f535be0988d6f1b6a0164865416f9cee05ba07dc1c501cd02de07d80b69b873eac13e87b30e56370a00dc01b1d35397e00d8e5e943b006c50e4ee780363b9a6eec01b1bb93a4600d8e9088db006c2364e9580363a526b1c01b1ac523ee00d88fa8deb006c37a472580361c92194c01b0651081600d820489f7006c27d453b803614ea627c01b189d3eee00d925888f7006c23d40c5803603127dcc01b20353ece00d930c80f7006c03d4fa580364dda7d0c01b1f7d2ffe00d8bfe9f37006c8bc40f7803603da147c01b051d3e6600d93229f1b006c9744f8580364b427b9c01b25051cee00d873a9ee3006c8fa4f63803649fa5cec01b17393d7e00d90ac9eb7006c9024c55803631521a3c01b068d3d5600d90c29deb006c77a4beb80362faa7a2c01b209d3d0e00d90529de3006c7784f4180363e62797c01b1f71384600d8e109c87006c7214def803637ba6f9c01b1be5039e00d80e6806f006c01b4dc9803637226e9c01b1ba53c76440811e9e230a14517c2dd060513e616e84f8929b2ca458081d71e222c42496c92d129a0b7c5174f1b9c02009a3fcc60d1c951bfe28e833d0ff2197432f90a10dfd3c462228da09ddb1e5c8a94eeb866a449a428c4c710a13ac60578b1f032a0f349284e618c0e17e45244db1898e09aa543c7ad0cca161a44ac5ff261d21de33d8e7a90df176c2e089d290cf0f3c54348518f2e46020bfc09d02fd20ee3508b268c43006c31041d79612075c58d480783d6201a409c2230a6a02bc4098325065e3e12409c01b25a200dc16892d4900f006c7f78fd3044611b23dec1a50306071a369c3491cc10cfe18593d081bf006c09691c081b71afc325406583fe1ef200dceeb00ca0b3400d88511dd6019435e90a8819b0c6c19f406b8cb6198c36940698c223cb2032d19d00ca136477640659b62036c06680650391019e70e90ec80cb36c40328eeb01be036c033806b0aa5019e89c883b1dd601a403382c7100e4332035d36b107501964098db110ee01ac03288950cf637b426687e50ef6219c75885391f9a21bc810807686130c2435b4f078c1a3f1a70bc4c7023a385a780c5211cf53bfe2e291309c7b14947f54cf98e9e49da66eccf919b9139671e84e50cd636d23eac61b0fa93bee2e386790bee186c3cc4ef78d464bc2309c6131fe91fe630287f89ddb01ac03283c89dd7036c06681cf233a36c6035806509ba0f226d7c52b220d2ee6295856c8b7f15c42df85849427015c95845c38b86284c5dc85dd1641284e2e885c51635170e4eb8a0d0b86284a1cbc39718ba44bc6d84c578b4a282a1cbcdaf072e315a774c35509ce1a5c35886b3200d3b0e99381f51845370e2e28dc28f371c343cd86409adf14cc2494d658cd219ac2738fca9ac749848bc4b1987de1fc2543d0c71ffa2a1a536c6370c7a35ba50ec09322b9282e50e8a6d1aca2c642f28a0a943b358c59493491439358e6b18d650bae275a228cec308a13256044808f192937760498ddd1d220fd237bc5e10ded109e546827d15e90dd62138374863b17a418e4ee7a2663a5276fc3cf23e53b76339867517053b0e76180a29d6f0234044808f194d3a963078f329d3f138c29584929d3737242484e998016)) (q (ReplayFast.packedGroup 6 0x260c28e897680ff147c2908b3a809303ec064850d094e01fc85f864d0ffe474c024464d8c1a0d3c4c284150d9a0f14714845f1c7a04cc0588f7923a101fe064850d094e01fc92989710d7e427a03fc0c91b9a147c03f40fb894e032428692bf0c9a42fc6b187ff0092138c149829b01f60dfc5cd47ff9692176c73e89dd0a362462326c6c10192143434587ff0c9a176c84f89231c4e14844be49238a3e14744b947ff8d824afc30693892252392c3138e43037a25e22ecc2dd0bb103267ab80c88e031afc7998ed31c89176616d8940885310a43ff45ab8b56289c2fc8a288b5717f43038ab2835f38fc3808e3081930324026868b059e3c3c064804d0bb20aac71881331a0e0b4c0d792db05f1012695f84e30a56424432780491cca04ac1e483cb0b5639ba2ecc0c923a513ee2fe8bc089473a1c15580551a0e409416940c99b9a13ec52484a71cc20324271931d038a193c5cd84a31ef103265248d6311121764491867b019249ca730c4a7009a3982524ca4909f70b7c27d4d7f81c2089c6bf4f0f855639dc9d34e6185264afc7358faf20a635fc7214a49924619ec3608e610bea22245248e4b20ea3c3c2ed811d0d222e5207dc6c11d0203ea730c5d9124619ec253804d1cee49cc25d8685070237c43368d9ba556374a6bfc2ef05a5358e360860d1eb1248e0268922928b251428c8946932348f44c84a49a32629842fe8b7e92371a844d1464d9236147c32643778d0a0dda4f0cacb0a42254a491c9bb0bb62ad22ecc6a1232a40a2253c5d9094d0c3e491852113c102960b18f85032a0b64052856b061e43d47aa457b8ce239342bd87e4817b14cc09892c3017a1232520cd63148217ec5244d638bfa182457f4ce792da14845814c438a3625b258bc83b162625b49b88a4a948f398452385fd162d30d630a8f58981715dc342845d09ae30346cd834d1ac52dde2bb8b768723302c1c88ce718850e7e61a8c37073e35fa59fc9870a2625ca50bc2df1469177e28a8b3e8bb317642ef8a171655177e2ec85dea167184472545df8bbe179450f50ad85be0b744d55075a4ca26ca82dc51f0a2e264a7cdc0e105de38fa7c9c365064207622ecc5d91eaf484c34280590aee4afc0f48e211f353d4e62785b49d8b189c1c385b69ce71644859434b86964df271ccfcf026938ae01b8fa12579371e305872706a215e48624c7d88d242ea5bbc35b26f921667bf91ab1b8d0ff63508bc886bf21641aa84e31cca0f2a05ec4631bdd013602683fd06be0ff405e4a178bc227624edc4dd1efe31f41f1491b93b6148448d464d8a3a246205ec04d0179171e3508a1a8b6702f41afc5e10b9e2f32179ca17135d02f650a85c7143d013602681ed0179059649485cf133902f6026860b017a3ccc35f8ed31c8a01340b2835f1d76182c99681e90b2a042c3dd8687071e19341798ec482cb01340f680bd0d7e01343058ed30caa4afc0b292d9215a39122bdc6a10f864dec92f416582ca07b40264165809a491c05e84a72456182c35f86551d421a242bb85b31ea64a5c7c98e38817b013430580bd02ca4bd42bd83550cda4afc96c862f17b52d2e75f83ca966b089c131915082cb01340f68019009a182c05e81ef03d216540a383fd0d1241d415481ed06be22cc0b28b350ce239cc85e924905c649045a58b770b9e2bb47db8a8296ef24a416e89ca969719c49398e2b1ead165695f83471f4216521afc1e9265a1eec95f868906be381c6f7834706f20f1259acb4b166a145c28c85cf13b52d2e5bb905b0a3a173c5a548b59752173c50248b384a2173c45a8b77099a22ca45ac4bf116942f61628eb905a50a6614c864e96ef2ddc2e789ea87fb0ff402646298d0e18a410085b482cb1c9c2bd85790cd219b41a89253257e182c6f781ef03da0d7c862808121860f2c8af939b01be38a485e8165022d43162068625053a482a861c0b11d4247ba1afc2c71d76042c83a40a786be029c70350bd8e4e15e4334866d028e12845f0915ea1771a249704f539ea64462859c47d0cdd42b675d812b1bdd42a611382630ca902f605e84a6a14b042c6f750a19bde15e47b1508f8c4a477c20650898af618ba83ac2c31cce0b026cec5791b39129e94d9164817b013405e924703950ff62bb92bf1ec502f695f92130aee1a1c360860b2512435405e84a705860ff49b1493785b60b7449b505d8d7e417430691e11c710f1e75f83c6966b145c28c8b3491f323e425f88eca0d70d147af49d5806a008c0f8404d809a27464e889d4962b13641be8b9a93ab283c2e78bba93a317042ed8a14819303242668f0e916f09442e785c116ea22da437c9d510de275458a89d0809b013480f85a520d516ce31383870b6541ae34392bf058e4cb473b932f189e0b0c2da92d7094e3de2832c29b0ca9193636092bf1c861934073505b8a2e14744ee4e119c22193a787c8bb0bb6240a026c04d1e1e415e95f905582663d6e0958fc89e1f01343438f0f08ba19ba787c04d0bb219b478784d9091d3c3e02685d90cda4afc1ab8f5b070213649714ec1a57e04cc0958e6f989e12043374bdb9d32123a24ac45f0cdd0fde1ab83f7079501261ab83cb0092124a1fbc049091d0aee16e937a83ff0fdc5ad407f93e6176c5c2404d8bb21a1c80f82bb009a0394069862706fe10b432792230b662fec2be864b0d66) (q (ReplayFast.packedGroup 6 0x12433d868d0fce1a8434582cf0ce240142de8dcd1ee6210c641875d914e234c476875c9087012433d868d0fde1d3c3f286a110862f142fb8fbd13da3f5c4904843809219ec34687eb0f721f943bd895315a22ba44e18843023a320428f870d08ea2b645738457208e3dfc34282ab02da437c47d4f73a00a01247b94fbd850a28bc4cc49bd922a4dec4de4f738d160b3c75ec4d71b1d30e60f38918804b14d405781eb256a449c01281e71ee528d63248075227a30ea4c3c60b20221c060f482ab146a48a20bfc17f03da182c3808987039528d60f78af893c3424426b8ead1871261e923817e89f3058c956417f8d160b3c6e685bd09f240142ca80490cf61a343f28715055616c471880550232056468382d305c63af42ca8953146a27840bf8aca89f316f4024867b0d16373434687e50ef60b3c3078fbd200a404433882ab0c5a16c40f581190a4604d408682d505c613e483f898712fb0b7475e44f98d4225f48fd84f9166540162de81ca9fcf39b499882d29f7b183c33d868d0fca1dec4a988d303961afc8088ad119022b64291913a8b7b37340248f990b793e968938f73004916f634582cf0556046433d868d0fca1dec2de8b8520fe2e527ccc68b0fc137360248dcc9eb7146c9374995809219ec34687ef0e9e2f4c60a8a8880d7047428f806b179525d64ba8994947717f42fb8a3a92ef145428989769b2318ac6c8407f930616c403f4f5790ee22d42ef4f3385ba0b6c4984f1b85ba0b6c4954edd8bfa4dc25bacb750f8505a601581689b3b15dc6ce46498d16192203dc13100f53b6e33490608dff12fc37f486f8a6a3c6a2e1c86f0b85027e075809e8a87196c2a146f5a1261bd205ed093017901962bf80648b7f17fc2df4eb18a523f9a1a5c579069532560458c949cfb19c476e4e6f8a2e3ef20dac681036904ee290813a8bcf145c2f340c58a4e03120a0c0f3028136ee12a8dba9cc317dc8bf473ba57e3e62132c66d0e7500a62fd8028824b0e641324045808a04922d7c6a10b5d150e35285428243054c0904e3f85ae4c2a410c51d1041389e16b8fa49be335f46c0838d1b15374e16f8a629b9b19ec85a4dc7913e0b7c45e463f8c7e25422ecc5d912ba0b7c51f49579b8e28e416f89569b8f0b6c16e893a92eb01244ba8eed12fd35a630790109ac7266416e8aea9a1b0d0c0e84415815a015c20a4ce7826a00cc086934f20363e92635ce2100ae0daa539c1eb14e52e76342838108ba13646f84b818b66425a064c0c90b7a1fea5bac5b119cd2b4e22e9091181a04ac7dd48d591aa2b4c9908958932f2ba45c08fd7132d2d0695f8f5b05552cfe0a68d0c96773c542328fba95bb2e1428f899895af0aa4910858c95672ebc28b8b8a950b4afc62a499395ae143c28a899294db2a9428b8aac945321dc5564a17982a29a24c8c9911312144c4ba49918a2a14845a04971a47a26442908b4c8b670d5c1a2862f1b924e2a253c3810d0a117438e8fdc809301242d9804d094e09cc4b849d194da35a24e6cef505a5267e19a8eb0931f267c16f8a8492e3012480f4955931e0b7456e447f8ce211fc99047ff89ba1ffa476c8ed0a3e229a4a2c377253e2cf249cc4611bdd04e629981388deb04c437a934c877b13741c083bd01fa2e6a139c37704e62cf245bc52b071d22d67bf8db507c51dae26c876a85070a0c76d45df967e14842ef47ff88ca151c8e647278a4e185420a840b015a02a41ed8b9d1f490dee1bd897f0a3a25d21bdc51f0a422cda024c04906f622da2bdc4d91fb90dee2bd8049009a1a2c2d287e1094e01242bd837b0c4e4afc39380490c4b169475281ca86f71694026868b257e079c3ff837b0c5e2cba2bdc0490af622da17cc2d319b60be22bdc4a7009a22d402485a50af6183c253804d257e07ac1b0893901a22d0c0f3862518d63e1249cc04d257e07ac0f388cb035248b4801837b126f058c01b48cb85aa0b4c0b0930501cd22de0f689d0916b189c8298e6b0c9d05ae0b592b70a111c9e778823919b505a616982d5044205a4073462583ce080a2bdc04903da274402484a7009a1a2c34283810b4a0b3c15586c71ba61c7426e81ca828b11a40a28169022d10d630583510e4e44a475085790c49012602492c7128905961a39118827304c483340db88b2420a024c4a70272251430590050092417406486bf01b63b54219843502ca40bc25d857a916716447e7464d970a131c481435d970e131c482413986ba129c4a281390976129c1ae80491cc6480c4654595926e285c4a94139a57e182c97a92d9211204e21aec8b306ba012425389d102ca22d428d8a291195128e251893905b62552251c2dd05be28da1aec64d0d82012425388b70c16427c1ae853703de07a4718816d0b290d76360909f0f76182c8948527139a192c2518f9b06b91936024864d12e2232a524c16d2451232e0b2857b8af60b7c465457ba4820134431908d0af646141fe4a299b8e261602890c291f32dd447c48b3809222ca4a2c04913a1193636084a70c1a44a43258ed5085e2744251c3511d4210321c7c6850702136422e871d20cd0126024864d0d7e129c95f84a30c160e3c7698f2e894701343458945059e128c96d81ae928b01240e1864c92472ac425f8aa69233037c15547ff8c9e39ac2db464d8032012207dc9450a36148454f40c980fe) (ReplayFast.packedGroup 6 0xd1444488b50bbe1f0a2d5c68b01061f8433d80490b561a3c3f284cd099e05fc3388691148e2c5a348c6a10092398c44486910b2a2d2451446918cf61a3c3f286a1207e0cd4828850d022621dc16e89348b57020c26684cf02fe19ec25d80490ce21a3c3f287ab0b56401c19a90c715d516ae5608e631ca62b2431f937b12a105fe0f6817f05fb16ac481417f83da0124041817f098e0bf45c2417f83da1bdc2958083099e1ee433d804902fe1a3c3f287ab0dee19c434882dd26f6401c7318335218e2d6a348c67b00921a3c3f287ab0dee1a443508797200e398c19a8345236e431c7ab47978cf6012434787e50f561bdc348879682ff07b437b852b0106133c0bf87b98c5a19220bfc0490cf61a4437b817f0d1e1f943d586710f724dec8038e63066a431c56547b980921a3c3f287ab0f2f401c19a90c71ac505fe0bf89528def020c37b84c7099a2df237bc083099a133c348804903da2c4c33d86a10dee398c8dd88770a1a2d2490f90508def1aac5b389548d2307b437b869100922204641909512051bde33d80490d16020c3f081ed05ce23e2348c1ed0b7b020c263868b0fc22e142d5c04905fb19ec173c5f916cd0b962638ad4850721b4560417fa01a40fa041c08302fe2ae2103c5230c5905fe041890b0106012433d868d0fde1d3c103828312ae05fc17282e30d160b3c17382fd130e265217ec20703950b9e34582cf05560b4c02a8d0685cb01244be82fd124a09f449d428382fe081c33d80830d160b3c02492bf055607b40f58119050604d408682d505c625f44bf89750d220b944c442838d160b3c041820703d6079c0f692bf00920a0c6e481cb14362e0451a42e58a4e339a141c60f2022072a103c68b059e081c98b828302fe012433d868d0fde1d3c04180191fce0aac71892cb02323e040b3829f05ca0b6c2d582e704fa33da2d5c9ef0d2227da172ca630d2229aa141c2070cf6020c34582cf262e0b9414142e7a4ee3b9417e42e5823e0aac718811902ce1a445c94283823e2dfa103c1ed010605fc34582cf050616ac7cc82e51716081c17385ff17810b9e041828317a5081e50d8bc1009219ec0578615040e1a343f287ab05ce02bc30a92bf03ce24642c68d0d06761922173c67b17560a1476842e5809219ec34687ef0e9e1f9c3388b5705ca28245aa8bbd1dee0a145c986f705f90b96024867b0d1a1f945c5879716c50a0e041817f0c1e22042d58f9905062f043028b63015e0b945d78049228239bc17184591ca22e7a141cf990b56020c440860f0c6a05fc024867b050602bc1728207175d0b960418b8a8507012433d868d0fce19c43dc828316aa2e9477b91410dee2e4a141c0490cf61a343f7874f0fda1e943f285bd0f2e2d3442e885b2282157428b83030ac20b9c172841d21820a0a3dcc0490ce22cdc5bc8ef722822db437bc2e31ca116f64f7879713c516ae34582cf0106012433d868d0fca1eac35586ad1f324afc15581191716201c2d586910b0e2e4a2d5c7e50ef6020c33284751715081e2f386631cdd05fe57880838106233c041804902fe1bdc40e86930fde1d3c10389bb0b5609f4517894a8b5724ac7888a2a840f012440e86930fde1d3c041817f0dee16ac1038ec70092020c0bf86f7103a1a2c16785ab040e1a4c3f687070fca3c6c338892b26f6289438088250a620d6c0f781e9003618bc08c857902ae4bd403a8a22840f182c02486930fca3c6c35089a90bfa081c80885bc8b57012434987ef0e9e16ac3dc882704fa1f4c5178948904f40f451346f782fe020c34582cf009220744dd8827053e1bdc13e8d5e8def1bdc5154827904e491c2d54827a58e1a840249317145a0b6c3e9926f14da2a9428e85b1154120760418a948fa717f481e47b9a07a26e22dec9b51fae244a103c9b71eb6244a0bfc1ed0092020c34987e50f5644d455a4083809219ec34687ef0e9e05fc041820711a6235c2de88ad05ba443c45d45bd809219ec34687ef0e9e22e476388c8840f020c02482070b7a234c33d868d0fde1d3c3dc8285145e300c4a047b98cf61a343f7874f182a26ca2dec207010616f40bf80490d160b3c4698701053e19ec34687eb0f721f943f3868b059e19c40e587d30e1a270c490882718151f4e350881d122a26ac856875f137a1454308835b137e07a471e8bd90c5d081e04185bd0d160b3c46987010fa6081c041817f11a616f4024867b0d1a1fbc3a787eb0e520d7c50f8831084e28ba418c969127a01d494947d38106072a179c5772729081e041817f11a61f4c2de80490cf61a844ac8a3b1eb62b8446a89c70d160b3c1af8ac300ea2782041c5bd02fe1a2c1678083040e0bcc0f6829f0dee012433d868d0fde1d3c60a88ae85e7020c46b4207810605fc487408382fe1a2c1678083040e234c14f86f702fe234c14f8083040e012434582cf1abe0a044d9420781063e642de817f0d160b3c46982f3040e15dc4488df303de4b047dd4207853e01246af827d10622a047b89137006a081a179c6a113e226bc1798eb50a221df44fc4083908616f40bf80490cf61a343f587b90d160b3c469829f15ea272c38688ed138627b413f8849158e3dc403a80230106309a4f6c68b059e209c7b8803300463f124e1c29f146e248613f8d5e91db13741398d5d04fe28da469c1ed0b79210e8fb85bd82fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1647a884838642387a224c31322520ece4b481e903de120c15490910d864afc16682c710ce3e241b683b30ad23e7c2c9858f12ca4e7c1c843b392ca0e9e0ec8f4b074711241d183b3074e0eb462349698552120c8488363059a0b1c4b48a0b0b3a11242b48f9f12fa185a2cecfe70b3925a618385a511b60b4a48ac915181d16762ce89350c922ff4584811d12d5254e9cf85b889074afc16682c7090613ac25e88af21f625a40f781e9251e219c4a9896492d322bc25e84eb11da16944ab49539f260e8a4a3c1e910cf15dc4a8448385520b341638313115e388c87d895310ce4a3c4b289470b260d3435b8389090607624a3cfdd128e0e42433c953058e22bc87d8e2306260aa416685c312d207ac2d28975066a0d9c190886709061adc4bec24121c125d67ee8947129125a68a789d523ae0e2435a8ed51291254e22e82a90d0a0bcc4a9896914e63a624b4c8af12ad2596315885913b20e6c6b98c65041a354a433cff103b221643248b1b161a2c944338b0092b31b04307865492af3ebc870495580163f724a9c48f0cde016499d48ed86c623b24a8d2c1129b3f1401b49498b860e4432489351536249479b8b2088930e8c22483a907423172224cc4b075e368a221c03306d11106221844108922792221ca0108862772476c3a311d9251e24f93e2925724ac45d49358c92275a495c4cf0996280a246c92106c6373c7a481311f9a1232476c64912990e8e476892b07460e94630492b98b60eac6dc492596522c042228b10924314cc29a8362840722bc101491fa45235fc1fa49159a160e9468249138a423f7a157cc0f055e308a44ec89d183124267cd8fca920f0fc45b047b99b0e1ee247fc62b072221641cd8d9491e70d3442b48f189120d24845862e91bb335437b89d8915734f40a88cf091534f9c76b80eb1975167632488dc8b3316642cd859d1b05166669b85991a85229e6c58d7d07e632f2451c3f11605227669b83991a75187e45488a711562274451867b0c3d23b66d38da107623122470c05706d1236e0ee8b3491ab23541068cdc91ab33640a68cf291a708fc16c48d180aa385433788fb0af207c245fc2df134522f6484890711b623c447f923b0c3d22e684c8368916f39ac7368316916b00cc0118134915f034407081c8915b08e494c48a58392038415048a1807a00ec002439797e62fe41c68bf487230e441cb489f984a31342f48c449137226c1d283b11985226e66583ab19812246336866b1b3521de6168c648def1bdc43b83b1074630ca43bcc3b074a35f2436c4870555216e6c68d850bd2355231dc9d11b8235b431d8db890b3367c595439f873e30ec6c583991b0115f62be857f10af18bc15543b788860eda421c615103120c62208b64904f024404b840c904b0aac02a8e02903b16a416147d38e8236423dcc3f115fd1e5e1cf8df08def362c61b83ab1aed09ae2ff867505be1d7c543826a8d23137442c463f96de14544c045df8bbe148428989328bbf24bc28a8a4e8b7b247c28a89f4871f151c7bf8465071d04ee19a813a828310740a045b3954e147c4a545ab911216c453c44f9812a02448394077a0fe01dc08c899e8963398c253c4b1200d0e3e8d5918e85fb149443642bb9f0a13e401b4283a0f2215a117c0f300f105fe3508edc81f70b6466d83f481930d2c6f740a79d3e079c2d9408397b237ba03fc07f121601fc04184c71716020c26684cf00fe2ebc5939007066a14ac73188b710da2d8c5e491af178101fe03f88cf00fe020c2638aa70192020c26684cf00fe12ec02480a702fe03ec295886d153903ee0e986a1128e2a6407d8a9f05ba0d542fd84a71cf619e4557417f95220d7c54940a78192020c26684cf00fe12ec0248a95014e2a7480383350ce2398c45b88630d1e40fc3f2894905762a82053c6a1155a251c54c80a70bf20b742868de71cf60cd433c84a7155d032604184c71f3201fc55340a7955a2a642fc838f20a208bc557407f8d42012433d817f050601fc06480a70b5623342fe8e7b11e6147c45640c980fe0a0c0bf86a10092029c00c88f3119a0b6c2fe88770a222e2447b40a791ae01fe141817f0106012426380a705fa032453485fd00923ccc350867b1cf61a3c3f7874f00fe285c5c640c98cf61a3c3f7874f098e133452f8ec713d5029e04184c7099e0a0c585804905fa020c0bf8283098e19ec00c852f0b7a29a42fe86a105b639ec25d868b019218441a892e7059e029c7b8859586f20f0a17ec083098e2b54141c17f0cf61a8404184bb009219c414182fd1f32177c2d5868f0fca1f9c22e81d30c7e21dc286859510da122c25892028c7f17f42fd88be8bbf3e6417e828302fe19ec3508083009222f444f8dc70bfa12ec0e98f0111a116ae16e82db11350bf614182fc8b2b16549bd851511c116564528ef711410a0e0bf867b0d42020c25d80490d16133c2668595050616ac295900703a621b452087e1125a12c44b18e7a8b5719ec024868f0fca1a8425d867103a629442d58a4515f60b6c00c937b12c916ae1aa886d0f42143443b82dd05b624d2141c59501061334267817f0cf60a0c295886d158d0a0e350804914660a0c2fe850d0a6618fc73d45958106133c0bf867b0d42012434586710d1e1f943d587e10b56401c19a90c70b2a177c5238b750c91177e2ca90071cc6) (ReplayFast.packedGroup 6 0x64007c00f0d8601a405b8ebb265a06fc3448de103da080c9d4882508d23bf41c18704840729cc80341bf801e1b0c03481bf062e02dc344932d1d76080c16181db052649f42bb93951c710a4e05b868900d2003c101932f0585080e344932d104a117480390cf1c2a16440f841bf816e1a2400786c300d20c2c0de81bf0572401c6f081ed14e506fe344932d1d764ea471c882500560b0c83685771db63c3c2a5828e816f003c3618203016e0db44ac800f00d2080c2d8914f200e3c3a05bc00f040616c4361806921460a5c05b92bf037a390c188854b1fd63c3c84f81e90a4615a425b82ab1bee10cc71a90491146412c0df885b075e0e8444f4203801e1b0c03490a3052637840f688b714160a6c66a893504060d8c319420389ae080c0ec429b80d2003c14981eb0472091c80782ab026a043416c429380d20aac034800f05261b0c95f8055116e0a6c0f482f3026a0434823891e85e723cc803429ba14607c47878cd503be117426b8feb126a19bc25481d8852749a400786c300d204040de873a8407135c803832120b106fe5838906801f01a4855800f040607b40f381bf0d124cb475d806905263d44413853b05362094382429b8d120e0c2244293801e080c0f381bf0c2a1a2475d845d0a6204ac47892e70661080e007932d1d7606fc0348689091a11740958e1511a23f6c0f8400f837e003c306928b00d20aac14d800f052e06fc30686c1052648bc153820308190a6e03482ab001e01a414b92bf0d0a0bcc244400f85260bcc0df8069001e0a6c15580691f123354153830706420e6a183c40d060e07b47384307860e24d214dd2bf00d20aac179806900aa251c1a4400f80d20aac0df82f305264afc00782a71d42015414d840c861b07b473c429b864239e41c481ed24d1003e14982f3037e01a43428ea100aa0a6c0f68f51001d0a6e342848885270bcc0df8069061a1b043068e4b05260c5c14d843705550a6e30686c11cfe1942149c06905e60c340df860d053637d414944899e1e37cc468866f021613ac6ce430d85e64afc186806909d612f40ec849e8693282c27584bd1b1d0c3617980690556015436386850a7613ac38e42f3837e01a417992bf05560c3415383490737388c1c443498a620d24205840d0c2a39c2186c57d27290bce03482ab037e4afc09580c900d206fc2988f0705e63e241cd830d03b10e6e50589350c922c848588a9a866338544688fb90cde23ec30a833108150c36436839085e714c422e86851c2a0bcc1559395026615f40f882778c2a422a0dfc30d05960c34344932d1d7601a40df832b04ee0e6c93a84eb1c722094706439b80d20c3475d932d037e09dc34483839c72209440e42778d120cac22e812b257e23ea0dfc1bf061a122475d827700d20e6c315838289130c349968ebb00d21224867857d04ee2152244c13500561122186c06921560c3213bc39104ee0762186c0690556167424d81bf061a01a402a8541026a12240f6803324d20e222a0c4eb097a38d40fd849f8736363a24dc069055616740df849b0aee01540f481ed20e2254224dc30d037e122627584bd11d90c3603482ab037e16842ce8069026604ac18681ed20e23e840f6907108ba37bc1a68e37273e15021c1c8591b290c360df8a0b0b3a04cc9b9812b0b4201a418682a7091208e40f390f906560c841c1849f1bf20e8c3dc4489a4d227541c4430d837e16842ce8e6b1292126c2448239048e0c3416945a180d20aac0348133168116762ce81bf00d213ac25e88ed03da1c022cece2300d20aac0958133037e01a42ce81ed18ae079c84d8fc90c5e3e2466a8935088224ac6dc848725a625222cec069025604cc22e81bf257e3f2446886690a820e249cf83211c6e27522a0c49b1bde0d3447f449b9f12453c4a441bf837e01a4855448d89d620947878d9d1c7111262759030886f3cd492e43b38e023c3a149c4eb104a12da0dfce23037e0a4c14d92bf01ce0ecc0d282d487670c2c0dfc069037e13ac71188af055601545a08d6086233cd415541bfa51e01a4360831703524a2c3078f0f229e40047e5406980d2070c0df430789d60e8a0dfc1bf00d2016c1898dea855f33ac59f8c60837f01a40e1806923ee0c4403482af06c64cd424684d71e924afc02c8fb91f663f2424f849b0c5610dc18381bf11950c4603482af12421b0489d914e855f01a416682af0e46070c27542af80d20b341638e53038612f447685a5003101a6188806884ef121c71a420386423cfc1c4864b24d105e616f809d239d01a61d982a9257e0b34163831302f207bc0f48fe5069601a485988671c4612f4275820312f20e2494781d9073631846b68ceb1aa236cc6dc803d041a106c72c81250b42275c4e788b1122e116c3b24179858e3f9c166844914160c4c18383b305524afc163896512ae1554848852d1e5a07140de8de10aca39f42ce85f51cee3cac67a82af117201640288391122a226c2068cb5273e125c2158089079a0a9c714856f01ce3de4276824d04ee086c2a0814d0c3e22f40bc81771fb115066768ce9034210742a048b991723cc41c881df273d0abe6208c31180a317460782af18c6094c07a819f020a107441e86ca92af0c4c45784eb1eb218544ab4965859a112418983b305520b1c895859d12ca37841d180591171259671183a303b2)) (q (ReplayFast.packedGroup 6 0xbe2152c1010549260e33381ae93033724247485f803e3d42212cd37084a34fa2bcc2ab00aa07a42bc8f628e0b3ae493e82d28af319b42bc86890e0a00da34cc68925b910d634186bb0d310df630586c106a23a0c42f837d086925fe301906f2335252619a8668927b24f44a388451431251e4e482dd124d24f6501851b124d24964928687209924d634184db0d391d6e25e84eb03ae1d6a497d0df07cd248e5038948825f14cc0978a13269924760978357269920c65b4833d171d0d261a48bb110622ca2205c5310815145e53b851714d103369b480cc812b11a46d64091812a024412549139f063d4a484c0ad06a63a3247ec1271f4923ce17582be81ef41ac07b48bf85e601fa055c5350156458a393c53501564582179c04905e516ce22f8ad685e70a5c0e1800f052e04e430b85b30d261f943d5913505e516ce14b85b3270a0c4c18a835903ce07ac04a891900663e9230bc8fd24f516ce14b81c300320a5a254c7ab226a2e2a1a7c6d31ebd0bce49e8b6285cf181c177429780fe012414b800f05ce1854179865f0cf6252c73185b3154e3cb449186930fca1dec23a811d119d0bce34787e50f5644d414b800f1cc61a3c3f282f305ce0a5c5d789a317162acc25f85a517a617fc7f6833506f62e7c8b7890a85e70a5c79282e7869e12a417382f28953197432d867b145a2ac44a5892f0c0e146c17742f3801e0a5c7318617069e0bcc25485431cf6416c4c18fd116f912a635286a909510bce14b858305e51036303863e869f003c14b86c30e4e1a842fc834f05ce197c33d894b125e2a9c6d888ce869f0d3c6d790971d3e4f1c738840c8e4f003c14b8a89134648ec30382df0a861c9c7318b8a8e4f4c8448545bd89923d6a1bdd2bf001e185471d872685e71cec48442a38b7a146c48e42978b060a8c90d858305460a5c35582f2852f160c14b837b0b060a8c670439b866a0e6a151c04905460a5c0e5483f95da0b744ce437ba40618fa151c29706f622fc151865d0ae61a3c485883f17a522fe5588947175d0a8e30282a3106a19ec26688ce907f13344104617917e2a221bdc5a506f624242a187430cee0a8c34785730fca268c4898a8886f70a5c901893d126a211491a892e85e72a8c33d8de90ae62d8a14bc297154627a433d8c0116c50a5e03f8049052e19ec007860505461a3c2b987e50f56163419a833d06f618fc30b81e703d62e2c44682f28c2f003c7cd8e3102de3f546e9897e86f70dec7ea8990852f0a5c007861703ce07ac41f82f311e5256e019895a8c2f185c7f08908925f252c16f8a2c852f003c14b8f9b1c6224bc0b749218c9a49ba328d0070ca2433a23bc33d08ed1d2633887470e9224843e1497d813a42da4bcc03318f924be35f892e8da7118436949759aca3ba2052c031014925a6300931492cb0b74717495b805e3f124acc0d31629201e95f88068ecb147c3b2478b8a2a1e2a214c2610851255e05e8d6e90270254409433f84ce0cfa4a4d0c722622f224a3c573242924fe13f8236927b2ebc37f8b8a926b27cc37f8a04852f0a5c752463f8a8618fa499c33d06722c2a39fc38109ba1cfa284c093012e1422498c36d098e0cc69d28331274124be291936e9257117c7ff4705828e1c122a5d0d70a963cba492d01523863ae40d682bc88a303bc22849218cb643f247ec4bf11f923fe4f988ff170d247e11288948e1b1c34516447f898e11fa483c6c313b523fe5538b8d0e1a2e2a479c94b154e233c70b84c70cba3bb231fc63f1cf523c609381e701be3ee47478b1e91db084469748d181aa3aec9c348cb9c42226a464c5d72269231673283c8917b148417748b9810238b412548b79c424e62458c92713ce02744d847019c4e0d0c38048a383ae35e244fc2dd19c908c613f82308f33180c3cc489b9c2a3dda436c5cd2519219e84981311f7e0d5c1a28e9a90b7136405e4855817a39cc37a4827a3724c1a410c7ed0f4a1f3224fd0792002127c7f847db8ce21f6a386d35123b21c3240ec5c5104120061c5800e8f73079c42b416583d23e840b2479984fe1e6239dc5271e0d1c0630a8bd91c4d1b3e8a285f922b51b1e49f851b14e90cde065808483af0cdc0eb46698ce63a7232bc3cf0cad013e02781348ca315bc7e14581a52e16047bf46498c0e24ba172c2e511ad18fe32e82ee8c67416c400461f8c7e147c288898a8407080c28f851514b9080e4988511126502de05b820289372bbc4d0849b1c5e2eb21bfc6050c0e28c2188c31106fe28f22d0c2a718a640ec93a459da452089c1fa437f86220dfa2bec60d069e4c4a113c0e1044e336a13cc37904f112a634787e5095239ea2a0cf81200606cc16a44a9852a17fc546449f868a18ba24dcaef05ba26820dfc1bf151617fc53e448d82660bca05bc0b70bfe2312244c5ff0c0e24f2224c0e51f8110de23391e2873715c42c4437f85ba24fa1b6c37f0c0a181c526433786da0cdc5c1437f94c218245994337866e0cec5ac436d86720cec59c434996a22492198c60727450c4616f82db12b50c1e1bc84b885e737245c042ef8ce61b3a15cc0e706fe0f2214dce4912210a4e17782d4840702dc46441bf8c06181c5e140b78c06181c480406990c61a3a007d13d001e070c0078069016e080c0f681be84071b0489d8191055506fe03490ab001e01a498b8348816f) (ReplayFast.packedGroup 6 0x3a8c1ba40ff9a6e03bc0448557035a03fc69c820587de37ea0d6cd430b3218dc214419b802e34d4025814b19e203f47028c19029a335c19f819b0f7a0b520cdc0171a6a012c0a58cf11c0a30640a68cd7090e015c0cd856903863db409a8593048e39da0cdc04b062a052c67880fd002e34d47028c19029a335c19f8d33033e017c64c80ef039205c40c190171a1e04240cd8d3f083a3a2c694823d0031066e077808901fa126469b841b1d1634a41318e5f040a350c69c82610e36409a0b9c33f0579052e0b9804b1f020b540d3814b00560c2c2248f4282e7012c19f8699034e1cda0a0c325064e4332088d1e7064234e47c88d36813f025c47d404b809605c464c80fd002e34d412b8c19007634ac0778d4119aa4afc1d893cf0dae1b8c813809f1a7234a419181dd1231012e6958a091a8203f400b8d3504ae30646958c9901de3b6402583b113f6245c59586dd0dbe1ce43bb81111e3234fc20e93cd089e155404e81cb05f60a32088c69f0092275a025c38b1a56005c69a8c99011203f460c8ed900764f3c02586df1e320ee43bb8425279a15540e48197035222a41298d328097306469e83c902821d5469f401781fa005c1c583a51e0a306200bcc99009609bc00b833f05ad005e4fc8c1900ba0fcc0778089067e34cc00b82291efa1ba437187770ffa113c2aa8635054a044477781970dda08e412c4111862a08a47be86e11a6627e40dc828f02220964130823d1a861adc80b8f8d085e061c66b8d3f1a7205cc68741119a6603bc04487a7033e066c6788d0f02221cda00bc33f13f20fcc07780fd002e05c47a686e90eee113c31a82a104c60b4a00bc33f1a6627e460c805d07e603bc04480fd23a61b943b987710ece0a4c0d682a1049a098c13487a7002e34a46a1819f033634fc18e8cf11a1e4bfc69c41ad837a27e407780891c8622946a182610f4e005c0cf819b1a7e33c46878549035922967c686470ad209c2149d1d31dde4d8414946e58ffa113c2aa8635114909be0258c191a56326450b822b87e61b943ba87f118f608a4115826f1a85012e02589f493f3107c20e8d431f1a34fa4fac0fd1c0d27be7a68d3a93730efc7564755893212ac45540fd93f203f460c8a231a7a289c69d89b91a6a27bc4558755095634da4f7ca290196034c51380d11e8a34ac07e8c1913de27d24dcca290196034c51380d11e8a34ac07e8c1913de26e44fac9f51d9528ae20c8d389373032c51380fd1832288c69e88ab02a6335c08584ad094b12944dc4a29944e34ec1f58a2a944703f407c8c991a7628a469b841b144e034c06880cb18323d145114a2b87de34e41f993291a6928a624c8a2693bb107c4ee4a279a76034c06780d11a7e107407e8f410202306464c8a239a56288c4f78d3b01d235044fd863d2045288e5118d37019e03440698d3b1e823264512c3eb07de46ac69c4a23819e03440698d3b1e8232645128d391446033c06880d31e8232640808d2b13ea033c06880d31e82326407e8c19020234ac4f787f1142e1b92512cd3b020234ac06780d101a63d0464c80fd183227bc51293831631289606889f494470fac1f992631a69285e36c89fa941318f46a049fb98ee31b24fcc0f9193127de0a98cd693eb08a41158faf1a5127c61d68d4093df34ec6a083b101fa30624f6cecb045208ac137c26f1a5118ce73690191ccd145e319851713d708a400c49e787ba037a2dcc62b1b29145e88b90db0c66145c0f580af249e079c3198fa50a2d161677585848b6b16d42dc84332285199e6da8667143a3c3408b49e58c0640cc2398de4937b14cc0988fbe91a7058c46992b48e4f19d435746978c2a1c9c7d241398272003a228c689202a0bac1638eb9057d0e9e33f869684e31afc2b683a704e2397400785230a5e410c0d681a51baa1a042594271874e09c42288b2c8cfb19f455e43a78d7e15b435a89e50ca909c635f8bb904e20e2c1d3913d13790e9e1c586bf177209c489e81ef074d26f61c583630745114635f856d0d6a195413886bf0ada14bc4de8bb90c6a1554134810113ca003c89e8f5d220a08a40f681e703d60d8c17c800f009a114474b88831c1a035474a4451997a362c61d8d93114e00ec20e845093cb040413886bf1772279408081bd173610cc95f8e4293cb3d740f68b4b27320c847f149e3922a278c603859b1821278e1d883ab1a0111f623e836893c3146c2b049dd8c6e113a492c2eb058e249227dc4fb14fd274621e8e0f1c49273e007807e938f180c8cd47998a5e4db219bc5e10f3100a62898028803b007419b49c3809a2cb24dfc8a100f10a6e30b829a8423003c167420f9a8a083c10982111a59083e614820f183526f607c91bc9373388447d44fd8d6213f24dbd2bf08f526d6026863e9363171417749af972e2aa40fa89fa8f1f173468340298ae617dc6ed80290f1e1e443d6876d1ed218dc5a749ab85be25fa2f1c5e326ad26a633a91da934312942568e148f0726843c18c3c8d3b1a0434e44379f9e10dc6f749a188320fb43fe486d849221b22dbd22d1c8216da4cfc247053d0e4689e8390932b039477149918a56262e00781ca92672c744998b02854b4aa4070c0e1054923565fe898911aa053c0a98c09041e301a46ac8d51842083c6174989855e053c0a98c0e930f1aec6f04443803e110a17cc2d304ce))) (q (q (ReplayFast.packedGroup 6 0x15c1df83b9183234dc0428f19026a380c69f810319e2019c21d4085a57e34ec60c80f3002e05c40c78c99007631bc36b86e30142409c1f58d3906463dc4329403d807a02067328c18807b005c07e92f30daa1bec01e81c9034e069467888ef1a1d00f600b8171031e020201cc01701fa00e469a803d25de306469d92f30daa1d5c37d8c751a6e128467888ef1a1e060c0fb40819ece326201ecd3d008612f401e80391a6a005c07e869b0d7a34ec0888c1925e61b543ab86fb18ea34dc2558cf1035623bc0e680538306343a01ec0fd032634fc69e803d0aae34ea01ec0171a7a00e469a83a911b100e60218039137200f49758327005e0d8c2758681086d00f660c8d3b002e020469b90ed1c3a03cc1cc841b019a015c021803d026a1d840c786df18de326201cc0811a6e005c07e8d3d010a30641ce803907d6049470e8d3b083603cc01e8ea30ec21dd436f844d18de155c64c8d3f031e06ac00781cc807b0fac0408d3700ae010c00b80fd26020dc469c80091fee01e464c86d700a61b8c68780a111de05c47018cf08073020469b8043002e4bac1918d39007200f2042c05701fa0212066c0810086043c08580cd1a7a12d434084bc824b005c8768d3a819b010c22184eb0d0222ca040c057008639e40408d0f019a027c081810b19e204940a5c577258104960cc8321002e0a9c93a8d391a7e23bc27786fd0e16057a04fd07d00ae027c73c40cd8086015c19083651cf214d4853804300ae39e41908f708103010c040409f864237ba040c0571cf2024c08683211ee2015c09a40538306003c8a64043802e34ec0298d3d0102033446c80431a6e052c19084811a76049460c80531a7a020404f8cf1019a005c07e85571a7e10c40d592751c3e057468788ef1c3a1b6c6378c99031e07220aec0570126043462a414b824a306469d8053013e33c400b8d3520024bcc36a86fb02b90496040811181fa4bba066c0fd07420ebc69a8c1900ae021204fc0531a7a34ec4f880531a7a34ec04080431a6e12ac69f85570199010e04080531a7a34ec237801701fa0e5422e814b021604942ab8d3f1d5a06ac07f8f35095a306464c81c9008600ec01c81711a6a044404f8d388297052c69d808101fa33c40b98193a5de30620b9c01721da38740aec8ef04b6343a0a5c0531a7a34ec1ca841b06de020400b80fd20f2052c67884b70aa2153c073824d1d5a306407986ef20be067c6878d3303060bb48a6414b80a641e469e8d3b01fa04942ab8d3f03563cd42a781cf01ce0bc4401412580a634f469d83950102033600b88d8808731d402183f301990206029869d1cc602041aa8d411a76005c0a583c9253a04948d58d3907de00f20a5c0531cc6066c040412591ca23a42e088e6810334f469d80171a6a0f2c80083c11bee34e41f688e30aae34fc0d587a126b1014e26c805280c7372c60c40539a76121c69a80118022005c46f401181fa0e341d28d3700223062025c0fd1b9500f60598c9880730e7477c8c6e802f34ec00b80390102306201cc039007a005c07e804b039215a42968d3d013627da025c039007a005c0d481a700a633c40e5814d1e263dbc66b403981fa00f401c80530096071a029c0170102069c6788017183222ac0a6856b19ae02cc6f08e70809700e42aa803d009634dc20d801701fa06f40318c19113a03cc09280b923ca0fac029844d1a6a1dd418d8ea306e1049600b80390d860922031cd4b10861b3201cc0170102012c69b80fd007a07240d38cf1034a343c04581a91a66065c71181cb115e106c031801718322274079814d19ae02cc7388f6f07d607f46958dbb04a6350c75486311d4600e201ec04b1a6e106c031801701fa05c40c781850326335c68781070296306444e80f3029a054c01e8cf11a7a069c0b981cf037206b469a831b093a34fc0928d3306e2022c3ac8ea30e163aa49f8815d049a350c2778f41085e34e2092c03d1ef6335409241b9833a127469f41ad9832022c0d692fd1eda34cc695825319aa4f9a0d6c0fd1bad05ce00b818f19ae052c60c81531a7a064c07e856b0d6e05cc6eb8d3482e7005c0c28d0f031e335c0a58c1902a634f42b28d3f0ad615540b98d3909de1e0a0b9c01703261adc0c78185080a21b20a5c081002d012e00b8081009503fe0078c1c8097005c07f8cd71ce2063c05980fd0096069c60e8f250391012e00b80ff19ae02cc73886150452063c60c804b01e6017407e8cf111563c6469f8d41083a06840a58403103206940d48d0f1a66022c7508d2b19aa094c92d414b9ce2063c0598f211d421fda07fc0ff1831012e00b80fd0096335c07fc14d02a633c402fc4a11a79012e19080b3031e39c420384091032069c45583b9090e07b44704017802e34d40a58cf101fe038c11e8c191156053466b848700960c841dc88e11c3e0e2424b85770cdd012e64c80ff034a343c0d58d3f1a6e08f444e814b19e205cc69c80171a6a3064455814d19ae121c02b8109035234cc02580d513f2038c02f80ef011235040d6825902e206440dc8e8b0c8e001c6944259826a22d408793fe847b005c69a819b81fa095a0b9c3ef196d03fe0a58cf10096005c69a8c9902e6066c69e88ab029e306466b8ead1a820e2c1dd80ff1a66099c13a40ff9a6e4afc4fc805f01de02240cf80ff1a7e3e346a1859927e2) (ReplayFast.packedGroup 6 0x38f408c80850032384c9008e3103e206bc70a815901a202c4063857d017e1a142e140c7977e19cc24d40bf80fe00641888bc7017e2b8c42240bf80fe0c449008d07127a211489a82d30d8e1ecc1718cf8815b089490640a980622922050c5991cad027e2818e308137016429387f90d7e183404286c10136119404f8f9702da2cec7c38019090a028443a40a781920da2050c60d23a2274204fc4650aa20f7440f90690d12400a04dc52723621fe436084651f0e141404d8fb308ca008459d84850c9e0be40ef90cc8137021446d40978a8640a2042c09f012e149c78a809b015205ac04280a11de2384416940a1812e026c12291970109027e04b823f0135025e04b8c730d821afc0e54097810a0f7428080971fd238cc06f40858a4e142404285270a0a11ac284809b015a46c474d409b8c1a10f2042c52723620f747ba4081814e079c246407d898e320203cc159281101de0fa800080cf0a747438ef480c7116403b405fa03e1a4a029c32b095d013e7c4800080970b1c01d404385020b6c17d8229053e2f7c4f2403d8c360a143cd403b80760ddc95f857880774afc01d857703b63d8c4a2403b9f12418c06b8578807319e433e40179c4a12da00ac02b00623b9a009c0d5036204fc01b4011873a01e400a86d480131d441ea40018556000400980111a6a0024678810b1a76019c8038d09183200ec0278c98801334ec0258c190012043468780111a6a005c97986d50df623ba004c0091a1e005c07e88ef1c3a1b6c03180111a6a005c9798d3a80130044004801304b640049d340119a76004469b80091a7a004c00b80fd072a00e43ba86d9007a34e40218c9918de018a021c401013500e60088d370072010c0048d3d072a106c000855500963064079844d07d60f249754043802622d201ec0091a7a0e549c040399a6e002469e83950836004c000855501fa00e419186d31a723e5464c80ef040900e6240846f1a6e002469e8395083600042aa801709a21e143c387570eea4c0469c90d10a8e10b41f090f107d63264077844c8023004401c8c18802334ec0088c99144a00ee00b80091a7a0ebc63786df0eee03ac0008555089a107c20c8d431a72025c4f689f91a5500460048d3d0026005c69d8039183203cc1d780110eea1b6403e8ea119a900e602b80fd275900460098d3b01fa026c0048d3d0002155407983af0071002600980010012010c01d80111a6a015c2438321013e39e4975852d0c22052c9bf40119a76004401dc03d01fa00040098dcb1832010c64c803b01d600242aa801707160ee403c8d3b1a8234d436f86d900ce1ddc11589dd08aa34ac6a18635089500f60218c99001203f46e58c19002e08a469d803d07160ee476583f31a6900f669d800901fa00046e58c190932135c69f841d007a34d402b830c8087000407e8013013614b491b856b0491002607e80011b9630642aa8d37008634ec44e841b01e600f469a848700a60fac22680090ee9014e01e8d3501e6004c0008555002e03f47ca92eb19320c8c6378d390dbe0fbc37540439a6e34ec00084e3002622d41c580fd1b9630642aa841b01e600f469a80571a8200243ba844d08a64f341f586350c6e34ac1b58d4304d2440a01ec0130002155400b806725e63a9c3fe40138026063c64c403987d61004515844c8027399460c803b007234d40b88001002e060c687803d19e23cd48238d3b0282010c00983eb07de0f9c69c40439a7630641d7805f113900f660c85551a7635040cc803b01d6005c1d8801318de0fac1f786d50dbe34e43848777268213b48778dfd082e350c31b8452807305c407e803919e200f400b8f671a7500f63e38c18807305c401c86e713dd00e600b8e1d11de014a009cc6f01d63d92000c043002634d402b80811a7e06ac000810b1c063cd40c181910d1226847108fb31c363c5a000d2bf19e200f400088c50071000601c8d3b002634d400080850716005c06380bf083e106c21c843f13f2350c69b8d2b0776350466a8c1918fe1b7439c89ed05123c8c64c4001810234fc0098d35007a34ec01c8017014233c4000841b083234dc69c83bb012e35044fc8d2b19aa18f4500869f0092280a050c10b1e6a204434484a48003020469f80131a6a34ec01c838b01fa021469b8001033e06646998d0f021a060c12d914d0316201427692fd1a72375c21083ef193102160408d3f0356004c69a80571a7600e400b80fd06420eec2188c19257e03cc073824d20be343c0868183229a247c01b4001807a34f469d80390716005c00080150daa39941178c18802b1d5c37d8371002a04f2040c0fd00860204678810b019a00f469e8d3b0aae14e40098d3500ae005c0c181911e6a069c6879009102205048508803039e23d41b592fd09de0ffc69c40819a76107401e8d3d0aae00e40508c19010a0202050c03d026e14e40098d35014200e2066cd3b083a00f469e85570a72004c69a80570072010c7018cf1010a020460c80a1877612da040c38b002e02046a040858342005c37d879511de14fc68784ed04b50206079841d0aae1b543b8878500fa114c2f084d28027020401e8335007201b41e540099a820dbc60c801701fa3a8c36c8c6f00f201f464c800919aa1fcc6eb859904d2004a033c0fd07d60fcc04d8c98807b34ec01c838b0086005c07e803d1a6a)) (q (ReplayFast.packedGroup 6 0x14ac05185672229028e00e84b10c2a424480384d701221174051820b07b238a486840a38026040c00e84b12122028c07f854d07ea400a07fd00709ae040c848809108ba03fc077cdb50321028e00e86150a56104200ec1450122004c79a801d090e028c90c84b70356048c7bf825b20050076081801c81470c8490b400981de0fbc00480a2832312dc24184b2828b4244091c1cb020704c4048800f002614cc82287e081d330d404891150369032e6a78d470756307a052c7b50bda2f52049cf7f0a8e46ac8684091a57e13640f3849f08ba2e0404883810ed638945cd409183ce02441a2862f055611741aa801311361a0416785a503ce02441a2862f0556004c1aa845d11361a0416784d91f120d5c01b81030716281c3158959028a024c052823f0442039c0748ebf250a3e040658a1f11aa2404179890c819711bc43b863b1142032c45d89bf17fa048c36b40cb9312054466740a5a1c20b3a049c239060a0b4a00bc37907863cec75980168123414435a8093012215ec26c82a90f723afc2ca409389b238b41e54053a6ba00da009c1ed0026014c344845d1c2a13644658f09028e3ee406582e880a71364344845d200e15ec80080551c2a024c44d837900a6389479d83c28127136422e8f090ed640640a381491c36154a015c6c10f91004e00981ed0d1211744658191001e117434481ed0026232c00ed0070395004e0f58013012600741548698803b1a2422e8e152032007461a80930026051c16286150a621a64184802b2122072a015c02b0a6204a4052834e8127007430a853121163f2200ec01308ba406434481ed06ce0804248812b11f6007404982a9048e2372100c45d20321a2435a82010256024e47d80931b2e0242100c45d203207b41b389548027004c0fcc5331321004e22e801320ae1242009c68908ba38540f691ff001e08142d690cf20320d9c30a8e010026422c82a401388ba47fc10081f921220aac36282b71db6004c14c8bfe840b036406980e315a6073a0fecda91b7a0e9463141f9859224d20fbd379003103561c083c706ee15dc59e8015028200ec1a382b701aa4a5c75584b6839b15c42e282e683931b3c0f69242838f372408d415f8ab219940af41b98b8a3e2a0d8cf8109fe12da0d6cab500ee283a0d3c33d1066057a0d2c2091f1e0c5a022c471008a13543c486f8833f2764595827f0665066e0868183274d066616e8f03145d065e22e871c8327182c307816e8323424c4de418b8ce63b820bdc04d0d1d04de1428136807b17dc2e5803c82e704c4272416b865215e206dc51301b5007e95f8894802b007c00a4165864a11f20afc51d08ed05762998866824b0b6c092414b8a223daa0a0c57f205904fe1418516814b00ac052413d8a3e09aa035c4c700d504de3008644826b0b740bd41258c063ed2088c5d5076d043e0f7816482030b7423f40fd8982156419e865881f721bc7418b1c81930afc16081db019238fa078d04501d71acc3e540dda57e24dc91440638ef61e3403140d78bf641ea066c6a12349031e2138a1e814324540a68ce9074a338a021ccfb1862053466f4001818a00040b38fef024e4afc00782a91c62201c0668c38800301540078001130603147278001015204d41548ead017e4afc007847b0c561684063803513aa1c141a58cd501420c3c2e389ad138a010c50840c7818a000405492bf1c9e1a2447d40018452031472784ed1d5a02fc95f82a903da079c5058c3b000231c41208cbd018e18bc01b88e115f220940818d1d19fe06640af870f0dce229c3f840c7818a003c45a9121094e1b12000c2a91abe4afc16982d91aae043412780370c66000466a81d5043a1cbc38f81f90b2e03742dc40c58552003c02a80c701ae031457c9042818b03140ee8055257e215c4ad80c503ba003c06b87030002031c10d8ead017e33542ce807f03da26bc4938a0d14321d044a385150b5d035e06380c503ba4afc06b88250216033442b40d7818a077402a80d7018e03140ee80551d5a02fc95f87050b2e1a1c5f582c10c5e0b441c18e390aee169c5058c711ea236546af8c3b197a33fc6be8d811be2347412a80f101120c6c0cc8e92818f03140ee92bf024e246406680c681af4afc9648e94819b077475680bf257e032491590a10d12282c7dc832b19aa37c431580a113a503269158704818f003c96640c584b60b6205fc00f1bfe0a7c07080bf0556091411c81ed05b20be450580c5018e0fd498b83631afa1bdc49940c78556015495f81e7021a059c81593a70c5616846ca839f10b1031615582d9021a079c02a8fa5274e031407d40bf801e265407092bf042204046ec89cc816304ac0998164813f15cc334409b8bae1632042d03905e5020e29581b480a31afc30580511da619542b481ed1eda3912028c60b0d7e01442b186550c8e192a028c60b0d7e09c4325403f813602143fc86bf0032149c01f80510d82462c05880d1035d014604d852700a100fe04d8527007e0146028918a807f026c04287f9007e027c04287f90a4e1afc78a8019013600fc05483dd006e020c05683b303be3ebc15a82d28107026c04287f90a4e3c54360860d08be38f40548083017e480423d840b07b60f74242862f015a462c767864e810702142938f15013602a43068082817f1fe435f809b08be1ae4360807f254e) (ReplayFast.packedGroup 6 0x1d3476340478e661d2c76340038006206a022c045000601dc045808f011221c440d884705ba011c43484590f15011e44b804710f21aec29580e8808f000c40d8077008e0b7442340478a36011444b80770116023c0448871108e3e9c389878b1c8e115c22c84f510d214e4340801309b615042594045808e011443c40478006206c03b884705ba225c047808d0d76148c4c3911510c221f44458521229501164118077108e000c40d82dd112e146c7d387190e2e1d34887888f0d72183c01f91211116218443486a10bf61c9a008c4e301ed001629481671fde07ac469822308da014c8f38b708007225c03b8003000a0062006c0df03290016002800d0116022404680cf01c605846468f5505a900360028045001a004429a805b011602240468047191a065420a8813200630fc87a9190808f003402382d125520d62023d37902c6003402d80ab1f49004602d909c801b011400686b90f920042022c005010e059c64a808b011a02246468223008a14a40b38a670d021194337404593ce3ac2002c0af000a1ae430787c91186004628b808b011e0224438886110d23e743c8876d008a0fe419e8010808b1814008c1ed10f90036447808b011e21e443888611f5239543b4916d10d100160028879111e02bc006844510c10036045808f011a3484689823b18d2345c69386391a4900160b380050d7221e4057808b011e02244308e55111e21c44348b531f623e72002c18d0491000e35d852f0006092435d93850a5e184c0028c511d6e46ac00685030a024472006ceb72356329435d8089011a374491c8ca3195215b41c684e9109e212a002c2411fe9000e35d8077008a042c26f80031fea17d40b8808b011a255c05980bb000a011c0c280110486345468883a9182500167fa80030bea255c05980bb02e2022400281c1227a003403380c10186208a05dc59306c5011603b80030a5e1aec1e984e90306011495980bb030a14bc959808f0112023400281c104ae04846538bf71d72019c0a98c9d1966083440440bb89d21aec05d4121811e022466380bba67e15b2022c07707a6060c0b9888709d20e2c00192b91fea14bc2aa8171011202340c78195000a3e0402280bb195630ac8d391ab193e33342cf8cc48177022404680bb1946321c615814f193620240fa880c817711c44344045811e022465f8cc71912053c022400d81760034044808d17de32ac0908ca2831f13a40b880bb001a022c0468047030a00441218cd11a2a34440908c12802302ec006808b011e00420c1c6bb02173a0c08540119a46305c66981211a3d000e7fa8011034a000c0c783ff030632520d2c01102623fd435d859306c6042e437887c8023060c00840c38186042c03a880f04fa202a085c089072d030e0478089011a46ac6538bf71856083464e40c1811e02246578cb317e20e4c8d58cb081670224046883b108220a44ec884d10960b6c13e9393135100460608011227a022c044808d0166323464a8c9117da070461591ab00ce322c6498c8f072608344ec40b381660306008913d1fea137c3069303031e060c0458089192e32445f68c8f0752067a008c52f0d7613a4732800318b23a041e181831b8a10c464a879906f20fa2001c6bb09d2397473280b3030602ec00180c30182022c0448c95192e2fb479a8c85235605440088c9280ef225c35e82cd215e0b2c0d28887107a01dc41140ef81de2f3c8c680ef179e4ae402a86830592114495f81ab03ce1c1416182bf0366042c01b8fb921be0cac73486b104021aec58f846716e2082416c88b90312092c4ca820484132dc458f823f21ea3afc102c79707e2154c8be8afc840303bc5e781ab00261a0c0f392b905921c1481041ab835603bc5e792b900aa1a0c0f88d071e8e38cc8d182011c9e0fd2100c2c9214600620d5c0ef179e0b240c8d2bf02d503be0c880ef04021fbc3a787e50e6206ac50a8a8324ee0b8c169821b1506236c3e88bcc8403013434984bb1ca60d72077c04d257e03bc1008693177612ec0b590a112f20d741548c6684031fbc3a781ab032228544ce8a8304fa28ba077c4510356128c0c8804d0ce228544ce8a8304fa03bc30385430c7e08dc28a851f16ba2e642588b86835708045ae804d0356080410284510a860824302883f1e022672104c65d242220fc4ce8605117908160f68bba840306ac228883f142a07b45dd81910ce208043f287ef0e9e443c1fe8bc9179a17e42d8803f13261f0a100c04d0d26004c1ae41ab804a01340f68bbb120a2d744288103170d06462288aec81ff080445f804d01fe181c0d587e50f560642100c201117e03fc0778607045224a4757899d0d0e08144ae85d9136a264c24a856f08450816731800e8403181c11489eb052e480c026863f138217620d5cd670d25064629981310b1a0cd48a340ff8452160c45f868901fe0516163932f11e503fe45f80ff0452048e00c85d881ff013428b840c81df05c414b804d05be181c11485830c7e145c28a851b01de003c09180ff1bd1048e28b850d052e013432e868f0fca1eac2c6833520a103be16f8607052e013431f851b0a2a145c75780ef0d1e03fe33b8743070903be28d85170c0e1f943f787ab0e9e161c2b780ef1d8e253c4958ade81df145c151892b13fd028e80384d72122040c048801308ba028c79a80ee8147)))) (q (q (q (ReplayFast.packedGroup 6 0x197c0368b9100ea2c3c0f68091172a2dcc28b80b3097e2b6c3498ebb156e1f92019c9fd00662e542ed80c0810707ac6e4403380da2e443388075161e21cc0f681ef03d229bc0418ba1021e00cc9248b9f009217f434787e526e203744c6408383da29bc0368b9113fa01d458785e10c0609fc5db8445168e494c5cc8efb173d01b64fe831f01062e840478adb050a421c3f287ef0e621d3c03681ed14de4d6c05ec4730fa101b604789fd01062e842f08adb050a0c7c84387eb0e520864036868b00ea2c3c5ca80e920822dcc19a84e30795023e047808d1555023e06f8b9510e60b1c0b5408393fa01445ca85db018501d603a8b95010627f45d185e501ee02f203ac9fd01062e8c2f280f70d261fac394838b11ee01d400781ed15b64a4c53740838716003c041810b03da29bc047809a82172e544008adb01662dcc72a80b583ca072a041c9fd1de627f45cc8121010602d455581f5172a2e842ff81b8816b2e541658adb01662dcc00980b481071ae404189fd173217441c5810a81072e640908b950ae204440418a6e822303dc3078615174204445a34083973204845ca857113fa174407b838b1f561ec43b18125174218345a383390f460ed45c8836f0106137c1b1913d03f504967d587b30e564212090c38b001e04840f680b4824327f447b8075173217441c586b90c16042e89e810b055a3b0a085d18d155503de47b84cf09962e8c0f28b90816702cc074c0e9174502ce4fe80b308de160c0858b0f0676177407b898d161e1ae447b807516f60d8c89e8c4a8217396c05940f7816627f419d80f702161dfc3d79155173d042e25d833b263623da07bc5dd0d723ce472e8b99155615c40fa85890f661cac779821681d3037c5c888bf009a12fc05ec0bd0d25037e45f804d01870c7c060c68f017b1f943d59135173d02ce2378ba101662e8c4fe80bd0d5a145c18f90870fde1d3c88740bd974227f414280b31746174c2ff80c1168e02f44c682dd0e9228ba060cba101662e8c2e986ff067a0e1481f8b9e817b2e844fe828501662e8c2e985ff11ee131c34987cf0fde0cd43a79127180629ba059d249174227f414285ff016602f44c640b3816611bc06085170d7621ba060cba113fa175c5cf8845016614d45cf8573174227f42eb82850bfe0b6c53781eb11a6261c2c287b30e9e0c0417181f71f4902f616e8bcb0e8e28ba059cb4723e22e842ff80b3161e17544fe82850bc61f5c26290c0816b026c53740b3974227f42eb8285168e0cf42ff8d4d1ff211145c883d30de1026e56d8ba103ca072c16d89fd04fa079418187470f56180c04d8b730a2e19d4055d2490f85026e4fe813109b614cc24980bd066a026c5ca408f95b627f479c81e509b649245cf851716e617f4278408d93fa0ab40478ba3215e02340fa8b98811f003c4fe82ad05e62e540f681ef14de023c0558f891732173c47b80b317420df402887bb168e2e449128bdd016a18246f684cd211a32843f5822d042902ce13f8ec926a102ae15682f3172a07a44a2800e811f0ab41798b95001e27f40f981f506ee2e62046c2cd215e013a045c08b041a084c6a8408b91da35b2044c1f5119d005e413805117a1002e95f800b025624e400b400b86aa07bc0f4801b0016260200bc12b05fa04cc7d08355212e136486780171bdd021e33a8f4e80cf0b6c0e6406585be0732023c51113c901162eb833d25da1f5c09b40039116011c00180490089011e4458003008e0bec03f80490116023c04480650f821f143f3876f0f2605ec349887d0cbe19e425d8887010e21840338ddb111e21c45a9838f10f1021e25d800324a6074c42984c310d10196001804705f601fc0478089011a01942fb887d0be219740bd87e50e62049405540658166221c032888f10fa019e001804705f601fc3438049011e022404685770c52019c4978d59199208fc7d740678006011c17d807f010e18849444065911e000c02382fb00fe02cc44380870116023c04680670ade1974332817b0fca1e3443e874500a2019428b861909ee3ffc2f785fd0c4207b441540678166221c047808d0be6186443e80658c1a000c02382fb00fe1a1c0438577252201946cc8e9100ce22b432740b3811e02342ba85f110fa17f4055c1ed106d01de2fb92a280cf000c024808f011a38a46ac4047808e000c0248076808f21f4023888f00ce211a023c003008e02ac3478049000502ae0238635015619dc42382eb265a0b1c06440ab800620f44119351111d01de022888a808f211c3f287ab0ef61efc02380ab111e02cc39d887d1f5a000c1798ebb02324cb4026885d0c0a057c03b901310ca07c4443845f246102ce05980bba386096c75d40b380060bcc43e40ab911e019e00181ef03d207b4044808d0d82182c3dd90eb009242a4656405ba02a22bc7d74047908e016c00182f310fa07b441b87e50e62180c023882280b71f94398884700ce08a402d4067908e1f943d580670bfe1efc7d6882f00ef000c02680870116023c044932d058e3aec0f390130b0e221c2b786870cde01dc68d8cb90312377203bc6871f9e3a3c01b40678fca1cc443e81ed106e016e044808d0c06011c11a82df168a205a023c089011a08c2022d1351ffa3eb2001c077108e000c02288368007208c00182dd01160224046827d008e08cc354817d0e2e) (ReplayFast.packedGroup 6 0xe0401d84bb002a3dd202ec04d10d60e0401d8693097600540f58c4f03ce254201dc04d0d2612ec0bd86790d16017401d817b0cba01343498071011601cc01987fb0a222b545348f6124a6193421189f280e7013434987ff1ec101c6026869300e2131c04b4071811601c4047807301062e3204bc08b00e2023c039890f0107180c041408f80760134349807105b60b92045c17b0cf201341ae8692810700ec039817b0cb6197402686930046010c1c087db0c323664173864c80e301347d1869280bb12f412888c101aa03fc935807080770174163804d0d263d8404181c300763c3a041d2bf009a05ec33c869306ba3d8425d9015044207140de8ebf057101ce0118061009a1a4c25d817b0cf219dc07780510fba1c941c091a91c420dac22e8015150901860bd8679009a1a4c0308ba9099a2412030c04d0d2612ec03080d50045018602e8013009a1a4c25d817b0cf201c4264807300c22a0c07f8bba80e32e9c07f8a7680c311743b583811e12050400a814900c2036483c855280c311741fb904f2389017602686170d2501662d888b70fb9000e00186ec80ab000c3794043818e3a2451f8285136500b678e80188047008c16480428047008c4e1802c8087016401189d9165600b42eb8191163900b602c80550d16010c01680590046015459588df13b220ec02e81ed163a17fc030828512da28bc03a81010e8e143428a8b0b0f5616cc01940618046017e0078ac680bb0aa40168055227a008c02c8b2b11be2764007892d053e067c6188cdf02a61a4c3f7874f221e2b1a016c023001e2b1c02a868b00b200b4021c001055500b602a868b00b202fc00182a90046276402c8b2b050a0154345913d005a14bc46f82ad1862010c66f805d00e20acc15b8153041e34c4349808b04ba1fac2b585651ad61b4435b8d710bea068c20e864106e61bca02ac08300aa008c5964055a27a0164011800f059210d495c806100aa049c95d81e70a7611ec02f85b88107023c011808312d5023e0118171165a020e1648435131501d62ff8673050a066202cc0231076003c8c68059010607b458e808f040e01d42d88d6912c6025c562896b1602075c16e8e18812f023c2d880231606008c46f8059010607b458e8075011e16c46b4800f012e081c4b188510c0a2afc16e89b4812f2584428895e811f01644c5407380e62c72041c00f00b200bc8c6802313b2003c58e8b2d14962c9c2b98423158d016601189d9231a491c02c913d00ea00b444088db163a237c041833f05a5020e46d8cd505520b4c78e82b30976235203ac023231a270a02cd24700b2220446d8f0b025a0aac15882d280b3008c8c69247163a01d495f805903b607ac0418131038d020e89e802d0b861a1c02692bf00b2008c46f9035097a020c15591270eb60adc0eb8c49029a340a041c687206a0aa447888a280eb008c596807381fe292a030c29f033e357a02fc023005a463442c402d8046237c4ec800f00b200b472984bc80b313ac344845d00261c8c42a8778805b31846c782a911a20abc15b916b21ea0f5c0454023805a008c1c84057801e491c017c051039500b6344802d0b2219bc01692bf04c900b60178059252a008c0168f4702ca0762016d035005a079c04188ca805f01640178f51005e008c0098059028207c2016c059005a373c0f8853104ed00be95f85911ec5008e011868900ae017c0178227245202a408a81630cde16440b7405fa57e0c8402f81df219d017e0188021014e2cc202bc3210d12015c069838903ce004c017805f0e42217a02bc68900ae038c17b91a302d2088c0174057a57e1a24007806105b2015c0f38fb9022a058c333405785b20c8495f8057021a3a6a030d2bf0442039c3448223005e017c0f683871195017e95f808303da217a017d2bf1f71008e02f8035005e008c1968e9480bf44f404d8075011e4afc164868900c2033c0698389092e12649cf8f790e42017c27587230026415471e816f20d1017e2b782b1001e034c06884bb05664afc16482ad200e39f405980bf0002282c48a81fd0ad615a479786b70bea017c48880a118ba1074039405f80be025c41a87e50fce265c43b80a10eb902ce19f864e80c3023c00792bf1bb210cc218841705ea026c03a82b305620b24156838700c203bc4f180b309d6004c2d0829d0c9e031403991490ba21102059c9e3001e030403980010c9e050c35f8bfb0d6d01ce03980b3184503062e485d10b86014450f40b3800607f46028c650342041412f86cb01ea0cfc618407380060ec41d280f303fa35246d580a119c6068412f840e80c3032c21984310856105c156838701de278c03980611b46166c6d2407398be166c62e4061875607f46df8db7034201846ad82d11a4a042487286c921d10186001825f00c207542f4821f0e5e1cb438f86ed00e639d2047c6890136128424b82c5011e0e2407281e2813744f41d1408f89424e7c2d49362811b25442bb81f080eb44f437b406d8b96271a019c033174601b41658adb00662e8c03686830592402c17d809b14de07b45ca801301662dca036c06d14de2aac0468adb00ea2c3c0478b95016602445b9408f82ea01b6555808d00662e8c03a8b0f1cb6026a019c06d00ea2c3c43980330cf619e45558b99011e29bc07f8b95167a0ddc13285ac811f00cc33d8aab009a)) (q (ReplayFast.packedGroup 6 0xef450a404d802a1fac368804d13661f5450d406b80aa01ac5028051141d01ae502806b017b0154042c1ed141d01ae0248055141e020c50f88bb06be26cc4f98603098e1a4c3f281c312520b7c0354073941e015605f88bf009a00543f287ab226a02f4039846100aa223416387b880e722fc0398605009a00543f287ab226a161c2b790131ffe2f22039c8bf00e62d8c00a87e50f5602142e99134810b031405e807300aa0334042802b159d021605e80cd018a01cc0428acc819b01cc14b804d002a1f943d5913516be01cc02a80c50b4a2b3a062c2fb017f01cc05e8583003a015205ec8bf009a00543f287ab226a01cc05e80d516c502f6026801509521f9205bc7ff006501ce45f80550106398c039807d116a3aec05b85b1039502de45f80730106398c02a804d00fa22d475d8543002a1f943d591350fce185471d80bd006501f61a1912680e722fc00a87e50f56013489a88bf00fa020c02a80150fce00940f38073017e16c405b8033249202f64d18515017902fe45f80730106398c00a87e50ef61f9c05f803f0066268c485861719022e2a05fc0831cc6145c02a868b0d8a31cc92489a3017b2f4c0628af080e74cb403940b7921200dc0b69046812f079c469803680fb00543f287ab009a44d444640638a1e12fc031405580fa2a2403e805505e600543f287ab009a181c07f80832026163419a87dd179101f602a82f3002a1f943d5804d226901a6282803280bf19ec516405580be22fc00a87ef0e9e1fb43d287e5009a0ab407f80d90ce201a406680191276231c51c882d14e20bfc18184cd0fd2158412981a31e3e0152034c05f0032145c07388bf002a1f943d5804d226a25c202fc0d90b0619c402f8b890066012403f8027002a22243f287e70f56194406f8ef7226a2cda02fc297002a1f943d5804d0b06017c2d5865080bf025c01986a3052e00543f2877b01b2160c3388069017e1f0c302805f06da24c4640833080d3025c01986a3052e00543f2877b01b2160c33880bd0a2a16c4034818b052a02dc03e8a64817b025c2d88033052e0364244803b01be080c05e861e812f0a5c00a87e50f5601342c19297208e15bc0ac809701d200fc53c858681df19c43e1865b0cc61a8448d85bb0eca242a074c297002a1f9438a87ab009a160c2c386a90c0a0db41bf833100be047409a40e79cc6020a04bc45f0a560a5c2c180970d0e00543f287ab009a020c077839b212d02f600a87ef0e9e1f943988ad5017a0a2a06fc4ed0a2200ea06cc5d9117e1aac75780ef002a1f943d5804d0b1a0cd4041838100323afc26e83c281ab181480e40038e16000a069c4e9222103467318001801e008c0008b2e819f411c2a389db01973e0413c40c9800a201a022c00f008a30e2063c0311fa503163398de28157003c055853511a6079c34b40ab9e4a02ac007837b06a60312055c033134e003c7318b8f144207b45e38911053632043bf87af0b4a02aa062c00f0a4e185497e87008187003c155819b208503066bd8d7509de346205fc5150a2225ba059c85b010502ae5eb88c917a9029e16f8a7e814319b474a409b811a218a04bd1ff1e8d023e09884e702ba118c08d408b8b9200b2008c91d002101ce163845105d61a1c06440678c16494c1a8834b130a13f4847405f8c9225ca027c00b004501162948615015e0f741a18412805b022c0078ac7009e01cc016805f00ce2c740228f39118612ec26d8b270066382c58589330ab501160338b1d00be2764589804f00e619fc59585ff011e39540f58b0b1ea201148938b02811f27640338b1d16560a14339805f00e620ec52582db1caa145c4f2406780be0bec039883b00c239540f68b2b0a2e2c2c525819f0cea0b6c4f2405f85f6072a027cb2300ce013c593802d00e6003c56380231caa201c4ec8a9d11be2c2c0198ff5007a11645898b2b0982018435c8b7b163a2074581404f92da013c16e805e809f2c9c2ba804f1076023c58e85f913622762047c1ed00cf01cc03380611656017c525828105b60bec0278597107618ac42c89d90b9625fc14f8be880cf27640278b1d00be20ec0338a4a809f165c01189d9153a07d4011850d005a01cc02786b71fe61a5428b8b131ca6310a016c0730d6a023c5959159005a025c581402d805a2c8c04d89d9011e2cac039918d00c22c74007883b0142019c548409b811e2cac3078a4a812f023c595860f0d6a01cc8ac80610a3a148404b809b014206d452140a193b201cc0478b2b00c22c746e1805e813700b40398b051caa259a04bc08f165601cc8c68a971caa250a016c073011e2cac0308b1d0c1e003c79c84bb005a4634381867f1e72183c35a9159231a3b1484083e312a619b42bf9069044e064c28284990b6d023e0398097001e2b1c011870313b21ac42fa883b011e3c9c58e84db03ca2c2c28b8b1300ea01144b680fb1605025e4ec800f158e008c54e8b23007a2c9a047c6b1074e19fc2bb939f21fd022e0f280728107003c011807e80e7008c4e78b2c80e31a8c27940698d4614543e140618d723ca4007918d00c207b403490f3239101a679c8577273e1e72030c60b0d72195202ec01500d1015607a841d00a900ee00a87e50ce202aa00ac17b0cf203bc00a8061181a1174011873f028e26da00ac08b004648ac026869300ba131c40a804d0d26) (ReplayFast.packedGroup 6 0x17e0018a8a80bb000c57b405580062f5a026c00316d1012e0018bb48093000c5c740458006269a01fc003139100ee0018bd4804f000c0138e83178d00ae0018abc8037000c547401588be00ca001c01b000607b400180150166000c00a89cf05fa000c00a89cf06aa07bc0f492bf1b9216745ed4015802a006c00182730105005600181ed003600ac28b8049009a006400a805d0fca1f9c02586a7007600fc4c7403b80321a9c024805d0fca19c4022804900ba1f9c00c803a8097145c338805f0032145c02486a501dd01164d28bb302fe2a3201fca890ce21d7c4d1403b90c619c401d8a830ebe267201dc07d0e1900560158019002a006c001860b139e01ac7e38537257e018a00dc0150006012c041401580fe00543f2802b0006012433881ed03de07a401d85f50d6a18443058593133e01540218d5f17ce0aa43e1813f0036145a01dc07f000607b4015803f0a1a011401d9241024601ca01dc003008a14340f6807f002a1f94398867114aa015401d87c30a521a8448d8043151205e45b14055800607b40158122808b14340f6808300fe00543f286710a6a149c033924914ae17643e1403f800607b4041868b005600fc02a80670089017e52b87c280ab00fc00181e903de07b4041802b00aa017c2ec81ed00fe4904039c1ed010600543f286710f8600ec9c880638152043a02fc13f00e5015634580458d8a1ada01fc00323ee00ae0018051005618440228a57007e020c929835103a202640e1807f0086005402f87e50e62188c03d8af4807f01140158003010607bc02a402b805600fc348808280bf2a245468efb150500ae01f852300fe020c2a3802b201100fe00181ed0066000c028803f002a018c3f288391512296c54687bf079e42e41948a82807f00fc02f40638006014403182db0102270457a408180c60b6c026805f04fe070c03dc00315e221240f781e91df6023457640638006017c920803b01661fea02fd2410066018c4bb803b006625dc0318003248249240288049009a017c3388e7b0cf62aec4a5893f1545017e02f85df1cf5018e019800300a201342ec808303de07a403192bf124a026c4a288ff00f60b7c4d1899d134a01f630d833680f723348b7894080c7000c1af808280ab18441a891e503a101160f6800380aa000c4cc807b00c6011402a9029009213ec03e809307d6398c04085bd0059024e292805510fe475c3a19201055241543448f0b035a2eea03ec04500aa29fc5e0806308ba000c8148671006601f405c8b5b13aa02741e7808307ce32e426c82a90276123a03ec09300f6018c0228e6300fa273a049c06308ba011400180550a1a145401980951692475c26b8092812b039c031408196b612c45d3407d802a1f9c02a90290ce213ec39e407b808a000c02a807a80c70114001805500c601ee053899880c7012402a806300f640a402a892080f7000c02a8adc80df2f841e24063808a015427d40458006018c041804d008a01bc00a87e50ef601545c289991206193464080330ffe079c2c0406f80aa018c5c2804d000601144cc8049139e01fc55a86c30cf6240c326868d0fca1dec640803318e6033a031c003009a011402a887f0102020a022c0450122020a022c05513322e9c28d8bc1009219c45c284bf0d261f943f6877b0f7e1e940228b5b03fe4dec6b18903023a4c6c4f087cd08ea0fb45e2866512f617aa022c04900aa2e9c5c28083071626641f58903097e1a4c3f687a50e0e1f943bd851b00aa1fa4640811d263627840ab815508ea107403781a108b60d042a287950ea500ae06589068007000c02a802b009a2d145e2807b00aa070c5d380450066018c0818b8480c7015455a93510fca12fc031807c808b015455a935103862e9c43f8139170a12fc022807d90422d6a022d3850626011203dc02b00aa2f145e0887f00062d140e180830092005475d932d058e40e43f287eb0162079c08c812718722e1428b877b0f7e1b4483f847900fa00cc5ad902b12d22eea001c055009a01fc00a87ef0e9e000c53f8ec715d5000e01580030c2a13e404181eb0a6a449c1a18096800700ac026800300aa21fc064400380fe00543f586d100aa01240018ba716b62bac09b8bc4800700cc04181710a5e234c0ae8b5700fe00543f586d10fca1e343bd8055009221ec5e08b5b15d62e143268bc5079e0a143218b6b20fe052c320841d088e0674083815b0c3a000a015c02b0a5e18b403d877d006501ee01586bf16f601545ad852f0c5a29fc3f185f5205219c4276851300f600543f380bb25022baa03dc02b007f070c03f402b82e201548148049003208a430780bd007e01ec03f82fb1f8e00ac2948033156a2f045ad8b850cf617ec25f85e71c9a1f943bd878d1bbe036c5b581070a7a056c170871080f7006405e803f012a4afc03d80c9006502563078fc7030e470a03dc0150fda1e943f2878d0ef64afc02a8bc116b6020c0f581030d1202c44818b8520fe15745b581190a72056415580951c660b5402980a105660c1a01fc055239600fc03f8033002a1f94031807b170902f602a8ba68163015425d8e5311f1013605e804d0aaa006402486710b8e286c4d989290bfa05fc16f8fd10fca19ec00a89ba80d7019c4e7404d80d6013450240738a2e02c41aa801a809b01fc03989cb0106014450f81ed009a))) (q (q (ReplayFast.packedGroup 6 0x4c03d861106b62ddc9728083042236046be802d1b15020e03d835b00164df401a808a80f704c401a80b300161174046834d090e0aa4041809100f6043439080a081234afc852408d8016401c4c540838552041c04b8d8a80f733f46c481511d5a30da032c00b03f100c60188e3303ba336c99e400b8016019400980911cee2e72032c0350122000c26c80a91ca60194353804e80cb00d403f84d91ca602f400180a90ae2398c0488083129200d426c8e53017a000c05485710ce6398c048808308ba122c7ee80df02321a8c35782ef0e3217144cd80a70301013e05e806300360194022404799b64cf416c4035808e1a0422e80f1026600d40488f46806b013c26d80130d0203c40cb845d00f60c8401a8f3c809f013c03dc0eb24a9013e3408ec101e1011e07889750d02136c009845d026604ac0cb89df0cdd00d60718e8525bd004e02786890026117401a81331e8d00d6344801308ba008c3bc857a806707b400d40298d6a0072013c01d001a4afc01380190d6a1ac401482d505ea152a014c027002207bc95f800d003a006435a86b102c638ac056854a804f003400c81c3002207bc006801d004e00640dd90030b26163c0d781e901de039406e80ff050d007603e8055001a006453d805d003a01ec02485110cea1a8c01980350d5e011c0144035801a006453d8035005101f600687e280f74afc00881ef0dea013c005834d03d2003c15d404785021d3c39a924c806b0b6c02e40118022011c01386b10052000c3038673001a018c026807f023e12ec01a81c30a263edc02e404780f601341b08055005229ec02e828105b6007435180030ce60344023804880f70074289836100aa00a453d805d05020b6c35180030ce62792029c0ef0f1e0b6201ac0ef0a5e4afc16a82d904da3cbc07a856c80670034058808c804f1ac400680268053003400d401d81de003471840118032003601d800d003a070c00882d101de05840ac81ed000600cc8128359006a028c0144035803a220402a403383da000c006816301de056400e8881257e0454019802900a900460068163002200cc00e81c30fc2004600680ef02b2007444092bf03da000c169803b043615cc008811500fa1f143c98ddb0099004622c8048801b0b5400e800d0022159c6f04011803a003401a81ed000600ec2b9853900f64afc00882d90436088c03e8dc90f8a01243c980db0099004600e80350a5e234c00840358a5e1732008c01d110207b40e1800d036e01ec0018011200600ec2b989b705b202a410d807d0f82015404d87ad0b7d004600e81c30145003600e92bf110207b400680a5025e02bc0608053006a004400040c18a5e00c40948011018d02be29780af032a38cc0948fa4814b007495f8881022a07b4001809b03da01ec00182d9043600ec2b9807d0f821eb481b407d81ae0132006c01d03760b6410d866d0cd601ec00e8881038607b480180e701d20034192846100fa000c04d80c1056216d203ec07d0006020405287a90136248a006c01d257e0b64111823f0a5e0032074c32f01f5039e16c852f0c2a02bc4098a1303a101ee00e92bf0a5e07ac46982d900a6088407480f901ee3cba019c15d0045007603d801d006600140fb82d502c607ac4a64033804a007408580fd01ce033c07c803321024a9207ec025009a015402581ed000600ec2b981ed0006018c05985d701fa040c024410b81de0564012804d03da000c085803a80530134024809b0051042e081804905363b7a00ec121003a039c07780a903da000c1f5812300aa046c01d8081023a07841e6810b0135048e00282d4803b00ec00e8121804a013200ec1ed00060fac1e7811d0b4a001400e80a9009211641f5809b0bf20b540318159110a3bfa08ec003015215c402a811b0102281c730411b80aa111402540b18bea47f40584115815e14d430a88d303d6079c01b8d0d000104460f68a0701a602043158d95055233ba069c111001e034c024800f01a6070c059811d0089044608c90908117022c5058577015101a606f806882130424031410b802a03e2045c08b0216287a083cd8b227a30ec0838ebc80531164014402d871a00b2086c3ad0059042e2e8802c821317740164107875e00b2082c4ed0a6d0406276855281ff13b41f240fb89da0f9a019c507006503e6285803281ef0f7c01940f58a9200ca079c16d006503be0b3803281d311ac01940e78a5200ca06fc525006503662918032819f119401940cd8c0a069a004c4190011032e36090648193175c09e40c58a26195a03cc96500f2227a05fc11d016502f606480bf017a12c406240c9808a148402640c58066145402240bf808a147c02440bd8096146c02240bb8096017444f80448173189c32540058b4a00140d482911105001600285a50c4a3a940d4860f039e03e412582a905a245cc93340059d4a16940e58ea5035216940e790f501f2079c83b85a5168607b415581eb000a4c5c47e83e50d1231ac1f8804c8007000c5e340ab800602aa00bc003002d02ce0018910814b000c05240b180060722054c003179d029e00188b08143000c3e9409b800620c204cc0030621025e0018348812b000c0eb4093800606fa046c0031c25020e0018a588103000c3a0407f80064a9a03ec0030d9d01ee001889880e7000c449406b80062bca031c0031441) (ReplayFast.packedGroup 5 0x30a001c0010d020cac0f2800f257e000c7ba80058032072a001c00100060aa40f28023001e1504234811702c6072a001c001001e4afc155868103ca1a74195849711f6049c0e540018016005c03180490022013400281ed0006175c31a80090a3a0cf406a87b10f02000408d800d07f60114009817700350006000800f000a18d40698111019a116405b401181560002002c0550002169400b40018002001400a400180020016002801080370a6c23c4011802216c400d807f00ba145c004804909e2018a008c0110132018c00d8045005e013404e805d04fa01240048003013625f42c587350cc2021a008c02900fa0044358909e8013002400185f90075005600e804e801300ec2fe8032800b0074010802b03da000c01d85730bf201fc00282d70ce6003405e8229008a017400f804b004e1abc00a871905a60b540f5821b0446056407980371fb2259463c8319079a0104004855f00d100ae06c862c804f012c024805d001a01140f68003007617e403f8673017e01e2010c02702b200ec00e800503da000c169821b004200ac02685f9018900ae006801e8043003400f801d0b6207b40018673004e056400680bd007617e400282d3043615cc7ec802107a201fc2d783eb0452012c05e80710d5e1c6429e804500ba01cc05d8c7912ca491413080ec804311640104027824600760f6800d017a000c02e8045003a015200fc04505ba017200ec07f00ea018a00bc017002200743058001804e000200bc00b002e007c054804f08a201540408039017a0124022801b00c600ac33a806d0b9607d43ec89ab0f6e19842d140218016012200fc017003e15dc9608721019e011c61583770001007e00b80bd0016000c73e8093007601fc01080990fbe1f0c00f87af0e8e006c4648c15007d0086018802d0042006a018c4690062033a016c6851e8d008600580170006003c1c08685028a01fc010922903621374059804900aa0114031829b0191007e50f805f1d9a01aa00bc00b003e01442d8801700ae00d401680a880af000c05e800f012a026400940319c6200c4113933c803f007c027c00b0076018c02785fd0035013e04c807f0092011400d805d179609ea016c07f009e000a00fc07f257e003c360802d0006007c02780a8803f003c360802d00b6002c342801f116e003c1c090810d0a224473b806e803f1b0430691290172032c456801e806b1a140058058805b002c028909f00ce041471880f3021d004e01d807f013d002e0058035005a000c084800b006a004c02b800f059e041a02bc0350016004c0078211262e072a016c0350016004c10882ab0016015c01a80650016)) (q (ReplayFast.packedGroup 4 0x2c007802b1709003e005851700562e9c53f84c10c060b6c014800e80570014013c5d70033002466f4011802e47dc0084001802e004400c8017005600e4008802700264afc7f381eb0066061c50e81630002244a007cbe317ca4912006c00f001900e6007916a806f003c1524035801e0382019c00f208500c600782f8805f003c954402d801e1502000cffb000100ae00790f48053138400040278cfe0002012c6b90001008e007829e8043003c575401f801e2b9200ecf290001006e0078042802b003c0098702800f003c0034005800200143598f290005001600780011396005c0028a0f00c2287c00d89b305b630543a380151caa27cc28b867500ee286a00dc085000b00144f4801b004a005200dc001001e005c00289e90016145c2c189cb1366456450f8c150e8e044c3518053039500160078017000a000450d8017140a146445d80031ff6287c2228015011e27cc260856111d61e7a004c2a90011005e0f28000802b00040f280108027000416480088023072c007d113000100260048002801b235c142890e8013294c00040038002000c00780b4800700040078003004615040f286810012119c25c92b7200603bc87a81008013008c0078541257e00340f580091d3611a4967400985520022006c7f50001002600080231caa) (q (ReplayFast.packedGroup 2 0xa446a4007802a001c2aa8005001607ac01b8e090011001e00280070002004c00b8ba91562007c01e8bae800f004c00a8a1f1d7e00240038030801300245fe400f806a005c017400b8036008c00c800b00222f140058a1f0b8a00045e6400b802e00440058023000a008400d80268017008c00180110036) (ReplayFast.packedGroup 1 0x600740128015001e000400288bb0026243c482800d0b9602246984005800a001c08c801300060054016800f1d7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29395 : (runProg 6 (evenMask 217) (s29395,get4 s29395 0) p29395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h80 h82 h84 h90 h93 h94 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,(R Z5175 u84 84),Z961,Z961⟩,⟨Z1957,Z6741,Z1957,Z1957⟩,(R u62 Z2786 62)⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4698,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1197,Z5304,Z1197,Z1197⟩,⟨Z2171,(R Z6899 u116 116),Z2171,Z2171⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4891 u76 76),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5661,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2336,(R Z7267 u104 104),Z2336,Z2336⟩,Z3427⟩,⟨⟨(R Z678 u16 16),Z5018,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u107 Z1799 107),Z5776,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2556 u117 117),(R (R Z7752 u28 28) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1051 93),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1990 7),Z6814,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2848⟩,⟨⟨Z269,(R Z4740 u76 76),Z269,Z269⟩,⟨(R Z1231 u84 84),Z5458,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u107 Z2224 107),(R Z6969 u116 116),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z462,(R Z4915 u84 84),Z462,Z462⟩,⟨(R u65 Z1689 65),Z5700,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2368 62),(R Z7383 u104 104),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3503⟩,⟨⟨(R u7 Z723 7),(R Z5052 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1829,(R (R Z5836 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2633,(R Z7808 u104 104),Z2633,Z2633⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4423,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1109 82),Z5247,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2041,(R Z6854 u116 116),Z2041,Z2041⟩,(R Z2900 u64 64)⟩,⟨⟨(R u7 Z308 7),(R Z4774 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1390 u89 89),Z5591,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2255,(R Z7011 u104 104),Z2255,Z2255⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z518 u43 43),(R (R Z4936 u63 63) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1735,(R Z5728 u117 117),Z1735,Z1735⟩,⟨(R Z2425 u63 63),(R (R Z7595 u28 28) u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3610⟩,⟨⟨(R u80 Z799 80),(R Z5120 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2668,(R Z7851 u116 116),Z2668,Z2668⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4551 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),Z5271,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R Z6879 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z330 71),(R Z4851 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1521 u26 26) u29 29),Z5635,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨(R u107 Z2276 107),Z7148,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3372⟩,⟨⟨(R u93 Z628 93),Z4992,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1758,(R Z5748 u117 117),Z1758,Z1758⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7703 u116 116),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3651⟩,⟨⟨(R u65 Z849 65),(R Z5143 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,(R Z6513 u104 104),Z1919,Z1919⟩,Z2684,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3979 u76 76) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R (R Z5179 u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1969,Z6753,Z1969,Z1969⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1205,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1205,Z1205⟩,⟨Z2180,Z6911,Z2180,Z2180⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4899 u76 76) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1639,Z5670,Z1639,Z1639⟩,⟨(R Z2345 u125 125),(R Z7276 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3441⟩,⟨⟨Z683,(R Z5032 u117 117),Z683,Z683⟩,⟨Z1814,(R Z5784 u117 117),Z1814,Z1814⟩,⟨(R Z2584 u18 18),(R (R Z7759 u28 28) u104 104),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4207,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5218 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6830,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2858⟩,⟨⟨Z289,(R Z4748 u76 76),Z289,Z289⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5486,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u107 Z2232 107),(R Z6977 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u62 Z3191 62)⟩,⟨⟨Z473,(R (R (R Z4920 u63 63) u84 84) u127 127),Z473,Z473⟩,⟨(R u65 Z1698 65),Z5705,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2384 126),(R Z7568 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3512⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5058 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1833,(R (R Z5846 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2655,(R Z7815 u116 116),Z2655,Z2655⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4468 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1121 82),(R Z5254 u117 117),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2047,Z6859,Z2047,Z2047⟩,Z2913⟩,⟨⟨(R u7 Z317 7),(R Z4781 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1424 90),Z5601,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2259,(R Z7025 u116 116),Z2259,Z2259⟩,Z3319⟩,⟨⟨(R u107 Z538 107),Z4960,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1743,Z5732,Z1743,Z1743⟩,⟨Z2429,(R Z7610 u116 116),Z2429,Z2429⟩,Z3616⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5125 u84 84),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z2672,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4587 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5276 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6885,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z334,(R Z4857 u76 76),Z334,Z334⟩,⟨(R (R Z1579 u29 29) u63 63),Z5640,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2285,(R (R Z7165 u104 104) u116 116),Z2285,Z2285⟩,Z3380⟩,⟨⟨(R u93 Z637 93),Z4999,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1762,(R (R Z5752 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u80 Z2493 80),(R Z7723 u104 104),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3671⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R Z1923 u117 117),Z6529,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2735,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4024 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z980,(R Z5184 u84 84),Z980,Z980⟩,⟨(R Z1974 u104 104),Z6763,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4728 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1212,Z5431,Z1212,Z1212⟩,⟨(R Z2187 u122 122),Z6924,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u80 Z1649 80),Z5691,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u62 Z2354 62),Z7335,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3447⟩,⟨⟨(R u80 Z691 80),(R Z5038 u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1821,(R (R Z5822 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u82 Z2596 82),(R Z7765 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4244,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1099 u18 18),Z5236,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u71 Z2021 71),(R Z6837 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2876 u127 127)⟩,⟨⟨Z294,(R (R Z4756 u76 76) u84 84),Z294,Z294⟩,⟨Z1372,(R (R Z5493 u63 63) u127 127),Z1372,Z1372⟩,⟨(R u107 Z2237 107),Z6985,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u90 Z485 90),Z4927,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1704 65),Z5710,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2391 126),(R Z7586 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3528⟩,⟨⟨(R u71 Z746 71),(R Z5071 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1837,Z5850,Z1837,Z1837⟩,⟨Z2659,(R (R Z7825 u104 104) u116 116),Z2659,Z2659⟩,Z3782⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4510 u63 63) u127 127),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1135 7),Z5261,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2054,(R Z6864 u104 104),Z2054,Z2054⟩,(R Z2928 u104 104)⟩,⟨⟨(R u71 Z321 71),(R Z4827 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1487 93),Z5611,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2264 u43 43),Z7056,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3335⟩,⟨⟨Z555,Z4984,Z555,Z555⟩,⟨Z1750,Z5736,Z1750,Z1750⟩,⟨(R u107 Z2440 107),(R Z7628 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3620⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5132 u84 84),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1885,(R Z5869 u117 117),Z1885,Z1885⟩,Z2676,Z3824⟩⟩,⟨⟨⟨Z158,(R (R Z4647 u63 63) u127 127),Z158,Z158⟩,⟨(R u71 Z1172 71),(R Z5294 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R Z6891 u28 28),Z2151,Z2151⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z340 7),(R (R Z4864 u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1584,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1584,Z1584⟩,⟨Z2316,(R Z7217 u28 28),Z2316,Z2316⟩,Z3386⟩,⟨⟨Z652,Z5005,Z652,Z652⟩,⟨(R Z1787 u43 43),Z5766,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2509 57),(R Z7730 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3689⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5154 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1931,Z6720,Z1931,Z1931⟩,Z2744,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4102,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z996 u18 18) u28 28),(R (R Z5188 u84 84) u117 117),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u7 Z1981 7),(R Z6808 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2825⟩,⟨⟨Z247,(R (R Z4732 u63 63) u127 127),Z247,Z247⟩,⟨Z1224,Z5447,Z1224,Z1224⟩,⟨(R u107 Z2220 107),(R Z6961 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨Z440,(R Z4910 u84 84),Z440,Z440⟩,⟨Z1659,Z5695,Z1659,Z1659⟩,⟨(R u62 Z2362 62),(R Z7354 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3458⟩,⟨⟨(R u7 Z716 7),(R (R Z5046 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,(R (R Z5831 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2619,(R Z7780 u116 116),Z2619,Z2619⟩,Z3756⟩⟩,⟨⟨⟨Z35,(R (R Z4252 u63 63) u127 127),Z35,Z35⟩,⟨(R u82 Z1103 82),(R Z5243 u117 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2032,(R Z6844 u28 28),Z2032,Z2032⟩,Z2885⟩,⟨⟨Z298,(R (R Z4765 u76 76) u84 84),Z298,Z298⟩,⟨Z1376,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1376,Z1376⟩,⟨(R u107 Z2241 107),(R Z6995 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 Z3301 126)⟩,⟨⟨Z499,Z4932,Z499,Z499⟩,⟨Z1724,Z5715,Z1724,Z1724⟩,⟨Z2401,(R Z7591 u28 28),Z2401,Z2401⟩,Z3550⟩,⟨⟨(R u80 Z787 80),(R Z5096 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1846,Z5855,Z1846,Z1846⟩,⟨(R Z2663 u116 116),(R (R Z7844 u104 104) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4528,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1143 7),Z5266,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R Z6869 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z326 71),(R Z4842 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5626,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u107 Z2270 107),Z7103,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3353⟩,⟨⟨Z599,Z4988,Z599,Z599⟩,⟨Z1754,Z5741,Z1754,Z1754⟩,⟨Z2465,(R Z7676 u116 116),Z2465,Z2465⟩,Z3644⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1898,Z6029,Z1898,Z1898⟩,Z2680,Z3828⟩⟩,⟨⟨⟨Z163,(R (R Z4671 u63 63) u127 127),Z163,Z163⟩,⟨Z1182,(R Z5299 u117 117),Z1182,Z1182⟩,⟨Z2162,Z6895,Z2162,Z2162⟩,(R u57 Z3020 57)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4883 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1604 u127 127),Z5655,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2323,Z7244,Z2323,Z2323⟩,Z3420⟩,⟨⟨Z670,Z5013,Z670,Z670⟩,⟨(R u107 Z1793 107),(R Z5770 u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2541 121),(R Z7744 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3707⟩,⟨⟨Z940,(R Z5169 u84 84),Z940,Z940⟩,⟨Z1949,(R Z6726 u104 104),Z1949,Z1949⟩,(R u62 Z2777 62),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R Z5176 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1959,(R Z6743 u104 104),Z1959,Z1959⟩,(R u62 Z2787 62)⟩,⟨⟨(R Z189 u76 76),Z4702,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1199,(R (R Z5306 u63 63) u127 127),Z1199,Z1199⟩,⟨Z2173,Z6900,Z2173,Z2173⟩,(R u121 Z3048 121)⟩,⟨⟨Z387,(R (R (R Z4893 u63 63) u76 76) u127 127),Z387,Z387⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5662 u63 63) u127 127),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2339,Z7268,Z2339,Z2339⟩,Z3428⟩,⟨⟨(R u80 Z679 80),(R (R Z5020 u63 63) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u107 Z1802 107),Z5777,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2560,(R Z7753 u28 28),Z2560,Z2560⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1054 93),Z5210,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1992 7),(R Z6816 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2849 u63 63)⟩,⟨⟨Z270,(R Z4741 u76 76),Z270,Z270⟩,⟨Z1232,(R (R Z5463 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u107 Z2226 107),Z6974,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z464 u26 26),(R Z4916 u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u65 Z1692 65),(R (R Z5701 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2377 126),Z7384,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3505⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1830,(R (R Z5837 u63 63) u127 127),Z1830,Z1830⟩,⟨Z2635,(R (R Z7810 u104 104) u116 116),Z2635,Z2635⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4448,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,Z5248,Z1112,Z1112⟩,⟨Z2042,Z6856,Z2042,Z2042⟩,(R Z2902 u64 64)⟩,⟨⟨(R u7 Z310 7),(R Z4777 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1391 u89 89),Z5595,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2256,(R Z7014 u116 116),Z2256,Z2256⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z519 u43 43),Z4954,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1739,Z5729,Z1739,Z1739⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7596 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3611⟩,⟨⟨(R u80 Z800 80),(R Z5121 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1866 u104 104),Z5860,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2669,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4570,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5273 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R Z6881 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z331 71),(R Z4852 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1553,Z5636,Z1553,Z1553⟩,⟨Z2279,(R Z7150 u116 116),Z2279,Z2279⟩,Z3373⟩,⟨⟨(R u93 Z631 93),Z4994,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1759,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1759,Z1759⟩,⟨(R u80 Z2484 80),(R Z7713 u104 104),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3658⟩,⟨⟨(R u65 Z853 65),(R (R Z5144 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u117 117),Z6517,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2685,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3983 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z969,(R Z5180 u84 84),Z969,Z969⟩,⟨(R Z1971 u104 104),Z6757,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1207,Z5310,Z1207,Z1207⟩,⟨(R Z2183 u122 122),Z6919,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3071⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u80 Z1640 80),(R (R Z5671 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2346 u125 125),(R (R Z7285 u104 104) u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3443⟩,⟨⟨Z685,Z5033,Z685,Z685⟩,⟨Z1818,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1818,Z1818⟩,⟨(R Z2585 u18 18),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4223,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,Z5219,Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6832,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨Z291,(R Z4749 u76 76),Z291,Z291⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5487 u63 63) u127 127),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u107 Z2233 107),Z6978,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u90 Z476 90),Z4922,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1700 65),(R (R Z5706 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2386 126),(R Z7578 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3515⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5060 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1834,(R Z5847 u117 117),Z1834,Z1834⟩,⟨Z2656,(R Z7817 u116 116),Z2656,Z2656⟩,Z3776⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4471,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1126 u94 94),(R (R Z5257 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2050,(R Z6861 u116 116),Z2050,Z2050⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u71 Z318 71),(R Z4782 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1427,Z5602,Z1427,Z1427⟩,⟨Z2260,(R (R Z7029 u104 104) u116 116),Z2260,Z2260⟩,Z3322⟩,⟨⟨(R Z540 u76 76),(R (R Z4965 u63 63) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1744,Z5733,Z1744,Z1744⟩,⟨(R u107 Z2432 107),(R Z7613 u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3617⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5866,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,Z2673,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4588 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5288 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6888,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1580 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2294 u76 76),(R Z7168 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3382⟩,⟨⟨(R u93 Z641 93),Z5000,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1763,Z5761,Z1763,Z1763⟩,⟨(R u80 Z2499 80),(R (R Z7725 u104 104) u116 116),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3674⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5150 u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1924,Z6713,Z1924,Z1924⟩,Z2740,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4046 u63 63) u76 76) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z989,(R Z5185 u84 84),Z989,Z989⟩,⟨Z1975,Z6767,Z1975,Z1975⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4729 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1217,Z5436,Z1217,Z1217⟩,⟨(R Z2188 u122 122),Z6925,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4906 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u80 Z1651 80),(R (R Z5692 u63 63) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u62 Z2356 62),(R Z7338 u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3451⟩,⟨⟨(R u80 Z693 80),(R (R Z5041 u63 63) u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1822,(R Z5824 u117 117),Z1822,Z1822⟩,⟨(R u82 Z2605 82),(R (R Z7766 u28 28) u116 116),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4249 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,Z5240,Z1100,Z1100⟩,⟨(R u71 Z2022 71),(R Z6840 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨Z295,(R (R Z4758 u76 76) u84 84),Z295,Z295⟩,⟨Z1373,(R Z5495 u117 117),Z1373,Z1373⟩,⟨(R u107 Z2238 107),Z6986,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u90 Z486 90),Z4929,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1706,Z5711,Z1706,Z1706⟩,⟨(R u126 Z2393 126),(R Z7588 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3531⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1838,(R (R Z5851 u63 63) u127 127),Z1838,Z1838⟩,⟨(R Z2660 u116 116),(R Z7828 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4511 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),Z5262,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2055,Z6865,Z2055,Z2055⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R u71 Z322 71),(R Z4832 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5614,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2267 u43 43),Z7062,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3337⟩,⟨⟨Z561,Z4985,Z561,Z561⟩,⟨Z1751,(R (R Z5737 u63 63) u127 127),Z1751,Z1751⟩,⟨(R Z2451 u127 127),(R Z7632 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3632⟩,⟨⟨Z811,(R Z5133 u84 84),Z811,Z811⟩,⟨Z1888,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1888,Z1888⟩,Z2677,Z3825⟩⟩,⟨⟨⟨Z160,(R (R Z4648 u63 63) u127 127),Z160,Z160⟩,⟨(R u71 Z1174 71),Z5295,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2157,Z6892,Z2157,Z2157⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1585,Z5650,Z1585,Z1585⟩,⟨Z2318,Z7223,Z2318,Z2318⟩,Z3388⟩,⟨⟨Z657,Z5006,Z657,Z657⟩,⟨Z1788,(R (R Z5767 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u57 Z2512 57),(R Z7732 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3690⟩,⟨⟨Z917,(R (R (R Z5156 u63 63) u84 84) u127 127),Z917,Z917⟩,⟨Z1937,Z6723,Z1937,Z1937⟩,Z2745,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4119 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6809,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2826⟩,⟨⟨Z262,(R Z4734 u76 76),Z262,Z262⟩,⟨Z1228,Z5452,Z1228,Z1228⟩,⟨(R u107 Z2221 107),Z6963,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R Z3120 u122 122)⟩,⟨⟨Z444,(R Z4911 u84 84),Z444,Z444⟩,⟨(R u1 Z1663 1),Z5696,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2364 62),(R Z7356 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3498⟩,⟨⟨(R u7 Z719 7),Z5049,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1826,(R Z5832 u117 117),Z1826,Z1826⟩,⟨Z2620,(R Z7798 u104 104),Z2620,Z2620⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4366 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z5244,Z1105,Z1105⟩,⟨Z2035,(R (R Z6846 u28 28) u116 116),Z2035,Z2035⟩,Z2888⟩,⟨⟨(R u7 Z302 7),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1384,(R (R Z5507 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2242,(R (R Z6996 u28 28) u104 104),Z2242,Z2242⟩,(R u126 Z3302 126)⟩,⟨⟨Z514,(R Z4933 u117 117),Z514,Z514⟩,⟨Z1726,(R (R Z5716 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2403,(R (R Z7592 u28 28) u104 104),Z2403,Z2403⟩,Z3599⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1848,(R (R Z5856 u63 63) u127 127),Z1848,Z1848⟩,⟨(R Z2664 u116 116),(R Z7845 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3795⟩⟩,⟨⟨⟨Z88,(R Z4537 u117 117),Z88,Z88⟩,⟨(R u7 Z1145 7),(R (R Z5267 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),(R Z6874 u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z327 71),(R (R Z4845 u76 76) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 Z1515 62),(R (R Z5631 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u107 Z2271 107),(R Z7105 u116 116),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3355⟩,⟨⟨(R Z620 u29 29),Z4989,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1755,(R (R Z5742 u63 63) u127 127),Z1755,Z1755⟩,⟨(R Z2475 u64 64),(R (R Z7680 u104 104) u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3645⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5138 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1899,Z6031,Z1899,Z1899⟩,Z2681,Z3829⟩⟩,⟨⟨⟨Z164,(R (R Z4689 u63 63) u127 127),Z164,Z164⟩,⟨Z1189,Z5300,Z1189,Z1189⟩,⟨Z2163,(R Z6896 u104 104),Z2163,Z2163⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z363 71),(R Z4884 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1606,Z5656,Z1606,Z1606⟩,⟨Z2325,(R Z7246 u116 116),Z2325,Z2325⟩,Z3422⟩,⟨⟨(R Z675 u16 16),Z5014,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1794,Z5771,Z1794,Z1794⟩,⟨(R u121 Z2542 121),(R Z7745 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩,⟨⟨Z942,(R Z5170 u84 84),Z942,Z942⟩,⟨Z1950,(R Z6729 u116 116),Z1950,Z1950⟩,(R u62 Z2780 62),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3895 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1960,(R Z6746 u116 116),Z1960,Z1960⟩,(R u62 Z2789 62)⟩,⟨⟨(R Z190 u84 84),(R (R Z4706 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1200,(R Z5307 u117 117),Z1200,Z1200⟩,⟨Z2175,Z6901,Z2175,Z2175⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1637,Z5667,Z1637,Z1637⟩,⟨(R Z2342 u125 125),(R Z7270 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3430⟩,⟨⟨(R u80 Z680 80),Z5029,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u107 Z1805 107),(R (R Z5778 u63 63) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2581,(R (R Z7754 u28 28) u104 104),Z2581,Z2581⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4196,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1060 93),Z5211,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1995 7),Z6821,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2850 u63 63)⟩,⟨⟨Z287,(R Z4743 u76 76),Z287,Z287⟩,⟨(R Z1233 u84 84),Z5467,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u107 Z2228 107),Z6975,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u62 Z3181 62)⟩,⟨⟨(R Z466 u26 26),(R (R Z4917 u84 84) u117 117),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u65 Z1694 65),(R Z5703 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2380 126),(R (R Z7390 u104 104) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3506⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5055 u63 63) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1831,(R Z5839 u117 117),Z1831,Z1831⟩,⟨Z2651,(R Z7811 u104 104),Z2651,Z2651⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4466 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1114 82),Z5251,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2044,Z6857,Z2044,Z2044⟩,(R Z2904 u64 64)⟩,⟨⟨(R u7 Z315 7),(R Z4778 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1393 u89 89),Z5596,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2257,Z7018,Z2257,Z2257⟩,(R Z3315 u127 127)⟩,⟨⟨(R u107 Z532 107),Z4955,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1740,Z5730,Z1740,Z1740⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7603 u116 116),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3613⟩,⟨⟨(R u80 Z804 80),(R Z5122 u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5861 u63 63) u127 127),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z2670,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4575 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),Z5274,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6883 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z332 71),(R Z4853 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1558,(R (R Z5637 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2280,(R Z7153 u104 104),Z2280,Z2280⟩,Z3375⟩,⟨⟨Z632,Z4995,Z632,Z632⟩,⟨Z1760,Z5750,Z1760,Z1760⟩,⟨(R u80 Z2487 80),(R Z7716 u116 116),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3661⟩,⟨⟨(R u65 Z856 65),(R Z5145 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u117 117),Z6519,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z2686,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3991 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,(R Z5181 u84 84),Z976,Z976⟩,⟨(R Z1972 u104 104),(R Z6759 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1208,(R (R Z5311 u63 63) u127 127),Z1208,Z1208⟩,⟨(R Z2185 u122 122),Z6920,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4901 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1641,Z5685,Z1641,Z1641⟩,⟨Z2348,(R Z7288 u116 116),Z2348,Z2348⟩,Z3445⟩,⟨⟨Z687,(R (R Z5035 u63 63) u127 127),Z687,Z687⟩,⟨Z1819,(R (R Z5787 u63 63) u127 127),Z1819,Z1819⟩,⟨(R Z2586 u18 18),(R (R Z7762 u28 28) u104 104),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4237 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1090,(R (R Z5221 u63 63) u127 127),Z1090,Z1090⟩,⟨(R u71 Z2018 71),(R Z6834 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨Z292,(R (R (R Z4750 u63 63) u76 76) u127 127),Z292,Z292⟩,⟨Z1341,Z5488,Z1341,Z1341⟩,⟨(R u107 Z2234 107),(R Z6980 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u90 Z483 90),Z4925,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1701 65),(R (R Z5707 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2388 126),Z7579,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3519⟩,⟨⟨(R u71 Z742 71),(R Z5068 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1835,(R Z5848 u117 117),Z1835,Z1835⟩,⟨Z2657,(R Z7823 u104 104),Z2657,Z2657⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4475,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,Z5258,Z1129,Z1129⟩,⟨Z2052,Z6862,Z2052,Z2052⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1433 90),Z5605,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2261,Z7033,Z2261,Z2261⟩,Z3326⟩,⟨⟨Z548,Z4979,Z548,Z548⟩,⟨Z1746,(R Z5734 u117 117),Z1746,Z1746⟩,⟨(R u107 Z2434 107),(R Z7616 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3618⟩,⟨⟨(R u80 Z808 80),(R Z5127 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1871,(R (R Z5867 u63 63) u127 127),Z1871,Z1871⟩,Z2674,Z3822⟩⟩,⟨⟨⟨Z141,Z4624,Z141,Z141⟩,⟨(R u71 Z1169 71),Z5289,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6889,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z337 7),(R Z4862 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1581 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2295,(R Z7170 u116 116),Z2295,Z2295⟩,Z3384⟩,⟨⟨(R u93 Z644 93),(R (R Z5001 u63 63) u127 127),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1764,(R Z5764 u117 117),Z1764,Z1764⟩,⟨(R Z2501 u104 104),(R Z7728 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3675⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5151 u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1925,Z6715,Z1925,Z1925⟩,Z2741,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4048 u63 63) u76 76) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z992 u18 18) u28 28),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R Z1976 u104 104),Z6772,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4730 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1222,(R (R Z5442 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u107 Z2216 107),Z6926,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3116⟩,⟨⟨(R u65 Z431 65),(R Z4908 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u80 Z1652 80),Z5693,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u62 Z2358 62),Z7339,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3452⟩,⟨⟨(R Z703 u94 94),(R Z5043 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1823,(R (R Z5827 u63 63) u127 127),Z1823,Z1823⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z7768 u28 28) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4250 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u18 18),Z5241,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u71 Z2023 71),(R Z6841 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2878⟩,⟨⟨Z296,(R (R Z4761 u76 76) u84 84),Z296,Z296⟩,⟨Z1374,(R (R Z5498 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u107 Z2239 107),(R Z6987 u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z488 u76 76),Z4930,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1712,Z5712,Z1712,Z1712⟩,⟨(R u126 Z2394 126),(R Z7589 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3534⟩,⟨⟨(R u71 Z749 71),(R Z5092 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1842,(R (R Z5852 u63 63) u127 127),Z1842,Z1842⟩,⟨(R Z2661 u116 116),(R Z7830 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4512 u63 63) u127 127),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1139 7),(R Z5264 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2056,Z6866,Z2056,Z2056⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R u71 Z324 71),(R Z4835 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5616 u63 63) u127 127),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2268,Z7096,Z2268,Z2268⟩,Z3351⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4986,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1752,(R Z5739 u117 117),Z1752,Z1752⟩,⟨Z2454,(R (R Z7647 u28 28) u104 104),Z2454,Z2454⟩,Z3633⟩,⟨⟨(R u1 Z823 1),(R Z5135 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1893,Z1893⟩,Z2678,Z3826⟩⟩,⟨⟨⟨Z161,Z4662,Z161,Z161⟩,⟨(R u71 Z1175 71),Z5296,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2159,Z6893,Z2159,Z2159⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z344 7),(R Z4876 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1590 93),(R (R Z5651 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2319,(R Z7225 u116 116),Z2319,Z2319⟩,Z3390⟩,⟨⟨Z660,(R Z5008 u117 117),Z660,Z660⟩,⟨(R Z1790 u43 43),Z5768,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2518 57),(R Z7742 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3691⟩,⟨⟨Z926,(R Z5165 u84 84),Z926,Z926⟩,⟨Z1945,Z6724,Z1945,Z1945⟩,Z2772,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4140 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1044 u29 29),(R Z5190 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1986 7),Z6811,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2829⟩,⟨⟨Z267,(R Z4736 u76 76),Z267,Z267⟩,⟨(R Z1229 u84 84),(R (R Z5453 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2222 107),Z6965,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨Z453,(R Z4913 u84 84),Z453,Z453⟩,⟨(R u1 Z1666 1),(R (R Z5697 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2365 62),(R (R Z7360 u28 28) u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3500⟩,⟨⟨(R u7 Z720 7),(R (R Z5050 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,(R Z5833 u117 117),Z1827,Z1827⟩,⟨Z2623,Z7799,Z2623,Z2623⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4367 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1106,Z5245,Z1106,Z1106⟩,⟨Z2036,Z6849,Z2036,Z2036⟩,Z2897⟩,⟨⟨(R u7 Z304 7),(R Z4771 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1388 u89 89),(R (R Z5508 u63 63) u127 127),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2253,(R (R Z6999 u28 28) u116 116),Z2253,Z2253⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z515 u43 43),Z4934,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1729,Z5725,Z1729,Z1729⟩,⟨Z2405,(R Z7593 u28 28),Z2405,Z2405⟩,Z3603⟩,⟨⟨(R u80 Z794 80),(R Z5116 u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1853,(R Z5857 u117 117),Z1853,Z1853⟩,⟨Z2665,(R (R Z7846 u104 104) u116 116),Z2665,Z2665⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),Z5269,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6876 u104 104) u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z328 71),(R Z4847 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 Z1516 62),Z5632,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u107 Z2273 107),Z7124,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3357⟩,⟨⟨Z621,(R (R Z4990 u63 63) u127 127),Z621,Z621⟩,⟨Z1756,(R (R Z5746 u63 63) u127 127),Z1756,Z1756⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7693 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3647⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5141 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1902,(R Z6443 u116 116),Z1902,Z1902⟩,Z2682,Z3830⟩⟩,⟨⟨⟨Z166,(R (R Z4691 u63 63) u127 127),Z166,Z166⟩,⟨Z1193,Z5301,Z1193,Z1193⟩,⟨Z2164,Z6897,Z2164,Z2164⟩,(R u57 Z3033 57)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5658,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2332,(R (R Z7252 u28 28) u104 104),Z2332,Z2332⟩,Z3424⟩,⟨⟨(R Z676 u16 16),Z5015,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u107 Z1796 107),(R (R Z5773 u63 63) u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2547 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩,⟨⟨Z943,(R (R (R Z5171 u63 63) u84 84) u127 127),Z943,Z943⟩,⟨Z1955,Z6735,Z1955,Z1955⟩,(R u62 Z2781 62),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3915,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R Z5178 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1968,Z6751,Z1968,Z1968⟩,(R u62 Z2790 62)⟩,⟨⟨Z194,(R (R Z4707 u63 63) u127 127),Z194,Z194⟩,⟨Z1201,(R Z5308 u117 117),Z1201,Z1201⟩,⟨Z2177,Z6909,Z2177,Z2177⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4898 u76 76) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u80 Z1638 80),(R Z5668 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2344 u125 125),(R Z7273 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3437⟩,⟨⟨(R u80 Z682 80),Z5030,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u107 Z1808 107),(R (R Z5782 u63 63) u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2582 u18 18),(R (R Z7757 u28 28) u116 116),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4204,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),Z5216,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),(R Z6829 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2857⟩,⟨⟨Z288,(R Z4745 u76 76),Z288,Z288⟩,⟨(R Z1234 u84 84),(R (R Z5472 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u107 Z2230 107),Z6976,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u62 Z3183 62)⟩,⟨⟨(R u90 Z472 90),(R Z4919 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1695 65),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2382 126),(R Z7391 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3509⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5056 u63 63) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1832,(R (R Z5842 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2652,(R Z7813 u116 116),Z2652,Z2652⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4467 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1115 82),Z5252,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2046,(R Z6858 u104 104),Z2046,Z2046⟩,Z2908⟩,⟨⟨(R u7 Z316 7),(R (R Z4780 u76 76) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u90 Z1421 90),(R (R Z5597 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2258,Z7023,Z2258,Z2258⟩,Z3318⟩,⟨⟨(R u107 Z535 107),Z4959,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1741,(R (R Z5731 u63 63) u127 127),Z1741,Z1741⟩,⟨(R u107 Z2428 107),(R Z7607 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3615⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5124 u84 84),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R Z1868 u116 116),(R (R Z5862 u63 63) u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2671,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4586 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),Z5275,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6884,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z333 71),(R Z4854 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1559,Z5638,Z1559,Z1559⟩,⟨Z2282,(R Z7156 u116 116),Z2282,Z2282⟩,Z3376⟩,⟨⟨(R u93 Z635 93),Z4997,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1761,(R (R Z5751 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u80 Z2490 80),Z7719,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3663⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5146 u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R Z1922 u117 117),(R Z6527 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2689,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3999 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z977,(R (R (R Z5182 u63 63) u84 84) u127 127),Z977,Z977⟩,⟨(R Z1973 u104 104),(R Z6762 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4727 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1210,(R (R Z5312 u63 63) u127 127),Z1210,Z1210⟩,⟨(R Z2186 u122 122),Z6921,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u80 Z1642 80),(R (R Z5686 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u62 Z2351 62),(R Z7322 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3446⟩,⟨⟨(R u80 Z689 80),Z5036,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1820,(R (R Z5788 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u82 Z2593 82),(R (R Z7764 u28 28) u116 116),(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4239 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1098 u18 18),Z5235,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u71 Z2019 71),Z6835,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨Z293,(R (R Z4751 u76 76) u84 84),Z293,Z293⟩,⟨Z1358,Z5489,Z1358,Z1358⟩,⟨(R u107 Z2236 107),Z6984,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z484,Z4926,Z484,Z484⟩,⟨(R u65 Z1703 65),Z5709,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2390 126),Z7584,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3521⟩,⟨⟨(R u71 Z745 71),(R Z5070 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1836,Z1836⟩,⟨Z2658,(R Z7824 u104 104),Z2658,Z2658⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4491,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),Z5260,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2053,Z6863,Z2053,Z2053⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5607 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2262,(R Z7051 u116 116),Z2262,Z2262⟩,Z3333⟩,⟨⟨Z550,Z4983,Z550,Z550⟩,⟨Z1749,Z5735,Z1749,Z1749⟩,⟨(R u107 Z2438 107),(R (R Z7625 u104 104) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3619⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5128 u84 84),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1879,(R (R Z5868 u63 63) u127 127),Z1879,Z1879⟩,Z2675,Z3823⟩⟩,⟨⟨⟨Z155,(R (R Z4646 u63 63) u127 127),Z155,Z155⟩,⟨(R u71 Z1171 71),(R (R Z5291 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z6890,Z2136,Z2136⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z338 7),(R Z4863 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1582 93),(R Z5648 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2310,(R Z7172 u116 116),Z2310,Z2310⟩,Z3385⟩,⟨⟨Z647,Z5002,Z647,Z647⟩,⟨Z1765,Z5765,Z1765,Z1765⟩,⟨Z2507,Z7729,Z2507,Z2507⟩,Z3677⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R Z5153 u84 84) u117 117),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1928,Z6719,Z1928,Z1928⟩,Z2743,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4051 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z994 u18 18) u28 28),(R (R Z5187 u84 84) u117 117),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1977,Z6773,Z1977,Z1977⟩,(R Z2821 u117 117)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4731 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1223,Z5444,Z1223,Z1223⟩,⟨(R u107 Z2217 107),Z6928,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R Z436 u89 89),(R Z4909 u84 84),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1654 u94 94),(R Z5694 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2360 62),(R Z7348 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3456⟩,⟨⟨Z705,Z5044,Z705,Z705⟩,⟨Z1824,Z5830,Z1824,Z1824⟩,⟨Z2613,(R Z7777 u104 104),Z2613,Z2613⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4251 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1102 u18 18),Z5242,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R Z2024 u104 104),(R (R Z6843 u28 28) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2884⟩,⟨⟨Z297,(R (R Z4762 u76 76) u84 84),Z297,Z297⟩,⟨Z1375,(R (R Z5502 u63 63) u127 127),Z1375,Z1375⟩,⟨(R u107 Z2240 107),(R Z6993 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z493,Z4931,Z493,Z493⟩,⟨Z1723,(R Z5713 u117 117),Z1723,Z1723⟩,⟨Z2396,(R Z7590 u28 28),Z2396,Z2396⟩,Z3545⟩,⟨⟨(R u71 Z751 71),(R Z5095 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1844,Z5854,Z1844,Z1844⟩,⟨(R Z2662 u116 116),(R (R Z7835 u104 104) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4524,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),Z5265,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z6867 u116 116),Z2083,Z2083⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5625,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u107 Z2269 107),(R Z7097 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3352⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4987 u117 117),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1753,Z5740,Z1753,Z1753⟩,⟨Z2459,(R (R Z7650 u28 28) u116 116),Z2459,Z2459⟩,Z3642⟩,⟨⟨(R u1 Z825 1),(R Z5136 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1894,(R (R Z5872 u63 63) u127 127),Z1894,Z1894⟩,Z2679,Z3827⟩⟩,⟨⟨⟨Z162,(R (R Z4670 u63 63) u127 127),Z162,Z162⟩,⟨Z1177,(R (R Z5297 u63 63) u127 127),Z1177,Z1177⟩,⟨Z2161,Z6894,Z2161,Z2161⟩,Z3018⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1591 93),(R (R Z5652 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2320,(R Z7238 u28 28),Z2320,Z2320⟩,Z3413⟩,⟨⟨Z669,(R (R Z5011 u63 63) u127 127),Z669,Z669⟩,⟨(R Z1791 u43 43),Z5769,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2535 121),(R (R Z7743 u28 28) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3696⟩,⟨⟨Z938,(R (R Z5168 u84 84) u117 117),Z938,Z938⟩,⟨Z1948,Z6725,Z1948,Z1948⟩,(R u62 Z2774 62),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4170 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1049 u29 29),(R (R (R Z5191 u63 63) u84 84) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1987 7),(R Z6813 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2847 u63 63)⟩,⟨⟨Z268,(R Z4738 u76 76),Z268,Z268⟩,⟨(R Z1230 u84 84),Z5457,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u107 Z2223 107),Z6967,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨Z455,(R Z4914 u84 84),Z455,Z455⟩,⟨(R u1 Z1672 1),Z5699,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2367 62),Z7371,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3501⟩,⟨⟨(R u7 Z722 7),(R Z5051 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1828,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1828,Z1828⟩,⟨Z2632,(R Z7801 u116 116),Z2632,Z2632⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4368 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1108 82),(R (R Z5246 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2038,(R Z6851 u104 104),Z2038,Z2038⟩,(R Z2899 u64 64)⟩,⟨⟨(R u7 Z306 7),(R Z4773 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1389 u89 89),Z5588,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2254,Z7010,Z2254,Z2254⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z517 u43 43),Z4935,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1734,Z5726,Z1734,Z1734⟩,⟨(R Z2423 u43 43),(R Z7594 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3609⟩,⟨⟨(R u80 Z798 80),(R Z5119 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1859,(R Z5858 u117 117),Z1859,Z1859⟩,⟨Z2667,(R (R Z7848 u104 104) u116 116),Z2667,Z2667⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4550 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),Z5270,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z6877 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 Z1520 62),Z5633,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u107 Z2274 107),(R Z7126 u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3359⟩,⟨⟨(R Z625 u29 29),Z4991,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1757,(R Z5747 u117 117),Z1757,Z1757⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z7695 u28 28) u116 116),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3649⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5142 u84 84),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1908,(R Z6493 u28 28),Z1908,Z1908⟩,Z2683,Z3833⟩⟩,⟨⟨⟨Z180,(R (R Z4692 u63 63) u127 127),Z180,Z180⟩,⟨Z1195,(R (R Z5302 u63 63) u127 127),Z1195,Z1195⟩,⟨Z2167,Z6898,Z2167,Z2167⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z4890 u76 76) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5659 u117 117),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2334,(R (R Z7255 u28 28) u116 116),Z2334,Z2334⟩,Z3425⟩,⟨⟨Z677,(R Z5017 u117 117),Z677,Z677⟩,⟨Z1797,(R Z5775 u117 117),Z1797,Z1797⟩,⟨(R u121 Z2548 121),(R (R Z7749 u28 28) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩,⟨⟨Z958,(R Z5173 u84 84),Z958,Z958⟩,⟨Z1956,Z6737,Z1956,Z1956⟩,(R u62 Z2783 62),Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29395 ok29395)
