import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s40236 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211559) (lf 999900282413105174) (lf 90117)) (node (lf 11208532131) (lf 1008916276754251848) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 8265042159511796252716) (lf 47834058006599) (lf 47834058006599)) (node (lf 13134604257418382426180) (lf 666609718516678668) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1138699) (lf 3490133) (lf 108863999754272) (lf 1138699)) (node (lf 26941055131661) (lf 1117015861950873696) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 8412670160794827784246) (lf 14027448519) (lf 14027448519)) (node (lf 15235375275) (lf 828753600028393480) (lf 15235375275) (lf 15235375275))) (node (node (lf 3422724115) (lf 9060024331) (lf 8191237165519779430438) (lf 3422724115)) (node (lf 1080961229026328720) (lf 8855301932278463594524) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 47834326425623) (lf 9150485886046581620800) (lf 47834326425623) (lf 47834326425623)) (node (lf 811091) (lf 8781316788803793485836) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 954857688062918700) (lf 127558248546398) (lf 50031738724379)) (node (lf 4362575931) (lf 963880277192015912) (lf 4362575931) (lf 4362575931)) (node (lf 6510321693) (lf 126458065109076) (lf 6510321693) (lf 6510321693)) (node (lf 17248952513) (lf 828747003763834900) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597573) (lf 3457325) (lf 104463939665946) (lf 1597573)) (node (lf 11611185315) (lf 15301640199) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489704943750) (lf 9150539918246993887276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 5534689829625983565832) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 3375461) (lf 127556636950560) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 864776894657396764) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226540187664) (lf 9150666024534118629430) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 15906676909) (lf 1044931879700398088) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190509587) (lf 900805696441352220) (lf 882806693846089776) (lf 46731190509587)) (node (lf 12416491669) (lf 126454307012636) (lf 12416491669) (lf 12416491669)) (node (lf 122609976533143) (lf 8412679173491640680512) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 738667307118886924) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 12214951990) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223011872) (lf 1008923970718318632) (lf 175926223011872) (lf 175926223011872)) (node (lf 6510338127) (lf 136354475212896) (lf 6510338127) (lf 6510338127)) (node (lf 3547567) (lf 855775198597922836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 104465953931290) (lf 1409392645)) (node (lf 56628540203047) (lf 1026937269984591883) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512009) (lf 9150620983040286703660) (lf 13490512009) (lf 13490512009)) (node (lf 131407143526599) (lf 6493929528659879837704) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 3457393) (lf 999900283352629284) (lf 1695889)) (node (lf 16040468655) (lf 8412490002516081475612) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 14227767354) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 7305793433487435923464) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 1116978477548142603) (lf 108864403341382) (lf 14295408773)) (node (lf 101717107957927) (lf 8855446047466539712540) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745097) (lf 9150666030031676768320) (lf 1745097) (lf 1745097)) (node (lf 2039929) (lf 855777397084340236) (lf 2039929) (lf 2039929))) (node (node (lf 120956816359564) (lf 109960223064122) (lf 120956816359564) (lf 120956816359564)) (node (lf 13356277955) (lf 100067101294636) (lf 13356277955) (lf 13356277955)) (node (lf 1004422578034032798) (lf 8486529211176512684116) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260687) (lf 936853186030469140) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3342663) (lf 891802890870751264) (lf 188423)) (node (lf 26940786663433) (lf 1080981565829988363) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198019) (lf 109963377180726) (lf 13893198019) (lf 13893198019)) (node (lf 136904835915977) (lf 738665108095631368) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214731785) (lf 3219847) (lf 855780697364103206) (lf 2214731785)) (node (lf 35737416572945) (lf 900805692213379100) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995510293) (lf 1035947767908483130) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507057856689) (lf 8781650052977196253192) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429642899) (lf 125353654517800) (lf 127557308973136) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 12214255656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 8412679177889687191624) (lf 121510733439179) (lf 121510733439179)) (node (lf 893021) (lf 7674728317161321299980) (lf 893021) (lf 893021))) (node (node (lf 53328528793629) (lf 12885426187) (lf 53328528793629) (lf 53328528793629)) (node (lf 11953940559313576148996) (lf 1080958476085575724) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859683) (lf 9150593986731289870426) (lf 1859683) (lf 1859683)) (node (lf 3244315) (lf 101165136347158) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548871) (lf 3326247) (lf 127556100734998) (lf 548871)) (node (lf 11476983971) (lf 1117002667811340360) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 9150485875051465343020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425541) (lf 104465416757296) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 614411) (lf 3490135) (lf 107764890763296) (lf 614411)) (node (lf 90671650296583557193433100) (lf 1035953267949748324) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14966972619) (lf 9150548930943806783542) (lf 14966972619) (lf 14966972619)) (node (lf 129757540335786) (lf 7674593206973476683784) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5570224147) (lf 117656804573195) (lf 8191291208715307974694) (lf 5570224147)) (node (lf 1466419) (lf 7896107269240841109532) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 123158187999296) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023651) (lf 693631310576697356) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 981879286095626284) (lf 7674755369545411149892) (lf 120407194837147)) (node (lf 4362575901) (lf 14630469672) (lf 4362575901) (lf 4362575901)) (node (lf 14832853149) (lf 123159664394326) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 7674539170375017906196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3211569) (lf 855774099488931866) (lf 1204363)) (node (lf 15369347237) (lf 15436144742) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453641) (lf 8855401020266358947884) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 6493920521460625080328) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 774704907278172292) (lf 3539301) (lf 855775199671664676) (lf 774704907278172292)) (node (lf 1062944631225090188) (lf 981870486713860124) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353743) (lf 981890277923356730) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211023) (lf 909828288926007304) (lf 7584211023) (lf 7584211023))) (node (node (lf 1243039678521843730) (lf 954848888546885643) (lf 127555698294832) (lf 1243039678521843730)) (node (lf 11946721428) (lf 8412670146501176623132) (lf 11946721428) (lf 11946721428)) (node (lf 16711868629) (lf 8412697187890150195264) (lf 16711868629) (lf 16711868629)) (node (lf 974935) (lf 104463000141836) (lf 974935) (lf 974935))) (node (node (lf 33537319477261) (lf 981884783653765174) (lf 33537319477261) (lf 33537319477261)) (node (lf 141300197695665) (lf 1008926169741606952) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376087583) (lf 131956831289446) (lf 6376087583) (lf 6376087583)) (node (lf 3227913) (lf 1044926382947483668) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 127555698114586) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 1117009264881107028) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912455598217) (lf 963870381587251254) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805189808295) (lf 7305586267904576503816) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 3424627) (lf 127556100849700) (lf 1302663)) (node (lf 12819226791) (lf 819740897981153308) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 15301640250) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792662171728) (lf 1044942874816839688) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14295474325) (lf 109960491499560) (lf 15570813112) (lf 14295474325)) (node (lf 135802102669479) (lf 9150611967044938924060) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040033) (lf 123158724870216) (lf 2040033) (lf 2040033)) (node (lf 141303956300009) (lf 1044931879968833548) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6375612447) (lf 117656804573242) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 8412535047308448284716) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 8486484176279750525014) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 7674728321559367811092) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3195211) (lf 101166210138144) (lf 1237127)) (node (lf 1333091880732491784) (lf 1008926169741606923) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1695823) (lf 8412616117599299239990) (lf 1695823) (lf 1695823)) (node (lf 136905372803273) (lf 104462731706376) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5436088337) (lf 3441021) (lf 104465954029606) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 1008892084880883740) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726246480931749908) (lf 1117015860944044090) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132506789224625) (lf 6051198665889813790732) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7896026205551422750854) (lf 136348502523944) (lf 130857454469230) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 475176) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 8486484168583169130568) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105581) (lf 8191246158425383026700) (lf 2105581) (lf 2105581))) (node (node (lf 53330676293649) (lf 981890277923356683) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377215173) (lf 7822284272944942678060) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913024035) (lf 9150621008329054142554) (lf 6913024035) (lf 6913024035)) (node (lf 3391773) (lf 7305649325995941199894) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286739) (lf 3522857) (lf 7674737329858134196246) (lf 286739)) (node (lf 15235113123) (lf 14362402902) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 123156845821996) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307766132901) (lf 5460866824533992112136) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1663115) (lf 3490139) (lf 122058542137376) (lf 1663115)) (node (lf 90673421238057828838834188) (lf 1080990363466727526) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040845519) (lf 9150566945342316298294) (lf 16040845519) (lf 16040845519)) (node (lf 7584194605) (lf 7305676339897124077576) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161191059) (lf 85764591550475) (lf 828759099868315690) (lf 14161191059)) (node (lf 1499315) (lf 8486403079600620503068) (lf 1499315) (lf 1499315)) (node (lf 14967038151) (lf 136352327729216) (lf 14967038151) (lf 14967038151)) (node (lf 1859763) (lf 828747003226963980) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 1116987273641295883) (lf 1044957172494745668) (lf 8043492070650799079562)) (node (lf 864796144030826654) (lf 16107044904) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008927827197329564) (lf 123159932829786) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3252619) (lf 104463537012756) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3408183) (lf 6494019610548032061466) (lf 1597587)) (node (lf 1368103) (lf 16107044875) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 8855419034664868462636) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608643271) (lf 7305577260705321746440) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385055) (lf 3195245) (lf 828759099465662500) (lf 385055)) (node (lf 3288719399) (lf 6715389547731715719196) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 13422362682) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503521126143398363182) (lf 1071957875511640072) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295408787) (lf 981870490002604060) (lf 7305793455477668479024) (lf 14295408787)) (node (lf 65424633159703) (lf 8265105201110486532124) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843415) (lf 8412724209487914467392) (lf 1843415) (lf 1843415)) (node (lf 7986667575) (lf 7674584201973245181964) (lf 7986667575) (lf 7986667575))) (node (node (lf 86322065875085) (lf 1026920777309929483) (lf 86322065875085) (lf 86322065875085)) (node (lf 140750441922736) (lf 1117012562409111592) (lf 140750441922736) (lf 140750441922736)) (node (lf 123710025195679) (lf 8265105231896812109908) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178765) (lf 7305703368091958116372) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 7674728324857902694426) (lf 10000375941)) (node (lf 127005875364007) (lf 981902372551442443) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638077641) (lf 7379562420672666271798) (lf 15638077641) (lf 15638077641)) (node (lf 9076843046387410583718) (lf 693629111553441800) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695903) (lf 3375481) (lf 8191246171619522560036) (lf 1695903)) (node (lf 26941189365801) (lf 7822239228152575868956) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 1008922871206674490) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107185) (lf 8191246156226359771144) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 47832446984211) (lf 116553870016523) (lf 999906881764573252) (lf 47832446984211)) (node (lf 105015642742935) (lf 864785690750451752) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 136352864600136) (lf 52232909905947) (lf 52232909905947)) (node (lf 16712130745) (lf 999900281742016524) (lf 16712130745) (lf 16712130745))) (node (node (lf 10671579287) (lf 131948912001035) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 864785690750566444) (lf 15235375299) (lf 15235375299)) (node (lf 15101321437) (lf 8486511197877514797142) (lf 15101321437) (lf 15101321437)) (node (lf 3162391) (lf 8191246162823429537812) (lf 3162391) (lf 3162391)))) (node (node (node (lf 40134926016521) (lf 3211601) (lf 127554489204768) (lf 40134926016521)) (node (lf 10994466657705893576714) (lf 1117012562409111563) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 117659958689846) (lf 7449747535) (lf 7449747535)) (node (lf 1117024664621465800) (lf 936823494652723208) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 14026940557) (lf 3359103) (lf 936849888703545382) (lf 14026940557)) (node (lf 132503030849709) (lf 1116978477548388380) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832804037) (lf 1117024657037197370) (lf 14832804037) (lf 14832804037)) (node (lf 8892402629997261095088) (lf 828743704692031500) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1237129) (lf 819749693805658123) (lf 127556503715908) (lf 1237129)) (node (lf 1581241) (lf 136347495383080) (lf 1581241) (lf 1581241)) (node (lf 999920078253801626) (lf 8486511190180933402696) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 210014640652382) (lf 1044949472155140108) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1335331) (lf 1116998268757737483) (lf 1335331) (lf 1335331)) (node (lf 1026937276696404162) (lf 8412580083304722071596) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15369789603) (lf 9150612004428334268512) (lf 15369789603) (lf 15369789603)) (node (lf 3211553) (lf 7674593214670058078230) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 738675003700281370) (lf 1106053)) (node (lf 55528357437477) (lf 15033171975) (lf 55528357437477) (lf 55528357437477)) (node (lf 7896134315035445444742) (lf 136350985551916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1062977070778040484) (lf 7231754255613330292744) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 9887652990688889487364) (lf 3408225) (lf 936856480001851424) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 1117024658312331376) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 8855464076158700388406) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941733) (lf 7231916385199915925512) (lf 1941733) (lf 1941733))) (node (node (lf 12013756563) (lf 819740903416971292) (lf 127555698245674) (lf 12013756563)) (node (lf 12282388627) (lf 117658213859356) (lf 12282388627) (lf 12282388627)) (node (lf 14430036119) (lf 8855392024062220468288) (lf 14430036119) (lf 14430036119)) (node (lf 958565) (lf 7453178237092054122508) (lf 958565) (lf 958565))) (node (node (lf 1286173) (lf 900819990092513334) (lf 1071984268622544976) (lf 1286173)) (node (lf 864796144030826654) (lf 1026937269984591912) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338139) (lf 136354072559706) (lf 6510338139) (lf 6510338139)) (node (lf 3350935) (lf 855774099086278676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3391803) (lf 8191120065332397817882) (lf 872488965)) (node (lf 56628540153895) (lf 16644137080) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399367) (lf 8855446056262632734764) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777063) (lf 8781316786604770230280) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187979) (lf 3309935) (lf 1044931881579446308) (lf 1187979)) (node (lf 7449468967) (lf 94568469331996) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898670224) (lf 1008916274136809530) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192058031) (lf 936853185225162760) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537312389) (lf 1026906486276390940) (lf 8191246178216592326704) (lf 10537312389)) (node (lf 11437512780695877238806) (lf 8412697168098940895260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101239497) (lf 8855464081656258527296) (lf 15101239497) (lf 15101239497)) (node (lf 16577781975) (lf 7453232280287582666764) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321998758028) (lf 1080963973643681803) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033730115) (lf 1117024657037197352) (lf 5033730115) (lf 5033730115)) (node (lf 8265145767599913156766) (lf 8412697198885266473044) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326221) (lf 936849887495585812) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 1044949473094664218) (lf 13221666949)) (node (lf 1035927981531652230) (lf 1026938369496236043) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560226109437932765320) (lf 8412580088802280210486) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835916005) (lf 7231817306008113594376) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1140957193) (lf 3473785) (lf 8781587017975575740452) (lf 1140957193)) (node (lf 62126769446959) (lf 8412535038512355262492) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569923) (lf 1026938369496236090) (lf 14698569923) (lf 14698569923)) (node (lf 141303419363537) (lf 8191291192222633558024) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10256777044238822162438) (lf 123154362794024) (lf 999907981276201030) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 1008900880973791272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955624935450) (lf 8855392028460266979400) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 16712016057) (lf 909831587729326092) (lf 16712016057) (lf 16712016057))) (node (node (lf 14966579351) (lf 900825483422728203) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021443) (lf 981879282807029804) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345490641) (lf 9150621006130030886998) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293463) (lf 1044949472692011028) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9740205152083120300038) (lf 3375445) (lf 936845484885409824) (lf 9740205152083120300038)) (node (lf 11745452195) (lf 1035951068658057312) (lf 11745452195) (lf 11745452195)) (node (lf 6375989319) (lf 126456051843126) (lf 6375989319) (lf 6375989319)) (node (lf 15906463915) (lf 855774098280972296) (lf 15906463915) (lf 15906463915))) (node (node (lf 936845489248239752) (lf 3473791) (lf 999903582021730342) (lf 936845489248239752)) (node (lf 132503030833297) (lf 8043645193033766928412) (lf 132503030833297) (lf 132503030833297)) (node (lf 990909030104334484) (lf 8043681241621995257920) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958547) (lf 7453151215494289850380) (lf 958547) (lf 958547))) (node (node (lf 1515657) (lf 900814492802809900) (lf 936859785918808138) (lf 1515657)) (node (lf 1414163272303001626) (lf 1026926274868150312) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6510321755) (lf 9150666034429723279432) (lf 6510321755) (lf 6510321755)) (node (lf 17249018097) (lf 7674521155976508391444) (lf 17249018097) (lf 17249018097))) (node (node (lf 2886000675) (lf 954873081225707592) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276696404100) (lf 109962706092076) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1859779) (lf 9150621013826612281444) (lf 1859779) (lf 1859779)) (node (lf 3326241) (lf 104465953898518) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 127555698081814) (lf 155653)) (node (lf 11476967587) (lf 1026930675263766600) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 8412616112101741101100) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604257418382426148) (lf 999883787524096026) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 106507) (lf 3359063) (lf 114361557975072) (lf 106507)) (node (lf 59926672416811) (lf 1117015860944044043) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966989007) (lf 9150539923744552026166) (lf 14966989007) (lf 14966989007)) (node (lf 130857723248842) (lf 855775197792616456) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5570207763) (lf 105562176487435) (lf 7674737338654227218470) (lf 5570207763)) (node (lf 8855301943827497320592) (lf 9150449837458353291292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641372183) (lf 116561118134336) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 5682272791614206427148) (lf 811059) (lf 811059))) (node (node (lf 50031738740763) (lf 963864887317676076) (lf 1071978769856446558) (lf 50031738740763)) (node (lf 4094124077) (lf 1008916274136809512) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 131955623329876) (lf 6241820701) (lf 6241820701)) (node (lf 17248821441) (lf 855768601528057876) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204359) (lf 3506477) (lf 882790193923620890) (lf 1204359)) (node (lf 125905692565667) (lf 15301927012) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 8043744281021662281772) (lf 1646665) (lf 1646665)) (node (lf 61029808365639) (lf 5682263782215928414216) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 702640716170477700) (lf 3391845) (lf 127557308121120) (lf 702640716170477700)) (node (lf 792728653582860428) (lf 10469310492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716473473078771728) (lf 900825483422728250) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1957999) (lf 104465953783816) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509573) (lf 10469212171) (lf 891813893100847152) (lf 46731190509573)) (node (lf 12349489316) (lf 131951865233436) (lf 12349489316) (lf 12349489316)) (node (lf 9076798001593970114710) (lf 8855401031261475225664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 747674506507845644) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537051025429) (lf 963870384875814966) (lf 33537051025429) (lf 33537051025429)) (node (lf 1441187618913386528) (lf 1026938369496236072) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510338079) (lf 126459138850916) (lf 6510338079) (lf 6510338079)) (node (lf 3383707) (lf 7231871355800711905300) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 909828290133966874) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 1026937272601968724) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147913) (lf 9150666019036560490540) (lf 128106595147913) (lf 128106595147913)) (node (lf 127008828350631) (lf 828744803935240200) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 3482023) (lf 127555698196516) (lf 1302667)) (node (lf 11745452199) (lf 8486276978811053899804) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 14362001466) (lf 6107603027) (lf 6107603027)) (node (lf 62129856946257) (lf 7453367386077380771848) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1745045) (lf 100064886702120) (lf 111063426596938) (lf 1745045)) (node (lf 105015777091751) (lf 9150593952646429409308) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040021) (lf 116561655005256) (lf 2040021) (lf 2040021)) (node (lf 206716307161204) (lf 7453250294686092181516) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302559) (lf 475143) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 7822239236948668891180) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 9150611997831264501844) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 999903580813770772) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3424585) (lf 936838887815544864) (lf 319495)) (node (lf 26940786647049) (lf 1117010364392734806) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698537163) (lf 7822320307239519846454) (lf 14698537163) (lf 14698537163)) (node (lf 136905372803301) (lf 747672307484590088) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3288473609) (lf 3375485) (lf 7305703377987562766374) (lf 3288473609)) (node (lf 62126769446953) (lf 10469457948) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544308438262509879364) (lf 1080983764853276730) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507057660081) (lf 5534689831825006821388) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14429708439) (lf 126453166161960) (lf 1071971072872398928) (lf 14429708439)) (node (lf 9076653868811560468630) (lf 981884780365135912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 9150548940839411433544) (lf 121510733373595) (lf 121510733373595)) (node (lf 892989) (lf 1044942875085275148) (lf 892989) (lf 892989))) (node (node (lf 53330676293663) (lf 12886040640) (lf 53330676293663) (lf 53330676293663)) (node (lf 97926681115941660810297348) (lf 1116987273641410604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913040483) (lf 8486529214475047567450) (lf 6913040483) (lf 6913040483)) (node (lf 3277083) (lf 104463671230486) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3408169) (lf 7305793441184017317910) (lf 155659)) (node (lf 12013854883) (lf 14228185172) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 116559775957036) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108474425509) (lf 12752191605) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1155211) (lf 3359067) (lf 108864402407456) (lf 1155211)) (node (lf 90673421238059478307651620) (lf 1080989262411497483) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714443) (lf 8265123229802647207990) (lf 16040714443) (lf 16040714443)) (node (lf 130857051963562) (lf 8191102041038283653128) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10134659219) (lf 123154362793995) (lf 1044949473899970598) (lf 10134659219)) (node (lf 3959873587) (lf 8043681221830785957916) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419007622332438) (lf 125357211287616) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023635) (lf 6051225687487578062860) (lf 2023635) (lf 2023635))) (node (node (lf 120407060603027) (lf 1008900880973791243) (lf 8191291225207982391364) (lf 120407060603027)) (node (lf 4094009373) (lf 15033172008) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 125358687682646) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 738671705165398036) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3244337) (lf 828753601236353050) (lf 1335435)) (node (lf 125905692565637) (lf 15435874315) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 9150548925446248644652) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012121219110) (lf 828743704423596040) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 139275) (lf 3359079) (lf 7305658340891777351716) (lf 139275)) (node (lf 1062946280693858444) (lf 1008892084880736284) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353737) (lf 1008911876090232890) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584210991) (lf 936849886690279432) (lf 7584210991) (lf 7584210991))) (node (node (lf 1243039678052057092) (lf 963856091224653852) (lf 1071957878195994672) (lf 1243039678052057092)) (node (lf 12349374612) (lf 8855392004271011168284) (lf 12349374612) (lf 12349374612)) (node (lf 1761493) (lf 8486484164185122619456) (lf 1761493) (lf 1761493)) (node (lf 974903) (lf 882782497342226444) (lf 974903) (lf 974903))) (node (node (lf 51129505521677) (lf 1008906381149601846) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115624272048) (lf 1026940568519524392) (lf 106115624272048) (lf 106115624272048)) (node (lf 6376054863) (lf 136354877866086) (lf 6376054863) (lf 6376054863)) (node (lf 3260681) (lf 8781397857995132813332) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 909831588668850202) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1117009263874179083) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012101) (lf 981884780365168694) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394310) (lf 7674521149379438624776) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433735) (lf 3506547) (lf 7305793448880598712356) (lf 1433735)) (node (lf 16040452263) (lf 7084369465202851627036) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 15435874362) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171696) (lf 8781532959386884407304) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14295408773) (lf 1105960) (lf 130854635896942) (lf 14295408773)) (node (lf 135802102669463) (lf 9150666010240467468316) (lf 135802102669463) (lf 135802102669463)) (node (lf 2040009) (lf 125357748158536) (lf 2040009) (lf 2040009)) (node (lf 17249018103) (lf 104465953816588) (lf 17249018103) (lf 17249018103))) (node (node (lf 2080595991) (lf 119852807700491) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 8486322023603420708908) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457348688) (lf 8855419057754612645974) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227925) (lf 8191237155624174780436) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3244363) (lf 882796790993436704) (lf 1368199)) (node (lf 1400875) (lf 1026940568519524363) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 8855337975369133785142) (lf 5436465227) (lf 5436465227)) (node (lf 1117024664621465828) (lf 882780298318970888) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5436219409) (lf 3473789) (lf 882806693175001126) (lf 5436219409)) (node (lf 91882494649641645491191824) (lf 1026906483658801180) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308438262509764628) (lf 1035953265466703930) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303419117745) (lf 6124985642184786214924) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10134659209) (lf 136347495235595) (lf 891820491110137924) (lf 10134659209)) (node (lf 12953526455) (lf 119852807700520) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 8855419050058031251528) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105565) (lf 1044943974596919308) (lf 2105565) (lf 2105565))) (node (node (lf 10625612834976808796176) (lf 1008911878707740736) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111478853765) (lf 7896071249239915102252) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 9150666044325327929434) (lf 15504023779) (lf 15504023779)) (node (lf 3490077) (lf 7674584207470803320854) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548883) (lf 3162411) (lf 8191246163922941165590) (lf 548883)) (node (lf 8338730055520019054755) (lf 14362001419) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 125355869110316) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474179749) (lf 5682227753418909384712) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155085) (lf 3539291) (lf 15570812960) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 1080990363735162982) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 8412724203990356328502) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 7674611221371986198536) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 774704900767711243) (lf 104465954062378) (lf 10403111059)) (node (lf 1466531) (lf 8855337961075482624028) (lf 1466531) (lf 1466531)) (node (lf 16577716439) (lf 7896161332227578953792) (lf 16577716439) (lf 16577716439)) (node (lf 1728691) (lf 855768600991186956) (lf 1728691) (lf 1728691))) (node (node (lf 981871590655615114) (lf 100059450884107) (lf 1044949476047454278) (lf 981871590655615114)) (node (lf 105565935550638) (lf 16643981352) (lf 105565935550638) (lf 105565935550638)) (node (lf 1826911) (lf 125358956118106) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 882786895388737556) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3424567) (lf 828755800259641370) (lf 1597603)) (node (lf 30239321546787) (lf 16107266160) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490512069) (lf 9150566939844758159404) (lf 13490512069) (lf 13490512069)) (node (lf 128108608643239) (lf 7674512142180183867400) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647199) (lf 3342701) (lf 855780697229885476) (lf 647199)) (node (lf 7449485359) (lf 774704901707366428) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670280) (lf 954873077803057210) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194343) (lf 882809989696618504) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537312403) (lf 1008892087498440732) (lf 7674728336952530599984) (lf 10537312403)) (node (lf 1396146124410372118) (lf 8412679153700431380508) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 16711868617) (lf 8486511185782886891584) (lf 16711868617) (lf 16711868617)) (node (lf 16712130791) (lf 828753600296828940) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230805) (lf 1026920779927552054) (lf 121506572230805) (lf 121506572230805)) (node (lf 140750441873584) (lf 1026943867054456872) (lf 140750441873584) (lf 140750441873584)) (node (lf 122610245099727) (lf 8412679184486756958292) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195149) (lf 1044931880505704468) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 1044942876024799258) (lf 11074117765)) (node (lf 819750800901554310) (lf 1008923973335646294) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027399305) (lf 105565330604086) (lf 14027399305) (lf 14027399305)) (node (lf 9076870068535266164902) (lf 6125012661583527231496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695919) (lf 3408249) (lf 1044943976207532068) (lf 1695919)) (node (lf 35737416622125) (lf 7896026204447548293148) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 1026937269984591930) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363561) (lf 1044943974328483848) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 47832447049751) (lf 116557561364520) (lf 127556503666756) (lf 47832447049751)) (node (lf 135802505322663) (lf 11543085096) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 8043735289215570313288) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018089) (lf 127555697999884) (lf 17249018089) (lf 17249018089))) (node (node (lf 12819095707) (lf 136347495383051) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 900814488306401324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212113) (lf 8855446079352376918102) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211543) (lf 1044943975133790228) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740061023700435124228) (lf 3244369) (lf 101166881308704) (lf 9740061023700435124228)) (node (lf 10994520702000933650442) (lf 1026943867054456839) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302214727) (lf 119858981978166) (lf 5302214727) (lf 5302214727)) (node (lf 1117024664621449416) (lf 999873890375434248) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 11879456905) (lf 3383707) (lf 999900283486847014) (lf 11879456905)) (node (lf 132504104607919) (lf 7379562406379015110684) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832803989) (lf 109964048269376) (lf 14832803989) (lf 14832803989)) (node (lf 9445818464107209818288) (lf 855765302456254476) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1515671) (lf 94561892663307) (lf 936857586895552582) (lf 1515671)) (node (lf 16711688377) (lf 12885426216) (lf 16711688377) (lf 16711688377)) (node (lf 990912328639266970) (lf 9150593976835685220424) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 25636552814) (lf 1071984264059142156) (lf 25636552814) (lf 25636552814))) (node (node (lf 2617548835) (lf 13422878792) (lf 2617548835) (lf 2617548835)) (node (lf 954873085387358340) (lf 8486367059599694495788) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892579) (lf 9150621011627589025888) (lf 1892579) (lf 1892579)) (node (lf 3244321) (lf 828759098526138390) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 747682203089240090) (lf 1138821)) (node (lf 10773096719422698307588) (lf 15033491552) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486430125394151096454) (lf 8265096202707324796972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1044961022799544484) (lf 7305541231908302716936) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 86321394720901) (lf 3440993) (lf 127556502716448) (lf 86321394720901)) (node (lf 97318390243469) (lf 774704900767809564) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 9150611981338590085174) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941677) (lf 7305703361494888349704) (lf 1941677) (lf 1941677))) (node (node (lf 14161240211) (lf 85765799510027) (lf 1071957877793341482) (lf 14161240211)) (node (lf 12416606373) (lf 119857237147676) (lf 12416606373) (lf 12416606373)) (node (lf 122609976631495) (lf 9150539929242110165056) (lf 122609976631495) (lf 122609976631495)) (node (lf 958549) (lf 7674539165976971395084) (lf 958549) (lf 958549))) (node (node (lf 18143888236565) (lf 900819985864507403) (lf 1071984269562069086) (lf 18143888236565)) (node (lf 105015575691422) (lf 1035944469373550632) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690001999) (lf 125359358771296) (lf 53332690001999) (lf 53332690001999)) (node (lf 3449251) (lf 7305649324896429572116) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 1044928582373425178) (lf 1409359877)) (node (lf 30239724199971) (lf 963886877550231636) (lf 30239724199971) (lf 30239724199971)) (node (lf 128107132035271) (lf 9150593961442522431532) (lf 128107132035271) (lf 128107132035271)) (node (lf 135805324288199) (lf 675614713043927048) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187975) (lf 3342703) (lf 104465954013220) (lf 1187975)) (node (lf 11879702699) (lf 7822194192156302082076) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906933904) (lf 1026930672914726970) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040911055) (lf 999903580008464392) (lf 16040911055) (lf 16040911055))) (node (node (lf 1286293) (lf 1080949679992307723) (lf 1044943977012838448) (lf 1286293)) (node (lf 1396180759362191382) (lf 8486484144393913319452) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 16711950549) (lf 9150611986836148224064) (lf 16711950549) (lf 16711950549)) (node (lf 16577781943) (lf 7674593209172499939340) (lf 16577781943) (lf 16577781943))) (node (node (lf 120956816408724) (lf 1080963975456096310) (lf 120956816408724) (lf 120956816408724)) (node (lf 5033746499) (lf 819749694074175532) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708973726) (lf 8486484175180238897236) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162383) (lf 882809990501924884) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 8781650062872800903194) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 1026938372113596502) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 8486367065097252634678) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 7305604282303086018568) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2214731789) (lf 3506553) (lf 1044957170347261988) (lf 2214731789)) (node (lf 35737416605737) (lf 8855256896282189807644) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 1117010363385823290) (lf 14698569875) (lf 14698569875)) (node (lf 141303419363505) (lf 1044949471886704648) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10256777044239291965446) (lf 123151745089547) (lf 127556637884486) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 1035922479140667432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765561280206010400794) (lf 9150539933640156676168) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1153058410315186360) (lf 936853185493598220) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14966841503) (lf 900825487919087680) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 1008900880973905964) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305041) (lf 8412724223781565628506) (lf 15101305041) (lf 15101305041)) (node (lf 3326231) (lf 1044957169273520148) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13490004101) (lf 3391829) (lf 127555160375328) (lf 13490004101)) (node (lf 783720904639398026) (lf 1035951068926492768) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 131953610063926) (lf 7449731143) (lf 7449731143)) (node (lf 16040878283) (lf 7305649318299359805448) (lf 16040878283) (lf 16040878283))) (node (node (lf 1204243) (lf 3506559) (lf 127556100866086) (lf 1204243)) (node (lf 132504104607889) (lf 8265006121918684200988) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761367) (lf 8265042170506912530496) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 7674512144379207122956) (lf 974947) (lf 974947))) (node (node (lf 101165137297544) (lf 11543085063) (lf 999913479236993104) (lf 101165137297544)) (node (lf 1414163272302936090) (lf 1116998268757737512) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6241869909) (lf 119860995244116) (lf 6241869909) (lf 6241869909)) (node (lf 17249018081) (lf 8191029990041315360788) (lf 17249018081) (lf 17249018081))) (node (node (lf 3422871587) (lf 963880277192015879) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 7822320301741961707564) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 9150666049822886068324) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 882806692101259286) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3260711) (lf 936853186164686870) (lf 286725)) (node (lf 12013838499) (lf 1035937874518523976) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 8486403088396713525292) (lf 56630687883331) (lf 56630687883331)) (node (lf 13134604253569890156580) (lf 101166210785318) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 221195) (lf 3408215) (lf 122058139484192) (lf 221195)) (node (lf 26941055082509) (lf 1117015862219309152) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 8265105215404137693238) (lf 16040730831) (lf 16040730831)) (node (lf 130857723248810) (lf 7231871349203642138632) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1812127763) (lf 109960223064075) (lf 8191246172719034187814) (lf 1812127763)) (node (lf 1080969475564880016) (lf 109961632350236) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 65426780905495) (lf 117660629778496) (lf 65426780905495) (lf 65426780905495)) (node (lf 679987) (lf 855766401967898636) (lf 679987) (lf 679987))) (node (node (lf 85231410240267290920763402) (lf 963864884028997643) (lf 8191246189211708604484) (lf 85231410240267290920763402)) (node (lf 4094124061) (lf 1117002666804314152) (lf 4094124061) (lf 4094124061)) (node (lf 15101305051) (lf 136353669906516) (lf 15101305051) (lf 15101305051)) (node (lf 1157561459784024256) (lf 7231817312605183361044) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1335431) (lf 3522861) (lf 891797393312579610) (lf 1335431)) (node (lf 15369281699) (lf 15301640203) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453701) (lf 8265105209906579554348) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808365607) (lf 666607513789169672) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 774698310208405636) (lf 3424613) (lf 130857453862944) (lf 774698310208405636)) (node (lf 1062946280693907620) (lf 954848888546983964) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461298454544) (lf 12885426234) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211047) (lf 882806691161735176) (lf 7584211047) (lf 7584211047))) (node (node (lf 1243008891726479364) (lf 10470121500) (lf 936849889374634032) (lf 1243008891726479364)) (node (lf 12349489300) (lf 136349911810076) (lf 12349489300) (lf 12349489300)) (node (lf 15101255893) (lf 9150548936441364922432) (lf 15101255893) (lf 15101255893)) (node (lf 8121147447) (lf 792710503452639244) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 963870381587218443) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 1035945568885194792) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376087639) (lf 131956697071716) (lf 6376087639) (lf 6376087639)) (node (lf 3178761) (lf 7305658332095684329492) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 936849887898239002) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1035944471588290644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 900819985864540214) (lf 14027399365) (lf 14027399365)) (node (lf 135805726941383) (lf 855766401699463176) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433739) (lf 3359091) (lf 882809991575666724) (lf 1433739)) (node (lf 12819226795) (lf 8855211860285916020764) (lf 12819226795) (lf 12819226795)) (node (lf 5704933443) (lf 14630469690) (lf 5704933443) (lf 5704933443)) (node (lf 62129856946225) (lf 7674728314962298044424) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10537312389) (lf 3892641803) (lf 114361961480272) (lf 10537312389)) (node (lf 105015777091735) (lf 8486529180390187106332) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950537) (lf 117661166649416) (lf 16711950537) (lf 16711950537)) (node (lf 206716307161204) (lf 7231916387398939181068) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214846491) (lf 475147) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 8043600165833586163756) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051153) (lf 8265123247394833252438) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326223) (lf 127556100718612) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3457353) (lf 127554354970656) (lf 581639)) (node (lf 1333091880732508196) (lf 1117010363385823243) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698504387) (lf 7896107283534492270646) (lf 14698504387) (lf 14698504387)) (node (lf 132506789388489) (lf 792708304429383688) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5435957257) (lf 3391869) (lf 7674638259462424887334) (lf 5435957257)) (node (lf 62126769446929) (lf 954848888547131420) (lf 62126769446929) (lf 62126769446929)) (node (lf 12544308438262509879316) (lf 1117012562409111610) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419314385) (lf 5682263784414951669772) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14429905047) (lf 131950455947304) (lf 127558248497246) (lf 14429905047)) (node (lf 12953526455) (lf 1026920777309929512) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 8265123239698251857992) (lf 122610245066955) (lf 122610245066955)) (node (lf 761917) (lf 7453376395475658784780) (lf 761917) (lf 761917))) (node (node (lf 35736342732817) (lf 954868679756480523) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907571876035) (lf 7379562415175108132908) (lf 125907571876035) (lf 125907571876035)) (node (lf 6778806339) (lf 9150612001129799385178) (lf 6778806339) (lf 6778806339)) (node (lf 3326235) (lf 891795194289324054) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286731) (lf 3424553) (lf 7674728322658879438870) (lf 286731)) (node (lf 15235080355) (lf 14227767307) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 117659287601196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909316706469) (lf 111063426048074) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1269899) (lf 3391835) (lf 111063425695776) (lf 1269899)) (node (lf 90673421184014633310388236) (lf 1117018059967332363) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966972615) (lf 8412697182392592056374) (lf 14966972615) (lf 14966972615)) (node (lf 1941613) (lf 1044926382142177288) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 131950455947275) (lf 8781587019075087368230) (lf 10403094675)) (node (lf 3691405347) (lf 8265042150715703230492) (lf 3691405347) (lf 3691405347)) (node (lf 14967038163) (lf 126456722931776) (lf 14967038163) (lf 14967038163)) (node (lf 2023603) (lf 6125012663782550487052) (lf 2023603) (lf 2023603))) (node (node (lf 120407194820755) (lf 1026915279751708683) (lf 1044949475913236548) (lf 120407194820755)) (node (lf 106115691372719) (lf 15301640232) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101304989) (lf 131955757547606) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 747678904554356756) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3309873) (lf 855775199000576026) (lf 1597579)) (node (lf 15369281669) (lf 16107044871) (lf 15369281669) (lf 15369281669)) (node (lf 1477224663142154308) (lf 8265123224305089069100) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 13208400238163494748198) (lf 855765302187819016) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385041) (lf 3424615) (lf 7674593222366639472676) (lf 385041)) (node (lf 1433647) (lf 1026906483658653724) (lf 1433647) (lf 1433647)) (node (lf 123709085524113) (lf 1026926274868150330) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449927759) (lf 999900281473581064) (lf 7449927759) (lf 7449927759))) (node (node (lf 1243039678521843716) (lf 963856087935844363) (lf 936853187909517360) (lf 1243039678521843716)) (node (lf 1499191) (lf 9150539909450900865052) (lf 1499191) (lf 1499191)) (node (lf 15101255881) (lf 8855419045659984740416) (lf 15101255881) (lf 15101255881)) (node (lf 7986798679) (lf 891789696731185164) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663781805736280076) (lf 1008906378532012043) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119024) (lf 1035947767908483112) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 105784551419033653416149022) (lf 136355548954736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293449) (lf 7305676346494193844244) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 936853186433122330) (lf 11074084997)) (node (lf 100617059360931) (lf 1117009265149542484) (lf 100617059360931) (lf 100617059360931)) (node (lf 13490495625) (lf 1026920777309962294) (lf 13490495625) (lf 13490495625)) (node (lf 9076870068535266394278) (lf 8191029983444245594120) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695879) (lf 3539315) (lf 7674728330355460833316) (lf 1695879)) (node (lf 16040583343) (lf 7379517370382741323804) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 16107044922) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792527724592) (lf 7453376393276635529224) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1237015) (lf 327691) (lf 891820490707484740) (lf 1237015)) (node (lf 105015642841255) (lf 819749693805658152) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867253227720) (lf 126457259802696) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 141303956299961) (lf 909828289194442764) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 6375596059) (lf 119856096297018) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 8855256905078282829868) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457348640) (lf 9150566962934502342742) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277077) (lf 1044942875622146068) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3342667) (lf 891803990382395424) (lf 1630343)) (node (lf 32438747504683) (lf 1026940571136852058) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465223) (lf 9150485880549023481910) (lf 5436465223) (lf 5436465223)) (node (lf 1080992019110461640) (lf 891787497707929608) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731940489) (lf 3506557) (lf 891813892429758502) (lf 9731940489)) (node (lf 91882494649641645491159056) (lf 1035913683047759900) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14295916741) (lf 1080989262411497530) (lf 14295916741) (lf 14295916741)) (node (lf 9445818464107210014928) (lf 6272559594774731063308) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12416376981) (lf 136348770959400) (lf 936856487383924804) (lf 12416376981)) (node (lf 136902151184567) (lf 123151745237032) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253867210) (lf 9150566955237920948296) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1941725) (lf 8781559983183671934988) (lf 1941725) (lf 1941725))) (node (node (lf 10625756950164884652048) (lf 1008911876090232843) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907571875973) (lf 8043645201829859950636) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876195) (lf 8486529217773582450784) (lf 1876195) (lf 1876195)) (node (lf 3522845) (lf 828753600967917590) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548899) (lf 3195179) (lf 1044943975268007958) (lf 548899)) (node (lf 1351717) (lf 14630469643) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 126455380754476) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307497435301) (lf 630578716770140168) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 130854635290656) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 1117019160754192486) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 8855446061760190873654) (lf 53331750412361) (lf 53331750412361)) (node (lf 1639371844329701420) (lf 828759097586614280) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 12013723795) (lf 774704907143184412) (lf 891813892698193962) (lf 12013723795)) (node (lf 1466515) (lf 9150485866255372320796) (lf 1466515) (lf 1466515)) (node (lf 14967038103) (lf 8043735284817523802176) (lf 14967038103) (lf 14967038103)) (node (lf 135255098540210) (lf 7231817308207136849932) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 981870491076804746) (lf 864791188308672523) (lf 1044957172628963398) (lf 981870491076804746)) (node (lf 105565935550622) (lf 981901273039798312) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332690034775) (lf 126458467762266) (lf 53332690034775) (lf 53332690034775)) (node (lf 3285391) (lf 891794094777696276) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 855777398023864346) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 16644104312) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 8412724198492798189612) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805726957799) (lf 8191020976244990836744) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647215) (lf 3244399) (lf 7305703376888051138596) (lf 647215)) (node (lf 3154468903) (lf 7084324429206577840156) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322158224) (lf 963880277192015930) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16175194319) (lf 891817188951375880) (lf 16175194319) (lf 16175194319))) (node (node (lf 117108525670547) (lf 1008892084880637963) (lf 8191237171017337569328) (lf 117108525670547)) (node (lf 1396180759362289702) (lf 9150548916650155622428) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1761481) (lf 9150593972437638709312) (lf 1761481) (lf 1761481)) (node (lf 16712130775) (lf 7231871351402665394188) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506572230797) (lf 1035927979182309430) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 1035951066443415592) (lf 1597507) (lf 1597507)) (node (lf 122610245099679) (lf 9150548947436481200212) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244301) (lf 882806691967041556) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 7674737332057157451802) (lf 13221601413)) (node (lf 1035923583015338118) (lf 1008923970718318603) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035209) (lf 7896071254737473241142) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870067985174806694) (lf 828747002958528520) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574581133446) (lf 3424633) (lf 8191291207615796346916) (lf 7600842271574581133446)) (node (lf 35737416622121) (lf 8043600157037493141532) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134467) (lf 1117009263874179130) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074449) (lf 7674755336560062316552) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10256632915856606773254) (lf 117656804573224) (lf 1071964475802632260) (lf 10256632915856606773254)) (node (lf 135802505322647) (lf 963864884028997672) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287955625001034) (lf 8265096218100487585864) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 141303956185273) (lf 1071957875780075532) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14966579355) (lf 900825483422728199) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 11543199788) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 9150593984532266614870) (lf 15101321425) (lf 15101321425)) (node (lf 3227927) (lf 8781541973183208931348) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740205138888510980100) (lf 3260753) (lf 882802288551657504) (lf 9740205138888510980100)) (node (lf 11745468587) (lf 1026943869403299936) (lf 11745468587) (lf 11745468587)) (node (lf 6375989323) (lf 123157516910646) (lf 6375989323) (lf 6375989323)) (node (lf 16040960227) (lf 127552475889672) (lf 16040960227) (lf 16040960227))) (node (node (lf 14026940553) (lf 3408255) (lf 127555698212902) (lf 14026940553)) (node (lf 106114751766673) (lf 105563585773596) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295802005) (lf 7822320312737077985344) (lf 14295802005) (lf 14295802005)) (node (lf 9445818464106941382832) (lf 7231790286609372577804) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1220745) (lf 864785690750451723) (lf 999907981678854214) (lf 1220745)) (node (lf 2039993) (lf 981890277923356712) (lf 2039993) (lf 2039993)) (node (lf 999919527894007962) (lf 8855464086054305038408) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 25636552798) (lf 7231799298206673846292) (lf 25636552798) (lf 25636552798))) (node (node (lf 2885984291) (lf 13422362635) (lf 2885984291) (lf 2885984291)) (node (lf 1026930679425286276) (lf 8855301941074556616748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007363) (lf 9150666047623862812768) (lf 15504007363) (lf 15504007363)) (node (lf 3277089) (lf 7305703369191469744150) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 765696601867157530) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 15033171979) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 8412670155297269645356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1062975421309026468) (lf 7674476113383164837896) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 95118293082253) (lf 3490145) (lf 936857579513495584) (lf 95118293082253)) (node (lf 130304007577765) (lf 819740897712603164) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750363153) (lf 8855473083357955145782) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177957) (lf 7674638242969750470664) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 864776894657298443) (lf 909831589742592042) (lf 7748434236364146507923)) (node (lf 12416606357) (lf 123155772080156) (lf 12416606357) (lf 12416606357)) (node (lf 118211661586583) (lf 8043744292016778559552) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 8191048000041778364428) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236557) (lf 12214919222) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 1117009263874179112) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 126458870415456) (lf 6510338135) (lf 6510338135)) (node (lf 3482023) (lf 7674584206371291693076) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 8781415875692177211418) (lf 2483101701)) (node (lf 56628003266595) (lf 1008922873824018516) (lf 56628003266595) (lf 56628003266595)) (node (lf 114912455614601) (lf 9150611975841031946284) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805324288167) (lf 6051207670890045292552) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1302673) (lf 3375473) (lf 891813892295540772) (lf 1302673)) (node (lf 11879702695) (lf 8043555121041219354652) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898621072) (lf 1080973869248479290) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16040911023) (lf 127556100620296) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295474325) (lf 1116978477548142599) (lf 1044949474571059248) (lf 14295474325)) (node (lf 11437512780695877238806) (lf 9150566931048665137180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843413) (lf 8855473088855513284672) (lf 1843413) (lf 1843413)) (node (lf 16577650871) (lf 1044926382410612748) (lf 16577650871) (lf 16577650871))) (node (node (lf 120956816408716) (lf 1116992772475125814) (lf 120956816408716) (lf 120956816408716)) (node (lf 5570617411) (lf 7084369473998944649260) (lf 5570617411) (lf 5570617411)) (node (lf 1008928926708908190) (lf 8855419056655101018196) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211535) (lf 891817189756682260) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3260743) (lf 747687700647411744) (lf 1105927)) (node (lf 26940786663461) (lf 1035945571368353878) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486230763019452426) (lf 8855301946572114755638) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 136905372803303) (lf 7674539163777948139528) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288473613) (lf 3539321) (lf 828755801064947750) (lf 3288473613)) (node (lf 62125695672361) (lf 9150404801462079504412) (lf 62125695672361) (lf 62125695672361)) (node (lf 8043744303020015894674) (lf 1008926169741606970) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507191877809) (lf 8781587002582412951560) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517546408279781031942) (lf 123154631229480) (lf 1071965575314260038) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 1116987273641295912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 8043744296414825070664) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 958573) (lf 999903580276899852) (lf 958573) (lf 958573))) (node (node (lf 999903581552459926) (lf 12885426183) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042021381) (lf 1026915279751823404) (lf 55531042021381) (lf 55531042021381)) (node (lf 17248821457) (lf 8486511200076538052698) (lf 17248821457) (lf 17248821457)) (node (lf 3162395) (lf 828747003898052630) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13490069641) (lf 3424597) (lf 12752191520) (lf 13490069641)) (node (lf 1417261) (lf 1080987064931844192) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 136351656640566) (lf 7449862223) (lf 7449862223)) (node (lf 16040878251) (lf 7674584199774221926408) (lf 16040878251) (lf 16040878251))) (node (node (lf 1543675923) (lf 3539327) (lf 7305793449980110340134) (lf 1543675923)) (node (lf 864788446912544912) (lf 8412580074508629049372) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470535) (lf 8412616123096857378880) (lf 52232641470535) (lf 52232641470535)) (node (lf 974931) (lf 8191020978444014092300) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 11543085067) (lf 127557309022288) (lf 1269787)) (node (lf 11584825526706189451290) (lf 13422362664) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241869853) (lf 123159530176596) (lf 6241869853) (lf 6241869853)) (node (lf 17249018049) (lf 6051225691885624573972) (lf 17249018049) (lf 17249018049))) (node (node (lf 6644097059) (lf 963880280480464968) (lf 6644097059) (lf 6644097059)) (node (lf 47833655337027) (lf 7896107278036934131756) (lf 47833655337027) (lf 47833655337027)) (node (lf 1876069) (lf 9150666050922397696102) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 891813891356016662) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 999903580947988502) (lf 548869)) (node (lf 15235063971) (lf 1080973870792310856) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 8855337969871575646252) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134604257418382180388) (lf 101166881873968) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 352267) (lf 3424599) (lf 15570763808) (lf 352267)) (node (lf 59926672416781) (lf 1035953267681312868) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893198023) (lf 8412679167994082541622) (lf 13893198023) (lf 13893198023)) (node (lf 130857723052202) (lf 7305658325498614562824) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 3422740499) (lf 1105931) (lf 1044943976341749798) (lf 3422740499)) (node (lf 1080969475564863632) (lf 7822320292945868685340) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12618104422856248672326) (lf 119859653066816) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13651122103079349665842) (lf 7674521151578461880332) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 85232590831888008332066826) (lf 981879282806915083) (lf 1044943978355015748) (lf 85232590831888008332066826)) (node (lf 4362575917) (lf 14227767336) (lf 4362575917) (lf 4362575917)) (node (lf 14832853205) (lf 119861129461846) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 7305604288900155785236) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3178801) (lf 936833390257373210) (lf 1597575)) (node (lf 11611185285) (lf 15301959780) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 8412679162496524402732) (lf 40136939708425) (lf 40136939708425)) (node (lf 56631493189671) (lf 6124985639985762959368) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 774704907479523466) (lf 3457381) (lf 828753601907441700) (lf 774704907479523466)) (node (lf 1062946280693907596) (lf 963856087935942684) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178595529) (lf 954868679756480570) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856897071) (lf 891813890416492552) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10182981046450943836164) (lf 954848891969896476) (lf 999900284157935664) (lf 10182981046450943836164)) (node (lf 101167016476820) (lf 8043735265026314502172) (lf 101167016476820) (lf 101167016476820)) (node (lf 14430150857) (lf 8265123235300205346880) (lf 14430150857) (lf 14430150857)) (node (lf 974951) (lf 101164465258508) (lf 974951) (lf 974951))) (node (node (lf 33537319477269) (lf 981884780365135883) (lf 33537319477269) (lf 33537319477269)) (node (lf 141300197744817) (lf 1117010363385823272) (lf 141300197744817) (lf 141300197744817)) (node (lf 6376087631) (lf 136354743648356) (lf 6376087631) (lf 6376087631)) (node (lf 3211529) (lf 7674593213570546450452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 999900282681540634) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 1080980467862077524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 12214288438) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407143297191) (lf 7231799291609604079624) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 3391859) (lf 891817190830424100) (lf 1695883)) (node (lf 16040452267) (lf 9150359765465805717532) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 15033172026) (lf 6107619411) (lf 6107619411)) (node (lf 62129856716849) (lf 8191237149027105013768) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670533) (lf 109960223064104) (lf 122058542874718) (lf 117108525670533)) (node (lf 101717107859607) (lf 8855464061865049227292) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843401) (lf 119860189937736) (lf 1843401) (lf 1843401)) (node (lf 206716307161204) (lf 7674638245168773726220) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214846487) (lf 1138746) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 8264961094718503436332) (lf 15235326147) (lf 15235326147)) (node (lf 53332690051105) (lf 8412697199984778100822) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178773) (lf 7305793440084505690132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122439) (lf 3162443) (lf 792724797103849504) (lf 1122439)) (node (lf 1333088032240467976) (lf 1117010364661170262) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 981897982089117834) (lf 8043681236124437119030) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835899593) (lf 101164196823048) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288604689) (lf 3416479) (lf 1044931881713664038) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 981870486714007580) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308434414017740820) (lf 1026943867054456890) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419314353) (lf 666609712812425228) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118209782145171) (lf 131950724382760) (lf 1071978769453793374) (lf 118209782145171)) (node (lf 1515703) (lf 1116992771199516712) (lf 1515703) (lf 1515703)) (node (lf 122610245066907) (lf 8412697192288196706376) (lf 122610245066907) (lf 122610245066907)) (node (lf 1711431637323710524) (lf 7674737324360576057356) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 53330676293661) (lf 963875879145439243) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 105564659515436) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806307) (lf 8855473103149164445786) (lf 6778806307) (lf 6778806307)) (node (lf 3375389) (lf 936831191234117654) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548875) (lf 3457321) (lf 1044942875756363798) (lf 548875)) (node (lf 12013887651) (lf 14228217940) (lf 12013887651) (lf 12013887651)) (node (lf 113812943986883) (lf 119858310889516) (lf 113812943986883) (lf 113812943986883)) (node (lf 130307766132933) (lf 936856482484977732) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1400971) (lf 3440987) (lf 114361960628256) (lf 1400971)) (node (lf 90673421238059478307651596) (lf 1117018061242564708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714439) (lf 8855419040162426601526) (lf 16040714439) (lf 16040714439)) (node (lf 7584194661) (lf 7231889363602151653384) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013707411) (lf 136348502523915) (lf 1044957170481479718) (lf 12013707411)) (node (lf 3691405331) (lf 8412616103305648078876) (lf 3691405331) (lf 3691405331)) (node (lf 14430134471) (lf 131954281152576) (lf 14430134471) (lf 14430134471)) (node (lf 1859795) (lf 6272586616372495335436) (lf 1859795) (lf 1859795))) (node (node (lf 711654513434574986) (lf 1080958476085461003) (lf 8781587035567761784900) (lf 711654513434574986)) (node (lf 106115691372703) (lf 15435874344) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832803997) (lf 136353804124246) (lf 14832803997) (lf 14832803997)) (node (lf 3227907) (lf 101165002129428) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3359031) (lf 7305658335394219212826) (lf 1335443)) (node (lf 1026915284114751620) (lf 16107233392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477224663142137864) (lf 8412697176895033917484) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407277777123) (lf 7231790284410349322248) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647185) (lf 3457383) (lf 1044926384021225508) (lf 647185)) (node (lf 3288719403) (lf 1116978477548240924) (lf 3288719403) (lf 3288719403)) (node (lf 132505178546321) (lf 1116998268757737530) (lf 132505178546321) (lf 132505178546321)) (node (lf 7449927727) (lf 127555697967112) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220755) (lf 981870486713761803) (lf 127556100948016) (lf 1220755)) (node (lf 30239992635415) (lf 8043744272225569259548) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950551) (lf 9150566950839874437184) (lf 16711950551) (lf 16711950551)) (node (lf 7986798647) (lf 936825693675978764) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663780156267462668) (lf 1026920777309929479) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922744) (lf 1080983764853276712) (lf 140750441922744) (lf 140750441922744)) (node (lf 123710025195735) (lf 8043744303011894837332) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326217) (lf 7231916391796985692180) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 999903581216423962) (lf 13221568645)) (node (lf 127005875298467) (lf 981902375571374166) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595131529) (lf 1116992771199549494) (lf 128106595131529) (lf 128106595131529)) (node (lf 8781695141208057757862) (lf 1044917586049024008) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433759) (lf 3252619) (lf 7674737337554715590692) (lf 1433759)) (node (lf 1450033) (lf 100066027552796) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 16643981370) (lf 14295916739) (lf 14295916739)) (node (lf 132507192107241) (lf 7674737322161552801800) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47830836371475) (lf 116557292929064) (lf 936856486981271620) (lf 47830836371475)) (node (lf 105015642841239) (lf 94561892663336) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 131954818023496) (lf 1794139) (lf 1794139)) (node (lf 16712130793) (lf 936849886958714892) (lf 16712130793) (lf 16712130793))) (node (node (lf 6375596055) (lf 125351036928011) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 9150404810258172526636) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401323032608) (lf 8412724221582542372950) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3293461) (lf 7674737328758622568468) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3178833) (lf 936839987327189024) (lf 1122313)) (node (lf 32438613270563) (lf 1080983764853276683) (lf 32438613270563) (lf 32438613270563)) (node (lf 6376005711) (lf 116560447045686) (lf 6376005711) (lf 6376005711)) (node (lf 1117020816129425608) (lf 909801896485847048) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879456909) (lf 3539325) (lf 909828290939273254) (lf 11879456909)) (node (lf 106114751783085) (lf 1080949679992553500) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 1117018059967332410) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445818464107210014896) (lf 6493920523659648335884) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1237141) (lf 819749693805658119) (lf 999906882167226436) (lf 1237141)) (node (lf 16711622839) (lf 125351036928040) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867162) (lf 8412724213885960978504) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17181802716) (lf 8191291194421656813580) (lf 17181802716) (lf 17181802716))) (node (node (lf 10625756967207516225552) (lf 1080969471201902603) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377182341) (lf 8265006130714777223212) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 8855464099248444571744) (lf 15369789635) (lf 15369789635)) (node (lf 3178785) (lf 7305658333195195957270) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 1044949472826228758) (lf 77978150488493595035746308)) (node (lf 55528088969251) (lf 14630871130) (lf 55528088969251) (lf 55528088969251)) (node (lf 127008023109831) (lf 131952938975276) (lf 127008023109831) (lf 127008023109831)) (node (lf 1062977070778040516) (lf 828739306377019400) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 9887580933094851559428) (lf 3342687) (lf 891820483057057824) (lf 9887580933094851559428)) (node (lf 97318390292621) (lf 1117024657037197323) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434569) (lf 9150593966940080570422) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974509) (lf 855780695350837256) (lf 1974509) (lf 1974509))) (node (node (lf 14161207443) (lf 819740903148535836) (lf 936849888971980842) (lf 14161207443)) (node (lf 12282388643) (lf 116558702215196) (lf 12282388643) (lf 12282388643)) (node (lf 16577650887) (lf 8265096213702441074752) (lf 16577650887) (lf 16577650887)) (node (lf 991349) (lf 7305604284502109274124) (lf 991349) (lf 991349))) (node (node (lf 981871590588432522) (lf 900819985864507399) (lf 8781587038866296668234) (lf 981871590588432522)) (node (lf 105565935485086) (lf 1008922871206674472) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690034767) (lf 131956025983066) (lf 53332690034767) (lf 53332690034767)) (node (lf 3318163) (lf 936830091722489876) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3359035) (lf 7674611231267590848538) (lf 1089541)) (node (lf 56628003282983) (lf 16643981323) (lf 56628003282983) (lf 56628003282983)) (node (lf 110514274869385) (lf 8486511174787770613804) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407277777095) (lf 1044916486537379848) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81605370723245044590002182) (lf 3285391) (lf 7674638258362913259556) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 7379472334386467536924) (lf 7449468971) (lf 7449468971)) (node (lf 1080978823360086160) (lf 981894675969933370) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175194287) (lf 909831587460890632) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295408787) (lf 1026906483658555403) (lf 7674737344151785357360) (lf 14295408787)) (node (lf 1396180759362289686) (lf 8265123215508996046876) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 2040023) (lf 8486529200181396406336) (lf 2040023) (lf 2040023)) (node (lf 16712130743) (lf 7305658327697637818380) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572181645) (lf 1080963975187660854) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 1117015860944044072) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708973774) (lf 8265123246295321624660) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260685) (lf 891813891221798932) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 8191291202118238208026) (lf 11074183301)) (node (lf 1035927981061849222) (lf 1026938371845161046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638012041) (lf 8043645207327418089526) (lf 15638012041) (lf 15638012041)) (node (lf 132506789404901) (lf 855768600722751496) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187857) (lf 3449251) (lf 1044949473765752868) (lf 1187857)) (node (lf 62125695688745) (lf 8264961085922410414108) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 1008923970718318650) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 1044946173351772168) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10256777031044682629126) (lf 117657073008680) (lf 936857586492899398) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 981879282806915112) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287955625000986) (lf 8412670170690432434248) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17249018041) (lf 891817189219811340) (lf 17249018041) (lf 17249018041))) (node (node (lf 12819095703) (lf 900825487650652224) (lf 12819095703) (lf 12819095703)) (node (lf 46734143692867) (lf 954857684640153644) (lf 46734143692867) (lf 46734143692867)) (node (lf 17248821471) (lf 8855464093750886432854) (lf 17248821471) (lf 17248821471)) (node (lf 3277079) (lf 8191291198819703324692) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605864921497911300) (lf 3342673) (lf 891809487940616224) (lf 79791760605864921497911300)) (node (lf 11611234467) (lf 1026943867054456843) (lf 11611234467) (lf 11611234467)) (node (lf 7449731147) (lf 125356540198966) (lf 7449731147) (lf 7449731147)) (node (lf 16040960203) (lf 828752500516749320) (lf 16040960203) (lf 16040960203))) (node (node (lf 14027202705) (lf 3441023) (lf 1071957877524906022) (lf 14027202705)) (node (lf 132504104607917) (lf 7822284264148849655836) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510330671253) (lf 7896107289032050409536) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818463007429755056) (lf 7305577262904345001996) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1515669) (lf 900814492534374444) (lf 127556637933638) (lf 1515669)) (node (lf 1414163272303001642) (lf 1008911876090232872) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1810525) (lf 9150611991234194735176) (lf 1810525) (lf 1810525)) (node (lf 25636487262) (lf 7305586274501646270484) (lf 25636487262) (lf 25636487262))) (node (node (lf 6644080675) (lf 13422911560) (lf 6644080675) (lf 6644080675)) (node (lf 8412670170696942895236) (lf 9150449846254446313516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 8855473108646722584676) (lf 15504007331) (lf 15504007331)) (node (lf 3293473) (lf 7674638250666331865110) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 101165404782618) (lf 1335429)) (node (lf 10773348921001831055364) (lf 15033524320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466157489772093574) (lf 8855392013067104190508) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1062977070777794724) (lf 1044912088490803208) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 95118293049477) (lf 3514795) (lf 999907975236206624) (lf 95118293049477)) (node (lf 130304007577741) (lf 85765799608348) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632502259728) (lf 9150620988537844842550) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175177901) (lf 8191147077034557440008) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 864776899690758172) (lf 104465954111536) (lf 1220629)) (node (lf 12013838485) (lf 125354795368476) (lf 12013838485) (lf 12013838485)) (node (lf 135804653068487) (lf 8265105220901695832128) (lf 135804653068487) (lf 135804653068487)) (node (lf 991351) (lf 1044919785340747788) (lf 991351) (lf 991351))) (node (node (lf 51129505521691) (lf 12214255627) (lf 51129505521691) (lf 51129505521691)) (node (lf 175926223011888) (lf 981902372551442472) (lf 175926223011888) (lf 175926223011888)) (node (lf 53332690001951) (lf 131956428636256) (lf 53332690001951) (lf 53332690001951)) (node (lf 3514795) (lf 828753600833699860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 8191147086930162090010) (lf 4630585349)) (node (lf 56628540137507) (lf 1026937272333533268) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638012103) (lf 8855473077860397006892) (lf 15638012103) (lf 15638012103)) (node (lf 128108608413863) (lf 6124994647185017716744) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433745) (lf 3441009) (lf 936849888569327652) (lf 1433745)) (node (lf 12819243183) (lf 8264916049926136627228) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 1117002666804314170) (lf 1728595) (lf 1728595)) (node (lf 1080995317645164718) (lf 1071961174046523400) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1220741) (lf 1116978478555529244) (lf 107764891713604) (lf 1220741)) (node (lf 105015777091763) (lf 8412724189696705167388) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711852233) (lf 9150620994035402981440) (lf 16711852233) (lf 16711852233)) (node (lf 1117028512710705334) (lf 828755799320117260) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 990878240020267148) (lf 105557411708939) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644359235) (lf 7379517379178834346028) (lf 6644359235) (lf 6644359235)) (node (lf 1008928926440472734) (lf 9150566961834990714964) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244303) (lf 909831588266197012) (lf 3244303) (lf 3244303)))) (node (node (node (lf 73735) (lf 3293511) (lf 792723697592205344) (lf 73735)) (node (lf 22542605918217) (lf 1080981567373705302) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500754599946) (lf 9150449851752004452406) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132506789404873) (lf 1044919785072312328) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957261) (lf 3187075) (lf 828759099599880230) (lf 5435957261)) (node (lf 62126769446957) (lf 864776894657544220) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 1026940568519524410) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 1044957168468213768) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159251) (lf 125351036780555) (lf 999913478834339920) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 864791188308672552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350219) (lf 8265105225299742343240) (lf 122610379350219) (lf 122610379350219)) (node (lf 958525) (lf 7305793435686459179020) (lf 958525) (lf 958525))) (node (node (lf 35736342749213) (lf 12886007872) (lf 35736342749213) (lf 35736342749213)) (node (lf 11953868501719538221060) (lf 1035922479140782124) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1153045214564942032) (lf 8855446081551400173658) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195163) (lf 855768601662275606) (lf 3195163) (lf 3195163)))) (node (node (node (lf 900799099506311300) (lf 3473749) (lf 107764488110112) (lf 900799099506311300)) (node (lf 26941055131685) (lf 1080987063388209163) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 8043735279319965663286) (lf 14027448523) (lf 14027448523)) (node (lf 16040681643) (lf 1044925282630533128) (lf 16040681643) (lf 16040681643))) (node (node (lf 1812111379) (lf 85770966892555) (lf 7674728331454972461094) (lf 1812111379)) (node (lf 1080969475564880044) (lf 8486367050803601473564) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232641470487) (lf 8855337980866691924032) (lf 52232641470487) (lf 52232641470487)) (node (lf 974899) (lf 1044916486805815308) (lf 974899) (lf 974899))) (node (node (lf 32437539397651) (lf 11543863340) (lf 1071971073275052112) (lf 32437539397651)) (node (lf 1414162721943142426) (lf 954873077803057192) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510321749) (lf 125358553464916) (lf 6510321749) (lf 6510321749)) (node (lf 17248952545) (lf 6125012668180596998164) (lf 17248952545) (lf 17248952545))) (node (node (lf 6644129827) (lf 981894678989979720) (lf 6644129827) (lf 6644129827)) (node (lf 56629748359235) (lf 8043681230626878980140) (lf 56629748359235) (lf 56629748359235)) (node (lf 59930162520133) (lf 891787500862357512) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162407) (lf 936849887629803542) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p40236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17f411752f580720262978c46b00be0eec97852f380be4bc62148408a5df02dc3dd88df25dd1efe3df80b6a5df21bc25047bf8f7e1ea403b52ed800e01d23e2c7c5016d4bae02f8156a5d302f406180a2a59f172496752e78f5221ca972c79908154b8e3dd80b6a47748ec12252e1829213e2463c8e7118e1c1a96fc6e906094b7602f825f007a01ca415c7a9105548c69188078a5b7038413082b1100d4b661b3835ca4df1724252524d873a0c12403c05f24de2254403824300220014926526f80be1eb43ec926ea4cb499412452d78dd20c0296ac27d05f94b4e3ea87e0a4a7005c05b92530f15206e44a881a90ab233c42a486190862182968c3a50dae0c123ffc7ff016d1ef63de80b6a3a702dc8e9849ea59f02dc25291d3a3a61eea966c2c10dd94b2e01d805f01c2066c03a87c98f920492964d2ad07454b1e07782fca58b4a2c0f5525b8402496a961c7a90f694b062bc84c70b2a155a913c06b244d4afe15f839686c7074c1b152bda54a099440788d8a54b1c5c9525207870e0b6c1d1480da40e203295dc381073d4ae647a883991ce20e295bc7d50fe54ad645b8818a5670b241cb52b190ee210c3dc52af81de0a6c17e527b811603bc14d927aa55b235442447978f2e21da955c2bd04a51d163a292a98ece234c47388e4901f230c40752a782da0eba3cfc79f1101489e15e9226897b12f42e652a58e3e1d12951c37106454a8647a888d91ce223294fc43b096d4a76171839ea4471f5440b4837a52620dc479922291ab235c46a47c38f8602da94dc889113e23ea43dc8e710f54a6609d83248f470e7c3d18836a52f1ca42ce8774a52b074c1cd529386160de2478c8f311e2487a3e4c7c911c21e9a948c48501a94a3e24885bca45f02f4061922e902b09c405b92531029204e46f8812a51b19cc3264803919e200a945c7f30f53233c3d4528380c60984941528980c202dc933815ca50f23cc41b528581a20e6a414c81510520ba2941c03b00e51ece47087b2a38b1c1c3b391c511894a063ba927f8ece4714478527da362228291fc6030e0e48fc450527b80a60282939c08700c607e4939827124f3200493bc8e1102949969328802a4c3018c93947ff8f76237c3d8479990c21e5e05b87990f891e263ff88070f121e5c3d2885f24c149d63df80b6a4c3498403b485b919e216a939c1f9048949c61dd8503081949be039800302a949b602691d8a4c7498c05b482991c220a2935c09108fe0352934d267016d1e563ca80b68fab233c3ea52678faa499646787be8f2b1e543e052638f860bac416c7971059498600384088fa3237c3e8478d80c21e3292fc061007a038492ec073246302dc91887a4a4b70b24035834304a5496645b87e28faf10c41fa47958f2a1f5c0aa5249a4921ffa92bc1cb02a9495646f87fe8fbf23843ef485791be215a929c8e10f7949463f781ec832702340c94791817a0bf23c6c105016e1eec3de87bf0f121e343c887ef0fbe1f540f681870b2a055a927c7d7116e2012926c15500e6492e3e8924991be1e92923c3710725491609292438fe2490647087c8a47f23cc462523d8f2e201a91dc807016e1e5c3e152398f6a1e443e58124832f02340cb523783f2090a0cbc113032d48d61739233816e209c918c8df0f7548be02880a0a45b0324065839aa45702f405f839aa45301ac16492278402094a460c06b0592080412a479d8f3a23028d9c71f0ee646cc3a14449809e11221cac08d032d0e4e1ca80cf072520d606883968f431e8441a52258416083438a479f8f3e236a911c845074148860b2835ea43f1c7c3ba5201a40220da3cdc8d50f3621241cf521d8de60b3c1cf521b8e5a100c283521986220c92907c1db241e0e5a90bc20700691e8e3d18844a42b080c029822ea4271cac3ba5211908a20be479882ea41f034c2df520d8b9621ec4738898a41704f40dd520981a60e62903c79b109148161b8814306492326464870690fb235c43e52039122227c41f488b91e6222a900c8f311a147fe3cd8833066d47f643c888391e6220a8fdc2fb05e60352367c6cf0edd47e6162827a917b1dc436488f111e622f28fbc74323eb172c25ec8d511ae226a259c4b3018212f28f9c72b066947c638d84c109c547be00e803107e517661e485d8a3db01b420d8739083147ae42e91e9916e1f5a8f3c41b23cb18c431d8714a3c7031c0668034a3c31d9c45288d711d1081e10282070e29477e03684870831477639a85b6a3b7124406a51d980ce115403f51d780ce03cc03f51d580ce113c03f51d391be21ba8e8c12f044200d28e7c2c10d7d1766048848708cd174e2ec85d30edd473604883c3239916ee240806d08620f0420d45b78b7603442db444980ce03d4224807ea39b11fc23351cb89aa135c38991c7064547263b3839f11ca239c42351c7845a089401a51c591e6238a8e1c20904f5470638b87450c0646fe46988a391ce228a8dec7671042230c47551bb8e261c2c0e881d306b946e62bc8556a36f044408d81baa36b1c5c38f86550d461d143b991b391a246c647988f08e8f1c5c3928746a35f0e241c58bf4a35b2c041c38ac4a357133c2688034a3530c2c8c1c38106ed43e68c191750c5243e28d3c2090586096a8d2c5790b2a468e2638554a3430b7c348828aa33f08e413247438e2e1d0a8cec49b1b41) (ReplayFast.packedGroup 6 0xf341e58714a7a74b2c1f953d181a612e29e7c48108350a7e14f80a487530ea43b753cd898615529e5c0bd07214f262ca81eca78f03bc9cf524983e64b749248242a78b0c4419153c386024f063c083aea5bf03dc96f53bf886a106a9dec46f10cd4eee03481d701a91bae01c842b0dd54ee6373876ea42348441cf53b780a202929dac3a5072149463e89250a76717b430b5359856a07e4043806324ea200c9ac53b185821b5c18053838092028a375d38300e91b8e37586e30edd4ebe15b9274a75b034c25a539f80a64e7a9d5c01901454ea602880a2a74f0bf418293a58d3e0aa29d1c29d0d121c4419253a1857e076c990539f853602929cec1db23b54e6e35f93998be61a229cbc3b7080d4e5635a80d4a727016c1f9534583ae01a49a2539183da025c9c7c7b30fe14b1601c819d25894d7e248935ea3b70b348ed538d8bda1a229c5c7cb0f694e262f98650a70f1a5c34452e7a5ce127a9c2d28b03d94d969b28124a7071e9c3d98096a7031b0433651d981ea47629bfc03900e54df62408418a6f710d420c537986361c52927c157249e092a9bbc15723d2005a9bac48109694dce37286df0edd4dc605f80bd072d4dbe07881b701454db694388cca6d70d941cd536980660fd29b3c207045d4d963e887c6a6c7140c0ae536190ce49429afc2cd0d7d491692281eca6bb055c9698186a6b70f04210535984864d5e1968390a6ab14748d753538f5201da9a8c48f0782106a9a7c3b708114d3634d82a4a69712ac37b4829855e20a413853498d1e227a9a3c2cd072d4cb61e0843507ed4c9602980a4a647184c1fb5319911222ca980c7c702494bd608281c50f6a1edc3ea87f502aa07ac19692f3873a0e4291cd23901294bae3d480788e0f0cd43d08706a5c703c405252db8ece213c1d052cb878e0f1438a527380a60a84052527184fa0282937c1cd10cd4996039924b24ad497e1668398a4770664051436191ca22742e5435986b21c341b0478d839a1e328f3c063247547460319264a35f01b48f351ad88e64c623c4c0650f1146860e3925e91e704fc8e848ef81ca4c02476c46f24dd23ae23a927091d303fc96548e7838e4cb2471c06d26492386036932291bf071c97548d7838e4b6a467c46d25e5232604192f491870ad4939407780be01da039c05f00e501d602f807480f3017c03c46058e3218120c2c0850309090e03182428133020c04c4271810e09c20c3c085030d10260328408812b020c04a445d81121172203c065080d1036032840c88170194205424780c6091a125c0630495091603182448493018c124415d80c205720abc06102ad0566030815882b701840ad415580c2055204bc083012d139e38d84e689d71c6c27544e98e3613a2272c71b09c909ce043827288bf022422f44e38e36138a45dd1af235922e61c391a08c0f1c6430346018e321802301c7190c0522c646b88c8915b235c456488791ae221a431c8d710c520ce46b8832914b235c452489f91ce238a40fc8e7103d1fa647387e88f1f233c3c747cb919e1f2a433c8df25c51e1e46f878690a3237c433484f90a2213a420c8511081209642888249023214440847ed90a21fb244ec89f1139224644f88909113227c4444881913e22023f5c89f0fd522be46188ae90cb230c43248a79186229a455c8f31161210e47988aa8d2b210c34a48b7908622ea44bc843112d21de4218876912b225445c47fd912a1ff23fac8b70fe91e4e47087928f1723843c5485391c2214a3fdc8e10ff51d9e477876691cb23b43b348e391ca1d9a466c8e30ecd232e4758766918b23a43b34707919a1c1a459c8cb0e0d22c646287068d2b22cc34a479391621a5200bc793002d1e3e3c780168f171e2c00b47878f0e005a962c0e100be4b1291bc063246d495e082806124ad4d060e29340a62f120498b52ab80d64aaa8fcc08f23f1119e04884668153022c05440a581160292129c06b04a5096e035825a84af01ac12b425580d6095212cc06b04b109ee047827aa387023c8e1441b80da106a0b4c06902d1028e04580a28143022c05040a78116029a03fc06700fd06460468190831f02340c74195811a065220ec06d0839107e036841e883301b420c51df8792477a8ebc04d23ad49b607a926ca34f01ac8d35345859a4a429a1c7f303d54b169628072a683021407f819b03094cfe2fc8034a67b1e143b752838076038c3e492829043230c410533b81c64a0a3e0c08b0f814ce605f86bea66f184c1fa442180da108299ac28504354ad634d82a68fc74ad43f153338ed60eb2611c59d184521b6421886ca6631ec43eec8df0fb94cbe04180dd050a010c04a532d81fa0552995c08d03aa4c82994c201045d4c9e033804d00fd1f0613e80a4816f1f0405b5325888601fa991c0f709020352990c0f7263f120c06a531d8a06361a3e6c8b70f994c6e42b87a4a633017c044879925e14c5e035843b0c7e107a98ac6c1096d4c4e36384a0a6231b0425052b7a56e07ba932d265016d48de15a9236a61f03dc985530d90b221a64708868a617023c15d80d48f77017c05b87bb11be1e9403b800524754c2617c80d4a60f017c9835267816e499c0ab530780ea001c203530590de127a981c06b057a0352980c42b093d4bb602f92eca5ff170c25252fd91ea1dc297dc0c106094be6196839aa5ef)) (q (ReplayFast.packedGroup 6 0x249450f878306e254fe06280c32a7b0e6c1d755139166220427155118d3a1dba492d5132a222492a9dc6890d161a5c35f55138b0225fc1c187170122023ca8987250e86234c468889f23621a3434395398d461dcaa89c5810e2e544aa9bc6b30ddd544ea899535913e517aa99c091011e4e327c7cf8f1f0206747785525aa4a1d9a48cc08b011e1a8448c54ff8116023c17b94feaa631db4153552f811602342c78149037d54b67c5819d1dd154ae3b387ed035d26d639287211369545e06380c301220234a8b85bf0ae1289e048808f0d26289aa93c4c309c95486048808d0b0e13342b955018eda06f20b6c16d0052030ca808168aa1f18bc38a55018a6e28e2a7fc69f054d53f615392a7818a02e4182491984520aa20b6d511138e05340b6952312313e469cd8686935349fc3b9416d82da26a406180c507363e42513d38d144d3e46a80891f8ed64a9a0b6c16d13410e46a7f904082db26a42bb876d0e2e54444e3814d0116023c185872502da247c1c08337106220cc41c889f109246a41cf82cf05060a9c48a416d818603141c8808b2a0205b4a7e4f839f223e0a4d4c17302de54440a6950f1352547c48c49a9938e05bc0b995210052030c0b49517138e0534a9189a8aa3f1c94a8f55018116549c7c8d5011f2206847945529907220c2a93c08b011a3e0a8ffd1ff11ed3e0e7c19020aa4b210494955238e4a0c2ca8f55218302022c046901f1e2206947c0551f866e1d0ca8ec7a111b9546e8eb83b2a6db06049b68378aa27024404786932a2554662cc8556aa2f0244046951589a615caa89d38d13655446045808d027606e23cfc79f09c9543e1848324aa1b06940cd8f1aaa1722c447b5509818a02e418055078f3a232aa18d43111895196a3284e2aa0b1c5c3a25503aa023e0e7c181a51e2554060cd819d1de553f6a7e94ff9e96067483e54fd811a4102a7dc2c304120952a7cc2bd29dd53de02a80a4a9eb1bec3808506a9e7083c1088714a9e3021c15787c2a9df080412a530d88e60eec206930d08bd53b603181f30f0d4efe1e093bea9d711dc1dd8629081953a60829266a9cf022423a8866a9cb097c0f9821aa9c704fc19554e181de0a5c05254df83a6063aa6ec7270ee5536e247841ea9b31ba4a6bc481096d535615d829529a7080c13d51bf8d1e525a478c8f111a1288e30391bf0e8527ce4f983db14454aa63a38387255153461c382df2391533e36594cd8f3a23627b6cf6d080d532e95085568677119c345433386661bfc19d4fab85620acc7d554c98072025aa63c55308bd531645b881ca9870afc1cc54c1913a2392a5fc08f058a0352a5ec2c904a552ee07e81051dc952e608c8394a5a71e2c3d3526780c2499a0c2c1cb030a4b4c0ab54b780b600d2a5ac5f529671cec38a41f5855e07d413f8270a963034c0608255003e01faa57c6c705d952b60e8811302d152ae28894a9891a107aa39c48728e53dee7bd85111eed49a60e3926902b5529e0e982c507210c1e07780a485ff0c1c05f82fea85b50b43a354a58bbe151c25b54a3857e0e6aa50c765292a167443c949fa3621dc2a4ec23921d1526e5728389194d526645394978bc6180aa4ac4c109c9524e45091b1252d52463b2948d898252323afc7630ebe48fe2f1923ea91f227447d548da52e139443e88f6a9170dd41d7548986ea4a62a43c77d0edd52162c5876ea9071cdc33194818ef21d6aa3fc4d30add51f6086818ea8f70e041bd54798d2e1dbaa3bc4910d7d51d623f80f1097151ce1e4841aa8e31de43b743f98d3a1bda1f8c3f100420fe2a37c8cb0f3a1b32a36c05528d70f0c1f954698cc6504aa33c7110c39519644088e4a8c71dec3b7546191f61dd2a2fc8d32549517643d88a30c021c04271545b8b4a1572a2cc4cd09f1515e1148328a8ab199430b545386e20caaa28c2290c31513e0b2944d8e7a148aa25c73d06b951262ce85cca88f0c4419354458e7a05941ae54438b2615baa20c77f0edd50fe2f68682a87b1e0c1d7543b90f61674a1cc8990b9515662cc85589137504444d54378e3e50d6440943391b61d0aa18c87d09c950be38f8743285b23448d88774a8570b141cb54298f021dbaa13c899113621ec46a84e50dfa1d0aa12c2e30d99508e0a384f8a84317c42f78034a5831604960541f899a15b2984c2f1261150262bd9408a55b4ab41d0541d82920ca2a0dc2df051d5066410883c8cef19dc3b7541786e20ecaa0ac1770375504e2f68618a5830214041838903ce06b2447d2c1111e504646a8742a81f120c25880d4a81b1e0c3b7540b86160dfaa04c4c30ab54a561629294a80f018c42f885b247a501693a800d0489500e044847710cd50061e0843308314e3e0f5938f01294ffe02a80a2a00f4ffc0e59006a7ff3f7c0e7904ea00f073480353fd88124c6c03b4ebf9d7e3a5a0aec0610a0623ac8f5815ca7f7069404a53f98be61a0a75fc2b31d7d4fde2c681c0a7eb00fc21384091edb4c6c03a4f659eda18a47b253f3857e0e9496f53f18b66134c2b653ef83a2044c0c753ed812a4e3c0f653eb8232063a8eac0f3009e47529f4c61308960fd29f3c22f06260c929f2c0df008a02629c6c69927194f8e026845700fd4f8618080d3096d4f7e2ee876ea7bb076c2df533f8bf64cfa9edc6410c8a1c529ecc08b037d4f5e2c7876ea7ab) (q (ReplayFast.packedGroup 6 0x280c1fb82390bc643b47408fed21d610140728151116600fc18692d300e926ae4a7922d2b3a28fc2a589470a6e27f4398854313f2130438d8a010eb2275c523874f22a2032c06480bb00da01ac0348305140e0b8c86f8ff313560cbc459866d223e178492f8654a933019c71b53fd8afe173290dc015000a4ff28fec5bf1ce52a1e03480671c9d295e0338e74948f15fc034806711025254522c11f02f5253e1b985430efa253c3ad959b22c928fe2a589989453152c50249838d3a185a4a7d5b1023e152c4a78a0113f214dc4b689fc929f253c33186592b62047c8a88537130628a451e849b148d28a68a895b5093647f24c1d151085656aa4a7d4f5129e197451749818d2655324a7c5372b62047c2a594f52b6e253c5018a8714ae56cc51f494fab6214dc08f877d0a9653d4adb894f13f2281c4fe8a050afe56e426084e5128e25dc43f8693043252624a7d5b10a6e047c8a8877d0a9653d4adb802700320fdc0368067004a260c5228a3b148e100cadc894f045e260410c90cb085639ea4c1c77d2b6a15fc1ed84eb10fe21e445388832b7228a42f186010d26260c260921aab730bdc1d955b7940228f453a8a7d0a6e0f6c32e91fd94a629e4260921b23fa139aa7ac02700324544ad8854b07ee047c03395b7140228f453a853707b61a3c52984c109ce21fc43c88a711061804a7a84291d4956de2a5811f093627e450185370e3615fc34789fd292a21f4a4888c4ab6b29f45488a5f2b6715fc260921b23fa5252ad8c06700d205eaad7c0cd019216faad6c1c710cd56ae8a8806d00ce10947534e2f80da38bc214842b1f8d38be03680671c62109471755a98af24a02ad3c3dd0f155696214842b229926ae4d5959f12b1568e01380190c1e0fda1b6c73706da554a8cac06d00ce46542148edeab431a843b7559f8cce198c4a3849b12c9567639b83692af9560e17183a29357196433195831356126c4db823915214fd61db93f4a1c701b403580671d0e42ae855826321c542b603580671d1242b413190e4ab0719643339582935726ac11c8a78ab37033406487350b7d56660338eaaab2f033405d84b4a337019c75d5167a21e4654314919aa2a3152c29b922d0eb20334064806b0b7e43cc9169151019203342df875900da457caa391590c52459a8a8d22d0eb20334064854b0a8614dc2df80cd0176009c00c915f097619743318a05148a2a1c1fb83db22a148b61ba95970192033429b85bf019648b41cc9146a45b565c916877d075d565e06580c900d601a41ac87372aa60e5aacad2132b270e7cac8c84f11f93a8612e8ea0ab1f163c1f9558d852a0bf2ac5c5890edd562603580671db6442c12f90d6ab0f39dc12e8e94ab0b098412f90b0ab07266411c8a04ab031a84114957fa8ce0c8aabec06b00d20c441af557b84be3b6aabcc06d00d655de2f58650aaeb01b40338ea704be42f2ab9c06d00ce3a9c1309122aa8f033405d9546a60f1eac42e8429260d55c633f86810c9555be925815aaadb0ac48f347898f120912ab5c70f0e26084aaa8c119021e06ea998c0df039a06842a9809726625542ab4c5890381559e0f99565857209129a9d35310e5215642a886aaac7478c20d5561891e106aaafc5f30d15557631f94eeaab341ec1309070aaaf0f0c233555181fe06840c3554f8566037493a45678ace0e52a46d22504a551ae03081cf0f854ede26a939987a21c529aec5690bb11bd615a824a8de31bc43b486f4a38b06c4a3e515d839604140cd935ca2ab03b403f4a95a55a4a92549c10d07292a260be837894f701ac12a802b01a929762658a338e7a1c524d0c367243125b62bf948c92cf1db40de93b7037525862f5954e92bb186430b805b28d5255e2f682750d0904de18a81370651254e2bc85990aa9250e1f283ed006922fe349838704320b6c149475f80aa02a22a2c091011e4e6229fc925117e259c4b685452aa214fa2a2c08b011e1a3434782a90452258229fc371117e554c4b6894312c61cbc4e3830b124a53fcaab89630bfa1c642f1866d0a66151429f895712ba254c2bf84c1238a22cc3af8881042a525408f832a92db25b44d049bd859e1b2a4ddd1551d62109c8ae496d92da22fc0628371018e030c29b8a5d0a920e6c2df8a7b136b16748a3496d924a24644b649b39d0243ac21390ec92db08e41b88925117e25b406288bf0056094c061839b0e9e43ea4b6d4ff2aa6152c3364967a9fe28ca45fc92529fe22fc48c866a917f03140158253124a53fc1b888bf1376259caad8a92917f2494048808b011e25b44d9938d0d361a244b082a705521a1c2f0868f059e085435186cb117e180a4d9c9b5124a26cc3a188d311460244045808f271a1a6c3448a890552178434782150c0526ce062802b04a624941b88091011e556c9c689bd0d1e26ca4dec9bd0122022c047938d0d3626cc15382a9059e085436591bf117f229445f49bd8122023c351955892db0314015825306e22a544de896d2ab708e487a55598d361a1aaabc91912c1555639995538efa1d6a3a2c7170b021d12492c925138d554606380c50122023c38487332a75553e32d8616aa7f18643888322924b2494a9f8a38aa9b0864303554b823e1392962c1c5258954fe1b8877d2a7d5526399875aaa8f1b5425d55458e260c92aa1c7230e8955064698742924b) (ReplayFast.packedGroup 6 0x194c4f58e2700ce01b4718806b1f4a108c06680bb09761ba47e58fb09c4f01b47e949eb8846033405d8e27085227ac7ec8fdb0baa12d24f5ce270852194c2118e392b2e27ac7eb4fcb84c225624f5c423084e10a47e480cd01923f2c7ce89eb13ad3f2e0358fa71daf097c4ac4e398846389c213842900d6009c00c8e390baa3e9c7e48f9701c214f44eb83f71f3a17f476b4e399f9638d601380191c5314f41f94e2780ce38dc32980671c6a14c448584fb00d2388471584230196032402e8e271c5238cc2368e2501d249a497c8e2c9c5313ec0338fab1c49389e033806b1c4e032c05d82b9056238e471692d11c5107ee0fe81fb11550efe31482b924ea216c2068013077e0ef49448331065e1d0c45588d09c6b019c71a8423213e17442ea85d70a7a38cc71794992b461dba84fc0672b5e38d2329c423019a02ec03385c3043e194c84f84b51c653eae03480671c42071c06680bb097601ac713806d1c62017437495471c5238e47d580e708f618a442e840d001e004c933485d90ba216c8f492750016055a84fc5c3213d431e2f586189d433a8474644f389e64dca84fc6531d3e019c10f902f82ee3aaa812c6730ce217ac30e4f5f819602ec37086730d420c02329cf5f02ee087c21180cd0176409425a8fd88c9f194c384864ea04b087c21180cd017601b481284b51f9d409610f8423004e006421395971f920fd40358fa70c263e747f4c25f12953eb677381c71dc53d7e10f8423019a02ec7af84b51f713d7e7af84231166153427a8fac9f6f454c213915a9f5b01b4211821f2b2e3dee8ab8f69884e453a7afc21f084601ac01380190a56241c2138e9f21e2420c8a7916101c20fdc4eb85fd217e3b5e01e8ed69d3f108cacb4e4d84c244824ebc02700324c8a483c06d2b2e455a10fc42300da01ac03380270032127448389d71d4e43b4ad2915b1c9a3edc27a83f70bfa184caba90bd007a4b740f9821e9c9b275c522c06700d229124ebc90700da01a44eb8f5f2025275e74f890702ee0334064806d13ae16fc7e849d79d3e108c459849d120e39342a684df017601b400c803b01fa3d7c84f81c713ae3da491d806b00da441401d80cb024e1f2c3e687f30f5607ac96e933b073a4344957913893af06944eb4f5f9d3e56ba770cee1204a06847964ee1834a066c78b4e9f89f639342158907092a1274211806d00d601a40138019004a05dc2958e9f07ee38bc80590fd01fa425c46f87d323d21ecc3d592dd2676432c8988ee1045d3a7e74f84fb085601b40358069230a38bc805918721fa144c28680fd212e237c8f487ab25ba432c30593789dc309f414d88c91ebd3a7e27d806d00d601a474f9195220e40547e985130a1a03f485088df23d21eac96e90d30c1a4de274fc4fb00da01ac0348e9f1fde41b47d2803b01fa237c3e9924100d201b40358fef01fa032401181250332066c0c7902e9d3f184c30485fd00da01a474f8f7b1fd200ec76bc1f304be4b7410fc7a70ff6087a74fc5fd09f601b474f8ed704fa3b8496e90d11f36144c286933b0e2a42d486380cb01920cfc9da4ee180da01743d287a70fa21fec0ab815b0016000c00880fd10ce3e6c11a821c9daf032c05d806d1dae1e9496e8f9b267642d417e83a5218d3b5e036805d004a1f440ab800b01fa219c7de82b523f23eb274fc06d0162071c845906104be492419692469ce7195c39c95789ca31c7c3b84e4d920e019c0368ed11c9a125424e80cd019205dc7188e6d1ca2397e27d85be9ca3019c03680691c92071c07e806b1d0e032c064926705623ad474d83a5072d3936033806d019a032404480851d9a396c517c5690b791e663cc840c920f126c4838a2e93d714ac2df49078852125406680c900ce241c8ca8eaf2b5e13ec4f585bc9c2b009c00c869d07e927ae214806702ee38dc543919514ae071c2a780fd22ba055c72f87d30ad221a47118ed6920f10a424a849d019a0324034806700ba27ac3c086d30dce38542df8ead1c9a3a7c0bb8e351ce603f40e389071ca23b8415987949ca3032c064832d22a138562118e511c2945461cc919a9d8f14ac1f94e15884a10a424a88b300ce3a94763852b1c2939462958a4693d71094214849511660334064806713d63a947638e151ca216f2761c58f25c13946266858702ee13e270ac067084a01a42148e47084615340bb84fb1cd638bc0e380fd02ae1f4c4348e150a9e457472c85691d86388e1dd845e9c2b033406485bc94fb072ca744a47804e00641f949eb804e006421189eb07e528a62c3876e93d7108c4f58a28947f28fc7128e11033a388a51fca3f1c2a06847284a3f834a066c70949eb804e006430783f493af025c9c581269213499c2958908929f0ae41588eb10dae3a52459d151129e48b43ac88b313ae150c4f54a2989e21dba4f5c423019602ec036806b00ce009c00c89eb1d4e43b4ad283f70cc6567c182957293d7108c06580bb00d6019c0138019085210947408ea507ee198cacf8613060a561a4ebc4230eb201b403380270032150c29b8a5313d6197433189d693d725644f580cb017601b40338a7d060a0b8c74a84292245275e53c83f7080626aead28ea69167567451f922d0a9614dc4fe87310a8627e4260871b14021d64523890522a201b4035806900ce01740138019128e26ac32e86631452)))) (q (q (ReplayFast.packedGroup 6 0x3b040fe832f833206940518e1a83fb13cc023806700da26ec76780e900d239240e3894f0b8603f40358e871bfe01740f687f30f961f5409388e709820f5c19783310a0e221444488c711b607f4952890f0f1d38860d29390937726ec03680671da526ee84f8f9d129f108c06680bb096a019c0368ecf1cda253c2e48a1a929f01b403384fb019a03242df8ed089e701b403384f31eea253c71789bb1c4205dc7184e21884638840338fa69c4301a403381771c4238942818faa937703344a780bb084638bc25d8f751c7213cc036806b00d2019c02e80191c563a9c7408e431d4a11e475781cf0a060edcaa386e913763a54314840d10c23a3470b936f26e538be7ba8e3900da019c7178ea71d4a10947554e2f9c723dd47174fcd8da61dba735c06d00ce39ac73884251cd93f2603680671da63b242128eda9ef710947444eb19c3a109470c4e339d32109474e494f9eea38e4279894f1c66019c7178e750bba3f24211876f0b263f1a746c083056203743e24e33929e3dd40338e66929f3a347ba8e3909e6108c0368067039238cc7538ea508f23abc21283b71d56176c758894f1dae385a4a7c0cd0176019c02e808301b61f144a784b69d63019c0368ea700d2390c2818479019a032c430840d0c4218a47bd8eb09daf177406680bb1dae12da719c4f30b2638e47ba8fc91c66108c03381771f8e38da505c423019a02ec25b869d14153f262ed8e2e9c8f01a40338e47084a392a505c423141538ce71c8f750ede1774717c17700ce38bc7194fc78ed21db47e885de9f4f05dc71b4f7b8daa1afa727c42300d2019c72384251c963dec7274e8d9eea38e4211806d00d6019c7438e85084a3a247468f7b8bb617747e8876e9eeb3dec7ba8fa71f6f17742ed876e9f4f03347ba80bb084612d27bacfa708563dd4036915702ee3f3a7d7d38500e53dee7d3842b1eea108c7bd817700da3f3c7e88fd29ef73e9c2158e390846033405d806d1ef639cc7db4fa79eea38e4036914d02ee3f1a7d1c5eb0c2d3de62d688970fb53dd621184f31c72109c2148f791eea05dc7d34f7580d23dd42818fa29f4f3e9c7bc8429084e38e42798423019a02ec036806b00d23dec7fd90eb096e44e437491209f4f3de421484271c7213cc21180cd017601b427d8fa302ee14c425a8f7a9f4711e406680bb00d601a402e8fc91eea3e8cacb84b70dca073c2ed86e91dae3ebc77a808322a13e762ed93729ef3109c71c806d1f6e05dc7e64e398846033405d8027003238e41f984f51ef23e742148fd90a7a12d27cec0670846009c00c83f309ea38da7bcc423004e00641f984f507ea38e427980cd017601a403386130a7a14ac25a8f791c42389489a8e329ef301ac03484291ef23e9c7ce850323093ef603580671d1203a47314fb18f3a213c3658fa58ec60e7a7cdcf5f1eef0ea49dc8fd68f2f1e5c2514e39a49213cc036926125a23f3c71c85c91f2938e603680671c623f4c7d8846f00d23ddc0358fa50846009c00c8f9507ea38e4309890b1f36097c8d04fb180d601b47d282b105723ec47de8fd525c30e9436b8fd6a5a305dc92452698d4a5372930c4231d3e176c93052498846009c00c924907e5498686893dea49313d4ad85247804e0064916c4f107e5466e389870d0a4546563918742a30b097c4aa5159819603243c18398a2a3038c13082b110ce499c3d2800300e544e6281826112a944d62e4850314a544160fc91e6a1a70ad493050d1819a02ec70a84b6a197097c924509f8846033405d84b6a05f0b3c13090e29fb709ac8d44ed780324b8c4f5c69f0edd194e12e956c89e713cc4f580670ca63b5c2ea81771d593f5e06580bb06093b5e4f584f30ca63b5c21180671fae10940bb853d148e3a927ebc65300ce40bc4f54a0b93e6282a76bc6531dae27aa483c57b2a4d194e27989eb120e194a7e8c0cd017639ce36f84b6920f109c21583d500da39cc2ea89069ce701b47e8465389e627ac211806d0ca617540bb853d148e56948a74e4da10610a48404a79a12e10a484c465380da194c483c17722b1194e21184290ca6176c29e8906947b45bc9f99134920f033405d8a4723224dcc25b465382ee457a279c9eb0ca622cc540890709e629e4201872114a61d0c469887b1c9a109c2958a3d09d6160c09d89329c9b27ac0bb865311662a042798a790e421d0c46891b1120e01ac0338e810c521dc2279c9070ca622cc54089eb084601b40358027003239cc27984f50a9a0fdc39c8609236929d635191b289e7194c4f589071ce6393421180cd0176019c7eb8ea5084a3aac25d865714ea0f6c2798a3c9faf05dc4f54e739c9a019c0bb8eae9c9b22cc21180cd017601b40138019085239340bb8fb722c213d425d854d1ce60fda726c4290846033405d806b004e0064726817709ea0fdc4eb865709762564878825f217d393621384290846033405d806d1c9a12ec7e8c1771ef53936036806b12b205dc7bd90eb0dd239327e5c743293e2342713c423148d241e4f58e27084601b403381771d4e56944834ed780da019c0bb8ea69c4f194c4f58e27084601b4035817721da456c4eb957512b1389e0a189eb8ca6108c036806b00ce009c00c89eb1f4a38c47138fcf1c5e3f4c7e583f50c263b5c7cd4fcb93d601b47138fcf1c7338bc2118e349c4f01b44f58fd10baa) (q (ReplayFast.packedGroup 6 0x4954a76815707fe02c4122423d89e607f47128955084e108c0368027003208f49168a78847b108c9238e2503fa109c214918d0eb201ac87f81c701c215dc279803b01fa108c066805d004e0efc2c4858f08ce15348c484fb011211cc1dd88df24ce1f4c3ed878b10c208f420643bf9c4a07f42138429231a1d64707806b21fe071c07084f30176017400c80a31ec2020c0d28933127e4a9446d889d0b9611e42819151077e45b489992e1231d25562148427084603340648027004625542c283310b1a17440c884672132462c82891890a06154c8ae49558a9214f42e18423084e10a44aa89d71c4e46342118f9a93af00ec05d806b004e006483c913d2266439407081c707ee275c2fe90b704be4b740f98faf0f4e06640d287fb1e8e49c410e49558a7a10a4213842312aa291e167806b04c2442c85689d721fd255629e8429084e108c4aa8a4723192556071803b00e61e9c92087a50a6214f4214842701fa108c035805d1c9204ac480895521fe426420082b12b593926071803b00e61e9492a87d101fa01ac7138429084e43fc84c90cd0562237c0f98403048938e626e87149c6326eca174dff8b2650ba540c8d5254908ee020808301fa071c44280db0f6a1ec43ea878f10ce08ec0aa47cfa1a2033405d84b5096e1dfc198876e8b3702ec013801907ea02942cd85fd04fa1f3c3fe821c9377073c281815691ff1e9c920859b8176009c00c80a307e6066447f412b93ae137c0954497850a02521ebc2df070e0e8a197d1870856464a0fec1fd09e601b4035832f210241b41eb9077092e142c14d8fe920c1142e05d80190149125e036803b1e5a036424b850b0f6a025413e80cb017638e2285c49700da3cb406c80691fca03f4035906d0076108c3d487cb25ba049c83084df211642844eb93f3212e10ac84e449780da032401181990a150f5e279806d065e07f4064802307ae066424b850b831e3b8224bc4f303fa0cbc24b83d780da01a47f280fd00d64a0c836432f89e607f401d842300da01ac03483d7065e142c2cd80b1038e3ff47f790111fea10ac485933b04c2402c80a87a50f4e1d6492a9241148e137c09380110202090ca8f853d1501166e0fe84f3084601b403580691376440c80891372676098415889010b3526ee0fe84f301c200ec211806d00d601a4215890b03da1fcc3d487cb00e626ec718933b1fde43f46ff91069c6301b4034913122763fd46ffc9d701fa23fe26f81268a17389447f890b03fa10ac285832f09e6038401d84231bfe03f40e392449217170c4854dff80da01a40138019201640543ac958f1f3523fe285832f07ae07f4279806d22ae37fc03688ff20aa01b406580bb05fa0c1434f91930192008c7bb8e2b8b120e52285c32f07ae07f4279811f00da01a4033817b1c92142c82a88ff1bff0e948b948ff80d201b4808803b0196032402e88ff0f4a1f446ff88e691ff01a4036901100d6440c07080cb019202ec96e90cf05fa0a6c13e8f67012a4bd48b9450b91fe07f427980e10076108c02e842b1c56170c29e85310a9238c4493892b127e072423784c10e4607b43a187f30fde23443d487d510ce220c039850b11ce08d4036806b21fa441c9238e5b8eb23e6a724c0230192063a71cc37105f9166e0e380fd01c200ec02e87a50f4e1eac3e8886724821fd446f812703da13ec26f85c30b3622cc2a6432f89e606640118e39034a01b419794df1ead38e60cc806d017600640518ee09c6314f42988549124e24ac49f84c10e4638be2838889286538ae48589329c4b29142794dffa6ae45ca1ebc3d7038e01a403681c92026175474f43d78846033405d83d7096926ee817806d21c6219612f90b487af37fc1eb84230bb63b5a1ebc1fd09e600ec3f887b30926047c036806b00ba4fdc4dd88ff0a7a14c42a48927125624fc38d84c10e461d0c46c88d110ca220c216850b07ae03f4442878b03f63cda70dc0cb01760ea417e4dff8b8607f407081ed137703240cc802300da13cc24b8ee1032216140d2842327be3dac2ea8fc6892f0664197c0bb275507f6036806709e6108c0348e4901fa07f473681c702ae1f543f98497065e3b3c2ed8dff01b626ea6ffc5db0b86019c03680691c92071c0f681a513773b5c70d432f8b86019c03680691c92071c07e81570faa1fcc05d801901d20cbc0f6449780ce01b40348e4909e607f473681c701fa055c3ea87f30846565c76780e9121607b40cc81a5092e386a485c5c9043d125e074806700da01a472481c701fa055c3ec882d23d201ac74380bb00ba00640508dff1d2226ec14b849b092e3a6c48582b1016d37fe074806700da01a472481c701fa055c3ea87f300d63a1c0648023010e0ad4933849503da063c0cd8e5a937702ec00c80a104fa01ac03680671d0e253c14b8e7b1d36097415880e705d122160d28884929f02ec00c82990141243e04381f90f15221606d80968663009c00c858b07e507f6033806d13763b3c4a784f30846033406480bb004e008c00c853d0a920cc40fe85d10b0a1634768819107e6119c0518e5b1d823b3470d804726610cc6279806700da253c4dd8ecf1cda03a40348e49038e170c02e888503da1fcc3ea88e7065a0cc2442c06700da13cc05d8019065d0cc68ac8eb483fb13cc033806d129e39b44dd8423017600642ef8593148e) (ReplayFast.packedGroup 6 0x2c40fe8067019a0324529850323f919de0fe84f31c4a02c402e83fd07fe242c50d462fa982173a1ffc4230f9e108c0338e71248e0ffc74e8e5b1db50ffe21180671daa11cc044806b1d1203f4158812b09f6140c76c8e352b5d0ff602e80b109e603f40fe811f0846033405d806b00ce009c00c87cf07e6119c26f84f10a7a14ac3178e891ce2071c1fe8e9d07fe0ac40738e1d014606ec2b48ed908f2140c48443fd8032108c02e802707ea0fcc29e852b0c5e17b434c84f10f9e02c471280cb00ce0ea41fe8e1d1eee4abc30c462f83fa286c5088503043d0ff600c842300ba009c1fa80cd0d320fcc27884df08ce1f3c05881fd09e6019c1fe83fe88031acc32743ff8082153c07e8e71038e069409387c70fa21f744dd81871db215a472e43fd89e601040588e2501be3ddc52b81c7121638821dfc56903210bae291854c847b17542df412b838e039c933405d8162017421180cd017612d42ed85dd0a7a1dbc21180cd0176019c25b8a0b26e63b2202ec1fd01620ff4033823d1c660ac47128e6b01ce071c27980fd00ba04ac36082eb1d8a0edc02384010c5e0ffc1df81eb121e1e2c0cc81a51d2607cc758894f1cf918be0338087010a240c7498e5d0f020dac94a83b08803032c0648067073a0e5c75c43bf8fa60efc3de42eb83fa02c41fe8067047a38cc1588e6b01ce071c27980fd01760064212890b05d60e74759862f03da06640d280a31d610bae15880e7038e019c02e802503de1fdc1ff882d010e0bac7478eb304fa47e2095c1fd01620ff4033823d1c660ac47128e6b01ce071c27980fd00ba04ac200890b03de0ffc1b8890288030ff41588e6b01ce019c7358eb906e2071c07e805d12060ffc3e481ea8257019c05881fd1f9238941ce812b08f611b423c84731dba3ae476c8ed50802175c2e886768257019c058823d03fa38cc7128e6b073a0ff415880e7038e13cc0648023025610944858eb30c5e07b40cc819b031e3962317c1c701fa019c02e87f307fe1f54043808511ce3a3c72c832d294d04ae73583fd0562039c7e48759038e03f4211806700ba3b1475c80470c5e0ffc3e481ed0b8604aa3e4c067004606640cd94df1cb918be48682e3120104ae07e926710ce13ec3e3812a8803019c06680cb019211ec23c8edd1db251dc92f86350c5e0cfc2df850d0e290ffe3f987ef0faa219c1dfc40102ad08f60588e2503fa13cc2118067077e39ac7e481c70eb23d7c1ff823d1fae409413e839d05363ac402081a50b37036c9c743ff83fa019c05884f31c4a0efc7e486d70b3611ec1fe8e6b038e03f400c83ff1d8a03a43e4808701063a3ca708e188f930ae406580c900ce01743ca832d276a3aca1ffc1fd016238941df8fc907fa1d6416784250f920ffc4a547c980ce006404380831d26538470e43ff89e607f4058805d07fe28d22cdcedd084a3b2a1ffc0fd076e011c95288d9101e09a40f9801723d238c21fec06b00ce3dec74243bf8846033405d83bf0dc6427a11ec0cb01760c02058c23d016207f4213842300d60ff43e7906a87fb08f405881fd084e389421180cd019602ec1fe926121361d6437492df1ebe12ec2ed83a887fb02c4930823d03fa109c2798e2501fa426c83a8759267609843d287d11c6225a21dfc5db096908f605881fd084e13cc712842300ba08f42cd8e9f01c203f406580270032170c2ea853d077e0fcc0e380fd07fa1f543f981ed03de06941ce8f6325be3d121dfc5c3038e038405d80190f9e0efc1fec9bb147a464211ec1c701c202c40fe842709e603f4211806b2b2e175429e823d07fa26ec3e7910087fb170c07080bb00320efe3ea87f3247607b211ec5d50b86071c27980fd03fa01ac7138f352202069492889ba8257383c09340b183fa10a421384f30076389407e8423019a03240358955047a0ffc07080b1077e442c87f875907fa01cc7cd90e5215a291c095852b0f8e1f444dd85bf22110ff6214842700d61f2487f43bf81c2108c213842900ba166c1fe83bf0eb223fc3e48f9b226523fe96e89328f93108c01d80fd11fd0efe2148427007603f4211918d2b120efc86b43fd80ba166c21480bb07fa49cc89e829b1c35166e0e380e101fa4cec13082b10f4a1ea43e8925511be100c200940487fb071c0708423084e10a407e805d0eb20ff47cd91332676098415887a50f52240493a87d10802237a1fec4230b3502c62118427085200ec07e806b01620ff47b08f3b1ee204ac3ac87cd0f563e6c99d8f4687fb10a4213842300d60ff4885859b21fd0ff60d2808301c200ec07e805d0f9201cc9b281c701c200ec07e88e711be08d411983fd0802494a058c0e1085200ec07e806b00ba29e44eb910b0162435a53cc0e108520334064806b1e763cc496e87a50fa226ec46f8e5f1edd275e3ac80e1084610a401d80fd034a275c53c80730f4a1e9c3e8924111be049c27d8e0f89be153253ccf9b2159275e3ac80e1084610a401d80fd00ba02c43e4933b12673e6c85b47c9834a00ec07e87c88163020c05843ff8846109c214803b01fa01b4035805d14f241bc85183ff1e5e020c06c859b20c602c60f980b125ba0ff4969459b804e006499b43ff80d641bc01d80bb07fe418c09592730f9a3ddc3d5933b20f10ffe035906f0076097c1dfc1f30b3502c60f9825f0106036496e87a50fa2))) (q (ReplayFast.packedGroup 6 0xb2c12953078bd6186a97cc4132025405e34e9016a5af434496b52e1803e00cc1f952d79afa15e46bd52d38bd652ca968c4c32a314b3616e9244a5930b7414552af85b60e7a94ac4c121414a0e2bf84eaa4e30aec0778300a4c303042dc5243811a4f6262ac7430e4a1c8c62a51a581a603041804c858e461c946424127824e490c0f64fe58b2a3f948d2525f8d3a51c2924d5930ee54916a6792a4a4771944326922d891e106290dc59d121547f635186ee9fdf16647f751f58e7617dc38a51e18b4a16646ea51ad8e1e1c2c8d651db9a1215e468351c38af22aa28decaf90af22bea8d6c24f0ca9463e2d28dcea3171a742f586570c2d462639c8714a30f2c942c08da0a30b039c0585159874256449094f478e8e3b5c46885c71e8d45566cd8581163d4536684858115e944ee2c384cd00b6015c27c513585b64722481c69f12051e6e3cd8742a20f1b2437851038d460b3c3795101a3ea4a9287fc693113d08ee031823aa1fb140c93350e58af6364a871c3db09c543462bd857f1b21433e39a87149157130445550cd8b3a1dc285bc5e30e42470285ac1e7074542b696686f6a1571cec1af4f3b8b3a3cea850c71b28c9427e32e875aa13b1c843a1509980a602a284bc3cf273141d606980c120e941e607b82fca0ef12ac376507585fa4052839c61d0c3219941f9506d80ba2662835d06b162e16046be506b8afe160c58e506380a6028a830c1e725b5415616782a4a0a303c4051502fa8ba517a812c17d28fd405e2f586570c31405623f848b0de5404e39c864aa0234784301500f859a1bca806c7330ca9402e39c86549ffb06045874ffb8e5216949404ff7a91e172a7fac0d107313fc637e87749137226c2e64fef8b3a371a7f5c05d14113fa61628fe783a60e5a7f2c88d28713f6607a807e9fab1a3ca9a4fd3a5721dd27e8c02f07293f3e0be81bc9f97135401a4fc7a5921d0a7dec72b0ee53ebe901940887a30f441e186169f57084410186189f4f2a0447b4fa38d4a46ca7cec6590bd63dc27cdc6591f453dee39386a50ee13dde8df86cb04ba18aa7bac0f706093dc6399864a9edf449483985c9224d36be2cc859d1b5d3dae26189529ecf135c38a4dd18b4a37427b0c5a5285d3d7e2cc942e9e8f46c49094f458efe177a79dd297291e4ff279bc3db23e13cc606580349e5b19843264f0783ce3b5e956874692070bdc481462f83ce18ba76ac71f2a093b4638f91c0924301744904ecf80ba27e2766c4510872193a765c2392579125e3938239092d3b169498ec1a5721dca758c72b28593a7e02d93e89d27036c9f6421f81b6087a748c0e5260d3a3e041954e9d1b03aca574e8b8e5252820aec1cf02b93a2607291ac945f124c5174969811625a2487c063121d3a1601e94e49cfb037c04b4e7381ee53620c2c105030939c607b92d69cdf01049fd4e6d898e516a2acc5790ab139ae3bf934a8dd7037c37548ed81d223b2475c06511d5255602d895491ff11ac47f47c983aa1f2272fc1d5077d221602088849cbb1e04adc49578d36255a72dc1db24bd39662bf94949ca71a74a34429f81e20a7a473c06111cd232606c88c89c9f1a64a1f456783aa159a10ec6330439392e09d89a09c9301248aa4e4780a24dba720c2c3238538fe31487889c7b124471dc2c701a938d62468511280138ce34d8699131938c610082529c4f46f41474e25903e0a3a710c2190d26525a70ec2bd04b1386e10082569c331c443284e158bda1a6430c4e0f8d9a53349524a878e260d7a53cc0fd0076237c52fd24b00e91e2690d878894af12440ed85bc8deb07e437a4a53a9360e041c28af6948f15ec2c18b1a947b1cf439d841c945f10a41974a0b8e7617ac32549d787b62df22b3c11b0acd25a603380ed23b52566076938292ab0a54309894f840608ba499c4cd0add24362fb803492171c7c7e5490987824df2481c7810de523fe1dc845e90cb18dcab047f7823615ac1ca47cfa156098443247c9891228ba3e0c77906ea1d6a364c2fd0d3e0c122eec58d09e71dfc4f543578c9e192c1ab873902d1125e352877311ee20cc45683350e0618aa10ec7090e1e489415e825483fb18a4ab2405d80d2019c02e81fd0bba087471d80690846033405d8429096a3f9a10ec5dd00ba38940fe84f30d92108c0708429007601a406680bb00d6009c00c84b50cee3fc480b83f307ea1d6427885fd0c263e6c7f58ff704be07cc96e87a70f661fec24b821d0f823c1a364c06700ba01a42ee8e2503fa108c74f86771c96491c543890b0eb23e6c7208a8700ce01a40358e3f0846009c00c83f50c2638f412e8958892f069424b45dd80ba07f421186c90f92109c2ed85dd00d2033405d876f21a239cc80747c98d9201740fe8fb70846434472746c9884607f402e8e350cef01a4723842708524032329c57b07ff130c27143fd8d1e1b2210fc0411c4102c60f9865280bb07f42798e25016201741fe83ff092601ac033821f1f7a398c485806700d6398c0e380fd004619dc0ab87d50fe63a0c0f681990336537c72946778846019c03580cd019213ec2818e8b1c6a16fa10fc42300ba009c00c8e2900ba087c2958e26893b1e6c952421f83fa13cc71280b100ba0ff41ff846d084603f403386771cde295c04492470f92087c24d849d039e140c52f92671c2a0ac47bb8e648f93) (q (ReplayFast.packedGroup 6 0xc6c1889147236630cc64f838711ea382c889911f0506227a74ece9d2266109c89b4e4d9c9a399aadbd5b70e2208a4a2f55b78d3a0614adb55f5831215ba5c1cb7f12da2e0a0eed1c72bc60772af6c73b2bbe1c52a09d5e30e2907760998324830b061413e81dd2826183411295ed28da39daaf6d5e100aa022c2c783e7029253dc0dd80bb018203bc01a86f10316119caf654138d3a504aaf9c03b00e957c60e39266ab0b0f04af14e778d3a57a47274dbf9b7e39dcac290a6abd70d7c08b8714830b01540c283072bd557be39e8f66abd70614af0808b0d3a077437886f70ed657aca3683c3091653dc33d9557017618640a491c7031606eaaf6c69d0bda1a247d595e8abd7077434e81852bc21bc402a808b2b5a579c112860d2bd31a2435b827aabcf186438885ef0be20ca4af2c133006907760c280550116184c0ee946d29ee02ecaeb55e386260c5401a55df862e577aaf0c05525c5563e26995c883bb18240c2869d1c9e1a2436986b703b930ce61d85991865077613d803300aa07726dfd58f1b7d56eeadd8684abbf0c6401a55dd890612d20c2c229030944be8978ebd04c243eaaedc2cb04a945460319150a7734ee430c4db18b3a37326d7cdaf1b6157661c0877525720deaaebc3e7027a280609b8329062600d20c2c055030a1a742f68e4f0d0a255c910946d078609dc500813723c5563e131825d1d013f361c08ed6940351b404e808b2aae28047e6545182920caa500d46d0a5601747f589fd1f4e28027e6c58f01aa062427a81ba83bb563c3b741858d3a17b40c286190b123f320c2c69b030a17b40ee866528a144a675791292bab098487a55d38e7a135c18c871483bb06140ee94cb8452394a0eec69b030a17b40ee858f0ede1b4ca2841dd8d3617b40ee9450a4431634a2041dd8d36061436b81dd1bd308a415547778eee53746f485991be5324639e922083bb1a6c0c286d30ede163435a86b32b7609d4047826b0d4617b404e809f053206d430e907307aa4efc92383c501aa07742c994cb1c9632420eec54d02c607747608392aae704ec19555518e260d6a760d44f0a9936de1c08ec106f532468d98c9f11ea20e46488c832352335264fcfbd0ee61c9c64f4c91907221ec3298ce523523242697d4cb236634ba0c2d5bb04ea17b434d82290c32061432c86bf01820c141558db7036e38ae3a9876e9b6f0dd41954db19b6216946db4dbfa1be561474a41858d3608a42f686190c3a0614225867123de18d42c784d12aa21c520c2c13b03090ffe1c08dbe830b56ec114808f04ea09dc34d85ed0c3a1864ae983ff030a18d404f86370c72196caea803506224b2a6dfc37725721dda697cd2f0b3234d21ffc2750d360aac18280bd038238ac0dc418584521a6c2f686192b76023c13a82770c3a574c31a865b0c7218dc35d867f04d61a8c04e809f07aa0664194832b0e260c241ff87850ede15dc2c4858f036a0fcc01380d51b7e164c2db84fb2996242c63e872b1f7a23d447b8839111a20cc8d4833719aa3394674818525a1532e4858d109b7f0e4c0b981dc989320cc47b43ff8b1a1dbc0dd817d0bae572429e85312bae0ffc8da957287ff0ffc8d98fbd1b7e23d441c887b2352194c67243ff98920e041be91b5107636fc648887d07fd312662494cb1895575e8d98d10abab46d47f555d38d7e19c40668942aba3043c0888714ab0f1c7cac355cf8cb21ccc32855cd8b1e0702ae5c395037157262c4856cab7717b434d95bb28a1571ea38858908cd571618595c3847247caacac2e32b2956ee34d8229054a1b5cadd55c1976e08e46f955bf85c6251aadec4db0add56ee15482a5013a56e61608304ab6f08a430e55b58d3656ce2c6940c9b7f36fca578db4ab5f1ce432655ad80ba25da3cbc6c70f2d56ae3938dd8a79702fc9e555a387821072acfc57b18e5566e26184c11a39564e38c8fd4a5634ac425153fba7f62332ac4c72925361dc2ac3c7290e563222abcd5910ee5532e39485a5098e532c3b855758182170293fd27f24d155ce6cc857b1b0955961ed8d50aa9f0f6c6a35135870e44d2aa6d4331a61551e38b95428df31664395921311ea4a0444686f9237154d63c091fb0765549e39c8715121b17d44865519a3ea00d2a7ac033045d4a6e94d8508a71703a49774fa79f4e4a5a980c387271522ae3c39300914322ac45054ed903e211aa74c4d529694a862bf859925a24a8490954e5a562127aa6cc2df0f35533642887b0a9831e7c95254b387b63522a57c729098e1694a658774a9431694909509f8ef21cdc1b4909ea93f015c9944dcb85c61b2a611c5990b3a372a454c5991845209614888251151389e16f8e268c5708e4315549b891216e2a4cc03309b90cf6031833d132d51a6165948ca8cb03042df545f82760ca2447c723111d516e06884b4a8ab13548e3543f81a212e2a1dc2e317c94b3634886a5259950d616f82dd16e950ce1b89298a85b0b74365540589aa1c52707c2dd1c1d4ff61b49218a7f7222c2ab53ed828a08b419453e9a87647c2906d20d0ca54f7e2ce8f7aa7b30b8c5ab53ab80aa06fa9ccc9430c2d4e4616f86caa71f0fb430d538585be4e129c5c2db2b294e1616e8b76a7071da41d952fd913e4bf29bcc723286a47c29b7c5eb25f14d5e0be81baa6971a74a2a533191a21d0a809d0132647) (ReplayFast.packedGroup 6 0x1a9493482e311f23ec447e56cd85824bec8e756cb88fa11c42e556918d325a4219cc06100c60ce2b64c76905495b1e34f82a4ad8b0b2c12c56c388d61282b60d5e3006a04bc192548186d25202a60c4c12981590e1b383112c8644caa85d50b0ee95afe2c49470ad7b122423356bb87120e82b5cc5f30c99405680a86b50d055ade232856cad6b1a8c481527da4d249f48df56b386ca4862b58c22914b15abe2be96ad870a227ab55c36527895aa602d9602a2670d9c899519788ea11bc23e9196ad4f154c81556a58c52456a989c0eb26251efe02f87bead47489412b56a18c7e4efab4fc03b01fe066c07081872c5601d298fc0f500ce076c98f569d811e0b0c06a569b88e60eec203569981fe07140c3421184f608443415363839e4d8ab4bc45301ea5a562ea95dcad2703c423f80a30042119ab48c5ed0d0924ce2c38932ad1f038c03b568d8f5601d28ffc72923fe4a5ab45d23d04955a26ac88fc295130c2c54444c981fa13242845687a29618a48a0568588b61a0ab41c05d13f95a0608480fd09c959fe07081eb25174a2c03a567d884e4632527ca1b0b3a1664527567b8b3a27f244dc57f113559e603580690e221c241af479f8f3e1d0ab3bc5031d2159d61858334ace71a7c3c082f70ddd59c643d91f0a4c7038c931566f8e7655f2ae7c5eb00da01acae7566d8e4e3dde3529269115b178c34788f511ee23e445188ad0f3a3ddab35c2dd0d224912b34c2e32575522e3be948a9d1b0acc746561b8b12586ab1ac6972c6925a60ed89689ce710ec7394e6f81b639bab1ec5852c7956f62c495bc9bc31a846f0479580c21e529d1c29527451e36042878c90bb018442e5667838e4daa7b6c42b007e01d2402c8050f5601cc00282449d233a4421491e911be004c0018f6c94fb021453e50ff8e3243fab32c5cb291e1dd2b31c719113d482e0be920aacc301641f9565f842a181a956d2ad0e8559760f385810b99596e2cc9212acb31a147208654acaf059c1af53e98afe4fa2af7d5df2bdd5956385870d0239594e07680a49e63031479856478e221c241ae562b8fbe1e9a9dbc71f276d587e34e85ed2c55584e0ed8396abfb350c2bf8d48a77311fc25a47778e7619420c2c1850d3a1ddc11482ab2bfa4ee2aebc3ef2bad57f62c7869d0eee08a40c282ab2c3e1b5cb2386091c9e1624aab95fd01a2584ab28c4cd09a20e52b27d42b03a606f26f0c5f1044618626d8d1e11b623782b26d0e904be3a8a9dcc69d0bda4ee2afcc5f12bf1592e26a83d2ac9308e468656478d3a59162f6861ca80b1cf4a0243618b3a0d820eec22d03b9590e1008c90ac830c44a5a563f8d6e5854379563d8b5e51fab1dc17d06f558e613f839e9fcb15e47f2563787ce133c27c56358d661a1237fc6ff0ee93d9e39c8f66ac670c840e0561fac3e17bc30c563184d656aab17cd850afe3682afcc69d2bf13f467e8827aac5b1a7430e80592bf9580e0489602ac5718644ae8c9e8eef1ddc0c2962982760702afec69d2bfa41caa8ad5150ae2589e24185beac4b15fc2e756238afe340ab10c0b9018a0bf2b0fc6190c3e1c449f683f2ac3b02ec06582fcac3704cc0c581beac33193cad791deab7b062cade560f81a6583ab0ac2bb05821a12b06d4d50d0958264ae8e4eac0f0aec13d55fb847234aa7b5c71b1b091ddeafd82252c12581c2c6876b0d3a17b4b069537193e5854351845b0b1a163c2c491b31a22368460c83870eee23d447e888d109e4abc5ce8f6b1761585e38f8772ac2b1bcc34284b5017e09eaafdc58f030a57eaa2dc0bd28b5584688f8f4b050a42eaa9bc69d0cae54dab04d6070b12163cb044791819e1e42b04d6092c21584e00e81392b9558462f6869d0c3a186436b8e4f0d0a0f0c15d84672c1f030417e4e7d808a39f2b03c7810d3a581c3b7560d8d3a1ad480a8e4eac0f16243c081852c0d582e05f80d3096a1bcab04d4d50d3a17b464f86850dae2572b03d43302760dc418a81b9075e58160e98394ac070f0c01a56018786405423355ff86e255caafec3c30c3957ee2c4869d0bda57ec30e83c323de41cc23381452bf957eeafd8e4eabfb0344ae555fb8d3a17b4af495f9803e00cc83955f781a609ea9b5c0fd02ad142e17b82aa830b0614afb822900a61e04045850b014a02fc05e80c101de54d49b583b0abef0614afb81b728a557de34e942898670f3c233418581161a740c28c330b1e052427c870f0e26133426784d10c3a0c948e3941501920e52addc5ed2b75515651995ef28a956de1c392ae98671a749108c32aaeb02f4aba55ab8d461a122a8c839118e15441bc53b78e5256aa89bc4dd02220c92899c1651922512c848c2c904a9413e246841a986730ccadb81850d3a17b430e861700a6029405f85ed0b121a74112876f04f61b4c3424ebb8a0629f2619cc332b6e061434e85ed0c3a014c75d8c9e9f870e041d04ebb814a03042334c9f8bda1a747278689040657a2619c1850d3a17bc30b8c330b121dbc3698c9e9c170e049494a33862228ca697c3832525327e2328e4e986700ccadb80210d3a06142f7861d0c2e00c48c58e4925c6029405f80bd018203bc9b8827b072a16f4342938d0d461b4c3b781b70a9a34bc96b8c9f276e1c743b991b311fa213c7058c33070e4abc5c94e0ba2de45ec75d9091209e3f0c21588e8993f))))) (q (q (q (ReplayFast.packedGroup 6 0x474492a80012e355d669368efeaeaf09741308eff1dd23844baa926d1df55d56ba797539c225d460bc8ef0ae9f03ac15c82612e9b10a471f531f88e611b477c8efb01224c7a816c6371dfd22d6236974d116a216c20483b7205a3bd2ba6c2b30d8e11b4358502da05a15a4ba5cee503965cf477152ef801e0acc36380eb08da0194977574984c63ba2b9ec1731de15c3631483b708f61032b5cc29b2bc1543e31a950eabeb10d44324f8f813a0702793cf271f1d147e28b850f0e29146e28d851f244955662f1862ca91303840f553c98b1257d29a9c0e526a65b0a947c0210835491eb61887110d211728c8c1cb23d249643fa81572792061a861d4fb29f20aa2317c3890c5d42b63998fc98d665ae27d9c013080d3d2686190f504be3aba79ece1d05864c4a70fd0f120d243cc7f690ed1d0211bcb3b47519e923cf470f40278d2e009c2e987509c6f556473a4751890614dc3a84d5f8be640324ffcfb31c6e09847d448bf8d2e585435b86ee8ea3516c2df467787120e0457040278d2e5c340134529835622fa013c6970a524ecc01387790dda1acc35a86a30b2614dc2df85b703b628a434b95fd1a9a1c9c3b888f510f61d446aa8d5f0cee47c23a8c751291633ca3a8c7270ee223ec44e88f52cba1c9c3a896bf161d1d462f189ff0ea25afc583475189821d424ffd6bf16111d4638c88c7061252245824677a96635ba294c6970ef21bb435a90ad0dee15242a185370b7e02f40ed867729160fc470a958d2719009e3bc86970dee4a3c4ff80270d2e1de437686b50dee1acca559247251e3f243a884291d7a4e740ed82fb279614a439b91910eb51d4601386970ef21bb49478fc90ea24e748be47518ef21a5c37691610ea2009c35a928f1f9202f42949190ae1b1744a38528f8ef21a5c37686b32956491c9479597231a109c76d559788521094764528f8ef21a5c37686b32956491c0bc9161084a454a923c6970ef21bb435a85490a6e16fc0ed91768a5314ec29485bea3230fc42f6970d0ede17449474fc9803600b4a99973d07ed27fe07989f9809e01fa4f9c5490a6e16da33bc67b066325741f8432f8abe40b2013c05d0d2e0cbc013852f019a0324a3183310b0a162c9d985c113f227cc8c8432f804e14bc197805d13fa16944ff432f804e1a5c2c29470804f01b401380190d2e1de450d88b32e921cd4b3d9597248e0fd47e4832f1422140c33b5247a766491c3b757499166164c50d806d00d20174b3d85990a46134c4ff57478b063602ba2c84f2575511e1b39446ae8702440479386a4031d1c90091a8ae831dfca42573f943e15e450b53a58116023c9d252b58116023c95a555f8b0a1dbaa96c69b0a895346048808f2abd192e38687110c9540663479533151d3e2e34894d09efb54b47be4f219e4240640d08f8aae7b031c06195210a7614a42dc5481818a030c1cb4f878e6e5202791c1a11e453b867708f868c5f16043174e198e1a3862b9dc5bf0b0a15caa9dc0c7018a0244047953aae7306740f6573789ea0fdab9ac4d30ae95cce3868322ae0b17acb8257318d3e51c2904d7310f0a16fc39b9208ae631cd43c2572f9a2e160457b51bda37a16042be8d26ae5b0aa4b95c0ef014555e6abc8fc2ae5353ec10e8684a5871a3c36548c9a5862322b93c68f2a095c96a7f8924ae4703f40e7815694471a3c511531ba6365a6ab90c47f096d5c7e1588244ae3b1ecc442571b8f4a01cab8cc0e51ed95c5e3478d8aae2b12bc37b523381d648caad7d5af2016104c33957138e560e144d457118d365c3e2f986848c571cbc315570d8c2e186418d805b044a1c5496584db0069520e1b49482a0ab0e048d4839f04d64152b85c09d05555c261c091c8ae0f094c1058322ae0b0b0c32a57038a22477ab80c2c929195bfe2af876eadfb01bc134434d8e2a1954912834ca6d3007c9b4434d85920d3412956fb86260c8aaf7c2ff2a3b1a8411490c6a1cf1a8430c50b9abde00d2750c7251d42547495250af89a630ca750c2392ce939fe8578ea11cfd42be857826104be42e2857d0af04c6439a5facbf324d22fd2b7cc05f01c60abc05b482badca098c41556f78b323942b79c7230b2a47da94dc4c10e524a5c2ce929a824f03f40e3812690ab0ee422e885507c1594e0249652ac6b014c971538986160dda989c5f32c693c9e9c496f31e4d20062389312843720043fd821aadeb163c27c55518d664fe29c4c1a51e4d3c360d2819b1e1940ee3859550a047021c042903a9c7f11ec71f4f958902107a3d1c7a323513cae38d8583113d3c5678a81a103363caa78acf15034a408a7c3cf871ded3dfe7bf8eea9f274e2435f4f8da6fa008403f4f859f0a06747c94f879f2a06747c34f7f9efe06747c64f279e4e066c78856f38342407a79ec2611e795bc619083b2adcb00f4b7256ef807a01d2b76c26110095bae0828156a9e753cc13d56e98d365032816c4892aad0f1e1e383f4a05353cc8fc482b90560b9a72bd02d1cae4b7481456e78c661c52b72c26300e55b8e2188908adc300e403a56df8d221a3c60156dd8e4a1c8c63256d9803a5b62b6dc087010a3c3a919c2b324663a32b6cc03107e94ade0e392b702a95b5e586859916155b562f586590c310b0e10482c304a55b4e24383c908415b4699496cf86220d9402b8324802b003c00a91e69f63) (ReplayFast.packedGroup 6 0x11c423d84771df63bdc77c809111c15ee623d862908115a3e130968eaf6b1a9447657ab829e4ed2bbec2bf1de54a461609290a74f0974bac8ee8a743038403a52edaf3210a4925847b00ca0adc04380b710ce1f148f487a510c24e8497686291dd653e470e8ee9065a00f403b977d1dc6140c7d99362a5db021c15b847b00ca492c3e2886110ce1e9421492eca743019492587c510c2219c3d284290c424bb697688ce9ce30adc13847bba7423bca223c3571dd5053eba987bb0846111c77d924b1ce23bdc0a78eeb01a210ac77a8eff277e500471a863709f6146477e8f011dc6297c15c8a7d274d1eee2238efb0f7611bcbd557af9eda3bd23ddd7532f5e3bfc77384471df6492c7388ef701a21eec7808637277e3bd477981db1dfa3db42e492e6a66f49d445ac7a91ed91eee2238efb249622d47388ef7029e3bac03181c3057249d43dd87a904be3db403a8ee91dea00dc1e08435266d5ec628c8ee2a49703a477348b58c4239c477b88b51c22493c7388ef701a2106ca3983cb1df23bcc0e981db1dca15d477e85531a8d22d6bd8814f1dd6090411b8ef3249622d2bd8c6211ce23bdc06897b11dea4efc77f57b1888e3bec0a78eeb00c6070c01f8f6d2f621e9411c87d110ce02140058ee502aa07447715767887e3bfa738ce712ecd52ee21293969ce339c428197aa9ce3111c77d8ee708da03a4748975294bf11e4bda8ef6888f5d4c0a78eeb00c6070c77f8ef303ae074c0ed8ee71dc63b94a5d8efd01c202142238a5f1dee5ed473891e911be3bc427d93f312123bbc77a82b104c25ede01f925c9ce33bfc77981db1dfa075c77181d329763b9c070844714be3bdcbda8ee5010a053c775806303861eac96e8ee91ce202dabdac47d08ea3c04bdb8ef89ce3053c77580cf056a0ac4bda4a5f9de6074c77280851dce03840ed8efd03ae3b8ca5d8eff029e3bac0e180cf08f2140c4dd91511d7647a477782b50f563bb496e8e711dd1111e211844708763bd477b803f14be26eabdbc3c910c95ed67768eef1ce30a54738524ba49601e2bd9c2b51dde535477647a387021e8abd8c14f1dd6018c0e1925d2f5f02149d357a58be619fc32657a38cfe3be2bb8c0e71dcd5d8e07196e4916b075c0e997631dc5053e0a788b52ee1053eba8814eaf2f18fc12a414f9dc63b9c708814f007a5e8c774414f829e0384bd29265274f3b940e98ef2829f5ebc0a7440b8fb62184205414f819e0964bcb80cf04a602f49d38259029e3bcabd7c3671de15eb623d8f00a74f033c9d3825906873bc41a18ef2a74f4e9cbb3cee303ae3bca9d3ceff0c723c0431f8ef708f638449d397672f573bf40ed8ef2a74f384405e80cf04a60b0c1008ee904c63bbc9d38e111de2098c77797a7874a3bcabb3cef70a063c0431081c3065a056c3ed88612f4e1034038800f00261e5415b97671de55ea62c584f8af4f140c20557a5865a5dc6067977104a55e8e06789a11c615e86b728ee8ae370a5418052e5865a094a286d1e708ab219c002971a829f053c77b83578c7e3bfa0a7c01f00fe108c77382091dda3c0415b8087049e080416485f7005e18841fd847b029e102cbd08ee303ae0d5cbce863d08aa489477d850d01d23bf40e492e4af433b9c0e3885d01d2114c77d414f805e13ecbce8ee3029e140c0ed8efcaf3f3b8c2818efd049e0b240ed839a829f3ba477185031dfa07c4015802501aa120c2448efb1df25d4c1dd8065007a4bc47448859029e1e2a28dc2b71e020abc77797970a355e760eb8168aecf5d9c776579b85863bb2bbec2bd29f20964bbe8ee8a5ff11ac1dc845ca49f110c77f400d8016003492752f385925d5477552e589f6188421184131dee019497251a1810e07e4058956d1dd209849938e108b5f3c0406980bf08e211ec23e8efb1dee3bf420a84130be64c4c19d85af0975432e8d78efe8a3703cc7088ee701ee3bec06b80bf21963bac8d0851b04a9468606b80f31c2203dc77d8ee721963bac05f92f31dee468412a52f39dce03cc70881c7010e017c07b8efb01ae030405e84291d22140cb7784fb1dfa1e943d7886710ee0adc7798f0126be1b0497f85bea343035c0798e1101ee3bec77390cb1dd6082c10680330182147c210451b88d611b42378ef91dee3bf428d96d2a197021c15a825f21964684196846f08e23bc47798efd1e02396e1d28e5a90570abc13f92f310555dce27d85032ee55e660e48ee6af2f18e477f579580fa03e2967c46f259d5e4ebbf8efaae77076c33f973b0b815e46196978fa76a3bc2bc6c01104895e2e7788eef1dfe4fcc7795789888618fca58841aaf0f1b5c77f578580ce03cc06a57838852175477d530f85620ad4777930f1dd908f6242823caf034df4bbfc43b1dfd5df612f8ef1068e3baaa5bd2cb296d5dee77883471dc55de605f80c10d7d5dde777826301d60acc36394fb05d209fc776459f8b3e1292bbac3a51de15dce0b48ee2aee308041058328aedf030403f531f88f24c7c77e576d81ca01da977c2c91de522d61a38ef08b3f10a423d88cf25e2102c9778ef90b3e22d477e576b9c623ba2a62c2b704e25314358576985760bf4389829506515d9e161976586863bc2bb1d2571dc95d8621b89f8a20b021c882575f865a5d7677694a71dc95d6e0e181c9038e3bf477184830baa14542df51d18492)) (q (ReplayFast.packedGroup 6 0x9f41ce92351ddd396e11c840300f25d4a12dc4fb04b6045c77192b701f61e542e0c00d1dfa07f477280230052053c0448ef9091215a4aba80d484b7003477e81fd1dca053c069825b01123be41a2c5690b81096e08b83451dc50576244811b8ad2119a007c0230052053c06b924b01aa120c77d400d805e00347758ef305924b940068eeb1de60b2408b8ee3039e02bc77b850303fa3b9408d8119256e03ec01793630fb621840ae9289010e02240078eed1df21034310825b0d020d4c38a415d805e05743108254801b00347ec8ef2801b396c77780af1dee3aec78086292efa045c77181cf0a064adc07d815d001a4a227ecce5b1dde5df40a797909d77396c77781171dc6073c0578ef70a064adc07d82c12f7a3aea72dc1171dc6073c0578ef70a064adc07d97711cb63c0475dc45524cd396ebb881171dc6073c0578ef70a064adc402c6292eae005222ac08701125e8c7764015a80e005420641fd83fa11523ecc1791c2107f60fe8f01022e3b8c0e58085015e3bdc95b80fb004600a40a782c12f7a1f6406a80f71df611b47788ebb0f2a3bf41968e5b1de51f660fe8f01022e3b8c0e58085015e3bdc03092b708d2122c24884850f8a3be477e8efb10c20eec281930f080d11563ec8ef3065a115440247d99dde11544708eeb015e3bdc08b8ee31de61f6498f8e1111ae3b9a3ecceef1de65dc40fe8f01022e3b8c0e58085015e3bdc95b80fb004600a40a7928909f6140c77e939d047a5d4407c445591c607f64708eeb022e3b8c0e58085015e3bdc95b862908f607f422a8eef2eb238443ec8ef288ab5df40fec14f1fb207f4bb88eef2f1e3bca0fec0af1dee11ec4708eeb022e3b8c0e5808500c24adc3e1923d205a3bbcbab975903fa1154708502d9de23bccbd58fd9815e3bdc23d88e11dd618a408b8ee30396021495b80fb065a1e540aec0af1dee045c77180fb004600a40a780d72496035477d848308fe3bf40ae8ef891c300bc77982c9088f5d94129434581f64adc3ca40af822e3b8cba58447015e3baa0acd3b51ddd02be95b80af068a1884ba88e111de61f640ac832d100b053c1cd47d9857e0b147778eed2ee20984882444786ae0d12057d753015e0d1477f863f0c6e3bac780826108e23bcc77793f31df502be3ec80af016611a41a28621022e3b8c95b80fb006201e4211841909f6055c8f48805088d1f661a287d91df611c48168f008fb300c423480fb0166045c77187a50fa2055c27d977f08311eee01180290f750d16018834508365e4c08b8ee32e9600c41a28421022e2384708924b09f63b8c07d81570fb247a423887ab1e023db477a95f51dfd23860188345249d1f6601883450836108c21084fb022e3b8c95b80fb02ae499c8f480012d190d1608b8ee3256e03ec234848d090e120477e8ef91df6073c044924b24ce120477d924b022e3b8c0308469091a3bf40e792b7090e3be404488670f4a00c427d841d0866110477a8f6d1c2105660ac848d1dfa045c7718469039e120477d924b01f64adc2438ef901121e520acc01d068a1f6477d81591fb238420acc8e11dde5dc401883450836188420c92b702b247a4b76844691c31f6477d8031068a106c20c80230052053c86580f711c24a4498585ae8fb300c41a284190fb25a3e2888efc8fb3492c01883450836188420c84d709f6045c77192b701f6073c2379289010a00347728eeb0232190a1a2d6e723d21eac2208e110fb23bac1a28eef2efe3becbb88f6d1dea5a8477f4345805e053c86582bd06891f662208e112dce47a43d587d9247a108c95b968f2f5e3bbc05790caaf5f3bfc21d84352f5e3beabc0d78100ed5a3e130968f2f03001412156e7822e3b8cb73974b838e3b9a0acc1171dc603ec27d8158adcf045c77180fb02a9432ebbe81171dc64adc07d8031004600a40a780d52f0a035c7088ee7038e05543ca91e9010a00043d58ee500ea046408d842321950d16bdd8f010c8e095208bc345022e238e7808347859a3bca08bc345022e5df4777411791c63bac0178115022e3bfc778834704ae18f4b7348e3868a02fc00e974b04c25d5c7088ef711c63bfaba5d7712e960d1406981131dca021401897811dfa11f4bdf8e112eb23bdcbe08621249f493c20d57c1aeb23bdcbb880bf01623ba49279326aeb35dc431480b11dd25d54bac8efaaf7f5d2c03181131dca021495b87c3247a5efc77b845503f95efeba5806302263b9404292b724ea1ea41a280d30062058403c842308315e0601897bf08e211ec77d8ef70a425e02bdfc0632ee25d2c1a281131dca021408b8115256e00c43e1923d1de6034c1628eed03f207f4bdf8ef6ae97044cba557bf8a423bfc8f28420868b3bcc0a7839b068a3bc29f9cef127e63bfabdec0230052053c06b924b01aa121477d4649af7a1a2a321c6430c921c52bdec69b04f54ade95b82ad005e094c1a192b6a61f10a4ba952b79dd60ac4777814f00520ab495b8ef30046035415a8eed005e47e417a942aa56f008c775930f1df60ad477682b11dde3bcc15c8f01015a0ab407d814f09223bf41cd8397065a0c64773839d074a19f42e495eb06aa4adc771530f85723c040a78485261d4cde2a785d8841b017c237924b266d082ebde820b041a147abdec0332ece1072967c1c9259d47d621d937ca35b0c5c8d691f4af77) (q (ReplayFast.packedGroup 6 0x1eb4416977704aa115453d41598c7e082a08bceef1dfe045c0ac8eeb0c7e07d20acc1591df63bbc08b806d029e238c106847108d63c0477c82c101220352106cef11dde3bfc1068f0106e23aea106ceef041a087477682b502b23bec92597511c22017c4b181f92efa111a4b1c21d1dda07e47788eef041a3bfc0598ef3057e0e9475d830505fa3c04360827d2989238e10e8eed03f20ad4ba88e111de2056477d924b1dde045c106805f01a611a4246848f1dfa3c042238173039e3b8a223c0870f8a1f0c45b881b0d6239c4360827d06010876ba88e11043a3bc412f8ee91dde5e9c31e421d82b23bec9258eef022e01b4106814f1de2111c985821d08d21234243848f1dd23bf477c8f010112559c15c923d11c5111e77881591df6492c777811700da083477f814f1dda021c15a90d3247a5df422380d508d2123477e88e382e651ac77144478122258c31886370d1508760ac8efb1dde045c0368eff2ea238440a7930b1cb6255424386c11dea3be401f842b26a505667778eff1ce6045e0ac81171dee0834ba88e111df6492c214846d11c63be4978885b10e608747768a5f26223f5a10eca5f04d6238c77c8ef71df6045c77f814f1fb23bac10e84470d153f6610697511c224bc442c92771dfe07e475d8f011de639c415f92d491c7238c52f977d06093f5e0a78fd72615396e15d971a91c7045c0a7809126063bac77b8ef12f4e3bfc36b8f011df61b84373876f2ea2384415c902d04be3ba431e8eed25da3bf4236924b041a0cbc9fa8ef48c7b0aecac641179dee083477f97511c22034c471876d1cb6297c75d92df060a3c0477d86c121963bac10e90c31fb218f48f38ef909123bf49768eed2ed2045c38a51e7aea23844214924b25e2216c43996c2a19709f423497511c220ae4816825f1dd20a54776904f83f25312816d7511c22492cba64fd98586489c1544e5b94be583a471c0d311c6297c36448e381a63bfc3b786e7060a0ea477848b588525db242ac42b07725db43d2885108b908364718eeb1dfe297c75d8f010c523bdc72d8eff14be3aec78088e31dd618a477b8621041a51cc77c8477011201b415c97511c22017c0a7924b10aa0aec98582fd091a0a5477e8ee904be00f4bcc925c90ab492c77f8a5f1d763c044718eeb0c523bdc310820d28e63be423b808905725d447088eed03f2215477a83c1277e1074827960f1dfa09f4738881b28d65ec242ac477007e10ac1dc8855248e17f49c0420d91c63bac77f8a5f1d763c0415c843b086a3bec77a820d11693aee36b95b8916b053c03688b501225df406a48b59df611c492597511c223be41dc845d116a21aa106c48d090e3bf477c80890419396e7398efa841b10d477a97511c225e6410647fd8ffa1eb252fd7751de5238e31081f491c3489412a47d9aef65dca3dfc07f29624a3a3ddc2b324e91e262368425269d170677b8eeb0f123ba42e097551e011e261588065249611a4060800d029e5d54780848b09223be477e808907764c3cbcc87c310ce49d491e87a510b63bfc2039773065a5e049f18e108b830ac42458ef909223bf49878089249611a4ba88e11007a5e643df44559e02122c77c84911dfa4c3c1dd808900ca492c234800d029e082477682af2f3249d442d84072ee6140cbbd420b84165e5a1a1d767295507d61a18e1c815f0984bb892ea80ef00f415997711c7e01dc77587a500d6204c0a782b303ea38fc776969d1dd5005600a80f51c2205647778eff090a1b5477884551dd6098415897710b82188431b8ef708a21d6433980af0f12109c77a86131dd207cc12292550f4a5b92057c0af1dfa003c3dd45c1802a3bfc24286d52671115605f86390d7d00562428eff029e11540ac8eef05623bfc2e08ef11dce5dc436a848508a21d6425d86710baa188431b8efd1dee02bc0e480150a061eee0b98ee28b8312140a784471dd609849d38e1088ab3bac223c2cb0c7229ea1a3c3c12be90d0615e844684b71a6c15541fd8392539a057c4791dee10ec52f400f9dce3844057800f2f1505669f98ef2815f046c0a780af05824c8208dc00d0056006c01680911df23bfc2398ef70c6e10ecab1400f868e053c035800f1dd502be77780af1de5045e1a08ef0815f3b9c70880af1dd6053c1a39765073502be1a3814f001f235c196839b1de5003601880af1dee07f4772800d08d211e4239800f1df900360068ee6801f046c77c400d84b617047808455001a3bf40078159022e3b8c95b80fb2be117060068efd04b6003c0ac81fd1dca02bc77b81171dc64adc07d80230052053c2e08eef26563bec77381c71d223844bc284891df2022493345c1815e3bdc4708eeb0c52003477e825b001e056408b8ee3256e5d5cba5801484b705644708eeb015e3bdc12d83471e0218a477982bf058a3bbc776975725e6434c77d880910c253acb868ef9239a3bd212dc8e303fa3b940068efd0ad23be42a7815911c23bac0578ef70c524c320acc00d1dfa056492597711df61eec7774159822e3b8cba588e11dd602bc77b8ef302b20afc16282cd1dde3bb4780808703f218a4bab956c82b313ec2e081171dc62384775825b1de20cb477980af1dee018495b814f24ea1ea472d8ebb02b209843ec4ebb91c23bac0fe8ee5022e3b8c03092b7005e44148f38eed03e647e4a538ee929aa) (ReplayFast.packedGroup 6 0x56c27d93171dfd060e0ac8ef708de11c477e8f010c8e0d0a0acd73d1dc65d44236847b08f23bec007cf01001e3bf2005c201002a02fc12a8eff2aba18e4bd68ef6800b3bcc0028eeb0016046ebb2973d1dc6005406b80bf2ea23844129825924523ba41318eef1dfe03dc31f8efb1dce3bdcbcf8e9080175cf4771974b1de60014775800b2e7a3b8c00a80d72ea2384402f925d000600f43ca8ee9065a046a005c015001a053c0438089010a3bb477c8ee50412537c8fc83950ac63e3a002c00b2e7a3b8c00a80d72ea2384402f8e0102b23bbc0fa839d000a1e943d587ad0fea20b477382e705da071ca4481ef0d22219c2c0838b010a54aa002c00b002a035cba88e1100e6060c000800483eb3bcc00a80bf029e0e5a0c1d73d1f5900160ac8eef00165cf4771801501ae0304ba88e1100be219c93a925d22a21e94401800509f601e412284230806188420f8ef682b3002c779973d1dc6005406b97511c223b9c0e388071de20cb41d28159010e0214bae4159ae7a3b8c00a8ee7038e03dc77d80d701825d44708805f10ce49743d28003007e01e49338ef5085213eca008ef680173bccb9e8ee3002a035c06097511c22017c130825f1dde3bfc7748ef101ee0e9477d8ee7038e002c43392750f4a216c7b681591dea001c001879524ce08e427d88cf1dee0f049bd400bae7a3b8c77381c7010e0214baf800a82b3005406b80c12ea238447b680751dea10a4309805b1dee4cb429594008237080400a8117817e094a057d7511c2200fc00a80d72ea201cc7084077840252da005c01501ee3becb9e8ee301ae5d44708808700163bb40aa895523d23bd43d58f6c802b060c77b80af002a12340fa401583063bdcba88e11022e01dc7758261015e046c7718ef3029e072c772808d00da073c77e939d1e02005477d86c7297e3bb40e3820d05625dc40ac87a50f5a495441692371d1a0ba40a98ef1070e3b5c1ba8d8e8237083400a8efb0236060c77b811700ee3bac15897511c220984006814f02d20cb40ac87a524aa090c12480050c425b4c9ad8ef910aa3bd20acc20d002a3bec0c18ef72ea2384408b80771dd60984bb8815900f23bd4211821d87821062106c0af03063bdc1068ee3039e5a3a106c1830a323bda057c0af1dda060c77b806d029e0834a5f8ef2841b5d44708805f022e5dc403b8eeb0562060c77b84871df209842468efd29ce209c00a8efb091e3c0436382ed073a02bc776814f28563bca057c0151df6046c0c18ef7022e01dc77582b12ea23844130977100be053c043910524ea18843d481591dea0f04057956108363c040699233073a4d6477940afaea2384408b80771dd6108c0574159807e10acbb64015802a05640c18ef7043a18847ca820d03ea14847d6421d9e02060c77b8481029e01b40ac8ef3297e3bb403b8eeb0236045c15897511c2209848698809116e4c54358420d841a3be4044821d022e01dc77582b12ee2083477c80892ea2384402f811b03063bdc13086210b765edc77a421d8236045c03b8eeb05625d4470882612ee2017c286415983060562106cef303063bdc1e48481023601b408b80771dd65dc40a794bf1dda3bfc21d91f528e618848d085192e063b8c0e78efc8237060c77b820d1df6046c10e8f0108ee3be4bbf9472841b083477e8ef303063bdc036847108d63c0477c8091273908760a781831dee01b408d8f0108ee3be493584691de652fc2d7977f23bd046e1068efd1de6060c77b806d02364e72106cef303063bdc036814f08de11f423a8efb1e023be4166926a830708340c141f5af323bf20c1c1831df607d4bad8ee683eb01dc77581831df609cc08b82b12ea238441309771001a053c0fa821d09f605a419691d084e718a4105421d843a083623c820d1df908760c18efb022e01dc77582b12ee22014105420d83063bec24197511c2208342119783096908360c18efb022e01dc77582b12ea2384413097711c7e082a0fac1831df607d4105c0151e0107d608b80771dd63b8c0c18efb05625dc40a7847b100a13ec2818efd0baa589a0c1c3fb022e01dc77582b12ea238441309771029e5d3c2e0842908da3c040c18eed011e0b1c06a80691dc65d2c48081f4830701dc77597511c22045c13082b108da10a4ba78f0107f617040fc8ef3059a082cba58ee3277602340488ee51df20eec057881710d609cc0c1845e841701dc775808708da5d447088429022e0ac4130977103eb017c9184077a5de01da0acd77f1ded01de03581172ea238440a781591df649ac77c81f51dee087403b41f582b23bec035814f090203540168eff0c7e10ec9e7407782b23bec03581172ea238440a7845b03ea3bf4241969d01aa0054780820b041a108c03b8ee929a253ba106c4832ea2384425d97831291082e00a8eff0dbe1a1a0fac1591df6045c00a8f012f320acc1dd847301125dc4ba88e1100be00340a7927510b607d447587d9081907d615997712ea2384402f94030f4a1884a7797a082b33bfc08b97511c22056477b81f50c4218e478082b30d8e082c106821d84c63ba4778925b1de50836bb897511c2222d401b8007007e00f44678ef51dd2217c3098201105a08bc13e82e884171b1c23697511c2210a4bb887a50f5e215c43b859e83eb056477b8117059e5d44708814f29de3ba401e8263116a)))) (q (q (ReplayFast.packedGroup 6 0x1b4ac24c25831e06540ea856c93af275c5c64c1ba7aa10625cbc145026624324ebc9d7170d2db63328e1494f7199430c440d88f2140c2064a5f88fe119a500c475298d26f60de80510375259e02b8053037d04460888fca92c71a6ca43495586225904a8c4949a842242611481fe920304340c848eb80a24142122c2290eda0914a33832891c7136c26c91c691af1dfca3c48558caa1a8c485482d8d1220ae24595568b6316c49e448279d2a449421591209027204c4138e6504be419a413c26304ba398a409d05f1cc2098482e48078d3e259a402c02f003a08ba3f2c6630d2e394c02d93b28fb31f6483290db0b92435a3ecc7d90fca097c83885c9221d1f9673a85c91dbd1f66abd910a8f771a5caa893130bb255c23d6c7810d3e0bdc37b47958d6e4e5236fd5e30651191e2f5865b271d179eb6796aa864f0c441b3813f064d17061138145065116ee1888367288916be1b393c48b570c441b38c908b3f104cabb4521862217aca2a90168a375aac9b8450d87120e0457344f78b062c2a22acdc90b3a3772223cc231bbd10ee0ea949a88431c2c389835c878f576c34242e985ee0eb2173c69f096d09ce34b8e4f078e1a0a03bc06b00ed092615a9104848b0f9c1f784f71401082e18a813328ad07fe350861c83eb1a8cb48415382a6082c39c870d03ea335c2c792a511a620e40a48325048a2a24a0a41f5998e082c0fa92a5285e16940cc870d2866349c1248ba883eb50bc0a98593126605f4385858f0ada16ac10581f506161c5c38e8621254a547c8d988d311a213fc3518839118e20bc174837f066a07fca6282310d82150439987090ce658620fac30b254a46cca1788d30d46164c41c893302fa10820a9c20b254a23448d892130b2607d42c4870b0ade05f495288dd109e1c34105815304e60b9c21d951d17b650cc65595b716d910ee8d986a3254a234c41c830b08430dfc1a0c26b2d2109ce2c48ce7254a50bc4698593107215bc0be9293070255320fac1f502a609cc7b08dda84e70b9ca8e81f5041609cc61682ed8b4a3ac2139c73904160bb417381f521a21c5c384937907aa185c34692a92a860e0c13942ed8682306a173c1f51ec20b9c5d4870b0b120b9c95288d1105e234c41c820b0e3a18845b6830b05d20cd446191a905d90b9e385870d041607d47b08d910b120b9c95288d310720664663824905d250cc5f743a58b4a487a173c2e705db054c386954d0e721ccc32d854c85cf4a9446891b103ea054c10581990e660e7490985a50492339c66e86570d42162499e424991a246c490985ab11ba213c469883906160e0495d92931f86547c16a82e10f1907d60a987391b9e07d468f82490cae4a945d08dd311ba0b8c42792bb19ad092639c81531b9e2e84124951d1849092639c81f51a3e1c741c392af282221220a9c71d2a82082c0cc87170e721c7441c887b05da0b9c663830b04921304952951f285e46cc46388d102a605442d285e7105e0cd415c83570eca52549bc83dd024a1f1c40987dd04e2061c1bf4357a7124a4c13887e3030d0d0e32f9672848b0e0412242e785ce36bca1742e79072334418585890e1a1c2ca198d1707020b9c1bc42ed85da35f21a0c70d1b5e50cc68b9301172d0bb641c820b0e160ac487f8577198e4344174cd2f05cf05f4a21942e85630e0c66342738e1a50cc65542498e723622122d4331a3d090e386870b02925bd419483d52cbd083634d9711054a1a8c4de420b8e7631d2104c38721fd07d63869432830704cc0dd4159844e052c194414f81ce1eea08dc46f01be154c0c387e524b221b43db845f000e025a05ac553263902ce3b581c0815f074c0dc401581d24ef2006c0552c05002e35f848b0d110016070967680070014196800b1dd65cf47718003002a00349138ee90a365e6a006d7510006003400a4005aea2000c00a8005001b3bbc07c82b3041500160058eeb00065cf477180151de60014776851b1dd208041a040059de6002c77580052e7a3b8cba88e11002a035c006814f0412003c7729265007a3ba414a91f8801f537c8fc83950b123e3a005cef1001e5d44708801501ae002c77492dd0f4e1fec0018ef305623bbc1d282ff04fa3a12007c00305723c0415897871ddd002e00182b12f65001600197511c22001477582b105720ad412f8eef1e023bcc7768eff1dd23bc41d286d7052a0bfa002cef3000602d408d40038006060c77797511c2209840058eea80070014ba88183002a03e40078ef91dce056477b973d1dc638440598eeb00061e943e892552efe477ca3984fb0c425e3446f400fae7a3b8cba8847708ea003a001cee701663bacb9e8ee32ea238440c1801501f23bbc00281591dee035c03980af2efe000c77a85bb1212188427d96ed23d2237a059c0b3002a02fcbb597511c22060c77780b3002a035c05f814f03ea3bb44158ef283eb02cc00281591dee0d5c8d3400b83063bbc00297511c22002cba44183800a056477b8015018202fc0a797bb1e023bfc31b86d7239d02ce00281591dee02ccb9e8ee3002a035c06097511c220cb40c18eeb03ea11c42358f011df20f2477f86372bea108477a84fb2ade3db20fad73d1dc60054ba88e111df603dc77388d71ddd060e19681591dee02ccb9e8ee3002a035cba88e1100163ba40c18efb01ee3bbcb7287a50fa2) (q (ReplayFast.packedGroup 6 0x56e23d840b02b52ee65dc8b5d05be2dea992c4710d8e1292937cf7501a64d3a91cc5ed26163bb28b4c1f9056a09c2810d2332c5601ca7f1c69b0bf609dc3424fdf9fbe072c0e390209fbf3f7c0e28fe28f7f2c8c2c08d9e8887110cbc4863f00661efc05f82549c7b023c71e5157810a49ba8a7c1d327d5449637480f7090a12da88bc0bd01a212ea3c7c78f083651cc343876d27e1045e08b807e9f731c2c384856f0eda1a127a7d1692d4a43d2487cd850b062c923c7c5f908ca1a2a102c04d27cd05b61c58bd6802f3ee4992936327de411407f808500d24864195832502da081418a8017224a49eca6a92271e9e445c8788041034207e4031878f121e0ed401a805b229e0edc8ab90830a3205a2841c0cf017a075c9e18790921f03fc04288aa8f1f0104034827d044e578c1da878f0f6a39bc8414017864a0cac9b1921902da4c949f7904500d23ee48a29395044e48a4af190f1076a243c00b80e72105243e9928fb900823d3c9b69062802f018c13e80ff010a48e47a78299222e07e448780170f4e1f3499d812526b63aaa91cc0ff034248e29cac32526c64514386871306563ee499293ef208a03fc9ca90291e9e445c02081a101ba0a0491c5395a64a014c9b680a0a6c73ee47ff908306564e447a7936302f54e4607e8041034a036c9c7c1250f961ed404b5359a6b206e2992d145064a0c541959381264a4dfa9c0c1b903821624b02537fa4320e4a992d36d273e486491483250e221c34029808b07661dac3c0877d0376074c1cd80cb059a578c992822922c219cc335937b882219529b6c0bf017a48641cd9144a6c703b49f19160a6b706644ac4073807603840395359aad2065a9a9c087055e49d29a7c0f709754c0e3508665260637844a153438e1a1c4432653399b4e1a4c60c532d8dae5a42995c27704254c8660d8654a63f09dc2fd8212a63b1c6434796aca4234844ae25317a52654a4ae25315907222341bc87052371480e9018558a18f196c86350e3a86e438a8aec49b0c5d165e18587471dae547c46988dd039203f4b338839109e1f548d49293073e1fcc04382af03364574073812b0b2e07b2988c48b08cd4bb64498891108223ec976500f872e0afc8075303a606185a08ec16702394c3e3478cc8a61b09ac989530b8d7a4fe2981d4210456187a979c42105922a1a977c0d926fd41862c09060a5db1bfc88552eb998e1604571409981b60262972c1e72d754b560f38fc2a5a31c4447052c9a28a447c363914a95f75cbc2c1857f15f54ade388831927314aa65c6868f17214a460f39578a51f20e4544433f867e0e4a944c1152f3930966128572a4ef04640ca5271898e16942834889a4e214f4295854307f649dc7af88889c5f1c8c26385951c5d22266c78595098e1ca4283888928c149de6d08d8907f61c8c26385a51c5d49c629585410832477c246853d24e248c46c852718a5615048ef8419091a150c93892310a564a9446891b1252e361a938d2311b31050624d8d90826304c40a0803490bb071442e52658d224e4292dc1c52d3d08f60ed823ca4ab071c0ad50e38afe438a866c7292199493e3909558a497021cb7c50158d2e4052711c4731c45491e23694ba94f71a7453d523d852e49c290ac299242942b632e90aca46f0364b70523585ee5b1a919c19b2d31142e34f850aa463161ca0f52258d324eca90bc6972aa147fe04196da832f07440cb51e781e24ffa37cc5790df1474638d9542a34f1c6ca8951a1863257aa8c4c6972bd1454634b95c6867b018419e50738d3a41ca887c13d2b99383e3488e0ea2170e041bc51058d2e58fa86dc57b25a1435e1e083cb09f13de66c3859d1b2135766ae859d1ac938ee7bc936a891f1a0c344848f1c75434e2189374887715a421d50d180ae485a42ec0db2e7110360e596ea8483140c031885d081a08e4120925c90bb218442e87af046a01ca865c05507860fd2861c1d3297d2a1e3858a86935726ac8ab47d787821f5a838c59d2cc9419e34f93d69df3167477c50658e62100c2f182390c59417e3c082fb0d3a1994b8a505d8b3a4a0225ec4bd232941460a685228a131304391857f0e86226c46988d111b621ec441889d292a47c428484c90b96011c0e3812501d21f2c9a1502d8cc255527ecc30b23fd3be60f38ef89faf061433748ad8e4e1a944568f7a9f971c6ca184fad8e524aecac887749edb15f40c093fa9e03533c3a14eff87aa258277ec6c5073d18ae35285e30c553bee185936c9df3484cac896ba9def133489d936685d31e04174421b8d224b22021c25d03e60a14021821a9deb0d9cb60813f24313bce0e4942e9de316d49e44eef8e321c6c6ab4eed8d121a0c16386be902b021c40a4eeb80b25cda774c5eb23113b9e3318ee691c30d741af82c911c13b9e34e86189dcb0afc18080bd29453b8e1b493c49dbf594c0bd4e9586225152748c393223d3a3634c9644918f0c2c4634e758e060cd2738d6432d553996b8083aa9cc7527c9e24e618bc21beca9c86849cb73b54952942f11ba171c4278fc29c2307642df4e01a67e4e1a6e7c3110e29372622884b29a5f1e04a3c4a5794ae58a268fc46d1d21345e0e381ec94af16242c68a568da31b6c368876e99bb12542d0910099af18e4b624adf95be2ad41c08ab295bf0e1c1c18ade99a30e2c1c28be29923) (ReplayFast.packedGroup 6 0xe6489749058d96017450389df00ba1b2c4cc89470e8e0b8c46e884f2576270244dc7252a091b2e2a3899d0d961c9450d874311a246c429a929714211b2e3658a348e3b237442792e48d970dd4120c71d13be1b2c44d8a1b120a090451d8723232a236c44e8921124e079c495965c924301a40338920848314d412049058a820902365c71d04821b2c2a08a488e3b1b2c51a871d1436226e2a382408e3b277c120806900ce15fc38e81e70a6a05ec4b2811f29811c7648282410a6a392cabe871d113624ae036908100d23f84281892a920b277c120890513fa14d44d1874311ba213c7e189c89257277c036806b00d2019c4958fe1210241a4733838922723f1a4fec90513be09040f3853512cb01a4033892b124304ec0bd4905898215fc8ca88d310f6291427244e7a51607b2120c6cb13be139cad881432b62047c7f5805d120a01b4035806900ce3b3c4fe8a1b0afe509c09d892103ce59747f0908120d2399c4b285cf08f2073c1db803f1332039412049fd9d9e3fac4dbd5b1023e017409d8531124227f42c194c092ef0524aa296f492cb017454a8763070e25dcb3793c50452281410a90b71405139e4ef86cb09ce3facad889651d9e14f427a813d143641fc0f3892092cb59e4034806b150e017409d8a33124227f42c1937889cf56c427381431d9d139ead8811f0d963fac02e89990e4a1d0c469887b09ce4a0c2608a1b0a6227f2365d59d0196032484389b707322a44365865d00ba01ac502949d128d1b2e4b28a91136e277c02e8a0714061a3c6af8fbd11f21e74adf86ca9abf01b403586a30d4a357c5024965819603241cc908713be033405d86632b9e0c144b286bf00ba38fa548d06d136f277c84386610cd2032c064839912ca033435f80bb060a108c71f496580d626dc548949d12c938fe036806b00ce447c8a591411d4643a417182d905ca38fa843c0cb01920e648a44fb58efe12ac3794f7980b24eaa4d1c7230e4a268a76dc383070a2b1a598d1cf0d0922263468e2e89e34bdc7da9205062a1c4c843814328a60dc427884f900b600d4b1b93e689e3222497b8143240a1c4c3868711210e514c3b6858709e2185c11780211c5e119c24580d304f61a12517ca2f1db659f48c94889a5ee4814389814306e2514c598888909f12cc602d861327cd22261b8814328a615044449219240a14ac94493fb111f1dac1d948898a56050c90287130a7a223c18a8371210e514c44496a909f25bd42c381950b0e16dc2c3914720823de42d2859903022cc2444d08702860dc490c9453240a1c4c38685430a82435c9558fb525ee0c543888889266619cc33786d70ca94cce30983d3238d435e99983ad09f21e045ddc6130ce522262958143240a14f418a83711112435c5dd8587032a16dc8a19041228e154c7bc52f79f6a14ac2a092050a860c54843814328a60dc41138229006a4bdc86b940305d219cc9d154038ed60dc490c945325120ecc9fdd1d702f54e8e1b89148a5ef050ca2993a3240a1c4497b829d2c194e8e97b814306e2514c1138fb5240a0c54388908707661da43b593b52d521a0a97bc14306e24864a2992050e1a150c2a08fb504524bdc3258e1b27f64e8c05e80c12a6a3e4a9d1d3fb02860dc490c9453240a150c2a0822925ee14ac99393a3251205ea9d1c64b1c361c341748f9309164e8c1d553fb86e20bbc16683aa8c971c4438687130ca251a432552f79cba19ca7dac541240a1c342a187110e26050c1b89219005a03144928889291a14fc48c94ff0ce61942769c05b27cd38be3418689058e53ca4e3c0d30735223e29e92050e26050c4e384f90b0e15dc2958cc70a86223c2498ccf19865bcc662488f86e2481438989c70a82331c2a18ccf1962050c27c85870aee14acb7a801715c6330c66285951c5e223c25e842503363ed2517ca2f2b2e3b4a76fccb1093633324e3c543199e0dc40a19453210e48649028315138e016c76f92f7078608a41ea8215188e1c94664874311a6228c5118605199a178c90b8cca9dbf050ca29805b138e481418a90871dbe4fec97bc03500ba4bda9fdc3e719914bde01a854113813b7e0a19453210e016c97b4bbb82860dc490c858f0a5606ec0e094ad1dbd2b265dd838b1591421e18992049f2f477c7274f7d8be2080430c4005a2ca456c23c915b210e458480180051d5d3cbe025807e9e173c2c7be4f219e4206840ce8f969e43000c0cd8f2e966f2cdc2d28b309e173c840d2819b1e154e9e193807ea10b121c85791de989331249095047886e013cbb783c107e614ac20c4d5d9aba16646a44117809a4e9c100811702ea2682205c1050a06102a78cc1c7211d30ce04180891e3115962b2848918653d4e04691bb27322402205c40b02ad166e8249153210e3d4c0e5859a9ea342147a8819d208d4fce59e85a516694f8e0c08db6a77b0604a5753a782ea4e9a2cdc045033a166a9d3d3a727790f863e9885307c14f2616d82e318854f0e38c871b1b854ed68d584f8a74f05e49d350b9a80a42e29d3d3a70402013403383250622094c06282cb27694ef64d08e1aa76b192c20895e2a7671cec96cc31125b134562638d14a74f01f49f1539f81224d8c77a53998e2a4db626d936ca72b16340dd536d89b200d29b1c3cf2c81474658b8b251632291c8e8535b86e20eaa99dc38925b5))) (q (ReplayFast.packedGroup 6 0x2c12273c1fb11561c943a188d310f6139c6598ae1196e241c08f81a306e20c9493b8673209122ae6228385159907ee6a881fb115513a6274942e91570cf43928a030e8513a63a188d310f6194c2bd85510bfe3b5219eceef18d631a45858fd483f71d943b184e703f6356c6bb8c6d197e35b41c184c318120cf447a88a310f6559430384e9042a047ca29433dacb656d46b941fb89ce4a9446891b11806234c3b2876318c232c40fd8d532a9e51720fdc383254a23448d881fb17f6596cada8d5483f73bbc95288d311a21c94417830b066a547c19e887b0eca1d8c0cc945d2d02130c48383dd07b207ec4fa88aa980732ec6348d670706596c60195b51add2c1e7fe8d6689ef13dc7b08b0694f33bbc6ad8d771af231b465f8d6d162a13dc3478efa89cf0e4c33984e709f645240b9817902ee424c8048ebd1f8a038453c4b0b98c615ec6334a0391a63bbc504889f1406350a584ccb3070233d2273c67309ce19dc7778b0918ca3d845048b0a89cf04ec2734d759ada3fec6b14a05940a5b7c6ba51ab98da2a546284f618b0615f46a94b0b919a227c8d888d3235635b4a508d6296132c545858f6116114a0e35d86bd01a9139e0cc83930a9a170c2c693f7037639240cb8ebd1f8a402484980e10076071c2734c6598da319c7b08c64938327049fc51afa7aa46ba00cd6d9003148161b39204a4d7050ca2352058286486286bc67719fa2c3c6b781e721ad26de58285811a91009627c802509a2133c1138221006919de33b89b7194547ee5798ca32d5e33e2504ca091a95472e00f827aa38f01540e051abadba1d0a8c9ccbb070233f28a5c0ef060922ce4598ca3070e2f4a89cc31b1da5435e6bb8cfd1dae31a2868c70f0e264c82861c1d3037542e607780a6803300649da4e3d803238f27a9c0191ea5421e00c9398a10300649b6507f803242e283bc019273d13c600c84f0a0db00648684131803204c2801c0192605123e00c848e9fff006495b4feb8032430a77ac0191de9380600c8e00848b006412245218032148236fc0190dbd238e00c88e2929300644a4411180320442486c01912193f8600c9526972f00645cb4fdf8032504a4aac01912a91e5600c87949edf0064935400d80320032767c019296d3a5600c96a89ccf0064af64e3f8032508271bc0192d81387e00c95e69bff0064b0141dd803207726afc0191d29351e00c95e297cb0064aeb4a918032577a4a1c0191285298e00c9308949f0064a074a4980324e72522c01923f523ce00c88f2947700648e34a358032472a06ac01901a900d600c8034943700648d54a1183ce560a504c68f1a9d2816349868f180d280e2bd8d469383477c32a49b787020e1457949a38b062c124ccc5830afe2c324a5c723098254143a188d310f6231c2ff91f0927f17ccb2c44f78af613da490d54b27f9245e017949891670e0c1c08be4815302a43af80531d190c0eb0a80ef06051b2eb7f8e4e8b3719c44ae440b9ab655946bb43df80324db4b5b8034874f1c54120c019267d07d613581f4819b1a5c37940cb80320514af240c98efe41da00cc0190a9222cc50d859d003214dc50840bb876e0f7a036c4c11f9501ae11486a12a7d01a61b8943c80cf05f4a0a40198032252a02ec7830765006600c8feb00ba019c00c8ecf138226da02ec0670032017427d854c80bb0064b41806700320904036806b00d2017405d899906d62a1c6ff944e8177286c12083710e8e234441788d310f63b3c2bf8a4509ca12fc3828dff0e4a017403680690a461ce450282390669019e00c80670a565a0a033c53d09f6006450d805d2cf650ba00cc0190ed61db42a38a1b04820dc42a0853501765accb559679023e5bc403394d52b5646ca05dc0c904820dc400c876b019654f2033ca4912da298a012c6cb0651008e0a4941d0e265bd200cc24106e224fc2a385351242280c00c80c90a8e03342df8a1b00d6019c5048261004644a42288f6e804703242a380cd048216fc3c08a1b0846032c05d806b00d2008c93d83a706020d6413e8229031e3f7c01284510cd618842cd840b1fc217247ff459b8192008c0c78f51122d102e0369141208211e4205402584820e74036806900ce001480184450b35006612080cb0176006401289a30edd2826035906901c201b403480671c3e281e22890f494070334064806b004616fc191818f0e2615bc52790f304be43024d1c3b3053a268c180493f8a6a151c50d8241019a032403385bf06e2399c75685c9048201a4033893f06e205ea49fc1772b32019c2288eae922f24fc758891693fb047cb59492184820dc449049df8d361a124e4c30b046a0cd24e0c3710481268ea88822e933b0b8c96149658b0a235a4a3c58728b124ae42795b68ea338dc0d28750920b05f4705440788da101a365c71309f11b261c3963923510e6634d876e848309041b3824100ba1b2c1cc837514110e66365839900ba24144cc87250e86236440786c9059e01744a380bb042a18f48cf931314091b2602e86cb13321c944ef83992c3a1d0c46e884f11a620e406580bb0d9224aa1ccc05d0d9626641cc805d128e277cad682db070e249e392879a873301743658947120a266439289df0e821a7c1cc874311a6237441c884f124e24ae82a89c0924f01744ef82290cde4c4c7ed89c08733032c064806b00ce) (q (ReplayFast.packedGroup 6 0x33ee127835a99ef014c02b81c099eb1a4460a4cbfa10215b2570cae11b3932f66c1857f1b3d32ee3508de89973095415e82a4996f02fc9e84cb598d216ba505c481090a282a659c5ed2ba50f1ea7d83c68d731ad4aab42518e761ae4128864c996313b438a4c6da0c60a9a635c4f10a992e969f48ba498d3089477a4c67870e0e245604bd197e20e0c6564ae18afe360256fcadf15c20e141c58bd098cb00cc010822e98c7463c6ed4c5189a63bc2604c03304f5301610886868ae713342c38c25021a15ca601c57f17152ff605e946497f71a5c35986ec97b7133438a4b119436399a257c4a7095e0352587d67111e92c261c38bda960f398c1924afb878248b2570c38915bd29e606581c093b3076c06a49d5821a0652284c59d0a110fae2c7871315220faca1149a3823e26824ccc2db2575265e2be93bc9297160c2bd8b388eef093c3bb48ab8afe35fa40ed08112a9206e1c780d4902f0c444d0836711e60c8a3c7cfbd22060e7a27fc3891e550a0e26a8fe084e3268c6a1424996220e2c6024205870a596c2cc8181262a23d20e5cd5102ff072c278817e83f71614a06417f98c21c940e5820503f61b0495288d311a220e48d8882f160a32c41858eb1070a46cca8f83350b264a4c9c4814d02fe09241388283133216046aa428383f211f40e787250e2e1f4c8b494c5102e178c3ea88c709fe055a138c839070a4e24135929302fa1a8c6b78b07252e358426993131f721e3c2914249a54a234c41c8385271209ac949818102fa0c2c468882f0e4a0cd475891b308fa547c0e7859323621c5c2e1824904e216142b784bf118e1a5c7304271870a1c5c27b8d530fa6252c8b485ad112e2072124c3851aae2c1c79585850d1a50320e5c2050396318429e8677254a50bc40d88d311a2237441c8b0b109e4a4cb6b818119f24b546b241cb840a19dc630872505061d0c46988d111ba20e443d882f109e50bc8d9847d10360c2c94993892a3e0ce419a8085039604140fc82b5049209c476b88ab073e4b540cd819f025652546aa42718e4a1d0c469871715f633d487f894b04e2488c206481b8cee328c5708f0719710a0e63087250cee4a94a1791b311a6234446e847d107220bc4278cb106164a4c9c4951f06720cd40e581f9056a09241418ed711560e7c0f2819f29e243fc40d8270850705f438b8af319ea06042c18cf9129658f467b4249a54a2374427942f236611f44698d57161e33f47958ed7073e0a0c0f28814840b07ec1248c6119620c2ca8f814d02760dc4a298e5d040a05ea3e9c38321fd0f662328682849331841ec87d30492265c185858f0e8e234c41c920b2215265e67d8fa70a5633da3e9c3d90a7a32e47d3852b19690f666308725033232c4124899707b21f4c67d8eb10e863e9c2c9859911a633dc67c88390b12266e544947e8fa7066445543d986161c943b1876516120e044ec89d519f63ac43a1951f1f4e164c2cc85a311a6234467b8cf9107221ec417858928fe5a0419a817d06fe07e40ab87d328ba0f64ad34997a32622ac67e4249996207ec63082490b1a1dfc4f588b28493163409d8a7883f707ec1248d771af231b465f87190d1e265c58a838505ca35b458588cd0b02266a585d1b1250e484c2c98a81252528262cc95a8932f09240fd8149197e265c2c78d771af21a3c38c8c6d0e56282426696f5038206ec865817d24624a4c2c98fd2959b456441b8593150305f44994a099ada14ac6ba8579133714f46b94997870213c4680433d83364a4a124c1fb09e20922172c1810afa5492124cc610e4a0b94658833d03f61d0c46988dd1072213c949817d132e50bc2c9893304922c4c0c08d6a84931c5c3478fa323f64a7412449978a7a435a172c2e503f60cf465881490e4a163c504874285cb07ec19e8cb1150231ac34784f1254a237442791b30d561aa4a178c511336265c0cc91ab1cb64aec0e482e526c12a060a4858f18d229e69528a0991a64a3c0dd433d83f60cf4278867694070b0cb0c433d83f60cf43b18a0319620e041c18a0909e233fa504c1490b1e3e8c95291b3285e234c46886a30b26228c8d88243141229e426692312dea432c0e04a7997fe29e46b44a09acb616945048c011ae229e6b8885f305864a32504c58f0a4a33dcb748bfc940713c48c9433d83f631141c084f118a107ee6a881fb067a4a944698a031a86353c34789a31da9280e6ab8b0f14123caa124c30b0e3e46cc3a38ed711a6234446e8eb1039220e4417884f08fa4e2419a92bb01ce0922274ca81107507ee65881fb067a13a495288d12362234c41c858918c24a4c909817d0b2615bc389943289d332c40cc833d09d231ac67f88aba54a46cca17830b1dae234c46e847d2a3e20e4427929327120e7c15b80e70f1913a69528fa311a6234446e8839105e213c38f8cf318c24e241cf967505c60b7c46144e785be5d1219ec33d115632c219ec33d197e35dc6ad84e70ce60fc4ab2915289cf0e041b88d00867b07ec6588c611a9e50bc2c991b30d464a9446988d1236220e41c183810b123e8c679833d06162fe46a68d492e224a5c1358d45204a0dfa19ed40d0d362fe20fdc1fb067a32fc58a838514f10cf627381fb09ee3bbc19e872514060c2ca8292a511a620e49498b070d1e35642748d6a940732ecb938cbc89cf07ec27388ab870a) (ReplayFast.packedGroup 6 0x1cec91d43cf863e1a6cb88952d11e60f3c7db93db2c8241de51781ca96630dccaa9955506da1c243be83732916391c772928529aa1a6c5984e4786e61df41d948cb86e2232c1d9877d2885232ea6a8371119619cc338854d271a0894114878320ee3b92465d4d506e21df4a45874f1d4e232c18f85f30cb21c541e792291dc90f3e2f9869b2a5a23cc1e786888f5b1e043d6850b1c8e27aa829c3732e66554a7b1c9d71d93426c8298f63258a3b2285fc7811d4f0dc4a0783ae974b17440024645a45a19149ea4b9b976a2e945cd40b59c863ab47538e55016a3aa285ed0bd085242fa5c0cf95283e47d25bfcb8116fe53045c2491faf3a247a1fbc61307ed51561b88e5c9e5f3cbc195545186e23da21fbd4f507ed3db61c28f6ca89f0dc4752522986e25acc18896d102de0d7a1d6d22724520eb2a22c63b183550f68eb943ca8870dc4a1ec05d0a9950de3c18ee4a8634f14025c32b0096509e03f80bf017a03cc1cd935aa8474f142a685d50f06017403485db01ee4a14a525421a7aa478c60d541f8c764f52a09ce95078608941fb4f698efa546c7b44eaf9d5e0ecaa07c325069e05ea465c66d044a08b411482bf060202e471b8031017a1524308877d0e9e232c0b4948702f60c7ca078590a82300ec01c800297072e0c5c04e999d32109474d53e181c207ba8b0c05900b60caa7b4c17506553abe07b93e09d4b4584757842b22a526ae4d58ea51ed23aaa611ceaf22c210a48ad44479846111a8b1c1310649210e42188789ba712cc8b144479ba61694223540f8e9e19b4112860b210d3a96ad284251d494a160699284938f076c4e393dca80f05d41d991251c994176398905ca8071304a488fcaa14305a40bd48cb86e25aacb598311044a05bc658909106bd180638d88cb114e0f6c300870121413b961d98ee5075d4fb62c495a0a4e336542bc8d9c92931d843b2894924e215f46c853e9957215f460753d1998a15f45714b299a0e15f457a494b929636e42be8b2894db548449c857d14d94f0e2be8b1c8f332aac2be8ba889fb52d44868e66877b01941de84fd0f31404eacf8c6e989b0e046264acba0262b2a482c90503754ed623e878ca757023c04594fca74b392474053218b064c827e2d3eb1f89167e32d859e9957151c0c24b0999560e0458453a38472378a9cfc38119914e7668186531a0d4e669d28a632e1603529b7cbd12a0904de0a18136a6db1d847f7533fa52e3032999d5212e7d4c9672491d5055546167799184a64315ec57c531784522464ac0832307ca0fb46a34d13ab36344a122c2210dbd04de1228919045204dca2b963707de351a655ccab17dd4c26a4a8d0489e716142794ed387ce3b4a981c26b27114bde6a38322a56f29fc960893aa51f0b6c6144f7f844a517a4bbc65b1efd0f9e4bb952f07ce0772946c3e71a8d4a2e3328184826b051c09a8e3ea513098488f4ed3a8a205247698976a4e3160476a525d89363042918c381070e2f52911cbe724170e0c6525209884e3aba8fdc9190d4218643888e1fa7da387a801c9190416400a6b3cd67159d404e1c48387156125268098b1a826f04dc4a481ff0e2205628e8c381262d46ae0759324a3271ca49384d1f81c2347a5f2cbe5180f54bc6034c33810a30ca8c8c71727850d3e1a79288905b20b4342518f80be4972007c1d3001d44ce0829190a2171244b9d40158392005208dc1cd023543960ed9208a1af0c4489950d18d3656ea122c9190489252648c894883bb077477d416da1a20e140b650d195ca0e0c55d5093870a2ac2565cacb07162ef25f2d52f17c941268248ca5070a2bd2831c70b21a141261c4838115c53af68bb8ebd084e45c268ac7390e2234546a344ef8e2a4b2c27796609aaf0f6c6374d15882a1952689cd151a2530d66ab8a9f07162d3a5eecb3f071630d2560cac115d60e2c5ee4ac187060e145604c1d983a0e2c59450259a160e2458f4c0398062e1a2cfc59f26464dba603c14900465bd41168c06860f0a6c1834f6d898e16947b64647845a191a80dc64b0822351a6b2cd65163d3fbe5238fef0afa35ea804d0091545404e2bc8b1ca01315f45c44ffdae8e2c827f7c76523a135866b08d8285cb0e141724fd58e461c946434f7f882637842f590130b3d3c8e0a1832898c73fbc6314f0da28a450c8a3904102363d2a6e8c12f065135d67bf8f0d1e46406a6a9d0e51afd2f466a98bd098f335d46bf47218e4231e222ac4550b323742633c71106260c545f8c943269522ae4558d9a97bf319c5f88afc95db2bb4561838517bd2bb61c5838315d92d465a88aa1070e2a6a57fcfd515860e1c57f4fd587120e2c5f94fd3a29e074c7e2d47d064932ae1c18caa9ec331d42bf8c6e9e8f420c1d781db0a453bee191832b028a351a065c0cb06513bc60658d470649398e567858118e937a6681858315e935e63b28f469aef2e2c2c08aa29aeb160c58f4d73827e351a6b8cc6f0b062b3a6b7cb870b062a8a2cfc7390b3d35ae0f3920698db31b41524c07844a286a589cc0707162c4a0bfc74102fd35a607890629acf15f46394bf187162fc26b2c57d1b2535862c18b2296a30e2c1c48b509ab70dc471b4d598b0a30926abc38507062a6a6a9c381070e2f72680c90d0c9933fe32584151a8d32c60bb83ae8c1b18346584cfd8216591a65cd4fb1971)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbee1b880050a3205ea160c37106560c94002927b244e12cc3398613045a08a4a848d150c6e4ec405e93eb13563c9c58242bd849201a400285210bd60af402b831f044a08a4a848282857b14842788371000a0c8c15e930705f6598215ec00506e20c8c29084f1027e0af420a96611a8e560449242bd849200141b8806909e21ce429083230e260af409f83130bd6574425986550ca259843078dff005a0b0413e82f52506058c291859303b6215472687fd1d450b0616091a52c0e4e6a328c13f06460c4c38987390bd65744abf95810ed21b8c1d7452189e201a433981cb07e201a4259944e87ef0c8c7a4831325550a8e8d28c650835092603484b306e20a8c19582490ce2386c894852116f909261b882a3064a1c343898e65000a0dc415183250e220cac03484f1049208b411489251a8e105417d83f72c9642642598d150916194242ac8551aa119461d580f902f60b349dd4249896619cc1f88248854713c40348371054619c43288e1b22520d34035892500d213c41518371027e19443388e1b22520d3418f812f0966001471f8b7d0a3e308a328c67106e20c8c389870d2d4644a41a693832a7d0d3625983f10396275c465918c854701a41b88005025e04fc151831f069a023c05c8925270631b21a6c739121a3f841418a35040219cc2878650854704fc1918313069a38dc047808b054624921a6c32306261c44389813f025e001439c841505f619cc1d5834d0dc60b3465d92e907351b8e39c902902351486465801685f710543254069800a14dc0028b7f05ee01a4b5585e706221cf417d93d30dc61cf4b558e710a4248a2371c02b045e462c86b42fb8e7a0c442658a5d040e17b411740698f020dc41d7806901a2528c5bf42f38e72243432a406996fe0bdc49282fb05e60dc406a908300d24fec195406986e24f040348b7f05e60bec17b892501aa13c485c878106e200141ce81db03a61b8cb9a85912a2250a436883f10dc2145c287813f025e0af4680841b18ca3d247b146e3a15e0f245c191ed205101a65bf82f305f60bdc49280d509e21b8c3c08371000a4f040ed81d300d25cd42c895112852072c1f886e1145d01a61b880050f020bdc179892505f603548578f470e1a0c8c02b8709025e504ca6a86970d0a1b5c517806897074c4ca3946e396fe0bec1b8800528b61b8c25a95dd08fe13c42c88fc52e692dfe3c09416947f515c114871121cd0af615e948c8dc71b8c259468b8d1628fa598c6310a3d123e2f68699091d19265988649084e10ac8b94b31a2da3acc214916a93ff17cc14147518ea227fa141cf67050600d2589c42b085244c2501c66f096641da465cb8b09362e42002c8cb06e23da41b888cb000a31ac02e91d72ae524fe05993810761232e002893f0efa232a49fc00518d61e0c465491f890212ea465c13b1d4d00162788004915b1acc90b8a0326251eb6359893e8d6b0e2c76a468b9e16097c6ba46499d6a109475c40a1a3be0282322c2c319ae5a421e7c8ad1d010db66a3916284933a940e5411b9d1a37fc9c640a1a9b61a2a002c00506e250c4a288371287901a6b0f81ca804f4c4cb48866e800b01a43c08697073a0dc408d90bf027e0014b5592a31c2a1eb41d983af0e261c3438883132e4a3f4c17d92ab1c5e38dc0508f4907863d8a002c069023642fc097813f06e21e0434b8e5d07660ebc17d8005004e1ad436e86b3083e5354124809128261e549128a2f071e072a124d387271a17ec117402791e6023c4a782412c110016034878106e20ecc17d811b217e0c7c0979479004e0db42a49553123e1c2412486dd079e0012124c6970dda4ee4341411b86e201a408d92a328a60c54189813f0f021a5c72e83b30dae581c479411b86e21e0434b8ea70766015c09786d729aa23ca05ac94f11e501a612496ab073a0dc49519453062604fc08d80b51c2a510c9558f490a9a01a41f8972b13ae3f4c76440b5823619cc12492a30e1a1c4c34c871106e20c4ca29813f062a3a346ff8e2f0ce2393ca21972b04fa18e419d94230a9a1e0c0348d59281a17447e980b5236a2c546b18d6d0b4a3d4205ad45302de19c431c8371280e1ff405a411b8492514c09f92a306260c54386871306e21df4aa9854919623f4c08d866d0d323a34a438dff1c9e16449af857482370924a29877d1962391c15f837125461c34aa983130e22046c8ef86370c921a0a08dc24928a61df46588e4725460c4cb5594bd06e23f4c2a4870d2aa604fc08f87110e26195489286bb27ba3b9413e869b0c8a1a242ba923d02362e0c6ae90c11d5a097c879411ba5460c4cb559453196252f40b78371280e1ff472a8ea91c2e3ab4721811b1d551ff607088ad217a4b743fe8e84915b43b421490f08c8b1a6c33f972c879f1914a6d411b820a067408d400b80161a1219dd1df0c6e393a180cd5718ed0b1e163827a84930dc4124427191e6473c00585f923c509264658b310a9a0174a6a82490bda1a644ae938c8493232c598854d0f063a9c0978057023e017403482bf1fa653541f883cf213608bc7578301006617ec060841d145e072c502827116fe354491491cf0e3e0ceca828fb91626092456085931159426e1f8854d0d363edc47986a329b628bc8d98d5091e71a14343809104810f3e3c18ea700ae0174a6a85f3079e4ca411780331dca) (ReplayFast.packedGroup 6 0x3f8605c80c5060a4ad27edd53314763a32735c69d0cca39aa7e9c4ab0cdd3f1605e92609d3749e48b44b49958e08645a44e878f9e3a1c12e8e9a9f730e248304f85a3223dfe8e48d109ed327dc62982391a6d3d9e2f989c09d6b4f246a093c91d690a2e1c3828b29da56da7b1c12f027e00d27a8c691051b0b741464e178d22385a7a3c5891e2b062c0c14f0d86263dfa785c221044e0c6c8434f018afe302a011c0a529ee008a1d9d43302760dc4a29831507660ebc9e393809df71a7c9cc402380a6008a778cd830d22302a776c69119993b6e6408ea11b8118365f283e7180e0c6c3064ec98e363e2a035d3170ce201aa674cdf3195e2bc48308ce89be336a4ae28df095932b241c190929d6b0b745fb4df19d4e3262636c68f1a150bc634f80bf05e20b146364de5974e4a545ce48379be22d2464d8de509e2060441b8d3a9d67196ca8e46478c8e196c80d4eaf8cb60cea42ac21910a9187e17b869f000a08a482f866519764ffc30f4ead84ae386cb7d4eab84d64802754d59319993a9e3478c7a9d3b1a3c666436d82b20c8c110836c906f079c41b4e99aa66346e1f78e8c9143464469d8b7b1142346a742cb830e86234c43d94951ce330343498d8a9ccb2f8c10c8cee9cab08945f84e4d8d32095c3228f7c9c8f37c45a481e71a7522864508bf69c032f047508bd49a7f38045c848a198be34fc6928caf06161cbc2f188a11c41390e56f8ac717ee418461d4bf19c7e2fc271cd4d32bf209ea568cad123e2194c597475182f21d4205ac8050169385e16e8f009b87370c60c4d59a30e35648aa4e018d222d4a6f9cdf316060e146574dfd817e12ea6bfce9d16272c4c74c4b439afe1872522cb2d166a39645a1440b948a102a6fdc0d10325339e6568ce703ce2baa6fcc3d30069000e78a8f85000537ce1c4838115e1376634286870bf2119a6e1c6911b592bde68a851e916b00f445a4ad195a22b949008af69b674f448d48b289aff4b2c71c43d3a1020f4a2b9c03508ca38021ecc8f3011e09041ec8034826315cc09846fb8df621525ebc4911dd92ace559858317ad226e2aa91a3098636ca390c89b0e4254126bad0ff17a91f8e0e28105030e1f8c8b44cf1859e47f2635d6cb0b42242a621cc5327123292620c6b30be64be261ec693182130161cf89f78d262f9a109c9f717ee27dc602411b8bda084c08d4a279f8655e442386a310723f6cb4846c98b1252e2273c1b1275101a62738dfb0e3201a2273c0690e32289c6778c3d1a76139c47e406993ae01a46358c41113e23143b3884711ea22944209269188635046508cf10d92525a6b6d1b31ac73ff43528d60988334fc6fe8f8b1881356685b927098d731ac61e4d57a8e64d443414c6b9bf63e2c69d406980d2310c3478c3c93af31ac4eb4d55a9b63e5437647fda8e61ff4615c03318550bee2fd82fa87df0fbc9464d019616329217dc24105f6023c4794cd19b2a42dc6c94cb1a00e3fe482081051e1931ae1c18387195d2dfe0698ff489ab135486749d797c60e045fb467593ae2dfc6fd42fb848219f433a80c505f530ae2fc8730984b48c49114c0587122b1a5c1cd7f0d26302a1e9c46507a5103e1e4840f1dd92dfe3478dac94bb5cb41524a45948a29746e14a279bf649a46fc497f944e25fa52ec3db1b4d29161ed8d84946b46746a84a039d1a1a646ff8e2e93ef0e2c1c38b0293af1a3c6d3493f9be616746ec48cb8b02364242ac71920211ff620d956128e6034c60247318d2e462434146e39bfe4624139461b8062161c2328c248143107cafb80a08ae711942b94271a9aa09c229fc27b00150d362328d58860f30ac61d8bcf0e6241c217dc5f911e6478c35f42a388c64fc2057c0af0d221a3c60940af9b4a1a4c60b40698d221a4c6fd400586e20012025c69d0c390016034800500965aac026c1170b55012e034804b009a509a025c04b00d302bc7258068815f0014298806906e202bc72e82a3045255ca151c0050a6e01a41b8800509e204ec0bd86730a3212cc15141639df608841138ef0815f24940348371015e0774010803102c60eac1d9876b027624fc86182fa82c724940348371015e0774010813b2ae605ec1839358815f02bc0348371000a04ecab9817b07560ecc059816300a60bee1cd80bf014902be03494330a7e0bec632892500d20dc43c0831f1a8e014c0579285075d02be3c08a45015e0eba17dc069286614fc1a6831f22720c4c11780530e1a0c5417d861a8ca352cc6aa461b80d20dc430d86732702522a30dd55320ed14feaff80688a430f6c6be406980d214c4002451f8a8a27fa20acedb19a22bc21fbc6130cdd0d368d2934e84930c7c9ea4069800a0924b559643000a092403483110b560b06287864280d30924b5580052c860924188800529d2179cb55837100d25acc2d58201025e00d439e84f127a612cc4d589f68493001429b8248857b05bc29142a387e241da124c24900d20dc427882bd05460cac192831505f653541a6822d07ee504c9c642a384920af403484f1000a0b0402b831f082a04bc2909509054638fc28f4521800a0884ab1851727a9105602b812f069a08a48d291cf082a504c7274415869a0fde3389224869b0fc450142c18ce212cc1b8832307ee14fc388834d0c362df48b08c9118450af6124806906e20af419282c10c96)) (q (ReplayFast.packedGroup 6 0x4943e387cb0f9a1f743da87ab012a395c9198f28922f3e0c54f8a9d23522a8224ec70d0612246452991b3236a1a8c648971100aa09ac65d8377059e127465346df82da439c35089190e8219c41f683e50dbe297413b8f6282db1d040b6813b2a660ca478688370e261c3418a8e8d1c2a1a644a188e5140638bc33880550382162445086bb2aad239653d8184906f1c442f785f101951eb65e0929317a905b62d7816c8f431dfcaaf4527ac1e1bca18ec6d5239a393a0b6d5330e8201a6034816d0639102e3498bc086f31a4c5a9431d88161c7c1bc8005254a23444178527159214b418e91b306161ce4209942f2a460cd43518593029a08c4291870f0ca914b65ea838b15c5149e27792a511a620e438f87312a0a14b42938d710a4a398a293c71f2a0a15dc95288d1105e234c41c9293271246cc750830b285e0cd40be826b0d46164c118947f27d208648e085e10a4e3ff498995ae8a5b14b49754731815e1a4c5ea8bc127123a841359313182913be95288d10e3e2b043909505015e33243988c7686f330d41bc84f11add102e20584ef0aee2b7c95288d311ba50bc41c884f0b2614ac6b88de92b6e4fa44cd8ab28e4335946648c79161631da277c4ef09f62b7c95291b3285e234c46e847d1072213c39089f70d2630145ea8bc105aa0b84a918a7d25251c8695288dd109e02bc66487210e634a9446988391d424e2413593131b451c8662984ddab6e2f22205c40b0a5635ba205cadf06f34a944698b8d21fe2d4a18ecac91d422bb20b6c16d000a3a341f283ed1a8e4a8a0b6c06902da0de474683d515be1c7c3a191b3285e234c3518593107221ecb48831d04d64e241bb8d710e0a3b542718ef086f32da456f871f0e8646cca1788dd0d46164c427831d02963b546f492af15650c76b488e8d0bda57e453d8e39114247bc05f80cf01a6134c0c7963d0ade12d43b5910482db14ac03440a18d2e1eb2034c0a102da1374034831d082a464499c890f11ca220466787670f420014ac383130e221c3418494530236047c7b18b93148a31f4ae2971325020cd449f86a304624dea18ec3930e62151c487841523224ce43b3884106120fc42058917227e37945a4831d1f7639941bc819b21111376278816d014201a418484dd0a7a461a26ed3392b0e105429e84dd0e32326c6778d3b106e391c56644dd8ece4a0467488410b2636c4540837882db01a418a831302da00144a18e8c84af581c996416d814205b4ac38069062a0c4c388870d0e26095c48784dd1ed6561c388869d0c3a0c4c18484150ece26a442086a32d222284135896506ee33a226ec393082a374212bc3930d1a370c30c861d1406405c322813f009e2e4c12b834d9f4238b412f8f9884af31f45928dab199e3444390819b23a105b668d80688237151c00240a181420d34444945300d2047c26e87110e1a1c4c08d825702d92226444800482db4a9446987171daa05b4a608cc309c35ab458c411b800a046c27088898a8e41aa270d2a511a6228c76a816d158230d457694c11c42303208dc76102362e0a1a6c0690e221374050871306121c34444839315be0c5418992a51daa234c46888dd20d635bc6b88de918f24db4451882f109e0d348f9839f2b6e3d8c12e8c0b0c0e13847cc49498d2e1acc32f80c891130e4c38f88891292095e44480af04ae390c9894949ada625243b0868d15be1d0c8d988d30d4620e4342826b18860ddc54a85471aea339a4a4c3f1039619bc75e81792291028626e806906261c44386871309e22b7c29e85410142095c38f87432a0a234473192eb1616252212bc68d015e22248ef87ac81431c7c12b80a115be27046ac8ed493831d0c46e884f0cde0e4c4e090c921f609741cf8f68938319bc8bb90fb236618a45c7459b8ed23b9226ec0691d320c5418987110e1a1c4c7468e150d32250c3228e2f09ba29d44e044dd8d32166c8d9942f0d46164cb4888a11c72118c05f80cf031e15bc3b5858509b93bdeb2690ba9ddb197c5fd4e719d422f026accd591cc64bac58593309c870b0c32f97a49ba30bfc5dc8dc31c123dfa034cdd100d138ee0e78e3a82375304738406980d20ca47918e43254604fc486811b07261cc42a383f1081605dc89f4e439e460ca403486210e3e4a8c09f8adf121a390c3b085771ade35c46f48fef0e8646cca1788d311ba164c23e8839109e0f7c1cf95b703e20b8c55994c52711390e951811f027e046c7214e8582ee0c8a721c71f1d0a13ba6b6c0af1da913be56f8ed482373a3434c8e15218e191497084ef023637fc31a930b04212d0e3599313242e0b0c2ec864e922f0fc420590c48e631cc468848a1ad22393c13d80d32aad137625a910482973bb45ea4069a5460ca439f84dd0296245c0348b4311422594398c90f26722b7c8c8873096872b7c38f811f12ca41ac742950480d32b7c03449178e7e0ca42f68e8d09de3a342258e148297052c1208bda8e632e4c72182db1f0901a6398890f00d11cc605791910e3e1d0c4698d6d113d1c8663e8ccf144e344226ed2a30e620ca439f8f230e4204fc12084dc8e4302bc56f936d0e4201a2398c3290e7e050c5a144dd8e2a137448b90970e613ad605e943e8c1b50743068ef697733ad45dc4b438d3217b45a1500786be3fd60b789a09c7f38fc8434d599aee45546ac821927d1) (q (ReplayFast.packedGroup 6 0x2bc3c093130d66197c5fd82c31d990de6278837888b301a410a8ed5216e2aca1bcc16d06864a943cb88d286872a8c6bb8b5306f21ad2180c59d165d04c6098894684b71acc1a1416d823601a410a84a90d360c0438f92a504b6234c46888dd236650bc41c91b1105e213c22c878f23823984135816c88b311f43b1868f2552365c5918a2d1a1e28c4b5d85a9073e079415987c3112a1ac4310845884b701a42548221044e046c1808fe12102161495288d3285e20e42c9856f02fa412424e853d04b63a9c9498e9c860312a4034811b0efe27ac2bb83010f1f412476a43018ec61a6cba084f30efe085495288d311a2237443d91b1109e46cc3518301144212ac529878f0de634345b982cf1d95288646e884f11a246c4469887b0ec61a6cba0877f14423edc3c74a2199e6340c1ed939c86031d8c3bf8c5318e60c0463084ab24390c0663783010ca512a60348215095202bc08d8adf0df61c7c29e8de9153a53646b044a9823612a456f8ed50aee235a254c11b0d2e1dfc0348c6515be1d044fb840b0e4a4a9446888dd0f5a46c4427878f0a8e12a4337896508ce485a4e1d2a511a246c42f08741159e2c6c8d992131cc21a8c2d282c32b5e2c62390cb212d5a332a034c5af027e051403486c59a162e3458f8389144a288495286c50e422342362c3891daa0e249528a95236650bc46e81df03ca11f4427839f2b6e1b1416a86950f89049e0938336922b3aac98948c9990e3e9c64947ad8d1a1d8c46888dd2362213c3b98cf1073d13be0f38a9486c732e41b1449d95ea2b8c55192a511ba213c95d899905c62ae434d94411645096e9528ed511ba37a46b7857d0b06213c6bd825b198101a62d7806884b74aec4cc82e3153a13cc6b0419f8be6399a034c13f20922b3448a825b09de1c943a188d311ba20e4427813f1af20e7c03483a12b6e0b8c0cf849d25261eb49e884f3199913be731853d1ae1096e48a8acd254a3b5446988dd1072213c464839f07420b3c17082d5254a23448d8921303923ef423e88dd109e234c41c868f0d1a05143a084ef04b64154152895913862b8c4e282c303ce1f0c73f8cc7112a151c35886210cdd2326347868d18f62b3c2058c47073e4b541678c75054a13cc13588c918e5245609f8c53254a24544688de91a022ca248ac13f18a62b349528ed511a627dc41c8ca5188646cc750826b0d465c4468640698aee0e7cadb82e300d21a6c3b7905515d21dfc57740698e8224540344ad184d6460a566cacd16c21c9409f8b730e86237442788d310722a8c76a96bb033e4a4c5b44acd96c21c9409f8b730e8605143468a4511ba213c469883920aa2da2414c2c32e2108fe11f882895931a3c6cf4ab39b3a16045904aa187b64de254ecc0b0b062ae230dc4cd0c35123ea99848e848b007c12244b98d3212e2540c65f188129f62bc93c294f708a48fd4a038e263d4a475c6d52c3d165e1c085968ae30e0472d450b81d24b3a1efc57107bd12e6069923888c31ca48384317862e3ffa22cc68f1be2333217aceb12a46164c828413f94ea57fc3a081451406142c08d8a7b05ea3f8cb5592ab1fc61a6c0029453254623ac097813f0e1a1c4415483d90d06023c2ec8dff1ec61954230866b097205d422c4a7b94063f8c34d850b2d5605143a0825b054a0b0c475c00528a64a8c097813f07b223aa52ec7631d4e1a3c9c48ccc91d725643868711062a1a0c2ec800d2d261954335845880bb0dc402e450b940629d417b87810d3e1bccaff850b11d6514a37dc6fb2a09280eb558a0294a712ac776479791461e5c5708c150fa6332a3cbce211c011cc6159879689df1d8c39884ee895b12b4bca4a4586f22e322b8c08d012215c2501c9250e82514c09d8068938354842668e66933737fc65f416782ce23824abc139238d24fe3488be6922f1a8cb4246b98bda1a6434486b92d2123260c0947a906b034c41a47cf8f9e3a1c73d41358e1e04d4b7a48378e1e4b420a3c58f028e0702416c36b00b90936126800a8f9b31ec3488bc0877b11e41de47c78d22304236fc8c925dd18d61e18e4e893b31d46848e0b198d105e0f38cf282c3058439f416d9b66359a0a2c16d067600dc72580370e8205b448c883711ca517c8fd820b03fe3c344a186710e1a19140a2878527da46d431b85d91c9d05163868919093a051420b449d8b1a246438681c1013e105a1f7d28307b100de24e816d12321c440ff83ef006e18d4b168a751c9d18d60b6849d006e2464633871121ce07fc1f787c72b421a8480b8d570e821c4c386832b0c6a164436f82eb82e60baa36fc5930abe1b7a3e3c6a10da61b9c727946d055518d60b68037093a0c4438f874311a621ec350891918ce1c440ff800507de13cc46b9277105a15dc13586348dbf242c3518e4e8c6b0e4c1ea853115a246cc7c186a328da393a24ece85065100de0b68919006e07fc38885ef0be23d8c1944363a7de0d8ca3e403782da00dc19dc00506e24c5a01bc5af0bda00dc02c816d21ce1b7c48c864506761c3420bcc9123690cee097805921ce24649958f631bfe4b2c31a8e4e806f511c0b690e70c8a515c38683930dbe196c09b83d5123209f495288d3107221ec24e8653236a18dc19d8c9112ae5c447278417006e013c02a826b2aae32ec18280bd01ae4facb1e906b09d6138c08189170d16) (ReplayFast.packedGroup 6 0x1bb233ec67d019a023c1018665244a250c64f8f47239919f606686650406535433e86f0819b245c06686b70d663f5a35bc0cd030a1adc34b8203129e015c029827b29aa2bbc05986f28d6f03340c2858d0d6d2b4661e8d9a922f18f43b580cd030a1ade67b894e819b1de406686630c7b080c13d94d50d6e1a5c37740cd95a2245c0028779040618f413d86b701992b464a7805700a6245c9fb8203275a09ea48bc0bf29a5240e120868291cf130448b48879d660012283c70315a23982202d38d0972534a153c69f05ee0a9c91a8d6912050f8626087270afe167486689c32b1223d447b88fb10f6221c44e8e590a0e173402388e7080a0f8268dc21916cd174eb1a82a10ba5068e46988d1111a46c40d14d198c6e536a680c0d1017a1ba422884b681bb03749a9424da9f609341e344d5aba228ec18f84d499e311ac4774cef8fa2215c28184791f6626ea674c03f00ea5c64070906e99cf033c6734be999d20b8c16e8be899d3307c16d8d1899cf02f4182429d853a0bfa668cac505c62ad2145c2db051532fe06992fa994f08e45614c9ba12e119a648c0bd27d52bbe05f93ac83ff515c114871103fd2a66171928e951f497460b46bf890a1afa52dc69915dd290e876847921e524e652d8a43151e24e4a604a6da0322a6249cc9390b0629b45214b83a432015c1128b831abd31aea1592bf054d310e32c875a9883428c85286c720f530161669690881f103c6fc45279f2a107ca6d852697af08a49e24b97a432287c9e248378e1220da5c7c4890b790fa60fc82b5102904d61f481350c2d000e0018ee1084a3c848138f212a1a3e225c1c70f0bde059a5b0c45702f50c062cc830082cf1cf45488167006917c635085f1044618725a4c29500152c3eaa3921b0d864402210d2f30841271e39e89c6927f24fc68746e38bda1a74afc90730c3a00c43714b0b8d3256ca577c5ed001519f633e867f1ced2bb602d803495d3534cb484acd8d22541ca164ab38b3a172ca478f7a917b1a9445e4a7d84020f1a128c73b0f32197c1284829840220a252ec5350009294e34d846505ea14b251acaaf070a2dc2376c6970f2a1bb21e9c59907a606049764a258b0215e40c34a238e764c4c7208fc894432e5c1109086943f1cdc84f816f0f7d285e2a580048f7f0c443df92d893ef1674394928093bb1a3c8ae49c78632595a4a9c7190d1e254a300c68f0c01270e58790cc92a71cb4352859d25f924ae7808c10924728d46d649178e3248fa050d21723be0282465c2770a59051e04f814690ab1a6c9b193f89053576ca7c86f28f874d8c90b47bf91820d7a3cfc3db1a0504f62c7813d1f1d1e6606982cd08321952210c39708411e5e93e8ae08f1f1c4c83f47218be622b224ec5f325064be217acbd70d0505b60b687810766041a0b6c10702da0a6e3c183b282db4a9446d889d093a09f42fe829b0ec61d843478ac925523a9c74e8c6b02d90a6e24e869b027e089c1108215020e3b442f0829b0a5a164c48586a30d0a0f6414c961a853704fc10a8ed10e02178485b849d0d360a6c95288d12362234c44682270442001408385fd0e42068c50f8d9d198e0bd463a4721942e3314639872119a10bd60a9841305e91c86209873905eb27fc38982f4853704fc24e82270442041c09d83b3286602cc3b58315053606ec9ad89c72c0a14b62c495bd07bd12762fe8107027e04ec1b883b327ce1dac67b44598caa10fc326440f8822103a205c69310a90f4e0c090da86f320a4ad74343a54635cca2941a3adee245c4a9416da54a234441788d310721c7c8d9938906163a84827833482631e642c091c2820f0d0c098869b0bfa05b403482150e3e4a9446988d1107246c408391c10e063984135904906ee4bac37d4107a54a237442788d3107217f4098834323661a8ca17847d02da1d8c34781070c425c441358c43152a0e7c0e480e705661ac445b81a309de2b3c9008ae28347287450c87c4820f1a3c3b192a511b2203c0348131068646cca17847d04fa08540d185a3020e13bc5b989dd13c2314c68682390d5e09949318266820f50bc2d18fa7254a234441788d9101e46cc23e8069042a2b3c4918aa316422bd48cf82390d5e570c1708333020e499a0d1d2a511a220bc46c88af101e01a42fe8131236650bc23e821502da28745c58b1d18ea3674684919f04721abc76b95c305c2493c19981df020e43f2098c4f10e3217f40b68131254a234c1a18069042a1d8c38f91c106f21d9400290b70e42096ca9688a30c0e0f5444687010bc21a6c113822106e238dc20883d313865ab46608cc50f3e068c86d43798eca1d8c58e96ad198d04c62fe80690686088410a816d06f21bec2bb8a7d20d64ccc697871f08b21a6c3df91c114460f5409888cb13850de62fe8005068605b495288d310720de412d85f31d4e1274347800504b6367ca968069044e088420584651ab51276346868904d62972205c68f16461d846cb82051d510de62fe80691c361a3c1a1874106f20dc472e8da90cd6556c75343798bfa0d0ca2a92a8868717f4034821502da0d0c1bc8adf08161bec731914d254a35e446e892b1821102e2fe8adf02da1a4c61e840b13ee3c1c55c437989e201a42fe837902da085424e906b0df614b41c1838515711ad600286b30cbe4c4c3c0869709535354377449d800a)))) (q (q (ReplayFast.packedGroup 6 0x7248c7812b1b7e03ec1038aec8b8b3a0487883cf08564efc87545219efa4c8a1b9c2ff05270dd488f426f8ef25522111c84f253906fe13785c5180606fcb17822305b64a9446e884f257623e20dfc22304de171460182db0aee1d940df8215043222ac92f8cbd073e212c3ce8e150cb2238c3528ae0837f088c13785c518060b6c13e906b0aee1d843b28e4b1ec20e7c145884704d6207c41c8293012623e49088e0b15c205f498981bf05fe0e4c8598321223d0d0639786a5249109be3288cbd06e6088c3b28c0304de05b47b088ab0e4a385c3a381450d46234c10a881f0682086a137c651197a088c60182dd06e61d0483581990ec21d941968521027e23e446988d9042a207c407879d043609a4149826511c61b3415b826f01ca00e404b87b510061a9412546518aee34ba1b9d62f20d61df41d9422b86e640b40024223844624ac2bb89632c5e08ac96b906b0aee1d84a8b86ed2d56179cb5988ab042a088409990b7103a2b82115c16d0dda22aa111c22b04451486952962e84474b5c2a785c5044658bc83581990eca3d84392874311a6234441c882f11f2548c8d48e0b2cea1f8c76b4223844624aa115ce4b20d5088e96b8cb1180632f429088ab0d42088c7b0822b1f36125c570422b84463d8429088ab0cce15dc83595a12a2e300c65e87550ca2250c11580212596266c3a4874d21ca4522328d06b0eca1944ade47558a4222ac2bb87552b4108ae11583f28eab1c44114875484471484455857720d6545c18882228eab1a843a986188457027c1158a2084471cdc33395a10eaa062c1118e3f013e288674680590165199e2f88de10cce4b82111c223045638fa3aac7370eaa088c4b385ed210d1d5639b87551d1a4f4c3cbc6671c291d567bc8e8c8a4332f429085772a2e41ac7718755042a1e5a47cccc70afe33023aac7371dc64ff41888057144114866018cbd0eca3d8429086518b2656542e2d6231a1114867b08cbd18060e4c6ac8ae10bfa17148c086612bfa12cc1f8917b22de126c29045c59ec241ac65e8c031ab22b8439585772a2e1d842e282150ca223e43ce95bd1196083414b827714f200841ef46518aee545c83587730d461a6c2f988cb1fc65c44341829708ca29e22e2cf6120d6300c1c98d5915c21ccc39585772a2e1a6c1cc85f30b8a23e43b986a32e221a0c16184652f4a1d540b145c58e661d84453879d0c0e171429086510cc2432478591488b8b1d842bf85c5284a340a6acc72b1eed232e34d82ab269a027c4654cb1925615dcb984037947600da1c8c391196134ee3338004804b163c0a4802499ff199435c92248c3f0014801861e826b0614332813494131cac504405380a64c4a634c4b30a760fc2624c0e126c115162a292828c73184c1f842cb8c720b2ca774c438f5248da61ec59d1fee4332618c3b91402533404b49d9890627625d7c087275d25a64b48a569687153c2db4b119b563dec6d64a4f80a623924c1c0050725245eb488e4f0bb25c12471c691285922b670a922500b61a641128cff0a3d1f0616196908f771ccc62147a18e56312419a46f1ad124a5a376c22902891b6e5cb866c8da31ccc33dc65d0f81144e3bc86ee87f33e5c7ce43d18b1a235a1a4cc3105b62eba17ecdfb08cd0586048869d06920f440b08467244a385406980c101a2122c35c86ed0de20a543c082fc82c31b6c368869d07a20d240b086f10cf61acc048869d0c32260c02d83f90ef21dac4718fdf0ade144c39f46db8d3a0d240b086f10cf6186404883d118d11b461a481610de21a741e8867b0c321b440488c688da30d240b083f90ef21b44378869d0d6619ec30c89830ad61adc3dd873e8da30d240b086f10d3a1acc1fc87790cf618644c1856b0d6e14d439f46cf8456088c01a4565a82201d20b0ce1529aa05842b186d12d210d2e2ce8fac82c31a742f686190bda0d242b286db0d3a0f445fd8a2912ba1b442b0898300b60244367802f1fbe319c0b08f632ca90586085832506960dd40b046cf812228ea2b2c69d0bda5832200c69d0f410d26048869d08fe17b49128e150aca555c1e1834909561dfc2588331117e24cc7b7818d14750d261a4844524490d2634e92251c2a11fcaab85650bda0cc457784b5099a24cc07a86b70802080474a810d022638c41a4817a88031a7423f92252aae17b4198858708021b3cb48440188021a74912809107863eac77a44018d3a48941e1847f0bda3854aab8331099a159449986b723da100445685430e7d22b634e85ed0f77489429583308d6f1c5410381191d2915969128e1500b602441e185ed0d6e1eecb1385650a263f7a3ddc77f117e293a36cc0e100f11ade912832f0d6e1b3e36c95108d6f033c70a85ed0d3a1a1411494d28c97199434e864b0c3a11248ea86f28c9749b48eb86f289f30394070908e83e70194044847324e9010e0f9804304ba5c7a265c4110c950fae36986ce814313e43e1873b0be65d0c05083eb17b6080a050c0a10be61cec6e740a18e7617ccba186b3099602842f98fe3028e2c4233ecd5d22c913e62f984f926261acc45682c326863b3437894d528bd13e62fe92170d664c4c161865f0d2e163c0a494790a563d9c059870b219613e2101c65f0f761cec5a140538cfa253c029858919ed014e33e894f00a6015c00e820304f6033cae544a7894e) (q (ReplayFast.packedGroup 6 0x555a333c23d18851946740906901060044878823d002a1e9491b439b8106019400890f1047a0acc363850b20d1001e00490ed00ca43cc11e801121e203bc86f9069000e43bc044839b21ee0acc363850a873743bc0768e81002243c487985c5073643aa2e2ccf110e211de43492fe873743bc0449069039203bc86f80ed1d02019400890f1047a11dc86e82af1d120e6c285447780aa43bc07780ed1d020044878847709aa0a644a7861321e913567408dbf116a429a23bc01121e211bc11e80d70f4a1ebc42b887725e212941cdc6210d825de2003d069039203bc86f8065002243c4237823d01ae001c3d787a910ee4d4c8d58470800f41a40e480ef21be019400890f108de08f406b839b235643dc33f90dd26a6001c42d8476800f41a40768e81047a001c9d04477847a004487880ef21be46ac87b846f01ae129436080ed1d02233c3109778873741a40768e81002243c411e80d708ee0bca004d0f300120e6c87784d51e6611de077847689ab43cc004839b21de0efc74080f308ef437c15982af08e343dc33f90dc877f0044878846f047a035c97383be88bb067481543bf847a48da1cdc01121e211bc11e807d10e621c43d488690736437c07780f308ee3cca1cdc2b321ea43dc00890f1068e4bfc875407d847a004487880d7093d002600890f121e611bc0048f3301da03bc86f807d1d0241a400890f1047a035c179c05f10e621bc3d48015000201d203ec23d002243c406b84a523561b0487b90f50c6e5de2004c01121e243cc237823d01ae020c0048fed00c2073c8e94009a0d2020c00890f121e611bc17984fb0736214400a800900fa1174877407d80be3a0403e91de873708f400890f101ae4c12179d0f30392020c00890f108de08f406b91d3047a017c740807d0a3227ea124cf9f01ba43ba11ed0f5047a108c00890f1018209241a3863721d61714a3980ed21de3ccc834810f0f62214497f4249847a004487880d7018202e487b824921e60bcc87593bf078250043108b3109f614647f681cf0736437c0778f3320d217241df8f9f00b234521dfc1a524a2599a1cdc0bd017e02e41df8f3300aa2a441cd90e8877f004487890f70d8e0acc879847101ae020ca3588950d610bce12490f3002243c423880d708563a0407980ed21be3ccc83486c7021e17249584249802243c4238823d0846035c71a970321d643bc21580891d0203cc076817120d2437c7998fed021e0acc03081c70ffd08f600880f7079d055e3de81c7025705c47f6410f910a05d47cf40f781da3ccc834817502e23e7c9c88fec8023035c07b80f101ea437c7998e81007204ac87b80112ec601d497790a70846575436a810f1366184c6348672821f04ac87b80f721be03d474080f11e66004497795d50daa00e406b807520d208f42119763214e02e40878d190c6e219487984fb0a32145ca3986710cda0ed41e68fed21de11d426a845d1f3e21ac3ea936a802304ac87b80f520d203c479980f721be1e943d388510f66004421182f31f3e055c879824921ea18dc4329473076a43bc23a845c85a713d41e096608493108c4d984f521ea43a431c90a7265e06640ce91ef29be40aa0abc5d521ea1b546e4410f8846144468c90f481bb06640ce902b021a0efa008c12b21ee41a40788f33047a0bcc7cf80dd002243bc1698248802303dc86f80f11e6641a407a8e81025643dc11e82f31f3e037421c816f1fda1e9c3fd87a50fa200e406080b90792477ca39886523da13ec28793db2252055c087801120da4cd485342d3a0d204ac87b823d01ae03c479980f51d020bcc7cf87ab0fea1e9402f80bd03fa0b4c0f58199033a51f481542d381ee437c07a8e8101e23ccc16a82d30dbd0bceb8e87a6847b07240e390f321d23fb428a823c81bb43b43d287d1025643dc07a8e8100be03c479980f721be03742398a4321de175417984fb0a2a3fb420687c920550bce11e90e881bb1e9442b87a901ba43a486e82f309f608f487983f599de05bc7f642f3ad3619fc877412b81ea3a040788f330072035c1798651136601d432890ed08f604ac87980f721be0acc07a8e8100be03c4799808320d2035c3d283f510ce071481546518256092687985d50a222ff2095c0f721be0acc07a8e8100be03c47998039010641a406b847d03921ef443387b30fde463c0958f9f034a39bc16d81ea825741a40e480f11e66020c07a8e8108fa035c07b90df05660bcc02f8e8f0f5243d4228847713661b3405c805702de3fb432884fb0a1e145c095820701f6092401a4651a3ea3e541e5831f23c911de91b8e8087eb1e9c3d987a501ee437c15980f51d02017c0788f330072020c83480d707ea219c87481c71fda044c04b819929bd0fd623d847721da4d7487742f38ca243b423d80f721be0acc07a8e8100be03c47998039010641a406b844505e6199c3de87b30d9a463c02d95d50c260fd4632827d1cde3e7c397c4f50c711b360418e81007236fc8c74667a0d2072487985d517f90bce83482f30392071c87985151fd90bce32890ed08f603dc86f82b30d4603d474080f11e6600e404180d7231e111407a8e8101ee437c05c95d51b7e184c02d83f500620bcc29b866e8ca303dc86f82b301ea3a040788f330072020c83480d7018202e421883c12dc647b427d8e350a32143c8798fed08fa) (ReplayFast.packedGroup 6 0x43ac0a1854d02ea41a474080130d8203b40ba803d21d6001c00a80dd136503b601f80e109f6001c03a87a50f5e215c43b80ed21e24dd4aee90ed14864e5a076c1ab11da43ca009c03d21d6050c0ba8e81007e41a4070816f1fda153427d81bf023e03bc03a87a50f4e1f44429925511be004c08480ed0bfa0f8c27284b3110243c446d8747124503be01e90eb000e00544d9891f21e103b633990f481bb4dd4878403d82ea3a040a180dd20d203840b78fed0a9a0b4c876806500b20f540df811f2cc20fc41da83c321de022423980ed21e20f3c68f85030a0a14046a184eb10f2222c87a86390e9e429c9e9803d2dde0c243d287a7234e21440fb878b020a155c22f40ed8966198c87a40dd85a643b40a1800709f605d47409661078a05bc8348fed1a3e43c4aee82bd0e1a43d431c8322819b57748784015885600460ba8e80801f09f4140828521ba03348534007802a3ccc0768e8100be03bc86f800f21e641a40e4801121e2172406e846f000e08f406b80bd01ee437407982991b7e1b643d287ab0f5e1fd443b94b903de23b481582d922ad03de02f81c90b9211bc04382af24964d4c28587f50f5207bc17186d881e7001c05f80f2802b003c87990690392004487885c908de08f406b849f10ea1fd40f680f71f3e41a406e80bd0332067400a40f7802243c400790f320d21724237823d01ae01040d294e5012d03ce107827a81bb153c06e80f3205603dc799819d20d103de00780070e26153c07985752056037405c906903363e7c02884651a8d03ce00380dd0332324206ed06901ba3ccc00890f1001e43cc2378007047a035c2e481c921d203dc7f6810f21d603cc00790f3018213ec281940121d9043ea728e7c81bb0044878800f21e611bc00380d720d2172406e90e901ef07241a784fb01e716b444b87f903d9037600890f1001e43cc83485c901de437c0768e81047a035c0608fed1a2e1fcc3f787f90f5233bc43b8ce908e243b48d590eb277e18dc87b400f800e08f400880d701ee41a408a800f21d6043c7408ce90f4a1eac3ee87f501e640ac1df80f72aea0374799906901e640ac0cd8f9f00a2001c00790eb021e0e6c11e80111d0233a43d2885121e202e42a788ff21de0f246a340f3801e43ac11e8011021e3a0467487a510a203cc00390f1017a04640c88e5f09d9037600790eb047a00440878e8119d21e9442880f320d2001c87880bd033a037481590ef023206442a788fe821f03cc087906881e7003c875823d002243c40cc80f302d240ac0cc800f21d6001c07b9069022a08f400880d71d0233a43d287ab0fba1fd41dfc1ed0b863f14874854f069e061c0828fec82d3066400790eb000e03dc83481150e1a1c4c11e801121e2035c05f81691d02017c67486eb0f523ccc077839b013a437ca79935d21ba43bc235935282d3066400790eb047a004487880f381e603b486f8f331cfa1ee443b880121ee25a4874400f800e03dc8348115002243c406b800f1d0203cc07690df1e66020c71a90ed00ca11b40b483bf02ea3e7c02084a1012a1ec443390e90566295c87b43bfa0d2003c740810f81da3ccc0b480f7000e035c05e80bf21d20d3c8a78fed20564bd40874169800e02f40cc819d27d640aa08ac1c721d20d3c7f640dd834a037205dd25b2055003e83481151fda071c037805f000e004487880d71c6a43b423680bb01de437c0b487a926a64374107800f01120214877902b02320032007c00700de41a471a90ed017603bc86f805f022a3fb40e3801121e211b406b81690f524d4c86e820f01ee1c4c05e90e9029e43dc8858119238a003a0b4c06f000e08f400890f101ae01d426a803b077d045600380f7017a0454188816889db153c27644a1800e1c3438980bf04fa0a0425044ed91fe43ba250d4f321b911c6740823d246e1b6479980ef225103de00890f101ee3a040d59068877f0c7c7cf4249a7de3fb20d5c51108e243b20d4c43521e9037606e8f9e802b2404815400781ee0efc00a90ed000e41a405dcf331d0200e400890f108da08f406b866708e21ed44358873093e170c7e2854f01ae02f444280971c460922036d2370f4e214c3d28857007211b437593e5248e221425080bb035206ac348806c877f00548768007047a004487880d701da03bc740839b21d60efc26a8075007643d47cf844b0e5d0efe00890f1000e005487680ed1d0241a4238846d047a035c06087a50f5e21dc1df84a50b864f74874447189f6145468f8fec877f215c003801501da0e6c87580ef21be3a0400890f121da1b0436390f721ea112c874935f0c42543c97884ed28da43ba1cdc0ef21be03b4740801121e243b4236823d01ae00fc9fa80750c421e943d787a910ee0e6c36086c721ee4d7c874439b802243c442b924709f641a407790df08da019411e80d72d86129487785c3087640ac04281c5029e4d4c2384015800e030487a8511087e5114a544007802a001a03ec43f0a2e143c8d74015a1e6004487880098b9241a2003d0f3001243b40038f3320d2020c032801121e211bc11e80d700fa0054982407d87360044878846f047a0efc74080f321be0abc86e807d10e621c442d88690cfe43bc1dd969b1402117c281902b0a9e065c7f6439ba1ee0e6c86f80f31d0241a4032823d002243c432886ab11da199c43946cd8a9e))) (q (ReplayFast.packedGroup 6 0x1049c740f78866477a06cc00f1f3e13ec28c97231fd9026600393ff01220f0c0b194f6801303741e184fb001e3e7c06c80092e0614648798fed039e4dac8f487ab246e026474040d981b243c4079c04520d1036606c8e810a5603ca06cc0d920d2003c7cf81a501ed03ce1e180f281b30f0c2498423079e02660278ec68013026487980d908460f0c24391ed28e6477c00385d9210a153c2f986b7001243c4b9084b5202e14941f8400989f6003c7cf846f0a323fb40048e3a81e7013c1f940d98132108ca3983c323be17cc00385d92c7a24cca3f90d307e60fc43b690f100b65b544ae81450cae248a04cc4232e0501460078f9f01fa069402093652ccd0126b338fec808b43b423f8007008a026474084532d2e12dc25a90f300a23ccc02480a50bba256204cc04521da003c7cf806f01c202643d287ab0fea03640cc81a51e665a4c8f38569136643cc077ccef0491036623f800701b2281c25a40d98b8617540f681c921e50266070800f1f3e00ec037847f000e01cc03a8423136612dc1e190f51d3e1ba46df4045a1da003c7cf902b01fe066c0e280451d0200ec07080d90fe61fc43d487df00ea061c04c89b281b343b40228e8101c2003c7cf803b205607140cd847f0926116c00381ed0b8612d4211844500ea496c87587a50f523f9442b87d101b210349cb8fed03b2290a022d02b08fe003c00384532d2e12d487985db008a3ccc02481bb014503660038f6f01b2437c15f90e881b3003c7cf80ff038a1f840c3854f000e3dbc06c90f701de176487640ef838a0214032847b029d036616690e88133153c8e640518b8641a4041847900ca003c7cf80070392036c0d2936103da0ab43f98f6f0faa07447f6850326d501160078f9f0082020c23c80650b8603fc0e681a120d2036c42e8e9326c21fc413e82ad0fbe061c9a0854f04da297c60490dc807f140c095401180220f040d491df08320344003848f07e100e60078f9f03b207547f690692056066c68b40138b8a43bc07691de802343ac2e190f120d2004c0088e80802711048ef812b21d643c487780e90b86003c7cf81c7043e3ccc4ac81991a2e11dc3f840118b8a43bc2a391de801f00fc02280f3000e004c0ba8e8100a23ccc01c80d90106017c01f801121e21754240906921e6072408490ef08ea0ee4087902b011a003c435886d0f521ee404c87c4801f43bc007845f0a9e03bc4804099a5de026415682d121ea035468090de821f06746184109802600fc02281088023011401f81751d020044237846b21e65c0c87741098a62477a079c2d321d50146003800f275100fe0ba8e8121da00fc87883cf08da004487580e5001e004c2e1800727fe3ccc9739236807f01148768013001e176c2ea906921e600fc875805923ce13d4799816f0a6215247f685032cc247bc97090f5005a266c31c8069032a117459a403f802641a42ea90f302ea3a0407090ed084e00fc03a83f50f4901162a380128023004c2e180f2801f004c2e18199001e3ccc0d890692056071402290eb00a243c407481ed0fe61ea4b8c801080a30114875800f1e6641a40d8902b038a004c2c681990b86001c0ba8e81007e03840f687f30f5201d487a842313664dcca6b4045801e3ccc83481b12056071402881990026001c0228109021e1124740410f8b8603840f687f30fea1ea408790a72ec6437c14f8fb6821f5784b5c82990ba6437c86e8a43249501160078f3320d206c481581c5010a066400985c321e203a40f687f30ff21ea443b804521da0194236936102ea3a041e786d92dde129416b90a7278e437a022c007008a5d847404045801e3ccc83481b12056071400985c3033243c407481ed0fe61ea42c6800700de011436c96ef214e49cc9109463278e44a421a8bba808b0f0421184f52cc1003e0cc800f21d605d47409069008a40ac046810f21e203dc21183cf07820774775410f801e43ac00984f5088a3edc1f8860f21e9042621896e3090214bc3eb8185096d011604980130b1a3f3a00ad0f70566437a007c00f01b641a2007c01302de3fb40ba804507aa06642e180071d021bac8789069038e345c74987f30f5248dc21189b321ea120494f8e73001e437a009c015140e004a07bc0e9246e1e9c3d994c880f30724074887310ea0bcc3d487f5246e01e4b7793e11e660b54853927b21bd03ceb8c87af10ee23ba077c1d321d10056009801521da03b621f90f4802b004c00a80dd889643d204bc007029e43dc52490e880db3a043d4923700f23ccc894803da78e3d2200ac16f1fda41a487881751d0211b407480130846001c70290eb007e5c641db93f50f4a1e9c3d787d10f6621dc0368f33002a139c81540159a3e1404282805f010a041492b878b061a17a43834013a0d205d4009803d21d6025c00a89b301de43d4878865d0a6e3e5204bc097000a352420b8b04812f05d47408013007a43ac0cc809721e203743758f3281bb00540cc8007036206dc81580ed010a07146a7817501d2001c740805f007e5c64b3f87a50f560e743fa81ed0932219c15682d9060a437a04bc013000e05d474080e101ba025c0db84b301db201ca384097807a43ac0ba8e81007e06640038f33012e1ed43d4923726ea26ca06ec03d21d605d4740803f033206cc0d88f33012e1ed43d4923721ea4dcc0774013807a) (q (ReplayFast.packedGroup 6 0x11c00a80130846114c21c8e8121da038403a87a903e5004e00a801103920024877800f1f3e012401f8f3301b6221410f87b50f6216543ea81fd2cce004a01fc015007a00440e4800921de003c7cf805121da03340f980790faa00fa028c015001243bc00884750392022400380650a3203647f691e900c2014405b4079802a003c7cf803d21d6011c00881c9001243bc06681f310b61ea40494049801243bc01e90eb0772003c7cf801108ea01e4799808d21da0254024409380ea5a6c0398e80811b00248778475001e3e7c003806509f614647f68e3b0b864dd203cc3b9110a533422f4065a6fa0084240806526ea12dc91080a280cb0b9c9714049802a0024877801108ea07240448065019a1ef201fc9b302e200fc024405181c24e9200ac00700a213ec00a8e8108a601cc7c690ec80e700fc0084015940e01bc01e800700e626cc87a8481002a4a7a039c03d00de014427d82ad001e43ac008800700e643b4240937d005a035403c817a80e7003c7cf8047015a01d43d282ad001243bc23a93f519de18847f6807321be023436e86be811b43dc35390f5002a353a03cc00921de0744b5380ba80a302b40078f9f007a43ac023800921de01447f680791d02023404b90ed1366024a04bc2ad000e120428c937d005a4eec874408d801e3e7c01e90eb008e0024877801108ea108c03a87a510ae4e5c21c90ec80f301440954073800e0abc15990e921ba43dc047934480a300f4875800f1f3e0044b3380731d0201447998e49001e3e7c07e800921de11d4211843d013243b2039d1e90f561f543f980ad055a003c7cf803d21d6011c00881c9000e01bc03a80731366108c87a8481002a12ec2e181ef073a0b5496f90de802b1ba436a8014807b003c01e844902f500f6224803d205601e42a7819680f301e4876844921ea00f4815808d001243bc1dd84491d02038402f801108ea072404487bd012b21a422f408d82260744046800f000e0ab406a848521ee0acc15b90df21d2437437494df247a4d6203cc5192dc500f674080e1001e3e7c01d805f00f20024877801108ea07240448553204248cc92c87dd0f6e02dc3f782ad03d60e7416a90df25be41e401e827d012a3cca03cc00f1f3e06640d291e71e6501160cc93fe802343cc0088079008a03740208097079d03768798079000e5a5204bce491e6501168798079000e5a540078f9f21e6037c740803b01c201d43d287a9008a004487680411e66015406e8fed038e03bc04b40dda1e601140208f3300aa022c03c80dd1a8a0044876800921de11cc1dd800f1f3e037c740803b01c201d43d2885708121cb43d480650112001c70281d9012e071408a902b21d2044ca568a4906aa43dc9658623006a07c43c3810102064c64264409781160024877847300ca02240038867055a025c06a90df092243dc5d780eda9c2437206fc04500f2001c4fc4041801e3e7c0d28040819b036c07093a51e6501160038045090601e406f84b4808b0024877801121da11cc1dd807901ba43ac06f804510e21e9c066840900ca02248788ce901d25b0c74081570d82188415686a728ee43da06fd0eb001243bc00890ed08e6003c7cf85c30baa43c407485c5093e3a0443888750f661fd44428f3312b206640b88d171fd9033606e8079001243bc00890ed08e6216442d8873008a170c2ea90f101d2127a022c00921de001c06688690089037600890ed001243bc00780df1f3d01e600890ed001243bc0078f9f084603742a3807901bf13ec28a969b01e63fb203cca0721d6002487790f121ea115c74097190f4a2144022cb4311fd00460768007001e01142888e35091a10641e580792f52004203cc511091a1064010800f000e01fc708817a808b12342ea8439096900e632e826e801300e40048f3320d2003c7cf81a5008a010201cd06900123ccc0078f9f034a037c020401380be3fb40b88e80801341a400490eb01ee43c4074801308d2121c244848b21da43cc0b490f7084a07242e481ed0332256474093f500f25ed2009c0f721e241a400490eb001e3e7c009803909f6144428a90ed1fda11b4212939701e747acb334039802603dc8789069001e3e7c087803921da17648ef935d0a9e1104815925b1d0100e600980391d02594c07985d70ba20e62079c0391d022564009800f087606ec2c485b901df076c874403981ee43c4087801320d2003c7cf80390b8610ec474902a807303dc878800921d65c643d587f508da0194009906901d202440078f9f000e00e406a82ad01de0d1481540ef810a07140cd8c48802741a407b90f101d20024875800f1f3e43cc0e485c902d207b40cc819b12b240ac740842b2e321e9400980ef21d9004e878800921d65c643d280f3002505a600490eb0fe61fbc3d480f32e323a040b490ed0882477a0b4c00921d61fcc3d497191d02216c879803f248d043e00490eb084610948ef90ec821325642ee965281ef41a400380450872477c298937481e713ec00490eb10ae1f4492390ed0a22036487940999376140c3ed8861272d00260078f9f01323ccc0048041034a41a2004c0991e66002407b80f281ff15a472f80312d79037e24380070872477c29884b48177003c7cf81d1017641a2049d31b00e901060078f9f008203f47f680ff2056024c9ac93ee808343c40078f9f01be) (ReplayFast.packedGroup 6 0x4f7c4a988f511ee23ec41c887b11aa22748ca823d0a9609162a08d84847b0e142c0859d09820f84272833d0b9901fe394807f047a35343529291000a33ca11ec07f0b02126c230407f964201fc5824025aa5e009210fc3870d26207c2949662812b1de43318094841f1c649a441fd82c2393a0fbc221055507be00f8a7a83db00cc8a8407f89361ca42ce807e83d71c8c3a188db113a23448d8944924364f7c2ce8ef30d5e1ab49c585ca83b70c8c0e9cb830bd6357a0e8c38909dd038635980e0807b1cac01e41b78e4a385a0d9ccd70a41029e77388e48047008c053419b870e066a0d5c57b279906a62fb8776834b00ac122417782ee1d420d1c44f264906863b59416833b1cac513419b8d22506a0cac22d1ca9064e2f982fa83231a5c3fe418faa1623d42ff9670830f0dd41f34169a7121dcc13586a3054d05760f386f082af0da45cb415587260a4a04ac0951c2904d6ae08c968257195c3904115a42e195c0b0411381ce0fa2087d4951af903862f987790d2e19745fd80e10ddd042613f90b682071d0c46988d9103e1e74080c8b903ea499207fc69d026903e61f2896081ef2b246cd40f381a6119a077c697030a17b4527958b19fd03b66a08df50c5e2d2a074d5b7070e389442340e1ac2a41e206fc371000d01d6756807481bb1964a8e40db86ea55ca06cc7790cba1a5c35990ad1e7a1bba066c3f122e1032635183f88177257420240b78d4a4912056c003096d028eb55816c81270b1c450407f95661d8445e407385c65c22027d6152295007e331928a802b1c6c4d44003800608b429880a31cd61dfca9b85ed202a107c00187e5028a007c34e83c71b561874027861900fe4a2c05b805500b2008400e953301f201cc00a8f450b0a065203fc5ed0d3a187430c8965063901ce34580931dc1000e0518e6b0efe14c42f680ad00e604248ec807f0c9602f400180bb12ca55d205dc66319561a747a2817902e21614a98888f18d6064c33f8390800701cc056877f0bda192c35191b3014639ac03980ad00fe1dfc8ec853d0dc6184c3318cab017617b408495370a62405420f8c9f164a1dfc0648031025e119c001858501fe177a064c0bd031e05d400140bb814639ac05686631aa202b43bf80a300e6476473585311a8a17b432586a3017600140668b7c8177242c2c985a51e8a16145ff4073814639ac056866300e602ec5be8d51254a23744278bf9000a0322066d2a511ba213c064d5b719e502ee03980ad0452028c7358663028a3542039c0ad0cc6028c735877f2a6e14c42f69015083e1a7446b85770b1a16142c585db0de61a8c05d81450c3a57e46d586b9078e09ac37182ab27fe01cc1d8882d245501ce03987cf155e2e9c5d893bd16e101ce0398403276e373469293e319b502ee3bf80a311ae176c0568e6b0a6254dc2f69015083e184c00289ab06ce0e4c32440b7955e01cc3e740ad81461a743bf86f7096217b430b8e6b11ae16342c2858b27fe58041f98cbb1855028e05185312a661a743bf9221015a198c33286570dae5ca48ef80b7003e007401080371fb636ac006805904ae568427982fd28ae0cbcaab8311250a43e47c193f2816f02b436b96910cca1a7405185ed29aa18741e18e28815b028c2f6869d0c2e02b40648401105502b6051869d0bda185c3bf94850661028e2f6869d0d12393c36b94d51c290266b079014812f4a2475140958d2e12a4b4840939b562e9c2018b8480131ca42ce8008811b07a4b1280eb074501e626181a280eb08e40034073966a100c58a406d96f655e45b84065af7218a4b45885e80c3545c40e405f8d1e598c028c847253901263519248808f3ab400340459a76414a020c1bf239100fe2f1840a807b0e1c16d924880230dc4008401583aa05743ca8e4e802708e463e4011806200a40178e36801f3d8c19240098e364a02003d06900260104799803d000e017c9d240078022004c87885c901d2002487784750392022400793610332004c0208f33007e43ac00393fe801f004c0208f33007e43ac02a803d011601147f68015001e011c87b82b300a2437a007c01321da003c0b883ce801f002487783bb0f52216c00990f101d2003c7cf840700e657cc740404787824d4491687390c8214747ef401580260104799803f21d6004487885c901d207240038014808b0ab4009801121e2172407481c9000e011486f80490d82014487b80470faa1fcc92681ee808f003c7cf80fd007e43ac01e80470021014600980411e6600fc8758055056e03b2024c00f1f3e03f401f90eb0026004487885c901d2002487784750392128c43988750faa1fd4b338155137607bc27d832d21da0e74a008b7f21d101160078f9f01fa00fc875803d0022004c87885c901d2002487784750392022439890f7008a128c43987d5008f599c4dd84fb15f643b2022c00f1f3e03f401f90eb0022004c87885c901d2072416c90f503de0d1c3f990ed0faa26ea01fc03d00260104799801121e2172400490ef0b8a4e9201ec011002643c42e4800921de00fc876803d21d617142208e80807f108c01f803d21d500fe00490ef0776004400990f10b9203a423a85c5093e3a04439807310b6101a01ec42300260104799801121e2172407481c9000e1134225806d002b1fcc02281ec802700440e4800921de003c7cf803d21d6))))) (q (q (q (ReplayFast.packedGroup 6 0x27404f81930d061a2413b8e3d0a590af60428089010e28744f089c5057a28521a2c0850112021c4f789d114de0af6901947a840f02140439287040e27a4a3d89ca840f222c04280890ab1046608c82fd0f92027c15e856b0a5a1d2c10342bd943a0bf408c81b10f920af418cc1970bb21cd48cd8523193603443fb42bd832e176414c82bd14561cccb8886bb0d7a1de43ab87531f26045c0bd42bd8e4e02140438a130b3a2784aec89c4823328742a582fd068a1f243bc94750ed2432c08c8033006217e423283c9072a0af433f834f1c9232e43368a2f06310d3e3a98f70857b1de467396c88233020417e87c90ef21da404f81192d920af42968cbf08cd0af604e82bd1fc606242318545239d04660da809f04ee1a0401a91b702321d2c38a43458ea63852198c841065f51ec4e243198fb22df217ec1b507310ad64b8872b2bb108fe4df899326022512101c19b29da0f5a0f4ca17146d051e3df813182de4862058d00f10520d6a050d4ff01210236084816d020e080c0cc808d17f22f0460887250e86234c4688839105e1c944bd8be717aa4804b3a8e0b1f9a548c0fc9169056a07140f481051032205492c9133092a28948fb408d840617f43a081cb020e02340a38107040602340b685fd0a5654bc0588ec301424da4b6c869b1bfe090434186890d4609ac90d8d051986480463840b189a2133426782d1028e00d2050c08d0a5632143a188d9115e362463a80a120ca2e2a050c16d020e02343a0858f073236740508784811b080c0df832f011a35f4a598c75143a1d1c81788d311a223743b188a310f620bc42784e30e021c14098942f23663b5c1cf860523e6188423e9184811b080c2fe817f06620f6c8718701254a234c4518605065e237442788db113a06fc8178763011a234441784c30e0a2a84083816d02120bf418c823f020e46cc66e942f0b460e7c8f986a30b260b3c0588fe3061a285218cc31918e508fe87192a511a6237442788db113a234441787050dfa08fc1a242fd85fa30321a2d5c316d10cc6197810918de0cc46608ea1170d0cc6637874711ba213c468882f11a620e43928d810662360c19ec31d19810cc69898eab19810cbe0df820302da04241988d03020e05b45f389e318a633cc34d872521c61e7c55087430e02130c8178d0511a6341c3b1868f114620e42c48c510546343c3028a63194a085498182a4840705b429a8203065e315446891b1252e080c198c16d1a110cbe0b685351a0a080e2a08202863b0e048d49675253a230a101c5350e3e1d0c46981bf065e23448d881090662041c18e820f11ba213c46d889d105e50bc95d91b30b260b3c3518fe3061a36bc22382030262115494b823f18e10c7618e8cc686634cfc608432f8e3e1d0c46891b10702331c1c0831da52e330a11fc839070259d4ae291a9041e023411f839e86334a9446e884f188e46cca1792bb0d46164c1678fe3061b16244658cf70a590bf65e092a511a650bc41c85930b32303c2c4947f184a2a245ea4243815e309476a4131820e286450e81991b3a4274a1791b311ba11f4357884f02621d8c1cf8a9501ce07249b041319daa0e046634109821213c417e4109821204c417e827d0bfa090c8ed858f029215047a3894726d214ac887895700462ff41ef424382121a4c65283831da904261c382fd0262163c38f86930e86234c46e8839109e05241218999257615c4a6c8b91037602840be8bb5021251ea121c1310e3e1d0c46988a305fa1a4c12183872a0a09f46638d79061a18341888c46861b331c2bc8e4b189504c6349871f04fa2b7ca82813115ea04c4349830d155615c454f430da54a2374427899925d50bf617e816d2d565acc10a811f037e04c4349871f254a3b548e088d307061c0443d84e51c962b9217ec2fd070e482a182c6931da90bf638f81bf0d265412098c199020e1a4c098838b042a0bf476a413183320e2c349827d0bfa1bec18281bf09e204c2182c10707161a4c37d82fda4d606fa098c38b0d26041c37d90b718ca4a942c081bf0d26234c46e88a3109e180c2f08131043e46f417e8d32843f087c9034131837e04c45da82fda276270217dd15517be3b52179c38d103502460478091018a031c7c842e7964a34440f38da085b319cc8be42d3a27e3a8c21591450dca4522168c033057b1a6c2fd8277056f1a149888688855f2dec55781e7176d0ab65bd8aaf1f722eda155c4d70632190c4e342a787da0f9454884130cb617ac0d48282853f0b0c70e82a4852717cc31b85d90d050a166a5868f15e6328c7b68cf885031b5435f40278ce619bc359802684ff2d1c1718afc84df381c8e4426d96fa353c16e943a80cb0ae4032425784520c8a115c22b0cb257ba124c2e305b630e2122c38125b508f611c8da282bb20348cf40c9a70a2d6203fc07f02ba032203fc23d0a960e142c0807f02ba091203fc19900fe08ac11e42459a1633cc636871909360d82064c23d0b02066427d824500fe0924679849b019230f2124c22b00fd09162a5823d870a092412b826d047a36ac12283850b021674394826f113223d42e587710d860022137c87b1e5647c43468efe84db0e1412485810d82170c491846084af0e1412485810b3a1b042e18da70cea083c44c80091b0a150449185ca849316042ce8b0e847b0e142c084230d4a) (q (ReplayFast.packedGroup 6 0x24d44f5895b0aee06bc08f93fd135a03648e88a2a8233557c53f40e1800207a40428087123651ec48e40ab83d2278204cc7790ef629fa028c0ab152e07a44f8800112820e244e98099107201444b540ab800225040f489f101562a0c96087e7250e0382055c1e913e202ac5388003151a021c279896b13220864349828a815702ac449884101c302644e940ab800225042be8085011250242ad8a4b098e1494532409983d227c4042808728f502561c38083010e0252000ca3703d2152400040958d22389a000c00106d2000404a80850112020c7a68099208500064e28119012a04e41c980850112020c043947b107a2104825911d1eb2383441088fd036a06c47df908d0002484c3ba81d50e4e066c51580e113710006042808728f6210447e883f112202242c98001135a156494b89a72b1e2692000c593010a021ca3d884111fa20fc448883d104220ec419819901121cac7de86a30002262c2ac9297130e563c4c2400186160e0405580010106021c0cd8197037e171c26f8126832f1d9c346869328e2084425c8a8a827302140448975137e27b44ca8383252620fc420889111fa1564909929713d2164cac789e6812b046404280950b26065c09c8975137e26541c192932572484a09cc197027202542c98119010a0224041808703aa08fca3d95d9107a20fc37e872b104222442ae86790336269cb5f89b883ab021404382b512e5065e09c80950f921cdc040808501064ff4099836906223b8c78890971476485209cc0950f9202140438139072640d209cc085010e0dbc819409983624ff204ac095027206c404c93fd06ea0e4c04391128273026404180871e820af41c94099812a046433f8e410d02026409c819703aa07b451591670a665b4a0ead619145651cc8b341978cf206d47154139813202547f480831eb9026634081190cfe390404a8139013207640cb811903aa062488b834503da1a9451541ed8e663cb20cbc47f0d0219fc72087f7032e1ccc32686611bfa53ca0cbca2b0fee075465b94f30e6a1a940cb41d98cf2046433f877903b21bbc33481ed15de5afc7e841ed8cd2516a0ecc47f03da581a04cc681023207643bc910504f600cc04c915083b3076409c8119012a0bfc08c81d51fd2020c0fb85c904061b1c792420383aa14dc0cb41f781063d6a0ecc679023202540da876f0cfe390429b87530eae1d2c2a597a523be3d3c51541398d0219e408c867f012a04e416281b5040607643b78303057607dc1a2818928564252162c67f01063dcc3ac8f54857717243a9919883ef1d4c62041978b3a298204ac1970cfe065c08c80850106021c33c868103ee3c74701905b012a080c82b81d9060640fc363834513de27442c4947f2bb21ca453042038d0251d410192e30ef222fc8e541f7832e19e408c81f7058a0aec83c42c5858a0bf4289947485fb02140418f1e858b080c04280830eb23c42101c47f28ea03c433484b483ef02140fb9059010a1d6482241d98ef21bcc88292c6812b04640ea8779012a07620fbc1970d0219e408c82c503ee075404a8a770e3207620fbc085010617240fb82030de644149638f0884070d142ce858904050b163b5877903aa07dc1a2859d040751fc53041f78b9225f44f08083010e080a0eac0850106021c1624197832e07540fb42c593da331c4c58a7f28f650640cd41f7810e021481e91ff023207dca3a82ff206e40c4363898f13de0b6c5c841f78d2e5afc83a8dd883b30214041808713da2c24663898b14ee51ec349883d108220843b3819b0aee51e453f4197810a021c0cb903883ab1d4c811419789161a8c8ff8119010a021c80e81390b9240dc078854b096904e60428083010e27b4663898b1b6e51ec393883d14562084070819b14fd04660cb8119027230cc0418089010e3d0c7ac93711fd5065e08c8139010602240698c331fce3d6209cc1d5027204640ec80d301a2121c1cb82fd032e0b120ecc1d5027204640ec87350e6e1ccc1c996d305fa065c0fb42fd823202140418f1283b3075409c81190bb2119c64d803103b2065cb0282c5863207de0418f5d1eae3c142818a550b3229420ecc119010a020c789833f1e21075609c8119010a020c0fb80bd03aa076461981b91e123c0c2ec8f170b6e13ec29981752772384c68f8f1a83ef04e408c8b8f23ba30cc1ca94b90ace00bc38a85bd010602240698491091a17cc0fb8a2a857b020c043836f1e7d07de7b282551e7104e62c48119010a020c04381391e1e593c78941398a6e0b145fe80c10316046404082fd2b92119434d85892e62070409c852d03ee09dc7f191cf057a0aa217ec1190b1202040448083010e15ac7a1827705fa4202162c08102321624b9882c505fb04e40e042c58d36062c0c48193058a00d40fb82771fc658542a2800a858b1a6c0c58193031200cc1f78a52857b1ccc836411982321a7cb5f877920ce06fc14b820710f2285404280890ab2166444888fb057a279490984c31242265215ec0850112156444988410533021c1974297810a022404389ed14d2331c6be8faf28f5046615e81190b12287417e8a31013a021404389e1069e40dc8268299052e0b14b0988ca869f02040428087093627d44e2947b108223f494b9269142628ac628866109390bf6a3a8eb52a29046617e87690ef2046415e81890316) (ReplayFast.packedGroup 6 0xd649d994ee8107268402c8037015a26ac2ed809526e6020a04ac549278a015c0978059006e02b40b780b913563edc0b2817b0c22282c04a417b8ce6020a05cc0ad00b200dc4d58005017202f42588165084225520b2c0ad00b200dc338808282bf19bc0018670815b0c440ba83248107454c904915a80b33fd402c405b9e62095202cc037062200141b380590e6e1cec02d9371106a020c191920507ee308c1f88095815a12d202dc36700b21cec39b831106460fdc1b3914880b34b641b38311000a4dc4041817b028601649e94037800a00dc1e08a3d208e025402d836725b252047b1817a80b7025401b83c1147a0c440b2815f2842016c1934095806e02541e08a3d062200141b38165043a568c41a8cfa812b0f0404a83c1147a001441a92d8812b106c20c824f0b5500de01b83cd00420c440168033012a41fc01883cb09fa107c06080831f2a4f5439b800506ce3a940f6866f04ae1a741698526812b00dc1e683cb004200c401680330622001483f84fd106a107a01bc367006d013614185eb045d00de01b804d279e4df418882c0809b28f49e7937d012a0014a4082ab062242ac28e804d20da0c8a026c00526fd00de51e80370106030420d8419012a013428d40958622512c04a835a806f0c440028ea5006e076c8f286310c7e40ec54381d70a3a09441cb41db83ee0c44337841d0836031c0ed41f7947a0c4484f841d0a32143c47040379d4a00dc0fb866d083a106c06381d383a63b8a0fbcea5147a0c4400291e50c6218fc81d90ab03ae14743cc8396806f3a9451e8311000a19c433985eb25a618fc12b91a120760bfca40882703ba00dc5dc41ed8e6e18ec33841e99c360a7a007c7110bea003a0f0ce312e0d0766b878daa836b0bfc95396cd036a18d4ac041d5817a4a643649628836b06d497b82211c6d06d611394e28363363c6c2896d1b41063e18587190e5613042ce9297031e41720d7c41f1f2a536c6aa80d30182441a0d6d06510863cda0cdc7190e3632020cbc20100ae421a00ec01d0021059e0ca822d002105661a48d2c827350d49ec8bec824f056450d41198442093c13b956a81d308e4070c375008d03661b8804681330ea417f40958a3a190a044d6b32455021e34c86ca80fb120403e8b80810b1cac7624083a64e4e9a040c5a10d5a242a028c58103c2168c2e6400180a2234c0004051810a20e414c805100034a94000405193c200044698051010228c4043808302da0d9472e8098810720e43f489cf01b226c4b59811f0f02021404186971a5e2594514958b0aee29dc52e8a41126e06bca488a58810f234c44688391146000409f8001010a02246978087139e272c0b685590bce0d94b598095198d021e6978577042a0214044808706f60dfc3b187030e0a180c2ad8a6a812b0214043858d13aa39744a79032810300044698095000a179c37696ab2d66089451880810f022fc4332810d0c7a408a04ac0010dda20e44e2809501b225c204ac085010e0e0c1be830b133d01464f0809511a600040b6883900a226c44e780d9810a021ca05405180021bb44be88d3103e1a4406c821500a2253206cc13f000102564f088d31146025434780990102021404480830bce0d9418896ab2d66088410a94970c0628ac2f0873b0e2a02ac8218f4d0362280a055c73b2ba24d8c01a40998bfa021404180870bce0d94b5596b3129e3cfc81991c5036248ba04ac8d3103e000404a86ed2d5608544be8083010e1a4402882910706251204ac81f0106021cb55895f042a3d44b59811f2d560c441b285e7010226347198221012a5ac483f851f022217e40b34095911a21ec04280891cda29ac0fd8a771cb213c452040518106021c14640018156025404c8051010a021c000854913164b043f3928728f625ca000c095000203640f380e912b50366000809507120144042808301b24b040d6895b0b0614ec4a840d98fd62134b5d8094800302541c480850106021c16d800101b20a3c3b081ad0fd62134903400185b6000404a8051010e079c07080e90f46331a074c54900a103862a489ac81b320844259206800302541c48083010e000416f80d90335000600082151dc60142000c095071201440008083010e03845c882db0512208c3f58549256d038602880950712020c0439483213e28ac07086930bc6209430140e18106021c4af82db05120366410884b073d02560f48001123a02644898083010e244416d80950ec203a204ac00103d2247404c8913024e24a438d80951276244416d838700a2020c04395b72392211c349881f126e0a2410a8e52813303640708099023235f4093c54300a104660f484df052d038607080ab010a021c08c8331112504660428089281201443bd83990b162832070c0991429036604c8001010a022406c892f0ab2224c42080e081b307a406c8385071226fa06cc581013201440f480850112020c06c89e90ab2224c3f681af023e4ff44ca8205137d03660f480992582081c3f3409983d2278404c8085010e036496087e7250e0cba06cc09900a20004070884111fa4a5c29b892c81331a6c02881e9013204644f640998d36014404c8119198d0266042808728f60264042808728f620e442383810d36014406c81198ef6557a06cd29d12b5026641f87eb07021a6c0288001010a020c04c811909e6))) (q (ReplayFast.packedGroup 6 0x3c0028cf302c20124586838900821cac0ae815516fa05946a782e3253a492442386a310725c3c1359389198d01260ae806102b605840bd804902ae2df40398cc682af055c0df417b80c21c6438d8d4b030e35f20b0cb7d02ba01841ba80391a9e0b8c0b0839d1d220574030837500720e041ce926f19ce530c76f914482c301240ae80610a860dd45be81bf0072353c171826f239208ac777404182c2353c024815d02f605fc5be82e300c203742a1819b008105fe1c08c4482f705846a78bbf05be0e1c024839d00c20bfc2a18375037e09ba0b0c0610da20572024c15d00c201240ad80610d1e1a446a580dd177d01263b1839d02ba0184399872b02c20594502865904da012405841658da201820b0c15d02c201843998d4b0d1e19ec6a7416181ba01820aecd4d001e01845be862101d2003c630415b8da2353a0aac69b0d2e05520abc54300c1055600282ff04da003c002815500c3018400288b3001e354437681ca80c301846a8800f02fd053e47181f5043501860028cf31aa22df4376814f1a9e000c0c292a511ba213cadb8060829f2df4952822311b9051e00980828263340c9908d1309c5045e2c68398822306f454981c0818b293c67f40839bc208a451f86190bde3d8a040c2db02ba56da028c74311ba213c46d889d018a2b2c5e38bcb1562014404082370105031611c8aff186e13bc5614087a3661a8c0fe40838b02079c3a285cf240e3f1c34a80eb12de00a202aca1702ae0154a6586630f22530c1ba914880ef0c0459b406d82c2327a02ad4cb0cc61de434e86ef0dee150c2a588ea802708a4009404b839e01da009c665001e1994025813700261b4c3738cbb00aa51b413940138006198c332861f0026061409b804b00da0be44f585911d761a8430486571c9e355c043962d0ac20ca438682ea80db1a84025861f0cc6068c32b81451b561c9c33281850006031465d93ff23ce4f2c37986a300da204c08890a901064382088cdab026a08e462f81e715b901b6157806c80271a8400186570cca004c062d4fb19ae096470e96c92c15004e0a286630cae031400380131b5503160a286631725012e02585ef0be224647b181fe81873a6c37a40b98ef60dd43dd40b18bd61f0432640ad8d2e003c9108106812b003c1b3801a811f0c4408c812681170a9c4b0408384c63a0a000c00103d501de000937680cb00041de405f80024d8202dc001029d0166000925280af0004a3540378002499a014c0010f89009e00087bc8037006c32d85eb03521cec34c9533244a0c5c4a195d10649006e32d84332449003e1b383110646003c02b9218801f009c02c82cb001e006c33794fb0c22182c342401b806e016401382cb0402006c03283110e7618cc38a9087143644dc02c802705960c4439d800f212e01643e18e4f0ce5006e047801b005200b402f971100b50196013800f00b20c44002806517ae4f143378221044e18cc83f94810b75019690c8027006e0c4402f85bb278a015c100804d1181017e5be80052902276c4bc962105b6447a013c5ab06220164007805f02be42ac39d835b03ae001441a942b072e0b3483192d3004d017e02f921880c3300455b92d517a5017e00781430a99003e188873700c24f14192805700be0d6c002948104420d7c085803527aa075c5eb8059143e19b400793472019017e03093c5006e2f5c6a5871904420c4419280570e6e01645be800500ca030c06794ef007218cc6a7907f210e1c546a291bb00ee0a84a808677050a017c2a489b680ef01849e2806501860c4419280570442016406794ef0c6602ac165868280cb1cdc188800502624acc1ae40618e6e0c44002806105fe1de484f832300b2001417f86e10dd21e4418880b080c300dc002808b006e01846a58b7d012a086400280830e6e0164188832d216201941af8ff311820b2416586210c7e0e5cb09912b2246070c893850302b5019603080371a962df404a821921623194402800501064dc441a80770e6e0164188835103ae4eec003942b059a44440fc80ad00ca4d5460d4065a2560cb489191ad00ca3b3c1db9120815b1b6c02c4095806e2fe2045cb9704d9020e030873706222c1c1ad4077800a00ac00d808b290225e4b10822f2c21018601b800529060bfc13680612902447a030c1d3000a520c17f803704da0c4419180590e6e00dc188822d044a182c84385490b6e3574893405986220d9c19180591f0e0d9c0028061015a045c100808306220c949028057025e05bc1ae9481001e3bd44aa807720fe0f2c8c5854d26521dfc34f876f1f6e2e9202cc061015a02542a48058815b0d9c1889006812b0d9c041820100c200dc1888005064a481402b812f02de0d74a40800f032e01dc83f8d451c9600dc27b8d4f16fa001433b92251a96464402f8284810701841b3814680c301841b38311064a1cec39b873d0e120d9c01b8b7d000a05d40a1816f225215341ac82bf01060bfc14e8b4881071cec39e80050efe51e40d785db174901861b383532291016601b83110e6e0da43ad876b27fa015c29b812f02de1efc1af824f00c227cc33e403786ce020c02c8037015a26ac9e289a1012a05bc097814300ae0c4406280bf01a64bcc25d84fd143e590c2a6409582de050c02b8005012a52049b889d9072e445c50f8ec10a9a2a1c1008110812b) (q (ReplayFast.packedGroup 6 0x3ce06f8d9902461a5c0089221011903be46e884f0042057206fc1230042366406f8d2d1722323c392874311a6234446e8839236220bc4278fbd242656dc23e8ce31d4246a4827967481bf008407794351b32048c38f874311a6234446e8839236220bc42780df05c62d8c934831d16d503be06f8d990e3e1d0c46e884f2576331206fcd07004300846cc812302d900866cc80111b2604c4a9985ed0042051403180ef01be2dac5ec84052cd608b411296b30d4a02ac67040df98e6001406f85411af5037e06f80ef1b2636640088b0b026203cc0ac8011185a37740a981b70d46245a0accd931b3200140a2822501be00441ce81990a1236542cf8d8681e7364c6cc8005028a0044585839d03322ea45d682250a12167c5cf40df9712364c34c8d99028a17b43108a7d01de1a94098871f1c2e037a077c0111b2604c4031802119c5018e3c080ee804300146c98d99028a004409892a511a62c2ca9980f3006600c40108bf10a8206fc0318383181d018e38b8063113d03ce2f68699056e293ca6980f30809050615b809304f2534a098c6ed1b3103162f680c50309048e725801082431a8c35281d881d31c5c46988d111ba227c8d8884f1dfa585a025cc8d00aa323a022c28702f63cd2008c1970a9600446cc83750a8600140078041028201146dc8d03164e012c38c80390a9236f44ee8d7c80972e5463f80e91b7501165c48b1b008205641ba8005008a160c0988161009614dc68e81ad1a5600e465485491a5a01fc693404b8e56160c1ed91592d76211c42488a310f620cc79b84eb09c6048409187010e0a131430283370672085c0254161801e31ca098c00f18e601040ac83db0a86001402281610a6e04c443c91b1000a34742a492971a4d05862c1804103ce180429b80410a9237146ef81ad0da237720acc543000a05040228b391a52252c0ac81e70a92376a0acc0051a52003c6468bab0e364cecb5d88471092211441c883323623ef466f93892b8a05e46f14139827205620a0c14112321a84008819b02c2051c6f5416182c2003c0cd814100aa03745c88de701d2323a0cdc161001e00140a08011008a36645c48c731a0e03741718cc5242236520cbc0111b310586008814104521e5c6cc4141802236642a581610022365c0a08d9882ff0e4c7044141800a341c002813902c20bfc5c481411f6236520a0c0410cb202e4259814122790596002800f17622e445b18b7502720d043959249175a1a8c32c87330161058600880551b3105765d58cdf185e2664694401182ca1c7c00893e92012291c9e8874311ba213c4cc8d7b09e22ca2008c011008a3b52008c1650022018e6cb8691181d00460b280630d8205740b2806300d208b44bf822517e200440b2816100c505960bf800f0a8e05920bfc6ed008a041c6468cdf17563a846f191b309d24e240bc8d651da905e6135868d0d465c3a0b2c6ed02ca041c6468ddb00ae00147d385351b8d05960b280451b2213bc58d4165808a48140df8ed50016341a0aec005001e01143768165000604ac0ae8b7515522ea47838b6282bb1bb495288dd109e057456a8c57178a35ac645415d828a0854376804502f2057416d8abd1e0e30b20aed2a511ba213c376815d15f105ee95288d1105e2364457871f084e39d43164179a54a237442792bd073e57ea0b2cd2d0692249c64741618dda000c5c492a511ba213c58d815d82ba2fb49728c2c82bb56dc68341278a96003a022c50d024e0e146548045142e3392022c127070a011466f850d195227340ae87630e3e041cb5996ab0bce085411091c1216e1784670869b0156057e53a8682824f057428680450eca1d8c4988af91672285c59e871f020e0c44b5996ab0bce047c10a8221238242dc2f08b3b13fe1cec59787152982049c59340458a1a0574376822902be0e1457c80451679057e654804519c905760ae8abd070a2f620aec38307162b9a06fcb570472037a005c3652d66179c34680a1001617cc120810b106d002e00e868d001650a417b81a080171a340ae96ab0442057c8488365071a08a450b96b300164aa433594d502ea44a20afc68d01425aac11085e7006a08a450b87c310aa29d433a415d81425aac11083652d66179c174815d02be09341ac83ab02160bbc138415f99fa09020aed6b30bce5aac2f980ab0d1253549ad415b86ca003c17482f1071e46cc25796b480c7364c3498c0e80af0cb408380571a15016e01486b080af016c19681070e4a1d0c8d9942f11a6234446e882f109e056c41c8057155a09fc5a2931304d646a45754057856611f41c496bb0392039c01486b1253a2e32014c8b7112a00a402b80630665016e19687410c42016c0ae82cf02be1a5c3bf91b30d461bbc7e986f282bf0cb40838fa317223a84676415d865a041c392874311ba213c0add025073d016e08387250e86234446e882f109e016c9728aad2b8a2baa02dc7250e86237442788d1105e236445791b30d5a50bc5398b3f07125aec1cf81df00b61f545d982392b860ccc381830f137618b20abc2c32e1d034606880c1094d05560a286390e8201040078229044a08b4a99831b072605542a6804d0ce206440bc86490daa2bbc57441558c2201040af804d1d5e05e47db864880c345040208639227e1094213914524da3a8a024c1751c923c9a020c0610a92) (ReplayFast.packedGroup 6 0x134322822d2a6608940028741008219c4028802900c2017c3768be680bf1c7c3a188d9101e1bb417f814516e60b7402f40618082012c0028045009a1d043388029028a0854030871f02050186020804b000a011402687410ce200a4a998145045a089432280510c26301c376806116a22d3454d8f070a7a2d62030c6ed05fe0514171805f102223749524029aa66051411682250c8a014431086ed05fe184c603871f17221d0c46c88d111ba203c8d8882f109e343c02f82d505b60b845e68ac524263ef4b5d847d0d620724014405f8c260854134806f1afe14f46e4404d80961bb400280870e3e1d0c46988d111ba20e48d8884f009a017c68795b7179a3ef4351969104d646a45f0405f8082012c0028045010e051402686ed0e3e1d0c17f821500be040c171853d09662a3c89e405f91b21e74469881f01022f9a026c6ed028a1c7c10a8b91009a2dcc5c8871f0e86237442788d1105e46c44698839042a040c934831d169d01365af810316990116026804b028a1bb43a0805f008a19c202fc6990bda02ea022c04b004200140228145044a08b4a99805107260182028c6991d5e18dc57b404d809a011402586ed000a17f43a086c1030a04ac0018e4d0e3e4a9400388dd109e017cadb8050809b001438f804b0e8623643ce88d3103e0114026812b1c9a314c003964916e501360a282150dda001404f40458096051410a86ed000a4a9446988d9103e1e740268045013f2dcc5f38d0f010330940a740458082001402586ed009a4a9446c880f028a08543a081850256021c0548de91c9a0fdc6298b7317ce2b7c6868ed504724af40228266809b012c0268087000a0552033cbc1159e35ac63a404d80ce013400892a511ba213c46891b111b21e74469881f00961bb40a2822d044a1c7c10a80b901023e9427f809f1782040463d409fa42656dc2c9852d1571019e95288dd109e012c37681450e3e085402f8b9102062d4a02fc04b0e8206140018aa325ca2e2a026d2a500961bb40a29533045a089418d871f0d3217b43a080ad009a019c5c881850006027c5c5404d815a012c37681450e3e0854026805f0103360c0818c0a80bf02b495288dd109e012c37681450e3e1d0400282150d3217b42fe86c1030a04ac00195b700bd013605692a511a2220c46c880f11a621ec02586ed028a54cc116822506361c7c3a08005042a1a642f685fd0ca601e41ea8617009a1b040c2812b0006367463a808100bd01362a7821500820bfc338804d052602e413480b10a9902e616d82e3182d02c61ea806f084e464c7db8a991afd02b695288d310f6012c0a2831b0d3217b40028d030ca601e41ea8d0916e6000c02586990bda185c95288d9101e0514112822d042a54cc37680050e82010417f8671009a3abc05880b9015a0b74b7e40b997d60bb45de40b198ba0bb469140ad85ba2c4c707409f91b6227403c85992cba2a92033d2a511a246c410a8103169a484c93485a516b601345aa405fa54a234441791b100a24af417082d5006e2f0c03c8bc6806f484c7de91f308fa16942d48333061e00da025c027011a14f40208027254a237442788d1105e236445788d310721c7c3a0808d015a19cc025800500be0f6c1c980cc80bf2e1c6378d832b6e18ac19e404b804e023429e8041004e001468183db011a1c7c083858d07e21d0c4698c53107214c46828aa10eca0e4c652929300ce44fa013c027000a017c058804b0b1e54bc0a480250d360704b6c809f219609040af404b80ae2b6402581e70a7a324a058c05f000a4a9446988d111ba20e48d8882f109e2f441cf83a1017202c402b40b989ba2d9202fc005004e4a9446891b10a7a14ac69892971a41009e0028d0b273e0014013805f0e4a1d0c46e884f11a220bc8d888d310723b5c1cf80b181ce06643928cc9171a3ef490995231c1627249da405f804e2d9495288dd109e31344d78199285e46cc1d0839f2b6e164c0e486a308fa0b3c07382b31792017c7f18599061a0042013c05715b226bc62c8c8116ca160c1c492a51daa2374427804b03ca077ca1791b3073e56dc074847d05661e4c013404b80ae1c7c56c8c5907124ab201ec03d2c620a2a010c6990366055a008c01100420012008c0111a0d00862a58020802303146c980df0246008406e865901c202e400889891159004607080110042061c025812301be1964399803d0d4602c2070c0e10042015406f80dd0e822d5c1c3816481c300842998b89017300841ce80df017216dc00881870096015406e81390456038461688a906ea449a070c1bf2602111c7648dae8097048c01080df0172031402580dd178a1a445b18c7f037e1c6c0398c4a81bf048c062802106ea011c07080df2746323206fc02106ea00441ce81230726037c06d40e1873a048c010801107260dd406d80c51756037e02a81b5045204e488f40c58022392c639839d065a00841c980c501be04e41b940df81be03146cb40df9712037c347871900e6331206fc0210a86008400881bf0ef6045a062cb89065a0314310823901c20082062cd950da200866cc80f3004209f400880df018a03bc9524021804205640798d990dda337a010cd990246037c0ac80f3004204c46468bab1d4224546f1402181e63664010812301be34a462b8b75022a3a84695415981e6037c00880c5185d)))) (q (q (ReplayFast.packedGroup 6 0xac2848b3281bf00ac6d240c58b02167425e81a72929028e1d994332bfe1dac389870d19ee4d9a00dc06f01462da40628aa30dda006c1c18b528037051437680290036170c0df80df1daa25fc0ca8f4701c33d7c00840df8dda006c2e181bf1a7e3b52062c02b0332031461a83850dda2dba062cb690332006c2e181bf005603145c880df0e3e4a9476a88d311a2237441c91b1109e4b545bc8a45001605a45b240df818a2e44066c029028a1bb4036c66500d9031600d86c10b8606fc76a802b171a1bb469f40bb803e02ea00dc02b0052006c2a38bb2803702e400d86ed00521c5c5bb8b5900be3e2c5c880c38cca02ea00dc01b0052007405181450dda08b4112953317e22e440468b590d2213c40df82b11da9023600e8bf106e250da00dc02b1c96023427896b3023e006c5568b9914ba160ca608ba280370234b59811f2d5613c495288d310f60d9c01482250036435c08d8ba1037e043a046c08d014700ac5c6408d9c9600a43768b51171614e40018d3f1ade3b52040c22d0289017e2a081be809f1a6c152804f05510126a5a819e805701bc0248107005602342ee816d04fa017c38f8c7b145a343c3a188d311a223748d9942f107220bc427847d199a382cb3a8fc323524aec0e2811280bf01240b6805f018a314a02fd2a511ba213c46891b111a61a3c024810700561c5cb0b942f0d46164c7f180c5188e0e0495d889f059e0c34809404980be028c0248081062200ac34d8091199a3e8c66585f31d3a4a944698ca509fe2b8c46c879d111a030c00882d10af617045b48283133a330c35185a501975a148d140c3999a3e8c66585f30e761c540158ca51d3a1a6c04892a511b21e742c480cb01861a8c7f189bd2101032e2f9873b0e2a32940c487f727f21a8c061cdcb16d1028e040805f00923a7495288d3114600ac34d80c301460854301870110f627f4272404980561a6c02480c301024a94469887b00561c5cb598e4b14ba047c005949509c1030e2bb940d037d012602f802b0d36024404092a511a246c446c879d00921d943b085770af600440618de91a1e3e8c686873b0be6037c10680cd04ee394435193f908ca0c4406540df862208841139086819b164c01592a511b21e744698839041a09ac13b852d2c7626f2061c02b0d364a9446e884f11a246c446988391146487c95d91b30a0e164c16786a30c063f8c10a830d00d1012695288d300920e0410780291c962c8c38e85471b3d012695288d12362234c0158d0f1f46083c68690490e7617cc18885c10e2a046402490811a0a0e940084081862229d402f8d831f4636042f9802b0d36330439d92a511ba213c4698fe30d06425c5c380c3010259a468140c38be6283c015874100d22c5c113931d210e27fc9b64081941e0d940b1405f80be0204681802b00521a7c0618d7d0efe12ac0258cc08187017c0408d031c962c5c95288dd109e4b5466040819c9600a495288d12362020406181d10a6a4a5c58c40c3810215fc02f8029254a234c43d80c28103017c2d792a511a6392c014887b010237a4061c9a10a6a047c9844081805600a434f80c3163a252446b877f095615dc04040c38186160c01492a511a621ec4d08535023e52546c440c38b0600ac014869f0efe12ac4a4808180964a94469887b1342590c08f94951985017e09f878100560bdcb7896b280974a9446e884f2576440c8d9402b809600ac0b685fd2d56179c402894f0d2e29d4479402b81be1a3c066804b02da4a9446988a3065a17f43a080292d56179c1b282152da208bc4a791bf0c0e001c01581f101864464335873b0102202443080e10d46017a070d119254a23643ce83fd22361e2431b911481034a9446988a3237e23643ce880f065a091c12582d701024b0a06fc0cd009605b4b59811f1c962b142788c1f0b062974a608c2881bb15b400840cd821202e62a38028809702e408485c3009502e60668c25254a237442780b901be170c06e40df81be012c5f740df819a309495288dd109e0e7c02580c99872092406440cd81be03342e1810917aa037c06685c302122ae406f80cd0b864a9446e884f25aa037206fce4b07a2023206ec10917cd012e0258e4b019902e605c8b52809717f402540cd81ba033407080e9156a37a406f40e981c22ae495288dd109e56dc95288d3153e35bc3e940e1a54a237442788d301c203a410f8d6f041103a654e80e100524a944698c250bfa1c5c44f8bd50d1a4a9446e884f23664aec35182cf1f6a02ba070cd030b062f9c06fcc25060903760848c10819b14e401440b981720e7a062c5fd065a0234025c5470095024e1f285ed2a661a641128a3b1e8e024c15b40bb80da3852058c535001d011e5cc80470472370203acd0917164a746cf4033865a01d46d5402f8066069200cc02f003102b6b6482751df5027e4238845111a46c47f891b8800328b40008d9e810f0884951408185660ae41324077994e2ac2037c5410053003c0144061a6ae46e202fc8052652243422c40518622179cb558365265242aa026c36b05e60eaa024c70f0f1d011634c85ed028100a60258145044a17b4a9986ed0e8201140268613005204ac001819100921b54b488aef04f50126603822d044a286c00280410286251c295873f0b6e1c5418d927713564dfc0248077228d00a60258045028a) (q (ReplayFast.packedGroup 6 0x213c00580770622025434d93ab0e821e143b78069044200843358029004e0d9c4d0812f1dea064c1ec840f049a5b340224027a40a1642005c02b254a2354014871700161a3434d8ac1118a009c8aa400b805600f42f3802d00d24a9446a87170122002c057880518ca2b044a78241118a0adc0fd9154801700b401e80210052002c2a3802b254a234c38b9155113e33241c280df1f462d12016c03d0d2e019c01680a102b500b605c806900ce00f418880950dda1a5c95288d3111a0084015874122aa00b40088367240a590c4d0812f0b22318c2db811f1136459449c845b07d6240a016c03d06ce019c01e8311005a186ca90836c805b019c01e921900d2088418880950d2e008403c802d006217e4a0284d908ca15cc1e3827502de0d649078fe70ae901e601e9219023e01a41108311012a1bb4010802b0e8201e441b810b006a590c49c4079807a0084a9d881680ef00ac03c406781724a9446e884f003600ac033807700f304245688c13163e35ac685407780d200f403b802880cf02e434b8069007a00a42f394290aee019c03bd53300db089402b8ef480cf01a401e92a511a600840158717158202d444f86a32c862b4490d80ca80af00c40ca8c6480a71f34750814a807b00f41b8801b0052008402981450dda00f402b806d0102019c11285ed2a6600d44a18699081e13c407980111c9a001c11c87cd011a3b5403b838b17810166072805880ef006c84e807700f22d049668abe80ef2cac9668aba80cf007401e4057807a014c0a295330052059c02b8053028a0854010871f003636a459087430716234c46c881f0f3a053a02bc0530dda008460a403d80a61bb4010871f00ae2bfc033803d0f362fca01ec07700a6008402b8145042a1c7c0478d0d0bda1a64010801b007a1a446d4408f8042316c0818c9c80ef0334029406780ae014c37680210036019c001808f00ee2f2a047c2db1a1901de57f8ac317e63c1c61b406780ce30fc1718bf280cf0b6c16e8d3c80af014c0a282150042393437685ed2a6600a400d909d11a6236446e880f109e019c02b823904ce150403b8be9011e4b34adb88bb160224fc795408f80a61bb403380292a6605140108e4d0036015c11c85ed213a085446c880f04ce01dc6688547213a237442788d1236200845fa92e5019101de014814501c6001c19082cf0dda108c9a581950cca1d7c07d8fa9282215943d3924102ee049202bc0670036427446e884f00a61bb402b8077259a0b6c62e4077979a0b8c5de40678036014c0a282150dda00a495e8ecb00ce151c565801b213a2374427802100ee4b3456d8c5d216a325203bcacb179a01dc5de8a11178d019e02986ed0036051410a8ecb213a237442780578006019c629405380a600ac010801b047a015c01080d880a700ac63b40278a7231e2010c0210056023c013854700a5015e01586c480a7015c010802b011e009c0298a81015e02748aa80ee813b008402b80a300a6023c010802b004e14ac0df80571502090a029c0210056023c013854100ae008404781bf254a234c43d809d00a602bc06a839d1daa031402b8021011e027402980af0146035601581bf1faa4dba029c02b0d6a014c362409d804200ac04781bf1faa009c034809d26261acc32f82c32686517a04ec13f00ae008401580af26dd02662f9837880af008402b8099013a50bc34d81fb0056032c2ce8d9a819700ac6c5409d804200ac0478535004d0266010802b011e009c2f982d101d2026439c8413236902660158021011e3f54008802700ae096c34d85f3013a02646b280d50b4a1d0c48588d30d46223406540d580561c5c6eb8cd916665c5c172409980ae0a6c010808f013102760158021011e31da02bc0570042023c16880e9013a29d404c802b1faa004434d80270be6277c341826b08b61d0c4698839111a14e46a9889b0b4a035464340e98be60b0c12986bd13bd0276010802b011e009c20987390be646d204cc02b0162318c758405794ea0084015808f004e17cc4ef826b01321ce404e89490162015c0a992a511a620e47d380d59a0a46a466c40b18056232204ec08f00420264385802b0d8a17cc34d868308c611944ef82751fc654b43a085892b161e142d880d5013a29e204cc5f3011e277c161802100561164013408f8622023c01080b1013202bc08080e9020d042601582fa820f00ac7258bdf22aa551c6c540e98042023c04c80af0056392c278888901d1040608d8021013200ac04780af0be61cec95288d30e2e392c5ef810117b631e444f410180562f7c6b28d6c8133023c511865f0051023e05c869b016217cc39d8715097e4a94010808f037e02642f9873b0e2a136ca968119012a207204cc8d12362234c446802b0022318c2aa845b01324fe2047d52d0be61cec047871481331a8c72840958b82089c0344045889a44a2010c6990052051437680f912c2011404095330d3200a407c8145044a00d46a386ed00420b1c9c686bd0d763d1c05485f3210e045404a80351c6e0c840b99654812b00a4086818d0ac60c9406a876f013212b43a0801d0f09008601480812a661a6407c8145044a00d404a802112c2196c08a96910c9e10dc00e8145044a1bb400d82ff23f244ba079ca9d1ac659ac6b040ef805603a65608ed4818b00ac5ee8c1d01d20e2c0628c2681d3) (ReplayFast.packedGroup 6 0x31c098809f242e4c4c22d826b0356224c448884111f61bfc8c140c783de06143328b6d244a031c3668c9e833f065c2c6815b0b1e15dc03781a7033e02c402280ad0e3644d20d3cd03016a1c6c50481a59c9602320cfc58f0aee067c0d0c0b1012a011438d8072833f056c2c6858f032e024c0f79191141206320cdc58d02b61664049419780de06061c0809c813f045c0cb819b00de027c04889970a6202a204fc06f0336024c04e80910b324b540c0809e833701bc086803f813a055c08b8577008a024c0488125007e1c9c378957925aa02b405486a310923f8c41995c521ae02ba0cbc5e30e32056c2c6858f0162024c03784c30b321c9ca85830b0319064e725805e83233de44b3861c831b392c057410f812a0274171804480d7043c1b8806a821f040c098810f012a59b408b410f85362e4406f8719022e043c93f415982b203720c5cfdd0aa64002020c42d008106262178040830f109c020417b885201020bcc42b008101c6038804082ef100c020416d8a9e16420b5c54f072900462b7801082d315d4008416788c600420b2c1890021058e232801082c3157c008415f8b6600420aec5b50021056e2c4801082b3161c00841578b0a0042068c4d30021021e1898086818f031c068407d887201f20a2c4df0289028634d80a081ff015407f41558afe500a004c57f0011054e02a8a4e829f15fc4e1408b8d42022c4bb414ba5da155a0a2c1bf0af6050e0fd801081df086402240df81de14f406f4141a7f2045a09fc005024900866be8d031f720082015c02b20ba00f209cc18b002104d647a877480670c2c3958381113e23349409709048a20c494385a90b4e039c19a83e9235100060008032826300046d3412180020482097c001036104ae00082ac824b00041734123800204d2076c00101d9045e0008daa822b00045884113800229b2088c0011a35043e0008a34821b00046f9410b8002084a084c0011245041e0008dc28207000433a410180020c1a07dc00113ad03de000841481e700045dc40ef8002243a072c0012671038e000901881c300048f040df8002461a06cc00114710356000893c819b000454240cb8002299a064c001149903160008db48177000464440b98002375205bc001195d02d60008d34816300046c240af800231f2056c001183102a60008d8e813b00046884095800236b2049c0011b4102460008b24811f0004563408d8002317a040c001190501ee0008bb680f300046104077800230ea03ac00117ed01be0008cce80d300045f140678002313a030c00119a9017e0008bce80a70004650404d80022c0a025c00115e1011e0008b70808b00045c9403d80022e9a016c00116b900ae0008b668053000459a402780022e72010c0011659006e00089231ba5002e26680108003009c3768001004e1a6c010801b00561d0401480450ed6002c2e18e4b027607a492180470f0a0e4c7d3804b005a50bc8d980110b261a8c7f1852d044e01ec01e834d1a0a33642cb80b0809700a400085411c96008400d802b1db6334a023c02900021504725802100560dc402580471901012e02280270d361dac000802d002204fc11382210a5a164c48586a31e2a0f62016d2a511a6223443d800b008a1dac00089070b32130c08f806080174a940008021003600ac005804b004e0004010802b0536177469b8fa31a71002e46e884f004e000402685dd0016008400d802b1bee59a4675400b804e00042ee88d12362006c015802d24d23a840058c98805b006c0158ced261e00b2026c0010042006c015804b9bda331c7508e4b19250116014802b0002009c34d871727ae045c0df8045009a014c6638d310e3e4a941c088d3113e012c22887ac80a74a9400080270d36562c008859911e101360138001009a1a6cac580e0809b01140008027022e1a6c9eb81bf003600ac38b8def198e34c407b8072808b0ecc000403d8d36562c2c482a318a200c653180ac805b0b8c05b4027804e002c0158c77004e00840158da3007a009c000801b0056427475088dd109e56dc0518cac804f01bc018803d000200b45858383198e1d040318145080a54cc7af8027002100f60108c1517aa002c738801a806300040168b0b037e1d0403180210016006c0188ed500a633d2018c741000200b4031800b003600c40298ed4806300846d4402d800200b42c68021017605142f686992a6600a40408225012614fc05f80cf014a58cc0ee8031081e0442016c741000202ec95288dd109e1e1434c958b00223d7c5848074804f11947a38a3a8017392c000c03d06ce002c010803d005a1a642f686ed00d208941268001004e14fc0228adf01524a9446e884f00360d6402693ef00be002c01480010a721bb40168021003603cc76a405f927e052c4cc92bb1f86540c668404d807a0084016800b0d3217b412686ed00d2089400080270a7e01141ac800705fe006c0b58096808b033ca158c04804f0d943c1853f071a0eba000c021007a00b400586990bda54cc03482250dda000429f80bf01a65854026400180024a9446980290e2e009c02f889e804f002c3768ade800300b4010800b2a6600f403485ed1abe1bb410a92a511a246c446c879d11a6207c01484230ec2009c6c680011b51009e3b18021003633d40a787c727be3032005c02d0172006c01e92a511ba))) (q (ReplayFast.packedGroup 6 0xc6004801f003600c48c8801104fa02bc06f82e5009a035401940318012006c00f91910022177401880b5011a060450440318022067c049813b037605f409a401b8012007c8c88011002606fc00d8d0307020084466819f250e392c09d89050101007e34f806480371c6c0048013037e1b04008801b0302227c418889911ea02748e492db01ce024c02280af03c6484c7de95c505aa5b2c02d401b83021c6c0048013037e004444f809d11ea211c009809301b24b5494b80910152067ca3c804f0061004e3bf815713d5002604e80110026042c06f800923220114056889f108e266403740098162004c0228011003e000c06f810b0e361d9c420889f1062006c046800f016a002429a8d04803f000c06f810b0e36227c423801f00d201dc96a808e803f037c44f88471332481c02581e7198d004e008819f01f6004c01b869d000654cc0c2801f037e319c70f8195030600d40be81a70e364a84a928cc6806f4644008801301f6011401b889f0ece20c44238841003656dc056401b81f602dcae29389261a045a009c01b0e3646440648012803703ec00d80378022067c46b81be8037006c72580668037004444f8847032601144cc81a4802717b40c28063014e00dc0ca80c700690046008810701ca000c04980ad0bda25fc34680450036166401b816d002650a49a583e5013a4c0465a80ae806f17b40c28153014e327c9a5969109161b3200dc01101ca17b44bf81070036056c0c280a7032a00d609c81828037004407281070006030c009c00f000a02bc04e8125033a01ba008c0d900de00d40cc801b00261a343b18053006e02c4020813128aa0114038812501260e8479d8847109221140548839106646c40688083022e00fcae2872729ba02bc3ba86a30e7a0c442c98fe306520d8c00840838be64c4c519826b271202ba01bc053006a066400d9455002602c4110822700e204940498f3b0152034404185f326261acc01b828305863452041c7630332006ca2a81250742212441980b101263cec0548045022e5714b2180ae80e3055c46b40538036515404e40358036515404e8035031a0242027c73d01a20c4411383a7026604e408e40378be628ca01ac01b00261d843468763065a011406c80b10122051c0ad922128f204c4049818f015200c41108227006a1acc0748af6806b045c00091d106424d5a018c0d1006a057c0ae8030806b056c06e801102ce0594018401b80361a343b18113020600d404e806f006e0e4c029872b0bda2e441148083009e3a340d1826b27121e8c41d883300e259d201bc19b0205004e0099455006b0cec081401380de006c34687630162130c01a832d0726004c0898103013a17b40ce8b910452020c746804f034609ac9c487a31076210407382d5106623f401b807184ba098473c4013865a0e4c0094065aa66051a009c72b06161d7434687630026484c3b985a50d4601941359389107620cc45883350bc208c43128683022e4cdc80580a880cb1cac3b986a3242616942c9830b13be1a1c730870f0e124cdc2a88831066e414405440138e560c2c47a88f71072231c41993890bc20cd41359313270e045c99b85e30c4e04c40099176806b006c01a80650206066c0294065815e024c00780030efe04c41cc8949013d01060098e14806b027405783d31c96024200dc1ab0352170c347813101c61b043b080b1003616640b083d5241a194c08486c310f2053c8d880a90116045200dc1ab0d1e04c42f68909032202a406781ab0352170c34781310bda038c360868d0082019400d810901160fb40228117092e02bc659824d15221b3c98f803480cb03440d485c30d1e04c43b183c307ca0f040b48ec100de05f404280ae803706ac3478131045201040c880a90356033c0d485c30d1e04c4071868d1c2a006c03780d10d1e04c43b18e4f01ba05a41a3815b02fa4fbc042944d015d006e70a81a3008a0344360801b089619c200dc08b0e7212cca3682a90cfe436400d8edd05d6097c31f910c80830f540c880a901a206ac06780b10352170c34781310bda038c36087610d1a1d8c35186ab0d4a1b0c0908683022e09ac037816301161ce47748045096625749c98309034606b42d183771076218c43e81890082138c0388064835b43548af8ed905d6097c31f9108832302c40d48761098216740c883d509c6053c43d86c3287106460d581618d1e04c42f68908819f02c40d581a90b861a3c09885ed0d821d8434681ad0152033c72782f50d4606ba067c0a90b861a3c09886c10ec21a340b0816702c610ec2df80cf0322048452d81af987a053c77f810883231a3c09885ed01c61a3413b806f00fe02440c881bb026600d20d6c1ab0352170c347813101c61b0434681ad02c2058c3b7878504520d0a0d6c0d10b2606ac34781310bda038c360868d1c9e1a2417a806f0d4609ac0458ee906120ffc002809c835306ac0d4868f02621b04443806b012506ae360810683531b04083868f026217b43608229009e09ac037809d021e01147d887a3022e02bc759800e834f1be46be419b845216ba0cbc371000103be30180ef0159052e734817b211504d62bc85990702052c98a86fd0269031e04e80d9033e066c0cb8045018e040c08380950452434410595951d1a09dc0578943001d031e037809d0b1e02c40cd815b0ed6) (q (ReplayFast.packedGroup 6 0x150c5cd400f8022188412c8007001e000c4c18ea30016003400a9686801b568c7ca800d227d00560018ea30c4245048a4817b05024512008c0010022152c4c1401382f64502008c0010a86034c05f8009001e000c7518537002212ec8a2817902f644fca009140802300040018ea300aa1b4420f9141030e0fc489f400f8a960002006c1792289002e29b80008013152400040038006002407a800a80130004724800901b604ec99381d503710026004800ba64e3cba004c0010a6e000406b80bd017e00243a781750a922ff40058325000215240ba800f02e2150c724800507261c4c9f5948d1f0600348a3914108f200445538aa51556140c94d4011800e410483e8ff9046a1e32006c00f000a0e4c56989b515ad002e0008bfd02e21d3c72480c1017a110c8ef8c1b0832346438993eb076a05a400780050726451c8a191970aa63c4c003818b1f0208ec80f4009801e00141c9914880070dd4000c001001604dc00580110006024c000852b00121674054400980160044001800d000214ac90295870a821dd447e88fb109e227409f800b0022000c00680090216037c1d085cd016900460098107001203cc00840138002002417f80f3240a05fa008c00d0012042c06f91c901390036000800b001254cc2c780ff17ca301c29e86152679002e009800900160004295801f002203845a1800d001e0e4c010917523021a7c8ef8d1927f219ba008c0110017002c00a40118022003c00f801b000214ac054809101263be40574011803e003c037801b0702066413e80010a5602a40498045015e167494b86f106963f64185815111ea078c16a87a1107208cc1ab400d80220064000854100220004012801d0012003c1c9801f2db200840119067004a04f44fc8149005e163c0cc83fb09be0fac9b986e7002e05ec74b8ea31c5a3afc075910f02e600340a58e451d6e071c07e81f30f9604a200bc149005e00940cc84df002e3ae47e0917f225a443c0b9803b09f20acc0069005025a45e478c87cb03e5008e0078720804312cc08482d8803f14f4000401d822e000400e854102ed0076000852b01510066009800b80023b4c295853d029254bc2c794150382008c05e8bfd0136594400c8ec302d64da46ff800a80271504000401180de004400a8009000214ac04e80a90122265c0098093024a1bc2008c01b00de0004004810d020604c438c80df240a14f4008854100e60424076401b8012027200ac0150012027407280df02621c6489a8009000214f4095401581ca00240988719000201d40478fb90a7a01da008c0010a5600ac03d400b80160562004c4f1000300240008a5d2d66046c08f812e800302bc00a8045016201bc3958001003e006c01080f70262083c418830b066a08cc00891912a4a0cdc082833911ea484c0e68fbd0d521aac46288a501de1794056820f10160b7410c898104d251bc1ee8058802b005408b8009003600043608005124a191c1b8801d064628ec2cd80f8802b0004352806f0002007c00d8727002a125c02f808107061c6c566401580de007c00d8011005a009c1c180148043002400d8371014657fc09d83b3045a02cc05293c701120eaa00fc0df00120a6c0df401b808a02c4000800900425aacb59811f0442179c36080a10d36051400f801b005201ac2f980ab0d120a5402e40298022024c05484c11d163f2a00dc00901425aac1148131042a000400d927d022d007e352801f0242045c34080aa804302bc03780010052088424b811701d2000424b81170e5617cc00480a10616089c00280210e1a0c6c18f8d470822195470c86a31f7a23dc4198337029a2d82010c69b0002088411380210012004428f80a928660244172807f0286024a014c0af001200a40008031010e00cc351869b0be6007c0748143266e195438692a2806700c4004829b0042004406f80912e2601ba018c0290042024c01981bf001200440379713006100ce004888700021b04351809900de02a403f8031abfe0242014c009032e02ba010c71b0161007e35186a50281000604a8011003e008401480310656047c000802700f6055401e400180120014a2a96ab124a0c8c6338131061200a4ac3800100660d0a000c011022e000404080bb00be044447340338cbe132a018c095003e0084004800528aa00c44928057006608941168e36806702540108029037e0024a2a8011232200cc016807b007a27dc1c180468067025400f802100121e040188029037e0014a2a803300be040400084931dd900ce004878100620eb40038131005200cc08b812300023884a4980ba80671ad4004403180520024b59811f037e51540198d7d00ee01ec05c8031098204c401a84e4806700a40df800928aa00440198079018a00c48c889f70706018201ac87f114e388408b816f00a100ce00496b3023e00a40088155015100c6004800528aa00a4b59811f00da004406480cd02aa032a014ca5d0011008608d8008803f0dc4004401b8bce007a004c09d00de002406f801a803f0c44024811913fd0026725806f013a02bc00d81bf0702002409d939502fa382c41c8847021e0e7a00dc00900220682004c06f0062392c018800f0036002400f91910022037c08680211ff614d401440218012007c8c8801b0062043400880df1eda00cc0108531018900ce26189a31f95) (ReplayFast.packedGroup 3 0x106ea000409380010a9600440f080010016003401c898300063a8c002800f0022001c00a8009227e005c04b8f75197e451410e801280130004005800d0072260c0018ea30012061c0bc9141228a452403e9117062a0c7c85040158002001c01c80031d4600140048ef7002e44fc0c38179228245142408f75097603c400a4017800200e45c880090966000c7518005228a05ec8a491411a32500465f92c8802b3d2c88f804321750036000898300063a8c00a91410a6e003200ac00100220964003898300063a8c002800f0012061c0bd914522924b7c04b85370002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40236 : (runProg 6 (evenMask 217) (s40236,get4 s40236 0) p40236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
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
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h80 h84 h90 h93 h94 h102 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40236 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R Z7254 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4486,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,Z5251,Z1770,Z1770⟩,⟨(R Z2581 u52 52),Z6029,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z194,Z3713,(R (R Z7446 u28 28) u80 80),Z194⟩,⟨Z1079,Z4666,Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z5467,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2764 117),(R Z6808 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z3903 u84 84),Z7609,(R u1 Z395 1)⟩,⟨(R Z1231 u84 84),Z4988,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2204,Z5596,Z2204,Z2204⟩,⟨(R u57 Z2945 57),Z6900,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z609,Z4214,(R (R Z7794 u31 31) u52 52),Z609⟩,⟨(R u62 Z1504 62),(R Z5129 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2364 62),(R (R Z5712 u38 38) u102 102),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3305 126),(R Z7058 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3531,(R (R Z7298 u31 31) u80 80),(R u65 Z23 65)⟩,⟨(R u90 Z895 90),(R (R Z4529 u38 38) u102 102),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1817,Z5275,Z1817,Z1817⟩,⟨Z2613,Z6731,Z2613,Z2613⟩⟩,⟨⟨Z294,Z3775,(R (R Z7472 u52 52) u80 80),Z294⟩,⟨Z1121,(R Z4908 u84 84),Z1121,Z1121⟩,⟨(R Z2053 u38 38),Z5506,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z2816 126),(R Z6837 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z447,Z4074,(R Z7689 u28 28),Z447⟩,⟨(R u90 Z1328 90),(R (R Z5007 u38 38) u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2233,Z5619,Z2233,Z2233⟩,⟨(R u57 Z3020 57),(R Z6932 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z657,(R (R Z4328 u38 38) u102 102),Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5158 u84 84),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u63 Z2409 63),(R (R Z5736 u38 38) u102 102),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3339,(R Z7098 u31 31),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R (R Z7353 u28 28) u31 31),(R u1 Z40 1)⟩,⟨Z935,Z4567,Z935,Z935⟩,⟨(R u108 Z1853 108),Z5305,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2651,Z6753,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z3829,(R Z7528 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z4931,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2878,Z6856,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z481 76),Z4115,(R (R Z7734 u28 28) u31 31),(R u76 Z481 76)⟩,⟨Z1369,Z5039,Z1369,Z1369⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5650,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3071,(R Z6973 u31 31),Z3071,Z3071⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4374 u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z5211 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2453 u127 127),Z5774,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3386,(R Z7140 u31 31),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3651,(R Z7404 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z4611,Z976,Z976⟩,⟨(R u117 Z1909 117),(R (R Z5443 u38 38) u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2700,(R Z6779 u80 80),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z339 7),Z3868,(R Z7579 u31 31),(R u7 Z339 7)⟩,⟨Z1199,(R Z4967 u93 93),Z1199,Z1199⟩,⟨Z2154,(R Z5561 u93 93),Z2154,Z2154⟩,⟨Z2917,Z6882,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z523 76),(R Z4168 u84 84),(R (R Z7761 u28 28) u52 52),(R u76 Z523 76)⟩,⟨Z1392,(R (R (R Z5091 u38 38) u84 84) u102 102),Z1392,Z1392⟩,⟨Z2326,Z5674,Z2326,Z2326⟩,⟨(R u62 Z3191 62),Z7011,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z762,(R (R Z4427 u38 38) u102 102),Z762,Z762⟩,⟨(R Z1735 u38 38),(R Z5232 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2507,Z5821,Z2507,Z2507⟩,⟨Z3445,(R (R Z7192 u28 28) u80 80),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3506,(R (R Z7263 u31 31) u52 52),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),Z4506,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5256,Z1788,Z1788⟩,⟨Z2589,(R Z6497 u31 31),Z2589,Z2589⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3722,(R (R Z7453 u31 31) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1097,Z4676,Z1097,Z1097⟩,⟨(R u71 Z2018 71),Z5479,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6813,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),Z3939,Z7624,(R u1 Z402 1)⟩,⟨Z1235,Z4993,Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R (R Z5601 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z2955 121),(R Z6917 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,Z4224,Z7803,Z629⟩,⟨(R u62 Z1516 62),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2384 126),(R (R Z5718 u38 38) u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3318,Z7063,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,(R Z7311 u31 31),(R u65 Z28 65)⟩,⟨(R u90 Z908 90),(R (R Z4534 u38 38) u102 102),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1825,Z5282,Z1825,Z1825⟩,⟨Z2632,Z6737,Z2632,Z2632⟩⟩,⟨⟨(R Z298 u102 102),Z3783,(R Z7492 u31 31),(R Z298 u102 102)⟩,⟨(R Z1127 u94 94),(R Z4913 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2064,(R Z5513 u93 93),Z2064,Z2064⟩,⟨(R u63 Z2833 63),(R Z6842 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R (R Z463 u12 12) u26 26),Z4083,(R (R Z7695 u28 28) u52 52),(R (R Z463 u12 12) u26 26)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5015,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u108 Z2271 108),Z5626,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6937 u31 31) u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z666,Z4340,Z666,Z666⟩,⟨Z1650,(R Z5165 u84 84),Z1650,Z1650⟩,⟨(R u63 Z2417 63),(R (R Z5744 u38 38) u102 102),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3353,(R Z7105 u52 52),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R (R Z7360 u28 28) u52 52),(R u65 Z62 65)⟩,⟨Z942,Z4582,Z942,Z942⟩,⟨Z1857,(R Z5422 u93 93),Z1857,Z1857⟩,⟨Z2659,Z6757,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),Z3837,(R (R Z7537 u31 31) u52 52),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z4952 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6861 u52 52),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4144 u84 84),(R (R (R Z7739 u28 28) u31 31) u52 52),(R u90 Z485 90)⟩,⟨Z1376,Z5045,Z1376,Z1376⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5656 u38 38) u102 102),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3102,(R Z6990 u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z714 7),(R Z4386 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z5216,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z5791,Z2463,Z2463⟩,⟨Z3413,Z7147,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3663,(R (R Z7413 u28 28) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),Z4623,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1977,Z5448,Z1977,Z1977⟩,⟨Z2709,(R (R Z6784 u31 31) u80 80),Z2709,Z2709⟩⟩,⟨⟨(R u7 Z343 7),Z3876,(R (R Z7588 u28 28) u31 31),(R u7 Z343 7)⟩,⟨Z1205,(R Z4972 u93 93),Z1205,Z1205⟩,⟨Z2161,(R Z5570 u93 93),Z2161,Z2161⟩,⟨Z2923,Z6887,Z2923,Z2923⟩⟩,⟨⟨Z545,(R Z4182 u84 84),(R (R Z7768 u28 28) u52 52),Z545⟩,⟨(R u90 Z1424 90),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2336,Z5682,Z2336,Z2336⟩,⟨(R u126 Z3201 126),Z7019,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z778,Z4439,Z778,Z778⟩,⟨Z1752,Z5237,Z1752,Z1752⟩,⟨(R u57 Z2522 57),Z5830,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3452,Z7208,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3515,Z7273,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z4518 u38 38) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,(R (R Z5261 u38 38) u102 102),Z1794,Z1794⟩,⟨Z2599,Z6713,Z2599,Z2599⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3739,(R (R Z7458 u31 31) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1101,Z4698,Z1101,Z1101⟩,⟨(R u71 Z2023 71),Z5486,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2787 62),Z6822,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4051 u84 84),(R Z7633 u28 28),(R u65 Z422 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4997,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2220 108),(R (R Z5606 u38 38) u102 102),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z2962 121),(R Z6922 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z647,Z4247,(R Z7815 u52 52),Z647⟩,⟨(R Z1600 u93 93),(R (R (R Z5145 u38 38) u84 84) u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2396 u102 102),(R (R Z5725 u38 38) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3322,(R (R Z7073 u31 31) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,Z7332,(R u65 Z32 65)⟩,⟨Z917,(R (R Z4543 u38 38) u102 102),Z917,Z917⟩,⟨Z1845,Z5289,Z1845,Z1845⟩,⟨Z2642,Z6741,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z314 7),Z3811,(R Z7512 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z4922,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,(R (R (R Z5521 u38 38) u93 93) u102 102),Z2076,Z2076⟩,⟨(R Z2848 u53 53),(R Z6847 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u76 Z470 76),Z4092,Z7705,(R u76 Z470 76)⟩,⟨Z1361,Z5022,Z1361,Z1361⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5632,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u57 Z3034 57),Z6954,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z683,Z4347,Z683,Z683⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5170 u84 84),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2431,Z5754,Z2431,Z2431⟩,⟨Z3372,Z7121,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z7372,(R u65 Z66 65)⟩,⟨Z961,Z4591,Z961,Z961⟩,⟨(R u108 Z1861 108),Z5431,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2663,(R Z6764 u80 80),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z331 71),Z3858,Z7549,(R u71 Z331 71)⟩,⟨Z1183,Z4956,Z1183,Z1183⟩,⟨(R u121 Z2119 121),(R Z5544 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2908,Z6866,Z2908,Z2908⟩⟩,⟨⟨Z509,(R Z4151 u84 84),(R Z7745 u28 28),Z509⟩,⟨Z1384,(R Z5060 u84 84),Z1384,Z1384⟩,⟨Z2308,(R (R Z5661 u38 38) u102 102),Z2308,Z2308⟩,⟨(R u108 Z3107 108),(R Z6998 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4411 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5222 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2481 108),Z5797,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3422,Z7155,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z160,Z3690,(R (R Z7421 u52 52) u80 80),Z160⟩,⟨(R Z1046 u53 53),Z4643,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1987 7),(R (R Z5455 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2717 u84 84),(R Z6788 u80 80),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z364 71),Z3880,(R Z7592 u28 28),(R u71 Z364 71)⟩,⟨Z1212,(R Z4977 u93 93),Z1212,Z1212⟩,⟨(R u108 Z2173 108),(R Z5584 u93 93),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2927,(R Z6891 u28 28),Z2927,Z2927⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4195,(R (R Z7774 u31 31) u52 52),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5113 u84 84) u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2345 u125 125),Z5688,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7029 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z811,Z4463,Z811,Z811⟩,⟨(R Z1759 u102 102),Z5241,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2542 121),Z5841,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3470,Z7222,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R Z7293 u80 80),(R u65 Z19 65)⟩,⟨Z877,(R (R Z4525 u38 38) u102 102),Z877,Z877⟩,⟨Z1813,(R (R Z5266 u38 38) u102 102),Z1813,Z1813⟩,⟨(R Z2608 u122 122),Z6723,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R Z270 u38 38),Z3759,(R Z7463 u80 80),(R Z270 u38 38)⟩,⟨Z1108,Z4724,Z1108,Z1108⟩,⟨Z2038,Z5496,Z2038,Z2038⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6831,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4064,(R (R Z7650 u28 28) u52 52),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R Z5003 u38 38) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2224 108),Z5614,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6926,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z652,Z4322,(R Z7848 u52 52),Z652⟩,⟨(R Z1604 u127 127),(R Z5151 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2404 63),(R (R Z5730 u38 38) u102 102),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3328,(R Z7086 u31 31),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7340,(R u1 Z36 1)⟩,⟨Z926,(R (R Z4548 u38 38) u102 102),Z926,Z926⟩,⟨(R u108 Z1849 108),Z5295,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2646,Z6747,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z318 71),Z3824,(R Z7520 u52 52),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R Z4926 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2080 u102 102),(R Z5525 u93 93),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2858,(R Z6851 u31 31),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z477 76),Z4100,Z7715,(R u76 Z477 76)⟩,⟨(R Z1365 u28 28),Z5030,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2279 108),Z5640,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u121 Z3058 121),Z6965,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4359,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1666 1),(R Z5190 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2449,Z5762,Z2449,Z2449⟩,⟨Z3380,(R Z7132 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R Z7390 u52 52),(R u65 Z70 65)⟩,⟨(R Z968 u84 84),Z4599,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1867,Z5437,Z1867,Z1867⟩,⟨Z2694,Z6771,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z335 7),Z3862,Z7560,(R u7 Z335 7)⟩,⟨Z1191,Z4960,Z1191,Z1191⟩,⟨(R u121 Z2126 121),(R Z5553 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2912,Z6875,Z2912,Z2912⟩⟩,⟨⟨(R Z517 u12 12),(R Z4162 u84 84),(R Z7751 u28 28),(R Z517 u12 12)⟩,⟨Z1388,(R Z5066 u84 84),Z1388,Z1388⟩,⟨(R Z2319 u61 61),Z5669,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u108 Z3117 108),(R Z7003 u31 31),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z749 71),Z4423,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1720,(R Z5227 u93 93),Z1720,Z1720⟩,⟨Z2488,Z5809,Z2488,Z2488⟩,⟨Z3428,(R Z7165 u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3707,(R Z7439 u80 80),(R Z166 u12 12)⟩,⟨(R u117 Z1062 117),Z4654,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1995 7),(R (R Z5459 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2755 117),(R Z6797 u31 31),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R Z386 u80 80),Z3884,(R Z7602 u31 31),(R Z386 u80 80)⟩,⟨Z1224,Z4983,Z1224,Z1224⟩,⟨(R Z2187 u122 122),Z5590,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2936 57),Z6895,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4208,(R Z7782 u31 31),(R u108 (R u76 Z592 76) 108)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5121 u84 84),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u62 Z2351 62),Z5705,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3301 126),Z7048,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4474,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u102 102),(R (R Z5247 u38 38) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5855,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3475,(R (R Z7248 u28 28) u31 31),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R (R Z7255 u28 28) u52 52),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4490,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z5252,Z1773,Z1773⟩,⟨(R Z2582 u52 52),Z6281,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3716,(R (R Z7448 u28 28) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1080,Z4667,Z1080,Z1080⟩,⟨(R u71 Z2012 71),Z5471,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6809 u31 31),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u1 Z396 1),Z3923,Z7613,(R u1 Z396 1)⟩,⟨Z1232,Z4989,Z1232,Z1232⟩,⟨Z2207,(R (R Z5598 u38 38) u102 102),Z2207,Z2207⟩,⟨(R u57 Z2946 57),Z6901,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z615,Z4218,(R Z7795 u31 31),Z615⟩,⟨(R u62 Z1509 62),(R Z5131 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2367 62),(R (R Z5714 u38 38) u102 102),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3306 126),(R Z7059 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3533,(R Z7299 u80 80),(R u65 Z25 65)⟩,⟨Z897,(R (R Z4530 u38 38) u102 102),Z897,Z897⟩,⟨Z1818,Z5277,Z1818,Z1818⟩,⟨Z2625,Z6732,Z2625,Z2625⟩⟩,⟨⟨(R Z295 u102 102),Z3776,(R (R Z7481 u52 52) u80 80),(R Z295 u102 102)⟩,⟨(R Z1123 u94 94),(R (R (R Z4910 u38 38) u84 84) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2054 u38 38),(R Z5509 u93 93),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2825,(R (R Z6839 u28 28) u31 31),Z2825,Z2825⟩⟩,⟨⟨Z458,(R (R Z4079 u38 38) u102 102),(R Z7690 u28 28),Z458⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5009 u38 38) u102 102),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2241,Z5622,Z2241,Z2241⟩,⟨(R u57 Z3021 57),(R Z6933 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z658,Z4334,Z658,Z658⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5159 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2411 63),(R (R Z5738 u38 38) u102 102),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3341,Z7099,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R Z7356 u28 28),(R u1 Z41 1)⟩,⟨Z938,Z4568,Z938,Z938⟩,⟨Z1854,Z5310,Z1854,Z1854⟩,⟨Z2655,(R Z6754 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),Z3830,(R (R Z7529 u28 28) u52 52),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z4932,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R (R (R Z5533 u38 38) u93 93) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2881,Z6857,Z2881,Z2881⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4132 u84 84),(R (R Z7735 u28 28) u31 31),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1372,Z5040,Z1372,Z1372⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z5653 u38 38) u102 102),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6976,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z705,(R (R (R Z4377 u38 38) u93 93) u102 102),Z705,Z705⟩,⟨(R u65 Z1692 65),Z5212,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z5777,Z2454,Z2454⟩,⟨Z3388,(R Z7142 u31 31),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3654,(R Z7406 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z4614,Z982,Z982⟩,⟨(R u117 Z1911 117),Z5444,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2703,(R Z6780 u80 80),Z2703,Z2703⟩⟩,⟨⟨(R u7 Z340 7),Z3873,Z7581,(R u7 Z340 7)⟩,⟨Z1200,(R (R (R Z4968 u38 38) u93 93) u102 102),Z1200,Z1200⟩,⟨(R Z2157 u44 44),(R Z5563 u93 93),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2920,Z6884,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z526 76),(R Z4172 u84 84),(R Z7762 u28 28),(R u76 Z526 76)⟩,⟨Z1393,(R Z5094 u84 84),Z1393,Z1393⟩,⟨Z2330,Z5678,Z2330,Z2330⟩,⟨(R u62 Z3192 62),(R Z7014 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z768,(R (R Z4428 u38 38) u102 102),Z768,Z768⟩,⟨Z1736,(R Z5233 u93 93),Z1736,Z1736⟩,⟨(R u57 Z2509 57),Z5823,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3446,(R (R Z7193 u31 31) u80 80),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3509,Z7265,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z4514 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R (R Z5258 u38 38) u102 102),Z1790,Z1790⟩,⟨Z2590,(R (R Z6533 u28 28) u31 31),Z2590,Z2590⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3733,(R (R Z7454 u31 31) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1098,Z4683,Z1098,Z1098⟩,⟨(R u71 Z2019 71),Z5481,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6815,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z3947,(R Z7625 u52 52),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z4994,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2213 u44 44),(R (R Z5602 u38 38) u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z2956 121),Z6918,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z632,Z4227,Z7809,Z632⟩,⟨(R u62 Z1520 62),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2386 126),(R (R Z5719 u38 38) u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3319,(R Z7068 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R Z7322 u28 28),(R u65 Z29 65)⟩,⟨Z909,(R (R Z4535 u38 38) u102 102),Z909,Z909⟩,⟨Z1831,Z5283,Z1831,Z1831⟩,⟨(R Z2635 u52 52),(R Z6738 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z302 7),Z3784,Z7494,(R u7 Z302 7)⟩,⟨(R Z1128 u94 94),(R Z4914 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2073,(R Z5514 u93 93),Z2073,Z2073⟩,⟨(R u63 Z2834 63),(R Z6843 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4086,(R Z7696 u28 28),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5018,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5627,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6938 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z667,Z4342,Z667,Z667⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5166 u84 84),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u63 Z2418 63),(R (R Z5745 u38 38) u102 102),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3355,Z7106,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R Z7364 u31 31),(R u65 Z63 65)⟩,⟨Z943,Z4583,Z943,Z943⟩,⟨(R u108 Z1858 108),(R Z5423 u93 93),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2660,Z6759,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z328 71),Z3840,Z7539,(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z4953,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6862,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4146 u38 38) u84 84) u102 102),(R (R Z7740 u28 28) u31 31),(R u90 Z486 90)⟩,⟨Z1377,Z5054,Z1377,Z1377⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z5657 u38 38) u102 102),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u108 Z3103 108),(R (R Z6992 u28 28) u31 31),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4391 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z5217,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5793,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3415,Z7149,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3665,(R Z7415 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z4627,Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z5451,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2714 u84 84),(R Z6785 u80 80),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z344 7),Z3877,(R Z7589 u28 28),(R u7 Z344 7)⟩,⟨Z1206,(R Z4973 u93 93),Z1206,Z1206⟩,⟨(R Z2162 u44 44),(R Z5572 u93 93),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2924,Z6888,Z2924,Z2924⟩⟩,⟨⟨(R u76 Z574 76),(R Z4183 u84 84),(R Z7769 u31 31),(R u76 Z574 76)⟩,⟨(R u76 Z1426 76),(R (R Z5107 u84 84) u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2339,Z5684,Z2339,Z2339⟩,⟨(R u126 Z3202 126),(R Z7020 u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z779 u12 12),Z4442,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1753,Z5238,Z1753,Z1753⟩,⟨(R u121 Z2535 121),Z5835,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3456,Z7210,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3517,Z7275,(R u1 Z16 1)⟩,⟨Z859,(R (R Z4519 u38 38) u102 102),Z859,Z859⟩,⟨Z1799,(R (R Z5262 u38 38) u102 102),Z1799,Z1799⟩,⟨Z2602,Z6715,Z2602,Z2602⟩⟩,⟨⟨Z247,Z3741,(R (R (R Z7459 u31 31) u52 52) u80 80),Z247⟩,⟨Z1102,Z4700,Z1102,Z1102⟩,⟨Z2030,Z5488,Z2030,Z2030⟩,⟨(R u62 Z2790 62),Z6824,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4055,(R (R Z7643 u28 28) u31 31),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4999,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2221 108),Z5608,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z2963 121),(R Z6923 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4315 u93 93),(R Z7825 u52 52),(R Z649 u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5146 u38 38) u84 84) u102 102),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2401,(R (R Z5726 u38 38) u102 102),Z2401,Z2401⟩,⟨Z3323,(R Z7074 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3575,(R Z7333 u28 28),(R u65 Z33 65)⟩,⟨Z919,(R (R Z4544 u38 38) u102 102),Z919,Z919⟩,⟨(R u108 Z1846 108),Z5290,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2643,Z6743,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z315 7),Z3817,(R Z7513 u31 31),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z4923 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u102 102),(R Z5522 u93 93),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u117 Z2852 117),(R Z6848 u31 31),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u90 Z472 90),Z4094,Z7707,(R u90 Z472 90)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5023,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u108 Z2276 108),Z5633,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u121 Z3046 121),(R Z6961 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z685,Z4348,Z685,Z685⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5172 u84 84),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2438,Z5755,Z2438,Z2438⟩,⟨Z3373,(R Z7126 u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R Z7375 u52 52),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),Z4594,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1862 108),(R (R Z5432 u38 38) u102 102),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2664,Z6766,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z332 71),Z3859,(R Z7550 u52 52),(R u71 Z332 71)⟩,⟨Z1184,Z4957,Z1184,Z1184⟩,⟨(R u121 Z2121 121),(R Z5545 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2909,(R Z6867 u52 52),Z2909,Z2909⟩⟩,⟨⟨Z512,(R Z4152 u84 84),(R (R Z7746 u28 28) u52 52),Z512⟩,⟨Z1385,(R (R (R Z5062 u38 38) u84 84) u102 102),Z1385,Z1385⟩,⟨Z2310,Z5664,Z2310,Z2310⟩,⟨(R u108 Z3114 108),(R (R Z6999 u28 28) u52 52),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4415 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R Z5223 u93 93),Z1706,Z1706⟩,⟨Z2482,Z5799,Z2482,Z2482⟩,⟨Z3424,(R Z7156 u52 52),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3691,(R (R Z7434 u28 28) u80 80),(R Z162 u12 12)⟩,⟨(R Z1049 u53 53),Z4649,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1990 7),(R (R Z5456 u38 38) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2718 u84 84),(R Z6790 u80 80),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u71 Z366 71),Z3881,(R Z7594 u28 28),(R u71 Z366 71)⟩,⟨Z1217,Z4979,Z1217,Z1217⟩,⟨(R u108 Z2175 108),(R (R Z5587 u38 38) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2928,(R Z6892 u31 31),Z2928,Z2928⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4199 u93 93),(R Z7777 u31 31),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u90 Z1433 90),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2346 u125 125),Z5691,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7036 u52 52),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4470 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u102 102),Z5242,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5845,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3471,(R Z7238 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7294 u80 80),(R u65 Z20 65)⟩,⟨(R Z885 u26 26),(R (R Z4526 u38 38) u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1814,Z5270,Z1814,Z1814⟩,⟨(R Z2610 u122 122),Z6724,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z284,Z3760,(R (R Z7466 u52 52) u80 80),Z284⟩,⟨Z1114,(R Z4904 u84 84),Z1114,Z1114⟩,⟨Z2047,Z5497,Z2047,Z2047⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6832,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4067 u93 93),(R Z7651 u28 28),(R u65 Z431 65)⟩,⟨(R u90 Z1316 90),(R (R Z5004 u38 38) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2226,Z5615,Z2226,Z2226⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6927,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z653,Z4323,(R Z7852 u52 52),Z653⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5152 u84 84),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2406,(R (R Z5732 u38 38) u102 102),Z2406,Z2406⟩,⟨Z3333,Z7088,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,(R Z7341 u52 52),(R u1 Z37 1)⟩,⟨Z928,Z4554,Z928,Z928⟩,⟨Z1850,Z5296,Z1850,Z1850⟩,⟨Z2647,(R Z6749 u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z319 71),Z3825,(R (R Z7522 u28 28) u31 31),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z4927,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2081,(R Z5526 u93 93),Z2081,Z2081⟩,⟨(R u117 Z2863 117),(R Z6853 u31 31),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4111,(R Z7716 u52 52),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5031,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u108 Z2280 108),Z5641,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u121 Z3059 121),Z6966,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4360,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),(R Z5208 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2450 u127 127),Z5763,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3382,(R Z7137 u31 31),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,Z7396,(R u65 Z71 65)⟩,⟨Z969,Z4600,Z969,Z969⟩,⟨Z1871,Z5438,Z1871,Z1871⟩,⟨Z2695,Z6772,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z336 7),Z3863,(R Z7564 u52 52),(R u7 Z336 7)⟩,⟨Z1193,Z4963,Z1193,Z1193⟩,⟨(R u121 Z2128 121),(R Z5557 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2913,(R Z6876 u52 52),Z2913,Z2913⟩⟩,⟨⟨(R Z518 u12 12),(R Z4163 u84 84),(R (R Z7752 u28 28) u52 52),(R Z518 u12 12)⟩,⟨Z1389,(R Z5068 u84 84),Z1389,Z1389⟩,⟨(R Z2320 u61 61),Z5670,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3119 u122 122),(R Z7004 u31 31),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z751 71),Z4424,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R Z5228 u93 93),Z1726,Z1726⟩,⟨(R u108 Z2491 108),Z5817,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3430,(R Z7170 u52 52),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3708,(R (R Z7442 u52 52) u80 80),(R u76 Z182 76)⟩,⟨(R Z1070 u93 93),Z4656,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1996 7),(R (R Z5461 u38 38) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2757 117),Z6799,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z387,Z3885,(R (R Z7603 u31 31) u52 52),Z387⟩,⟨Z1228,Z4984,Z1228,Z1228⟩,⟨Z2189,Z5591,Z2189,Z2189⟩,⟨(R u57 Z2939 57),Z6896,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z4209 u38 38) u102 102),(R Z7788 u31 31),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5125 u84 84),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u62 Z2354 62),(R (R Z5709 u38 38) u102 102),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3302 126),Z7050,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z825 1),Z4477,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z5248,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5860,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,(R Z7249 u28 28),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3503,(R Z7260 u31 31),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4494,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,Z5253,Z1779,Z1779⟩,⟨(R Z2584 u52 52),(R Z6409 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3718,(R (R Z7450 u28 28) u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z4668,Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z5474,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6810,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z3927,Z7615,(R u1 Z398 1)⟩,⟨(R Z1233 u84 84),(R (R Z4991 u38 38) u102 102),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2209,(R (R Z5599 u38 38) u102 102),Z2209,Z2209⟩,⟨(R u57 Z2947 57),(R Z6908 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z620,Z4219,Z7800,Z620⟩,⟨(R u62 Z1510 62),(R Z5136 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2377 126),(R (R Z5715 u38 38) u102 102),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3315 u127 127),Z7060,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3534,(R Z7300 u80 80),(R u65 Z26 65)⟩,⟨(R u90 Z899 90),(R (R Z4531 u38 38) u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1819,Z5278,Z1819,Z1819⟩,⟨Z2626,(R Z6733 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z296 u102 102),Z3778,(R (R Z7488 u52 52) u80 80),(R Z296 u102 102)⟩,⟨(R Z1124 u94 94),(R Z4911 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2055,(R (R (R Z5510 u38 38) u93 93) u102 102),Z2055,Z2055⟩,⟨(R u63 Z2830 63),(R Z6840 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4080 u38 38) u102 102),(R Z7692 u28 28),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5010 u38 38) u102 102),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 Z2269 108),Z5623,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3022 57),(R Z6935 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z663,Z4335,Z663,Z663⟩,⟨Z1637,(R Z5160 u84 84),Z1637,Z1637⟩,⟨(R u63 Z2413 63),(R (R Z5740 u38 38) u102 102),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3351,Z7100,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R Z7357 u28 28),(R u1 Z42 1)⟩,⟨Z940,Z4570,Z940,Z940⟩,⟨(R u108 Z1855 108),(R Z5419 u93 93),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2656,(R Z6755 u31 31),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z325 71),Z3833,(R Z7531 u31 31),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z4934,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2091 57),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2882,Z6858,Z2882,Z2882⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4135 u84 84) u93 93),(R (R Z7736 u28 28) u31 31),(R u90 Z483 90)⟩,⟨Z1373,Z5042,Z1373,Z1373⟩,⟨(R u108 Z2285 108),(R (R Z5654 u38 38) u102 102),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6984,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5214,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2456,Z5789,Z2456,Z2456⟩,⟨Z3390,(R (R Z7143 u31 31) u52 52),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3656,(R (R Z7409 u52 52) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),Z4615,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u117 Z1914 117),Z5445,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2704,(R Z6782 u80 80),Z2704,Z2704⟩⟩,⟨⟨(R u7 Z341 7),Z3874,Z7583,(R u7 Z341 7)⟩,⟨Z1202,(R Z4969 u93 93),Z1202,Z1202⟩,⟨(R Z2159 u44 44),(R Z5564 u93 93),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2921,Z6885,Z2921,Z2921⟩⟩,⟨⟨(R u76 Z529 76),(R Z4178 u84 84),(R (R Z7766 u28 28) u52 52),(R u76 Z529 76)⟩,⟨(R u90 Z1421 90),(R Z5096 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2332,Z5680,Z2332,Z2332⟩,⟨(R u62 Z3193 62),Z7016,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z772,Z4431,Z772,Z772⟩,⟨Z1741,Z5235,Z1741,Z1741⟩,⟨(R u57 Z2515 57),Z5826,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3449,(R Z7195 u80 80),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3510,Z7267,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R Z4515 u38 38) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R (R Z5259 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2596,(R Z6577 u31 31),Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3735,(R (R Z7455 u31 31) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1099,Z4687,Z1099,Z1099⟩,⟨(R u71 Z2021 71),Z5482,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2772,(R Z6816 u52 52),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z418 65),Z3963,Z7626,(R u65 Z418 65)⟩,⟨(R u57 Z1250 57),Z4995,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2216 108),(R (R Z5603 u38 38) u102 102),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z2957 121),Z6919,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z638,Z4231,(R Z7810 u52 52),Z638⟩,⟨Z1584,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1584,Z1584⟩,⟨(R u126 Z2390 126),(R (R Z5722 u38 38) u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3320,(R Z7069 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R Z7323 u31 31),(R u65 Z30 65)⟩,⟨(R u90 Z910 90),(R (R Z4541 u38 38) u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5285,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2637 u52 52),(R Z6739 u31 31),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3787,Z7496,(R u7 Z305 7)⟩,⟨Z1129,(R Z4915 u84 84),Z1129,Z1129⟩,⟨Z2074,(R Z5515 u93 93),Z2074,Z2074⟩,⟨(R u63 Z2842 63),(R Z6845 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4087,(R Z7700 u31 31),(R (R Z466 u12 12) u26 26)⟩,⟨Z1341,Z5019,Z1341,Z1341⟩,⟨(R u108 Z2273 108),Z5629,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3032 57),(R Z6939 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z676,Z4343,Z676,Z676⟩,⟨(R Z1654 u94 94),(R Z5167 u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2423,(R (R Z5750 u38 38) u102 102),Z2423,Z2423⟩,⟨Z3357,Z7111,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R Z7365 u31 31),(R u65 Z64 65)⟩,⟨Z954,Z4584,Z954,Z954⟩,⟨(R u108 Z1859 108),(R Z5425 u93 93),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2661,Z6761,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z329 71),Z3841,Z7541,(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z4954,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),(R (R (R Z5539 u38 38) u93 93) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6863,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z493,(R (R (R Z4147 u38 38) u84 84) u102 102),(R Z7741 u28 28),Z493⟩,⟨Z1378,(R Z5058 u84 84),Z1378,Z1378⟩,⟨(R u108 Z2289 108),(R (R Z5658 u38 38) u102 102),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3104,(R Z6995 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z720 7),(R Z4392 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5219,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5794,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3417,(R Z7150 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R Z7416 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1025,Z4628,Z1025,Z1025⟩,⟨(R u7 Z1984 7),Z5452,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2715 u84 84),(R Z6786 u80 80),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z361 71),Z3878,(R Z7590 u28 28),(R u71 Z361 71)⟩,⟨Z1207,(R Z4974 u93 93),Z1207,Z1207⟩,⟨(R u108 Z2164 108),(R Z5574 u93 93),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2925,Z6889,Z2925,Z2925⟩⟩,⟨⟨(R u76 Z575 76),(R Z4184 u84 84),(R Z7771 u31 31),(R u76 Z575 76)⟩,⟨Z1427,(R (R Z5108 u84 84) u93 93),Z1427,Z1427⟩,⟨(R Z2342 u125 125),Z5685,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3207 126),Z7026,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z780 u12 12),Z4443,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1754,Z5239,Z1754,Z1754⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5838,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3458,(R Z7217 u28 28),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3519,(R Z7276 u52 52),(R u1 Z17 1)⟩,⟨Z864,(R (R Z4523 u38 38) u102 102),Z864,Z864⟩,⟨Z1805,(R (R Z5263 u38 38) u102 102),Z1805,Z1805⟩,⟨Z2605,(R Z6716 u80 80),Z2605,Z2605⟩⟩,⟨⟨Z268,Z3756,(R (R Z7460 u31 31) u80 80),Z268⟩,⟨Z1103,Z4704,Z1103,Z1103⟩,⟨Z2035,Z5491,Z2035,Z2035⟩,⟨(R (R Z2795 u38 38) u53 53),(R Z6829 u28 28),(R (R Z2795 u38 38) u53 53),(R (R Z2795 u38 38) u53 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4056,(R Z7645 u28 28),(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5000,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2222 108),Z5609,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6924,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z650 u93 93),Z4319,(R Z7830 u52 52),(R Z650 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5149 u84 84),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2402,(R (R Z5727 u38 38) u102 102),Z2402,Z2402⟩,⟨Z3324,(R Z7075 u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R Z7334 u31 31),(R u65 Z34 65)⟩,⟨Z922,(R (R Z4546 u38 38) u102 102),Z922,Z922⟩,⟨Z1847,Z5292,Z1847,Z1847⟩,⟨Z2644,Z6745,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z316 7),Z3821,Z7515,(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z4924,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u102 102),(R Z5523 u93 93),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u117 Z2854 117),(R Z6849 u31 31),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z473,Z4095,Z7709,Z473⟩,⟨(R (R Z1363 u28 28) u31 31),Z5027,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5636,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u121 Z3047 121),Z6963,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z687,Z4352,Z687,Z687⟩,⟨Z1659,(R Z5173 u84 84),Z1659,Z1659⟩,⟨Z2440,Z5759,Z2440,Z2440⟩,⟨Z3375,(R Z7129 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,Z7378,(R u65 Z68 65)⟩,⟨(R Z966 u84 84),Z4595,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1863,Z5434,Z1863,Z1863⟩,⟨Z2665,(R Z6769 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z333 71),Z3860,Z7558,(R u71 Z333 71)⟩,⟨Z1187,Z4958,Z1187,Z1187⟩,⟨(R u121 Z2123 121),(R Z5549 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2910,Z6869,Z2910,Z2910⟩⟩,⟨⟨(R Z514 u12 12),(R Z4154 u84 84),(R Z7747 u28 28),(R Z514 u12 12)⟩,⟨Z1386,(R Z5064 u84 84),Z1386,Z1386⟩,⟨(R Z2316 u61 61),Z5665,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3115,(R Z7000 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z746 71),Z4421,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1712,Z1712⟩,⟨(R u108 Z2485 108),Z5800,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3425,Z7157,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3692,(R Z7436 u80 80),(R Z163 u12 12)⟩,⟨(R u117 Z1053 117),Z4650,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1992 7),(R (R Z5457 u38 38) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2746 117),(R (R Z6791 u52 52) u80 80),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z367 71),Z3882,(R (R Z7595 u28 28) u52 52),(R u71 Z367 71)⟩,⟨Z1222,(R (R Z4980 u38 38) u102 102),Z1222,Z1222⟩,⟨(R u108 Z2177 108),Z5588,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2929,Z6893,Z2929,Z2929⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4203,(R Z7779 u31 31),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5119 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2347 u125 125),Z5695,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7045,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4471 u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u102 102),Z5244,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2547 121),Z5850,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3472,Z7241,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R Z7295 u80 80),(R u65 Z21 65)⟩,⟨Z887,(R (R Z4527 u38 38) u102 102),Z887,Z887⟩,⟨Z1815,Z5271,Z1815,Z1815⟩,⟨(R Z2611 u122 122),Z6726,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z287,Z3762,(R Z7469 u80 80),Z287⟩,⟨Z1115,(R Z4906 u84 84),Z1115,Z1115⟩,⟨Z2048,Z5500,Z2048,Z2048⟩,⟨(R u126 Z2809 126),Z6834,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z436,Z4071,(R Z7654 u31 31),Z436⟩,⟨(R u90 Z1317 90),(R (R Z5005 u38 38) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2230,Z5617,Z2230,Z2230⟩,⟨Z3018,Z6929,Z3018,Z3018⟩⟩,⟨⟨Z654,(R (R Z4326 u38 38) u102 102),Z654,Z654⟩,⟨Z1606,(R Z5155 u84 84),Z1606,Z1606⟩,⟨(R u63 Z2407 63),(R (R Z5733 u38 38) u102 102),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3335,Z7090,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,Z7342,(R u1 Z38 1)⟩,⟨Z930,Z4562,Z930,Z930⟩,⟨Z1851,Z5301,Z1851,Z1851⟩,⟨Z2648,Z6750,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z320 71),Z3826,(R Z7524 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z4929,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u102 102),(R Z5529 u93 93),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 Z2864 117),(R (R Z6854 u31 31) u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z479 76),Z4113,(R Z7725 u52 52),(R u76 Z479 76)⟩,⟨(R Z1367 u31 31),Z5034,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5644,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u121 Z3060 121),(R Z6969 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4364,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u1 Z1674 1),Z5209,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2451 u127 127),Z5765,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3384,(R Z7138 u31 31),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3647,(R Z7398 u80 80),Z88⟩,⟨Z971,Z4604,Z971,Z971⟩,⟨(R (R Z1894 u38 38) u53 53),Z5440,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z2697,Z6774,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z337 7),Z3864,(R Z7568 u28 28),(R u7 Z337 7)⟩,⟨Z1195,Z4964,Z1195,Z1195⟩,⟨Z2131,(R Z5559 u93 93),Z2131,Z2131⟩,⟨Z2914,Z6877,Z2914,Z2914⟩⟩,⟨⟨Z519,(R Z4164 u84 84),(R Z7753 u28 28),Z519⟩,⟨Z1390,(R Z5071 u84 84),Z1390,Z1390⟩,⟨(R Z2321 u61 61),Z5672,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u62 Z3188 62),(R Z7006 u31 31),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4425 u38 38) u102 102),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1732,(R Z5229 u93 93),Z1732,Z1732⟩,⟨(R u108 Z2497 108),Z5818,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3441,(R Z7178 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3710,(R (R (R Z7444 u28 28) u31 31) u80 80),(R u76 Z185 76)⟩,⟨Z1076,Z4662,Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R (R Z5462 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2758 117),Z6801,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3886,Z7605,(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),Z4985,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2200,Z5592,Z2200,Z2200⟩,⟨(R u57 Z2940 57),Z6898,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,(R (R Z4211 u38 38) u102 102),(R (R Z7789 u31 31) u52 52),Z599⟩,⟨(R Z1472 u61 61),(R (R (R Z5127 u38 38) u84 84) u102 102),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2358 62),(R (R Z5710 u38 38) u102 102),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3303 126),Z7054,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z827 1),Z4478,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1767,Z5249,Z1767,Z1767⟩,⟨Z2560,Z5866,Z2560,Z2560⟩,⟨Z3495,(R Z7250 u28 28),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R Z7262 u31 31),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z4502,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z5255,Z1787,Z1787⟩,⟨(R Z2586 u52 52),(R Z6493 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3719,(R (R (R Z7451 u28 28) u52 52) u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1092,Z4674,Z1092,Z1092⟩,⟨(R u71 Z2016 71),Z5475,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6811,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z3931 u38 38) u102 102),(R Z7616 u52 52),(R u1 Z401 1)⟩,⟨(R Z1234 u84 84),Z4992,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2210 u44 44),(R (R Z5600 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6912,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z621,Z4223,(R Z7801 u52 52),Z621⟩,⟨(R u62 Z1515 62),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2380 126),(R (R Z5717 u38 38) u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3317,Z7061,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3545,(R Z7302 u80 80),(R u65 Z27 65)⟩,⟨(R u90 Z907 90),(R (R Z4532 u38 38) u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1822,Z5279,Z1822,Z1822⟩,⟨Z2629,Z6735,Z2629,Z2629⟩⟩,⟨⟨(R Z297 u102 102),Z3780,(R Z7491 u28 28),(R Z297 u102 102)⟩,⟨(R Z1126 u94 94),(R Z4912 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2062,(R Z5511 u93 93),Z2062,Z2062⟩,⟨Z2832,(R Z6841 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R Z462 u12 12),Z4082,(R Z7694 u28 28),(R Z462 u12 12)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5013,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2270 108),Z5625,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6936 u28 28) u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z664,Z4339,Z664,Z664⟩,⟨Z1641,(R Z5163 u84 84),Z1641,Z1641⟩,⟨(R u63 Z2415 63),(R (R Z5741 u38 38) u102 102),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3352,Z7102,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R Z7359 u28 28),(R u1 Z44 1)⟩,⟨Z941,Z4578,Z941,Z941⟩,⟨Z1856,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1856,Z1856⟩,⟨Z2658,Z6756,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),Z3835,(R Z7532 u31 31),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z4935,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2888,Z6860,Z2888,Z2888⟩⟩,⟨⟨Z484,(R Z4142 u84 84),(R (R Z7738 u28 28) u31 31),Z484⟩,⟨Z1375,Z5044,Z1375,Z1375⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z5655 u38 38) u102 102),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6987,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4380 u38 38) u93 93) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5215,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2458,Z5790,Z2458,Z2458⟩,⟨Z3412,Z7145,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3661,(R Z7412 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z4616,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1919 u102 102),Z5446,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2706,(R (R Z6783 u28 28) u80 80),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z342 7),Z3875,(R Z7586 u52 52),(R u7 Z342 7)⟩,⟨Z1203,(R Z4971 u93 93),Z1203,Z1203⟩,⟨(R Z2160 u44 44),(R Z5566 u93 93),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2922,(R Z6886 u80 80),Z2922,Z2922⟩⟩,⟨⟨Z535,(R Z4180 u84 84),(R Z7767 u28 28),Z535⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5100 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2334,Z5681,Z2334,Z2334⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7017,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z774,Z4435,Z774,Z774⟩,⟨Z1746,(R (R Z5236 u38 38) u102 102),Z1746,Z1746⟩,⟨(R u57 Z2516 57),Z5829,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3451,(R Z7197 u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3512,(R Z7270 u52 52),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z4516 u38 38) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1792,(R (R Z5260 u38 38) u102 102),Z1792,Z1792⟩,⟨Z2598,Z6609,Z2598,Z2598⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3737,(R (R Z7456 u31 31) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1100,Z4688,Z1100,Z1100⟩,⟨(R u71 Z2022 71),Z5485,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2783 62),Z6821,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z421 65),Z3967,(R Z7630 u52 52),(R u65 Z421 65)⟩,⟨(R u57 Z1251 57),Z4996,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2217 108),(R (R Z5605 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z2961 121),Z6920,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4243,Z7811,(R Z646 u93 93)⟩,⟨Z1585,(R (R (R Z5143 u38 38) u84 84) u102 102),Z1585,Z1585⟩,⟨(R u126 Z2393 126),(R (R Z5723 u38 38) u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3321,(R (R Z7072 u28 28) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z7325,(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R (R Z4542 u38 38) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5286,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2640,Z6740,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z306 7),Z3789,(R Z7499 u52 52),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z4919 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2075,(R Z5519 u93 93),Z2075,Z2075⟩,⟨(R u63 Z2843 63),(R (R Z6846 u28 28) u52 52),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4091,(R (R Z7703 u31 31) u52 52),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1355,Z5021,Z1355,Z1355⟩,⟨(R u108 Z2274 108),Z5630,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3033 57),(R Z6941 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z677,Z4345,Z677,Z677⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5169 u84 84),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2428,Z5753,Z2428,Z2428⟩,⟨Z3359,Z7120,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R Z7367 u31 31),(R u65 Z65 65)⟩,⟨Z958,Z4590,Z958,Z958⟩,⟨Z1860,(R Z5429 u93 93),Z1860,Z1860⟩,⟨Z2662,(R Z6762 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z330 71),Z3854,Z7547,(R u71 Z330 71)⟩,⟨Z1182,(R (R Z4955 u38 38) u102 102),Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2905,Z6864,Z2905,Z2905⟩⟩,⟨⟨Z506,(R Z4150 u84 84),(R Z7743 u28 28),Z506⟩,⟨Z1379,(R (R Z5059 u84 84) u93 93),Z1379,Z1379⟩,⟨Z2295,(R (R Z5660 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u108 Z3105 108),(R Z6996 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4399 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5220,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5796,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3418,Z7153,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3689,(R Z7418 u80 80),Z141⟩,⟨Z1028,Z4639,Z1028,Z1028⟩,⟨(R u7 Z1986 7),(R (R Z5454 u38 38) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2716 u84 84),(R Z6787 u80 80),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z363 71),Z3879,(R Z7591 u28 28),(R u71 Z363 71)⟩,⟨Z1210,(R Z4976 u93 93),Z1210,Z1210⟩,⟨Z2171,(R Z5575 u93 93),Z2171,Z2171⟩,⟨Z2926,Z6890,Z2926,Z2926⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4193,(R Z7773 u31 31),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u76 Z1430 76),(R (R Z5109 u84 84) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2344 u125 125),Z5687,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7028,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z783 u12 12),Z4459,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1758,Z5240,Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z5840,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3469,Z7220,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R Z7285 u52 52),(R u1 Z18 1)⟩,⟨Z868,(R (R Z4524 u38 38) u102 102),Z868,Z868⟩,⟨Z1808,(R (R Z5265 u38 38) u102 102),Z1808,Z1808⟩,⟨(R Z2607 u122 122),(R Z6721 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R Z269 u38 38),Z3757,(R Z7461 u80 80),(R Z269 u38 38)⟩,⟨Z1105,Z4723,Z1105,Z1105⟩,⟨Z2036,Z5492,Z2036,Z2036⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6830 u31 31),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4062,(R Z7647 u28 28),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R Z5002 u38 38) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2223 108),Z5610,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6925,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z651 u93 93),Z4321,Z7836,(R Z651 u93 93)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5150 u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2403,(R (R Z5729 u38 38) u102 102),Z2403,Z2403⟩,⟨Z3326,(R Z7077 u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z7338,Z35⟩,⟨Z924,(R (R Z4547 u38 38) u102 102),Z924,Z924⟩,⟨Z1848,Z5293,Z1848,Z1848⟩,⟨Z2645,(R Z6746 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z317 7),Z3823,Z7517,(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z4925,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2079 u102 102),(R Z5524 u93 93),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u117 Z2855 117),(R Z6850 u31 31),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u90 Z476 90),Z4099,Z7713,(R u90 Z476 90)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5029,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5638,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u121 Z3048 121),Z6964,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z696,Z4358,Z696,Z696⟩,⟨(R u1 Z1663 1),(R Z5176 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u127 127),Z5761,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3376,(R Z7130 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,Z7389,(R u65 Z69 65)⟩,⟨(R Z967 u84 84),Z4598,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1864 108),Z5435,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2693,(R Z6770 u31 31),Z2693,Z2693⟩⟩,⟨⟨Z334,Z3861,(R Z7559 u52 52),Z334⟩,⟨Z1189,Z4959,Z1189,Z1189⟩,⟨(R u121 Z2125 121),(R Z5552 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2911,(R Z6872 u52 52),Z2911,Z2911⟩⟩,⟨⟨(R Z515 u12 12),(R Z4156 u84 84),(R Z7749 u28 28),(R Z515 u12 12)⟩,⟨Z1387,(R Z5065 u84 84),Z1387,Z1387⟩,⟨(R Z2318 u61 61),Z5666,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u108 Z3116 108),(R Z7002 u31 31),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z748 71),Z4422,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1714,(R Z5225 u93 93),Z1714,Z1714⟩,⟨(R u108 Z2486 108),Z5804,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3427,Z7164,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z164,Z3696,(R Z7437 u80 80),Z164⟩,⟨(R u117 Z1056 117),Z4651,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1993 7),(R (R Z5458 u38 38) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2748 117),(R Z6796 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z370 71),Z3883,(R Z7596 u28 28),(R u71 Z370 71)⟩,⟨Z1223,Z4981,Z1223,Z1223⟩,⟨Z2180,Z5589,Z2180,Z2180⟩,⟨Z2930,Z6894,Z2930,Z2930⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4206,(R (R Z7780 u31 31) u52 52),(R u108 (R u76 Z588 76) 108)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5120 u84 84),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2348,Z5696,Z2348,Z2348⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7046,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4472 u38 38) u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1762,Z5245,Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z5854,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3473,Z7243,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R (R Z7297 u28 28) u80 80),(R u65 Z22 65)⟩,⟨(R Z888 u26 26),(R (R Z4528 u38 38) u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1816,Z5274,Z1816,Z1816⟩,⟨(R Z2612 u122 122),(R Z6729 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z290,Z3763,(R Z7471 u80 80),Z290⟩,⟨Z1118,(R (R Z4907 u84 84) u93 93),Z1118,Z1118⟩,⟨(R Z2052 u38 38),Z5501,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z2813 126),Z6836,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z440,Z4072,(R (R Z7688 u28 28) u31 31),Z440⟩,⟨(R u90 Z1322 90),(R (R Z5006 u38 38) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2232,Z5618,Z2232,Z2232⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6930 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z656,(R (R Z4327 u38 38) u102 102),Z656,Z656⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5157 u84 84),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2408,(R (R Z5735 u38 38) u102 102),Z2408,Z2408⟩,⟨Z3337,(R Z7097 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z7350,(R u1 Z39 1)⟩,⟨Z932,Z4566,Z932,Z932⟩,⟨(R u108 Z1852 108),Z5304,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2649,Z6751,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z321 71),Z3828,(R Z7526 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z4930,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R Z5530 u93 93),Z2083,Z2083⟩,⟨(R Z2876 u127 127),(R Z6855 u31 31),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4114,(R (R Z7733 u28 28) u31 31),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1368,Z5036,Z1368,Z1368⟩,⟨(R u108 Z2282 108),Z5645,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R Z3069 u127 127),(R Z6972 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4371 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1675 1),Z5210,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2452 u127 127),Z5766,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3385,(R Z7139 u31 31),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3649,(R Z7400 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z4610,Z973,Z973⟩,⟨(R Z1897 u53 53),Z5441,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2698,(R Z6777 u52 52),Z2698,Z2698⟩⟩,⟨⟨(R u7 Z338 7),Z3866,(R Z7578 u28 28),(R u7 Z338 7)⟩,⟨Z1197,(R Z4966 u93 93),Z1197,Z1197⟩,⟨Z2136,(R Z5560 u93 93),Z2136,Z2136⟩,⟨Z2916,(R Z6881 u52 52),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z522 76),(R Z4167 u84 84),(R Z7760 u28 28),(R u76 Z522 76)⟩,⟨Z1391,(R Z5089 u84 84),Z1391,Z1391⟩,⟨Z2323,Z5673,Z2323,Z2323⟩,⟨(R u62 Z3190 62),Z7009,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z761,(R (R Z4426 u38 38) u102 102),Z761,Z761⟩,⟨(R Z1734 u38 38),(R Z5230 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2504 u80 80),Z5820,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3443,(R Z7179 u31 31),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3712,(R (R Z7445 u28 28) u80 80),(R Z190 u84 84)⟩,⟨Z1077,Z4663,Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z5465,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2761 117),(R Z6804 u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3899,Z7607,(R u1 Z392 1)⟩,⟨(R Z1230 u84 84),Z4986,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2202,Z5595,Z2202,Z2202⟩,⟨(R u57 Z2941 57),(R Z6899 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z605,(R (R Z4212 u38 38) u102 102),(R Z7790 u31 31),Z605⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5128 u84 84),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u62 Z2360 62),(R (R Z5711 u38 38) u102 102),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3304 126),Z7055,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z830 1),Z4482,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1768,Z5250,Z1768,Z1768⟩,⟨Z2566,Z6001,Z2566,Z2566⟩,⟨Z3498,(R Z7252 u28 28),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40236 ok40236)
