import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36112 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98967589650476) (lf 155653) (lf 155653)) (node (lf 1044931881915957412) (lf 131952938975276) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912724033677) (lf 1130496974085505032) (lf 114912724033677) (lf 114912724033677)) (node (lf 1085498367650955440) (lf 7453232285785140805654) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1140957193) (lf 126458065109076) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607917) (lf 8043735278220454035508) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775720983) (lf 1130531059885998102) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640521278) (lf 8781541996272953114686) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 15944730714125) (lf 7822284264148849655836) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120705065) (lf 8855446061760190873654) (lf 8120705065) (lf 8120705065)) (node (lf 8265136760400524181660) (lf 1130512369932877872) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3457325)) (node (node (lf 99517145063587) (lf 112161460944936) (lf 99517145063587) (lf 99517145063587)) (node (lf 4765294659) (lf 119860458373196) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 6494001586253917896712) (lf 1908841) (lf 1908841)) (lf 3457381))) (node (node (node (lf 1409359877) (lf 112162266251316) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 8265123224305089069100) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 1130488178260787212) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 8191327230915257237530) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 6641584557038233780252) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 9150593965840568942644) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 1130494776672829472) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 8781695136252470034526) (lf 3211529) (lf 3211529))) (node (node (lf 720662262378037388) (lf 8855392004271011168284) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911276699) (lf 119859250413626) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 1130517868833275972) (lf 53332690018337) (lf 53332690018337)) (lf 3162431)) (node (node (lf 30239724199971) (lf 8855419032465845207080) (lf 30239724199971) (lf 30239724199971)) (node (lf 11953868503918561476612) (lf 126458467762266) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 136355080093864) (lf 8560199052099731406856) (lf 136355080093864) (lf 136355080093864)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 131953610063926) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 9150404814656219037748) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933443) (lf 1103469879568367636) (lf 5704933443) (lf 5704933443)) (node (lf 974903) (lf 7969759141945038684196) (lf 974903) (lf 974903))) (node (node (lf 7822230220957683957892) (lf 8486276978811053899804) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 8043645207327418089526) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136904298930389) (lf 1130496975964553252) (lf 136904298930389) (lf 136904298930389)) (lf 3162391)) (node (node (lf 1318945) (lf 7895981175048344272936) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 9150620990736868098106) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 1130531063778312272) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3342667)) (node (node (lf 1384489) (lf 6863008545114027376684) (lf 1384489) (lf 1384489)) (node (lf 126458200121538) (lf 9150621000632472748108) (lf 126458200121538) (lf 126458200121538)) (node (lf 7584211047) (lf 7453151215494289850380) (lf 7584211047) (lf 7584211047)) (lf 3391869))) (node (node (node (lf 42334217805837) (lf 131954281152576) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 112162266251316) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522516036) (lf 1130525562193559572) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905574121688) (lf 8560199068592405823526) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1270046982634954770) (lf 7527091322972686172188) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 135801968320663) (lf 8486421108292781178934) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 1130517866820010022) (lf 120410684874907) (lf 120410684874907)) (lf 3211553)) (node (node (lf 12013838499) (lf 7527091329569755938856) (lf 12013838499) (lf 12013838499)) (node (lf 4362592317) (lf 8265096213702441074752) (lf 4362592317) (lf 4362592317)) (node (lf 128108608643271) (lf 6051207670890045292552) (lf 128108608643271) (lf 128108608643271)) (lf 3408215)) (node (node (lf 57727112224777) (lf 8855274919476792344620) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921925) (lf 8855446079352376918102) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662138960) (lf 7969786150348663422988) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1277980)))) (node (node (node (node (lf 548883) (lf 1409068) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 8265060173910305767468) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 1130512367248523272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 7010528442413815775254) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 123159664394326) (lf 2214731785) (lf 2214731785)) (node (lf 131954281685164) (lf 9150539922645040398388) (lf 131954281685164) (lf 131954281685164)) (node (lf 65426780905495) (lf 1130494776270176282) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 7969930296323065118788) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477261) (lf 9150449837458353291292) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 105565599039546) (lf 1531963) (lf 1531963)) (node (lf 6510338135) (lf 1130525564072607792) (lf 6510338135) (lf 6510338135)) (lf 3244337)) (node (node (lf 99517145063557) (lf 123156577386536) (lf 99517145063557) (lf 99517145063557)) (node (lf 13624713411) (lf 136353133035596) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 7969741112153366380552) (lf 66528037642343) (lf 66528037642343)) (lf 3228009))) (node (node (node (lf 2483134469) (lf 123157382692916) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 8855446056262632734764) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1130496974353940492) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 7453232291282698944544) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 8043537106642709839900) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 7084387493895012302902) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1103489671583268896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178765)) (node (node (lf 990879889489035404) (lf 8486484144393913319452) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1126004372998013082) (lf 136351925076026) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1585320401457315872) (lf 1130514570432561222) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3350935)) (node (node (lf 10847144912192706764834) (lf 6715425585324827770924) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 112163408068740) (lf 136354475212896) (lf 112163408068740) (lf 112163408068740)) (node (lf 24294309930) (lf 8781650052977196253192) (lf 24294309930) (lf 24294309930)) (lf 3424627))) (node (node (node (lf 145136608681988) (lf 112162668904506) (lf 145136608681988) (lf 145136608681988)) (node (lf 130303739076749) (lf 8043618184630142189620) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 1103473178103300116) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 8781650068370359042084) (lf 16712130743) (lf 16712130743))) (node (node (lf 152837887811602) (lf 7084360458003596869660) (lf 152837887811602) (lf 152837887811602)) (node (lf 4228309031) (lf 9150449851752004452406) (lf 4228309031) (lf 4228309031)) (node (lf 136354476007638) (lf 1130514568150859812) (lf 136354476007638) (lf 136354476007638)) (lf 3293463)) (node (node (lf 1297089473536073744) (lf 8855211866882985787432) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 35738356211759) (lf 117660629778496) (lf 35738356211759) (lf 35738356211759)) (node (lf 126459072495778) (lf 1130534362850115672) (lf 126459072495778) (lf 126459072495778)) (lf 3457357)) (node (node (lf 57727112241189) (lf 7822239236948668891180) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167996995) (lf 8855401042256591503444) (lf 5167996995) (lf 5167996995)) (node (lf 909391) (lf 8559955859918876213260) (lf 909391) (lf 909391)) (lf 3506557))) (node (node (node (lf 95118293049477) (lf 1753174) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 123157382692916) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 1130493676490096662) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056429) (lf 8560262118987189125158) (lf 2056429) (lf 2056429))) (node (node (lf 12550643867) (lf 8855256896282189807644) (lf 12550643867) (lf 12550643867)) (node (lf 1107986125593821334) (lf 8265096208204882935862) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224362949183415074970) (lf 1130534359494672422) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178789)) (node (node (lf 15235080355) (lf 7084387486198430908456) (lf 15235080355) (lf 15235080355)) (node (lf 35738356162593) (lf 8043744292016778559552) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777063) (lf 8191047997842755108872) (lf 131407277777063) (lf 131407277777063)) (lf 3440987)) (node (node (lf 7046766601) (lf 7822284272944942678060) (lf 7046766601) (lf 7046766601)) (node (lf 1495239061920104516) (lf 9150593986731289870426) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192107241) (lf 8781695091172493295628) (lf 132507192107241) (lf 132507192107241)) (lf 136349911810076)))) (node (node (node (node (lf 1335429) (lf 119858310889516) (lf 1335429) (lf 1335429)) (node (lf 10994520702001000833058) (lf 8043735273822407524396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 8707854109071898083468) (lf 1103500665089097736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007267) (lf 8781505945485701529622) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 123159932829786) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 8855401024664405458996) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 1130511268944838682) (lf 119311441748119) (lf 119311441748119)) (node (lf 3285391) (lf 8781650085962545086532) (lf 3285391) (lf 3285391))) (node (node (lf 10478020865789331144716) (lf 123155772080156) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638576115755) (lf 8043645209526441345082) (lf 34638576115755) (lf 34638576115755)) (node (lf 12913153249393756520526) (lf 1130512370872401982) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3522869)) (node (node (lf 810740302977712260) (lf 8043699242826365239336) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14161600707) (lf 131955623329876) (lf 14161600707) (lf 14161600707)) (node (lf 8121032745) (lf 8560054936911655288840) (lf 8121032745) (lf 8121032745)) (lf 3457387))) (node (node (node (lf 9463472261) (lf 102266795671606) (lf 9463472261) (lf 9463472261)) (node (lf 33538124849165) (lf 7084369478396991160372) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353741) (lf 1130512367516958732) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007221) (lf 7969876233336327274528) (lf 2007221) (lf 2007221))) (node (node (lf 99516339626117) (lf 6862963500321660567580) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074917) (lf 8043618185729653817398) (lf 4094074917) (lf 4094074917)) (node (lf 1777753) (lf 1103496268653133856) (lf 1777753) (lf 1777753)) (lf 3293453)) (node (node (lf 1826977) (lf 8855446047466539712540) (lf 1826977) (lf 1826977)) (node (lf 4094124077) (lf 9150539925943575281722) (lf 4094124077) (lf 4094124077)) (node (lf 123710025179297) (lf 1130531063107223622) (lf 123710025179297) (lf 123710025179297)) (lf 3162439)) (node (node (lf 127004935774371) (lf 7527082324569524437036) (lf 127004935774371) (lf 127004935774371)) (node (lf 1468220762757849154) (lf 8043735291414593568844) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16175177901) (lf 5903624713299868942348) (lf 16175177901) (lf 16175177901)) (lf 3408249))) (node (node (node (lf 11275411588) (lf 136351925076026) (lf 11275411588) (lf 11275411588)) (node (lf 1062944631225090188) (lf 105565196386356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 1130500273425743892) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 7969786164642314584102) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145171) (lf 8043591149838238384156) (lf 118209782145171) (lf 118209782145171)) (node (lf 7986405399) (lf 119858981978166) (lf 7986405399) (lf 7986405399)) (node (lf 52232909840411) (lf 1130534359360454692) (lf 52232909840411) (lf 52232909840411)) (lf 3244315)) (node (node (lf 123708011454621) (lf 7527082322370501181480) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228309039) (lf 136352327729216) (lf 4228309039) (lf 4228309039)) (node (lf 23891312676) (lf 1130534363923857512) (lf 23891312676) (lf 23891312676)) (lf 3244369)) (node (node (lf 2751782921) (lf 8855256905078282829868) (lf 2751782921) (lf 2751782921)) (node (lf 12175256455500821782594) (lf 8855419056655101018196) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 16108085478) (lf 6125039685380314759180) (lf 16108085478) (lf 16108085478)) (lf 3408255))) (node (node (node (lf 112160656171140) (lf 1966192) (lf 112160656171140) (lf 112160656171140)) (node (lf 62126769446953) (lf 7822338320538517733428) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307415701) (lf 1130507970141470742) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 8781505956480817807402) (lf 1941725) (lf 1941725))) (node (node (lf 14698111123) (lf 7822257242551085383708) (lf 14698111123) (lf 14698111123)) (node (lf 3691421737) (lf 8265105215404137693238) (lf 3691421737) (lf 3691421737)) (node (lf 14832853197) (lf 1130512369530224682) (lf 14832853197) (lf 14832853197)) (lf 3260711)) (node (node (lf 1351717) (lf 8855274917277769089064) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779502624) (lf 8265123235300205346880) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 131407143297191) (lf 6125057697579801018376) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 97318121824393) (lf 8486367059599694495788) (lf 97318121824393) (lf 97318121824393)) (node (lf 121510062301387) (lf 9150666050922397696102) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507191877809) (lf 7969687075554907602964) (lf 132507191877809) (lf 132507191877809)) (lf 102265856147496)))) (node (node (node (node (lf 1597603) (lf 136350985551916) (lf 1597603) (lf 1597603)) (node (lf 12483657899) (lf 9150539918246993887276) (lf 12483657899) (lf 12483657899)) (node (lf 7449747535) (lf 1130534357481406472) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 8781695096670051434518) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 8855419039062914973748) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 1130525562596212762) (lf 135804250415303) (lf 135804250415303)) (node (lf 3416479) (lf 8191327260602071187536) (lf 3416479) (lf 3416479))) (node (node (lf 121506572230805) (lf 9150503880653881835548) (lf 121506572230805) (lf 121506572230805)) (node (lf 11584834534455804051482) (lf 9150449853951027707962) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967070935) (lf 1130525565012131902) (lf 14967070935) (lf 14967070935)) (lf 3277113)) (node (node (lf 30239321546787) (lf 8486466136592473571368) (lf 30239321546787) (lf 30239321546787)) (node (lf 8338874188302428700867) (lf 126458199326806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835915945) (lf 7674728314962298044424) (lf 136904835915945) (lf 136904835915945)) (lf 3375473))) (node (node (node (lf 10000375941) (lf 116560447045686) (lf 10000375941) (lf 10000375941)) (node (lf 11068316686594672459788) (lf 7896026217641687826484) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16107962577) (lf 1130525561656688652) (lf 16107962577) (lf 16107962577)) (node (lf 8121147479) (lf 7231871364596804927524) (lf 8121147479) (lf 8121147479))) (node (node (lf 810733704834072708) (lf 7822194192156302082076) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11363464594523139899412) (lf 105565330604086) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 66526963769429) (lf 1130525562998865952) (lf 66526963769429) (lf 66526963769429)) (lf 3244303)) (node (node (lf 1564823) (lf 6715389554328785485864) (lf 1564823) (lf 1564823)) (node (lf 4362575901) (lf 8265123232001670463546) (lf 4362575901) (lf 4362575901)) (node (lf 123709622460577) (lf 1130531063375659082) (lf 123709622460577) (lf 123709622460577)) (lf 3293511)) (node (node (lf 126455112851618) (lf 8264952087519248678956) (lf 126455112851618) (lf 126455112851618)) (node (lf 12027736550504854511682) (lf 8265105227498765598796) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211047) (lf 6493920523659648335884) (lf 7584211047) (lf 7584211047)) (lf 3506553))) (node (node (node (lf 1376393) (lf 117660629778496) (lf 1376393) (lf 1376393)) (node (lf 4228259887) (lf 8043645206227906461748) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 1130514567077117972) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1121531563521933528) (lf 8191210143922015158310) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 32437539397651) (lf 9150395794262824747036) (lf 32437539397651) (lf 32437539397651)) (node (lf 93696104730988573316399126) (lf 7822338321638029361206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558297154224209946) (lf 1130511269750145062) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375389)) (node (node (lf 2885984291) (lf 8855247895680004816936) (lf 2885984291) (lf 2885984291)) (node (lf 12953575607) (lf 8265060184905422045248) (lf 12953575607) (lf 12953575607)) (node (lf 61029942616103) (lf 7231754255613330292744) (lf 61029942616103) (lf 61029942616103)) (lf 3424597)) (node (node (lf 26940786647049) (lf 7527109346167288709164) (lf 26940786647049) (lf 26940786647049)) (node (lf 14631403723) (lf 9150666041026793046100) (lf 14631403723) (lf 14631403723)) (node (lf 1974385) (lf 7231871351402665394188) (lf 1974385) (lf 1974385)) (lf 92369446043676))) (node (node (node (lf 385041) (lf 131955086458956) (lf 385041) (lf 385041)) (node (lf 91882494649641645491159056) (lf 8486421107193269551156) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9002984002601856041108) (lf 1103496267982045206) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986733119) (lf 8781650074967428808752) (lf 7986733119) (lf 7986733119))) (node (node (lf 1286173) (lf 8855274910680699322396) (lf 1286173) (lf 1286173)) (node (lf 8120623145) (lf 8265123229802647207990) (lf 8120623145) (lf 8120623145)) (node (lf 15101304989) (lf 1130525563669954602) (lf 15101304989) (lf 15101304989)) (lf 3260715)) (node (node (lf 3557105701) (lf 7896071247040891846696) (lf 3557105701) (lf 3557105701)) (node (lf 12953567392) (lf 9150593972437638709312) (lf 12953567392) (lf 12953567392)) (node (lf 8781695141208057757862) (lf 7674584199774221926408) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3514795)) (node (node (lf 128104984289445) (lf 116559775957036) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713566560397) (lf 1130488177992351752) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789224625) (lf 8191075026037589147668) (lf 132506789224625) (lf 132506789224625)) (lf 117659019165736))))) (node (node (node (node (node (lf 286725) (lf 100067101294636) (lf 286725) (lf 286725)) (node (lf 1044928033423917192) (lf 136350985551916) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323533) (lf 1130500272620437512) (lf 130306155323533) (lf 130306155323533)) (node (lf 1085497268139327664) (lf 7969741119849947774998) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214731789) (lf 131955623329876) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607913) (lf 8265096207105371308084) (lf 132504104607913) (lf 132504104607913)) (node (lf 48934106488855) (lf 1130534358420930582) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014103650366) (lf 8781587032269226901566) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 33537051025429) (lf 8043645193033766928412) (lf 33537051025429) (lf 33537051025429)) (node (lf 1405158271735988264) (lf 9150593966940080570422) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1826911) (lf 1130514568956166192) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 99517413499043) (lf 116559507521576) (lf 99517413499043) (lf 99517413499043)) (node (lf 5033730115) (lf 123158993305676) (lf 5033730115) (lf 5033730115)) (node (lf 7584161895) (lf 7010510420318724866056) (lf 7584161895) (lf 7584161895)) (lf 3506533))) (node (node (node (lf 2483101701) (lf 116560312827956) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350187) (lf 8486484153190006341676) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449731143) (lf 1130491476795719692) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 8560262112390119358490) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 7084306414808068325404) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 8855473082258443518004) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 1130496975696117792) (lf 135804653068487) (lf 135804653068487)) (lf 3227913)) (node (node (lf 990879889489084564) (lf 9150539909450900865052) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015911211163) (lf 123157785346106) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 1103500669115629636) (lf 53332689952801) (lf 53332689952801)) (lf 3244351)) (node (node (lf 56628540203047) (lf 9150566937645734903848) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289283) (lf 131956025983066) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355549880488) (lf 8191291192222633558024) (lf 136355549880488) (lf 136355549880488)) (lf 3506545))) (node (node (node (lf 13221798021) (lf 136351656640566) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 7084387492795500675124) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933395) (lf 1130491477332590612) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 7969786163542802956324) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087519248516) (lf 9150359765465805717532) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 134152566636692) (lf 8265006136212335362102) (lf 134152566636692) (lf 134152566636692)) (node (lf 1117015867454570708) (lf 1130500274499485732) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211543)) (node (node (lf 53330676293661) (lf 8043555127638289121320) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356244535) (lf 9150666026733141884986) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013430876934635680) (lf 1130534362313244752) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3375437)) (node (node (lf 26940786663461) (lf 7084369473998944649260) (lf 26940786663461) (lf 26940786663461)) (node (lf 15436792007) (lf 8043744303011894837332) (lf 15436792007) (lf 15436792007)) (node (lf 7584211023) (lf 7674512144379207122956) (lf 7584211023) (lf 7584211023)) (lf 3416479))) (node (node (node (lf 9887652997286160605188) (lf 136352327729216) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4228243495) (lf 116560312827956) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522515988) (lf 1130534358286712852) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056411) (lf 8191291208715307974694) (lf 2056411) (lf 2056411))) (node (node (lf 1270064574820999186) (lf 7822239228152575868956) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 855784546461073558) (lf 9150503894947532996662) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029675210) (lf 1103500667102363686) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244321)) (node (node (lf 15235063971) (lf 7822239234749645635624) (lf 15235063971) (lf 15235063971)) (node (lf 35738356260897) (lf 8486457142587358347328) (lf 35738356260897) (lf 35738356260897)) (node (lf 128108608643239) (lf 7969669054559328321544) (lf 128108608643239) (lf 128108608643239)) (lf 3424599)) (node (node (lf 3288670217) (lf 9150422824656682041388) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921869) (lf 9150621006130030886998) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792662138928) (lf 8781505939988143390732) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 112160655638556)))) (node (node (node (node (lf 548899) (lf 112161729380396) (lf 548899) (lf 548899)) (node (lf 3154485291) (lf 8486421102795223040044) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 1130514566271811592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 203417570656306) (lf 7453340372176197894166) (lf 203417570656306) (lf 203417570656306))) (node (node (lf 3288473609) (lf 126458199326806) (lf 3288473609) (lf 3288473609)) (node (lf 131954281685160) (lf 8043744285419708792884) (lf 131954281685160) (lf 131954281685160)) (node (lf 103367511432038939215151126) (lf 1130496975293464602) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3219847) (lf 8191291225207982391364) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 116558702215196) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638710399019) (lf 7527136375461634375738) (lf 34638710399019) (lf 34638710399019)) (node (lf 6376087639) (lf 1130531061630828592) (lf 6376087639) (lf 6376087639)) (lf 3260721)) (node (node (lf 99517413499013) (lf 126455112319016) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161584323) (lf 119860995244116) (lf 14161584323) (lf 14161584323)) (node (lf 66527500754985) (lf 8191102041038283653128) (lf 66527500754985) (lf 66527500754985)) (lf 3359083))) (node (node (node (lf 4630618117) (lf 126455917625396) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898317) (lf 9150593961442522431532) (lf 33538124898317) (lf 33538124898317)) (node (lf 12396644407632502292496) (lf 1130500272888872972) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9224480056518695862450) (lf 8781397864592202580000) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339626131) (lf 8264898035527627112476) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074931) (lf 102266795671606) (lf 4094074931) (lf 4094074931)) (node (lf 9076770979996205891734) (lf 1130511269347491872) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149)) (node (node (lf 1319067) (lf 8855419025868775440412) (lf 1319067) (lf 1319067)) (node (lf 1126002723126591642) (lf 8043699252721969889338) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401054597152) (lf 1130517868967493702) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3522881)) (node (node (lf 10847144912193109426215) (lf 6862999537914772619308) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 116561454579844) (lf 131956831289446) (lf 116561454579844) (lf 116561454579844)) (node (lf 199018987208746) (lf 8781695088973470040072) (lf 199018987208746) (lf 199018987208746)) (lf 3506547))) (node (node (node (lf 1188972292932182020) (lf 116560715481146) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 792728653582860428) (lf 8264979113515059462196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 1130494775867523092) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 7010528451209908797478) (lf 16577781975) (lf 16577781975))) (node (node (lf 152837888065559) (lf 98966515908636) (lf 152837888065559) (lf 152837888065559)) (node (lf 4228309015) (lf 112162400469046) (lf 4228309015) (lf 4228309015)) (node (lf 136354476007636) (lf 1130517866685792292) (lf 136354476007636) (lf 136354476007636)) (lf 3326231)) (node (node (lf 12953329821) (lf 9150359772062875484200) (lf 12953329821) (lf 12953329821)) (node (lf 4362592311) (lf 119859653066816) (lf 4362592311) (lf 4362592311)) (node (lf 7046996005) (lf 1130531064717836382) (lf 7046996005) (lf 7046996005)) (lf 3490125)) (node (node (lf 3288670247) (lf 7896026213243641315372) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 9150548947436481200212) (lf 6107537483) (lf 6107537483)) (node (lf 909359) (lf 8781316788803793485836) (lf 909359) (lf 909359)) (lf 3539325))) (node (node (node (lf 112711552835717) (lf 1785946) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622121) (lf 126455917625396) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 1130494776001740822) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056413) (lf 8781650069469870669862) (lf 2056413) (lf 2056413))) (node (node (lf 14698127515) (lf 7084387479601361141788) (lf 14698127515) (lf 14698127515)) (node (lf 1107989974220062870) (lf 8855392018564662329398) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956382669815962) (lf 1130500274902138922) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227941)) (node (node (lf 12013887651) (lf 102265856147496) (lf 12013887651) (lf 12013887651)) (node (lf 4362575921) (lf 8265105220901695832128) (lf 4362575921) (lf 4362575921)) (node (lf 128108608413863) (lf 6051252706886319079432) (lf 128108608413863) (lf 128108608413863)) (lf 3473755)) (node (node (lf 97318121824421) (lf 7896071249239915102252) (lf 97318121824421) (lf 97318121824421)) (node (lf 1495239061920104460) (lf 8855473103149164445786) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192107185) (lf 5682272796012252938260) (lf 132507192107185) (lf 132507192107185)) (lf 94569274638376)))) (node (node (node (node (lf 1597573) (lf 123156845821996) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 8265096202707324796972) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 1130522262853320712) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 8191291199919214952470) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 131956025983066) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 9150548929844295155764) (lf 3557187603) (lf 3557187603)) (node (lf 122610110881991) (lf 1130512368456482842) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293443) (lf 8781695121958818873412) (lf 3293443) (lf 3293443))) (node (node (lf 10478020867438799912972) (lf 131951865233436) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 34638576115739) (lf 8265006138411358617658) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025195735) (lf 1130514569895690302) (lf 123710025195735) (lf 123710025195735)) (lf 3408183)) (node (node (lf 810742502000967812) (lf 7896161319033439420456) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15235342531) (lf 136353669906516) (lf 15235342531) (lf 15235342531)) (node (lf 13282196226605860044840) (lf 7969786148149640167432) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3506539))) (node (node (node (lf 10000343173) (lf 105565330604086) (lf 10000343173) (lf 10000343173)) (node (lf 11068316686594672508964) (lf 100067638165556) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 131956429430988) (lf 1130514566540247052) (lf 131956429430988) (lf 131956429430988)) (node (lf 2023543) (lf 8191237162221244547104) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 7084324429206577840156) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074901) (lf 8486340043499488362550) (lf 4094074901) (lf 4094074901)) (node (lf 53332287348821) (lf 1130517866417356832) (lf 53332287348821) (lf 53332287348821)) (lf 3326221)) (node (node (lf 1269911) (lf 9150593952646429409308) (lf 1269911) (lf 1269911)) (node (lf 4094124061) (lf 8043744288718243676218) (lf 4094124061) (lf 4094124061)) (node (lf 123710025113761) (lf 1130534361642156102) (lf 123710025113761) (lf 123710025113761)) (lf 3211591)) (node (node (lf 127005875314855) (lf 7822230229749414133804) (lf 127005875314855) (lf 127005875314855)) (node (lf 1468229558850871362) (lf 8486457149184428113996) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 15906480301) (lf 6051198665889813790732) (lf 15906480301) (lf 15906480301)) (lf 3424633))) (node (node (node (lf 1122436) (lf 1572928) (lf 1122436) (lf 1122436)) (node (lf 1062946280693858444) (lf 7527136372163099492404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 1103486372243030036) (lf 14430134419) (lf 14430134419)) (node (lf 8121032793) (lf 8560081975002093977638) (lf 8121032793) (lf 8121032793))) (node (node (lf 14429905047) (lf 8264952078723155656732) (lf 14429905047) (lf 14429905047)) (node (lf 34638307680279) (lf 123157516910646) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033349713947) (lf 1130496976098770982) (lf 50033349713947) (lf 50033349713947)) (lf 3277083)) (node (node (lf 123158188531868) (lf 7822230227550390878248) (lf 123158188531868) (lf 123158188531868)) (node (lf 11732417495893935570990) (lf 7822338327135587500096) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 195720049623076) (lf 5460866824533992112136) (lf 195720049623076) (lf 195720049623076)) (lf 3342673)) (node (node (lf 7046766631) (lf 9150404810258172526636) (lf 7046766631) (lf 7046766631)) (node (lf 120410282221763) (lf 9150566961834990714964) (lf 120410282221763) (lf 120410282221763)) (node (lf 1966319) (lf 7969714092754625363980) (lf 1966319) (lf 1966319)) (lf 3441023))) (node (node (node (lf 112161729912964) (lf 2031736) (lf 112161729912964) (lf 112161729912964)) (node (lf 91880723694654925561987088) (lf 7896125296833490157620) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510330671253) (lf 1130511268676403222) (lf 121510330671253) (lf 121510330671253)) (node (lf 137455329968348) (lf 8560262121186212380714) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14698373275) (lf 8043618171436002656284) (lf 14698373275) (lf 14698373275)) (node (lf 8120623157) (lf 8486466144289054965814) (lf 8120623157) (lf 8120623157)) (node (lf 14832853149) (lf 1130514568553513002) (lf 14832853149) (lf 14832853149)) (lf 3309863)) (node (node (lf 2751766563) (lf 105564391079976) (lf 2751766563) (lf 2751766563)) (node (lf 106115691323553) (lf 8486484164185122619456) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805189808295) (lf 6272631650169745866760) (lf 135805189808295) (lf 135805189808295)) (lf 3375457)) (node (node (lf 128104984289447) (lf 8855301941074556616748) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323595) (lf 1130480481410842632) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057856721) (lf 6125039689778361270292) (lf 132507057856721) (lf 132507057856721)) (lf 105564391079976)))) (node (node (node (node (lf 106663500726404) (lf 100067638165556) (lf 106663500726404) (lf 106663500726404)) (node (lf 102266125508770) (lf 8043744281021662281772) (lf 102266125508770) (lf 102266125508770)) (node (lf 5302214727) (lf 1103463281961631756) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 6125039693076896153626) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 9150566944242804670516) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 1130531060154433562) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 8781695128555888640080) (lf 3482023) (lf 3482023))) (node (node (lf 88521223348365) (lf 8043735265026314502172) (lf 88521223348365) (lf 88521223348365)) (node (lf 11584834534455803985946) (lf 112162668904506) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123160269373654) (lf 1130531062570352702) (lf 123160269373654) (lf 123160269373654)) (lf 3309881)) (node (node (lf 30239724216359) (lf 8855401018067335692328) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 131955757547606) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 7969885227341442498568) (lf 136905372803241) (lf 136905372803241)) (lf 3408241))) (node (node (node (lf 11074117765) (lf 119858981978166) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 8043600170231632674868) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 1130534357749841932) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7453232293481722200100) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 7895981168451274506268) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 99517816152213) (lf 7527136373262611120182) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509781) (lf 1130531060557086752) (lf 123709622509781) (lf 123709622509781)) (lf 3260687)) (node (node (lf 1826967) (lf 6862963506918730334248) (lf 1826967) (lf 1826967)) (node (lf 4094074925) (lf 8486484160886587736122) (lf 4094074925) (lf 4094074925)) (node (lf 1013431976714764496) (lf 1130534361910591562) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3342663)) (node (node (lf 1035927981128999074) (lf 8486313016404165951532) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 127008023044291) (lf 8486484170782192386124) (lf 127008023044291) (lf 127008023044291)) (node (lf 925807) (lf 7010429357724455305228) (lf 925807) (lf 925807)) (lf 3187075))) (node (node (node (lf 11275411588) (lf 119859653066816) (lf 11275411588) (lf 11275411588)) (node (lf 7449485359) (lf 8265006135112823734324) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1103496267847827476) (lf 1744981) (lf 1744981)) (node (lf 136905708437736) (lf 8781505954281794551846) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 50029725442067) (lf 6863008536317934354460) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015642841255) (lf 7896125297933001785398) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558295504352788506) (lf 1130512369261789222) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490077)) (node (node (lf 2886000675) (lf 6863008542915004121128) (lf 2886000675) (lf 2886000675)) (node (lf 12819325111) (lf 9150503900445091135552) (lf 12819325111) (lf 12819325111)) (node (lf 57731273252903) (lf 7453115184498247565320) (lf 57731273252903) (lf 57731273252903)) (lf 3473749)) (node (node (lf 57727649128485) (lf 7822257251347178405932) (lf 57727649128485) (lf 57727649128485)) (node (lf 119860459299010) (lf 8265123247394833252438) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129856913457) (lf 8191102043237306908684) (lf 62129856913457) (lf 62129856913457)) (lf 94568469331996))) (node (node (node (lf 647185) (lf 136353133035596) (lf 647185) (lf 647185)) (node (lf 91882494649641645356941328) (lf 8855355988668131672116) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 9003002017000365523092) (lf 1130517865746268182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7449862207) (lf 8781695110963702595632) (lf 7449862207) (lf 7449862207))) (node (node (lf 18143888236565) (lf 9150422815860589019164) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362510377) (lf 8486484158687564480566) (lf 4362510377) (lf 4362510377)) (node (lf 14832804045) (lf 1130531061228175402) (lf 14832804045) (lf 14832804045)) (lf 3309867)) (node (node (lf 3557138469) (lf 8043645199630836695080) (lf 3557138469) (lf 3557138469)) (node (lf 106115624206496) (lf 8855473088855513284672) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076843046387410583718) (lf 8191093033839028895752) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375461)) (node (node (lf 128104447385737) (lf 117659287601196) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793849485) (lf 1130491476527284232) (lf 121509793849485) (lf 121509793849485)) (node (lf 1085498367919587536) (lf 8191291198819703324692) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 119858042454056))))) (node (node (node (node (node (lf 548869) (lf 102266124582956) (lf 548869) (lf 548869)) (node (lf 1044931881915957384) (lf 7822338316140471222316) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130305886822541) (lf 1130507969201946632) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 8191102048734865047574) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 136353669906516) (lf 3288473613) (lf 3288473613)) (node (lf 105564995944616) (lf 8486457135990288580660) (lf 105564995944616) (lf 105564995944616)) (node (lf 47834326425623) (lf 1130491477735243802) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 8781623061066245931070) (lf 3162371) (lf 3162371))) (node (node (lf 18143888187405) (lf 8265006121918684200988) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405189058732671016) (lf 8855473083357955145782) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 53332690034775) (lf 1103496269726875696) (lf 53332690034775) (lf 53332690034775)) (lf 3178801)) (node (node (lf 99517413531813) (lf 117659019165736) (lf 99517413531813) (lf 99517413531813)) (node (lf 5033746499) (lf 126457528238156) (lf 5033746499) (lf 5033746499)) (node (lf 8121032807) (lf 7453232278088559411208) (lf 8121032807) (lf 8121032807)) (lf 3539301))) (node (node (node (lf 4630585349) (lf 117659824472116) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 8855419034664868462636) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1130493675819008012) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 6125057710773940551712) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 92369446043676) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 9150620987438333214772) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 1130500274231050272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260681)) (node (node (lf 990879889489084556) (lf 9150548916650155622428) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1126004372998078634) (lf 126456320278586) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332287299617) (lf 1130525565414785092) (lf 53332287299617) (lf 53332287299617)) (lf 3277119)) (node (node (lf 10846928735012546469922) (lf 8855446054063609479208) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 117111747289221) (lf 136354072559706) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449698347) (lf 8191327221019652587528) (lf 7449698347) (lf 7449698347)) (lf 3359091))) (node (node (node (lf 1122313) (lf 105565599039546) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 102266661453876) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 1103472078591655956) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 8781505953182282924068) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 6715425576528734748700) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 8486367065097252634678) (lf 1499191) (lf 1499191)) (node (lf 123159866687700) (lf 1130507971080994852) (lf 123159866687700) (lf 123159866687700)) (lf 3227927)) (node (node (lf 1297071879269613584) (lf 8264916056523206393896) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 35738356244527) (lf 112163071557696) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 1103503968992739416) (lf 15504007363) (lf 15504007363)) (lf 3391821)) (node (node (lf 2751782949) (lf 100067101294636) (lf 2751782949) (lf 2751782949)) (node (lf 126458200121538) (lf 8265105231896812109908) (lf 126458200121538) (lf 126458200121538)) (node (lf 909415) (lf 7969660049559096819724) (lf 909415) (lf 909415)) (lf 3441021))) (node (node (node (lf 9887797112474236461060) (lf 1671244) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 7449468967) (lf 117659824472116) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 1130488178931875862) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056379) (lf 8560226090190170095654) (lf 2056379) (lf 2056379))) (node (node (lf 1270064576834273307) (lf 8043600157037493141532) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1107989974220161190) (lf 7896161326730020814902) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029675162) (lf 1130525563401519142) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277089)) (node (node (lf 11476983971) (lf 8043600163634562908200) (lf 11476983971) (lf 11476983971)) (node (lf 4362592305) (lf 8855392024062220468288) (lf 4362592305) (lf 4362592305)) (node (lf 135805726957799) (lf 6051225685288554807304) (lf 135805726957799) (lf 135805726957799)) (lf 3359067)) (node (node (lf 7046832169) (lf 105564659515436) (lf 7046832169) (lf 7046832169)) (node (lf 42336231399437) (lf 9150666042126304673878) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792661942320) (lf 8191327223218675843084) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 116558702215196)))) (node (node (node (node (lf 1161964990027153412) (lf 116559775957036) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3959791659) (lf 9150503889449974857772) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132620) (lf 1103496267042521096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023669) (lf 7969849206241004863510) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 131955757547606) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 8265105214304626065460) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 1130500273828397082) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227907) (lf 8191327254005001420868) (lf 3227907) (lf 3227907))) (node (node (lf 10478020867438799962132) (lf 117658213859356) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 34638710399003) (lf 7822284280641524072506) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087631) (lf 1130534360165761072) (lf 6376087631) (lf 6376087631)) (lf 3309873)) (node (node (lf 810742502202319010) (lf 131952670539816) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15235326147) (lf 123159530176596) (lf 15235326147) (lf 15235326147)) (node (lf 8121098345) (lf 8560036922513145774088) (lf 8121098345) (lf 8121098345)) (lf 3391851))) (node (node (node (lf 2483200005) (lf 131953475846196) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350181) (lf 9150620983040286703660) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396716465226540220432) (lf 1130507969470382092) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2040053) (lf 7969849211738563002400) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670547) (lf 6641602571436743295004) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187605) (lf 7527109351664846848054) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061472918) (lf 1130512368859136032) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244301)) (node (node (lf 1319063) (lf 9150566931048665137180) (lf 1319063) (lf 1319063)) (node (lf 4362575931) (lf 8486421110491804434490) (lf 4362575931) (lf 4362575931)) (node (lf 123710025212121) (lf 1103500669249847366) (lf 123710025212121) (lf 123710025212121)) (lf 3547567)) (node (node (lf 10847144912193109418018) (lf 7084360466799689891884) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 116561924366468) (lf 136354877866086) (lf 116561924366468) (lf 116561924366468)) (node (lf 24294015018) (lf 5534689831825006821388) (lf 24294015018) (lf 24294015018)) (lf 3252619))) (node (node (node (lf 145138219294724) (lf 117660227125306) (lf 145138219294724) (lf 145138219294724)) (node (lf 1062946280693907620) (lf 8855274923874838855732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 1130496974890811412) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 8191120071929467584550) (lf 16577781943) (lf 16577781943))) (node (node (lf 1252047979033059346) (lf 7527082315773431414812) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 3691307031) (lf 116560447045686) (lf 3691307031) (lf 3691307031)) (node (lf 1794139) (lf 1130525563267301412) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 15100813469) (lf 7084360464600666636328) (lf 15100813469) (lf 15100813469)) (node (lf 4228341815) (lf 126456722931776) (lf 4228341815) (lf 4228341815)) (node (lf 23891607620) (lf 1103512765488545886) (lf 23891607620) (lf 23891607620)) (lf 3539277)) (node (node (lf 26940786663433) (lf 8043600165833586163756) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107553867) (lf 8265123246295321624660) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 6125012663782550487052) (lf 7449927759) (lf 7449927759)) (lf 3359103))) (node (node (node (lf 112711552966797) (lf 1835104) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672361) (lf 131953475846196) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510599237829) (lf 1130496975025029142) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007277) (lf 8781695105466144456742) (lf 2007277) (lf 2007277))) (node (node (lf 102814874558611) (lf 102265050841116) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653868811560468630) (lf 9150539923744552026166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 1130507971483648042) (lf 15101305051) (lf 15101305051)) (lf 3162407)) (node (node (lf 15235113123) (lf 8043618178033072422952) (lf 15235113123) (lf 15235113123)) (node (lf 4362575905) (lf 8486466149786613104704) (lf 4362575905) (lf 4362575905)) (node (lf 131407143526599) (lf 6125039683181291503624) (lf 131407143526599) (lf 131407143526599)) (lf 3490139)) (node (node (lf 92919941079177) (lf 8043645201829859950636) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495237412451287052) (lf 9150621008329054142554) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192074449) (lf 6125012668180596998164) (lf 132507192074449) (lf 132507192074449)) (lf 98967321215016)))) (node (node (node (node (lf 1335443) (lf 126455380754476) (lf 1335443) (lf 1335443)) (node (lf 102266125508770) (lf 8486457131592242069548) (lf 102266125508770) (lf 102266125508770)) (node (lf 5436465223) (lf 1130525561388253192) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 8191327228716233981974) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 136354072559706) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 8265123228703135580212) (lf 3959873587) (lf 3959873587)) (node (lf 135804653084887) (lf 1130514567479771162) (lf 135804653084887) (lf 135804653084887)) (node (lf 3318163) (lf 8560262136579375169606) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397525) (lf 136349911810076) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576050203) (lf 8486367067296275890234) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321435) (lf 1103496270666399806) (lf 15101321435) (lf 15101321435)) (lf 3178809)) (node (node (lf 810742502202318980) (lf 8043735271623384268840) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14161633475) (lf 119861129461846) (lf 14161633475) (lf 14161633475)) (node (lf 136905372803303) (lf 8560081958509419560968) (lf 136905372803303) (lf 136905372803303)) (lf 3539307))) (node (node (node (lf 11074084997) (lf 1490998) (lf 11074084997) (lf 11074084997)) (node (lf 11068316686594672508940) (lf 7527091336166825705524) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 15034097868) (lf 1130517865075179532) (lf 15034097868) (lf 15034097868)) (node (lf 991351) (lf 8560262115688654241824) (lf 991351) (lf 991351))) (node (node (lf 117110136348821) (lf 94568469331996) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557072917) (lf 8855274924974350483510) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882133) (lf 1103500666699710496) (lf 66526426882133) (lf 66526426882133)) (lf 3162383)) (node (node (lf 1564827) (lf 9150666010240467468316) (lf 1564827) (lf 1564827)) (node (lf 4362575925) (lf 8265105217603160948794) (lf 4362575925) (lf 4362575925)) (node (lf 123709890961617) (lf 1130517869235929162) (lf 123709890961617) (lf 123709890961617)) (lf 3227975)) (node (node (lf 127005875298467) (lf 7896017206044386557996) (lf 127005875298467) (lf 127005875298467)) (node (lf 1468229559387742274) (lf 9150539935839179931724) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 131957301805228) (lf 6124985642184786214924) (lf 131957301805228) (lf 131957301805228)) (lf 3449251))) (node (node (node (lf 11275411588) (lf 112163071557696) (lf 11275411588) (lf 11275411588)) (node (lf 3288719403) (lf 7822284277342989189172) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 1130507970007253012) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264484952) (lf 7453340380972290916390) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 117659959222418) (lf 8486313007608072929308) (lf 117659959222418) (lf 117659959222418)) (node (lf 34638307581975) (lf 131953610063926) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 1130500274633703462) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293467)) (node (node (lf 1335331) (lf 8043591156435308150824) (lf 1335331) (lf 1335331)) (node (lf 106115691405495) (lf 7896125303430559924288) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892455) (lf 6051162634893771505672) (lf 1892455) (lf 1892455)) (lf 3375445)) (node (node (lf 57727112241161) (lf 7084387488397454164012) (lf 57727112241161) (lf 57727112241161)) (node (lf 119860459299010) (lf 9150593983432754987092) (lf 119860459299010) (lf 119860459299010)) (node (lf 16108085478) (lf 6125057699778824273932) (lf 16108085478) (lf 16108085478)) (lf 3473791))) (node (node (node (lf 112161730035853) (lf 117661435084876) (lf 112161730035853) (lf 112161730035853)) (node (lf 91882494582086001678942224) (lf 8043699249423435006004) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002018649834406084) (lf 1130512368188047382) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986864223) (lf 8781695107665167712298) (lf 7986864223) (lf 7986864223))) (node (node (lf 120409073868947) (lf 8264979100320919928860) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362526761) (lf 8855401025763917086774) (lf 4362526761) (lf 4362526761)) (node (lf 15101305045) (lf 1130517867088445482) (lf 15101305045) (lf 15101305045)) (lf 3195179)) (node (node (lf 3557072931) (lf 7527136365566029725736) (lf 3557072931) (lf 3557072931)) (node (lf 106115624206496) (lf 8855419045659984740416) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870068535266394310) (lf 7231862342004387381256) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408225)) (node (node (lf 128104447402121) (lf 9150449846254446313516) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082829) (lf 1130484879457419272) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856689) (lf 7674566191972782178324) (lf 132507057856689) (lf 132507057856689)) (lf 1376296)))) (node (node (node (node (lf 1089541) (lf 105565196386356) (lf 1089541) (lf 1089541)) (node (lf 12483649698) (lf 8265105209906579554348) (lf 12483649698) (lf 12483649698)) (node (lf 6375989323) (lf 1130484879725854732) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 7969714100451206758426) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 136355548954736) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8486511179185817124916) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 1130534358689366042) (lf 135804250415255) (lf 135804250415255)) (node (lf 3383707) (lf 8560289168072744091736) (lf 3383707) (lf 3383707))) (node (node (lf 121506840682645) (lf 8265096193911231774748) (lf 121506840682645) (lf 121506840682645)) (node (lf 11584825526706189451290) (lf 116560715481146) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1843297) (lf 1130534361105285182) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 56628003282983) (lf 8265123222106065813544) (lf 56628003282983) (lf 56628003282983)) (node (lf 5704884293) (lf 136353804124246) (lf 5704884293) (lf 5704884293)) (node (lf 136355549880550) (lf 8191246156226359771144) (lf 136355549880550) (lf 136355549880550)) (lf 3441009))) (node (node (node (lf 13221601413) (lf 123157516910646) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 8264961099116549947444) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 1130485979774369812) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 7674593222366639472676) (lf 974951) (lf 974951))) (node (node (lf 954862087519248530) (lf 8043555121041219354652) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 134152566751396) (lf 7822284278442500816950) (lf 134152566751396) (lf 134152566751396)) (node (lf 136903762043093) (lf 1130534359092019232) (lf 136903762043093) (lf 136903762043093)) (lf 3293455)) (node (node (lf 1827007) (lf 7084324435803647606824) (lf 1827007) (lf 1827007)) (node (lf 4094074909) (lf 9150566947541339553850) (lf 4094074909) (lf 4094074909)) (node (lf 1013431976714764448) (lf 1103500669920936016) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195211)) (node (node (lf 126456052383911) (lf 8855247897879028072492) (lf 126456052383911) (lf 126456052383911)) (node (lf 14362927298) (lf 9150566957436944203852) (lf 14362927298) (lf 14362927298)) (node (lf 7584211023) (lf 7231790286609372577804) (lf 7584211023) (lf 7584211023)) (lf 3219847))) (node (node (node (lf 1155085) (lf 123158187999296) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 8855301945472603127860) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 1103500665894404116) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708437720) (lf 8191237165519779430438) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 50031738724379) (lf 7084369465202851627036) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 8043699250522946633782) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733373595) (lf 1130514568285077542) (lf 121510733373595) (lf 121510733373595)) (lf 3522845)) (node (node (lf 11208532131) (lf 7084369471799921393704) (lf 11208532131) (lf 11208532131)) (node (lf 105565935583414) (lf 7896161332227578953792) (lf 105565935583414) (lf 105565935583414)) (node (lf 61029808136231) (lf 7674476113383164837896) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 2751766537) (lf 8043618180232095678508) (lf 2751766537) (lf 2751766537)) (node (lf 14631395522) (lf 8855419057754612645974) (lf 14631395522) (lf 14631395522)) (node (lf 62129856716849) (lf 7969759128750899150860) (lf 62129856716849) (lf 62129856716849)) (lf 100066027552796))) (node (node (node (lf 647215) (lf 117661971955796) (lf 647215) (lf 647215)) (node (lf 106114751766697) (lf 9150503893848021368884) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002018649834291348) (lf 1103500666028621846) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 210014640652382) (lf 7674728344649111994430) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143888236557) (lf 105563585773596) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705077) (lf 8855419040162426601526) (lf 8120705077) (lf 8120705077)) (node (lf 14832803997) (lf 1130534359763107882) (lf 14832803997) (lf 14832803997)) (lf 3375405)) (node (node (lf 3557072901) (lf 8265006128515753967656) (lf 3557072901) (lf 3557072901)) (node (lf 12953452704) (lf 9150620994035402981440) (lf 12953452704) (lf 12953452704)) (node (lf 9076870068535266164902) (lf 8781388844198808289288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391845)) (node (node (lf 128104984289417) (lf 119858310889516) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871693) (lf 1130493675550572552) (lf 130305886871693) (lf 130305886871693)) (node (lf 1085498367919587504) (lf 8781650059574266019860) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 123156577386536))))) (node (node (node (node (node (lf 286739) (lf 105564659515436) (lf 286739) (lf 286739)) (node (lf 1044931881915941000) (lf 7896125292435443646508) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8707854109071898132676) (lf 1130511267736879112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 8781397859094644441110) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 119861129461846) (lf 5435957261) (lf 5435957261)) (node (lf 131953275011240) (lf 8855392017465150701620) (lf 131953275011240) (lf 131953275011240)) (node (lf 52232641372183) (lf 1130493676758532122) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 8781695118660283990078) (lf 3187075) (lf 3187075))) (node (node (lf 33537319477269) (lf 8855301932278463594524) (lf 33537319477269) (lf 33537319477269)) (node (lf 1405189058732654632) (lf 9150666024534118629430) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 6510338139) (lf 1130517867491098672) (lf 6510338139) (lf 6510338139)) (lf 3211569)) (node (node (lf 95119098552453) (lf 119858042454056) (lf 95119098552453) (lf 95119098552453)) (node (lf 13356277955) (lf 131955086458956) (lf 13356277955) (lf 13356277955)) (node (lf 7047274537) (lf 7674593206973476683784) (lf 7047274537) (lf 7047274537)) (lf 3359079))) (node (node (node (lf 1409392645) (lf 119858847760436) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898341) (lf 9150566939844758159404) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712209) (lf 1130494775330652172) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 6272640670563140157472) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 7822176177757792567324) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 9150666023434607001652) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 1130507970812559392) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293449)) (node (node (lf 990878240020267148) (lf 8265123215508996046876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1126004372998078618) (lf 131953878499386) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457315920) (lf 1130534361507938372) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309887)) (node (node (lf 10847144907794660253730) (lf 9150593959243499175976) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 116561924366530) (lf 131956428636256) (lf 116561924366530) (lf 116561924366530)) (node (lf 24294309962) (lf 8560262102494514708488) (lf 24294309962) (lf 24294309962)) (lf 3391859))) (node (node (node (lf 1188972292932182020) (lf 1523770) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 130304007577741) (lf 7822257255745224917044) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 1130493676355878932) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 8191264186018032074788) (lf 16712130775) (lf 16712130775))) (node (node (lf 152835740327954) (lf 6862999529118679597084) (lf 152835740327954) (lf 152835740327954)) (node (lf 3691405335) (lf 8855301946572114755638) (lf 3691405335) (lf 3691405335)) (node (lf 136354006221012) (lf 1130512369127571492) (lf 136354006221012) (lf 136354006221012)) (lf 3277079)) (node (node (lf 1297089471455658000) (lf 8486276985408123666472) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 4362592315) (lf 116561118134336) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 1130531064315183192) (lf 15504007331) (lf 15504007331)) (lf 3440973)) (node (node (lf 22542605918217) (lf 7527091331768779194412) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 8486466160781729382484) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 8191020978444014092300) (lf 7449927759) (lf 7449927759)) (lf 3473789))) (node (node (node (lf 9887797121270329483268) (lf 1736788) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7449600047) (lf 119858847760436) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522401300) (lf 1130491477466808342) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3113020) (lf 8191327237512327004198) (lf 3113020) (lf 3113020))) (node (node (lf 1270064576834265106) (lf 8486322014807327686684) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1107989974220161174) (lf 8043735279319965663286) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029609626) (lf 1130531060959739942) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326241)) (node (node (lf 12013854883) (lf 8264961092519480180776) (lf 12013854883) (lf 12013854883)) (node (lf 4362592289) (lf 9150539929242110165056) (lf 4362592289) (lf 4362592289)) (node (lf 131407277777095) (lf 6125012661583527231496) (lf 131407277777095) (lf 131407277777095)) (lf 3391835)) (node (node (lf 57727649128457) (lf 7527136367765052981292) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 8855446081551400173658) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792259289136) (lf 8560262104693537964044) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 131951865233436)))) (node (node (node (node (lf 1204357) (lf 117659287601196) (lf 1204357) (lf 1204357)) (node (lf 3959808043) (lf 7896161321232462676012) (lf 3959808043) (lf 3959808043)) (node (lf 8707854107422429315212) (lf 1130517864806744072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056437) (lf 8191210135125922136086) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 136353804124246) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 8486466143189543338036) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 1130507970409906202) (lf 119311441748167) (lf 119311441748167)) (node (lf 3252619) (lf 8560262135479863541828) (lf 3252619) (lf 3252619))) (node (node (lf 10478020867438799962124) (lf 119857237147676) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 33539064422427) (lf 7896071256936496496698) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376054863) (lf 1130511271360757822) (lf 6376054863) (lf 6376054863)) (lf 3424565)) (node (node (lf 774711505958748292) (lf 136350717116456) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13624729795) (lf 126458065109076) (lf 13624729795) (lf 13624729795)) (node (lf 7584161833) (lf 8781397851398063046664) (lf 7584161833) (lf 7584161833)) (lf 3441003))) (node (node (node (lf 4630814725) (lf 136351522422836) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 9150666019036560490540) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771728) (lf 1130511268005314572) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007253) (lf 7674728328156437577760) (lf 2007253) (lf 2007253))) (node (node (lf 117110136283283) (lf 6715389547731715719196) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661834773) (lf 7896044233139708969014) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 1130514567882424352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260685)) (node (node (lf 1564833) (lf 8486511165991677591580) (lf 1564833) (lf 1564833)) (node (lf 4094124085) (lf 8265096210403906191418) (lf 4094124085) (lf 4094124085)) (node (lf 123710025179345) (lf 1130525565549002822) (lf 123710025179345) (lf 123710025179345)) (lf 3178821)) (node (node (lf 100616656707747) (lf 98967589650476) (lf 100616656707747) (lf 100616656707747)) (node (lf 1630279) (lf 136355548954736) (lf 1630279) (lf 1630279)) (node (lf 16175177933) (lf 5682263784414951669772) (lf 16175177933) (lf 16175177933)) (lf 3375481))) (node (node (node (lf 145138219352073) (lf 131953878499386) (lf 145138219352073) (lf 145138219352073)) (node (lf 1062946280693907596) (lf 9150422829054728552500) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698602707) (lf 1103478675661520916) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 8560054953404329705510) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 7822230220953321111580) (lf 12282159251) (lf 12282159251)) (node (lf 7986405415) (lf 117659958689846) (lf 7986405415) (lf 7986405415)) (node (lf 52232909905995) (lf 1130531060825522212) (lf 52232909905995) (lf 52232909905995)) (lf 3195163)) (node (node (lf 15101075617) (lf 98967321215016) (lf 15101075617) (lf 15101075617)) (node (lf 4228341807) (lf 131954281152576) (lf 4228341807) (lf 4228341807)) (node (lf 23891607588) (lf 1130534363252768862) (lf 23891607588) (lf 23891607588)) (lf 3178833)) (node (node (lf 57727649128487) (lf 8264961094718503436332) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107521091) (lf 8486484175180238897236) (lf 6107521091) (lf 6107521091)) (node (lf 16108085478) (lf 7969687071156861091852) (lf 16108085478) (lf 16108085478)) (lf 3383707))) (node (node (node (lf 94568470126724) (lf 1884262) (lf 94568470126724) (lf 94568470126724)) (node (lf 62126769446957) (lf 136351522422836) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237781) (lf 1130500273559961622) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007261) (lf 7969786166841337839658) (lf 2007261) (lf 2007261))) (node (node (lf 120409073885339) (lf 7527109337371195686940) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362526773) (lf 8043744286519220420662) (lf 4362526773) (lf 4362526773)) (node (lf 14832853205) (lf 1130511270018580522) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 8338730055520019054755) (lf 8264979106917989695528) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362477601) (lf 9150548936441364922432) (lf 4362477601) (lf 4362477601)) (node (lf 127008828350631) (lf 8191075019440519381000) (lf 127008828350631) (lf 127008828350631)) (lf 3244383)) (node (node (lf 128104447402149) (lf 8265006130714777223212) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 9150666044325327929434) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192074417) (lf 7305604288900155785236) (lf 132507192074417) (lf 132507192074417)) (lf 100066832859176)))) (node (node (node (node (lf 1597587) (lf 131952938975276) (lf 1597587) (lf 1597587)) (node (lf 11544125602) (lf 8855392013067104190508) (lf 11544125602) (lf 11544125602)) (node (lf 6376005711) (lf 1130531058946473992) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 8560262110191096102934) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 131956428636256) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 8486484157588052852788) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 1130517866014703642) (lf 122610110881943) (lf 122610110881943)) (node (lf 3350935) (lf 8781695123058330501190) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 8486421093999130017820) (lf 86322065875085) (lf 86322065875085)) (node (lf 11584834534455804051498) (lf 8855301948771138011194) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101321431) (lf 1130517868430622782) (lf 15101321431) (lf 15101321431)) (lf 3227961)) (node (node (lf 1368103) (lf 8043744278822639026216) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 123159664394326) (lf 15235375299) (lf 15235375299)) (node (lf 132506789404841) (lf 7453367386077380771848) (lf 132506789404841) (lf 132506789404841)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 112162400469046) (lf 13221568645) (lf 13221568645)) (node (lf 11068316684945203691532) (lf 7822239241346715402292) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16107839692) (lf 1103500665357533196) (lf 16107839692) (lf 16107839692)) (node (lf 8121147495) (lf 6272640672762163413028) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283269) (lf 7527046286976412385308) (lf 117110136283269) (lf 117110136283269)) (node (lf 33538661720085) (lf 9150422830154240180278) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 1103503965234642976) (lf 66526963769431) (lf 66526963769431)) (lf 3211535)) (node (node (lf 1826971) (lf 6641602578033813061672) (lf 1826971) (lf 1826971)) (node (lf 4362575917) (lf 9150548933142830039098) (lf 4362575917) (lf 4362575917)) (node (lf 123709890961569) (lf 1130525565817438282) (lf 123709890961569) (lf 123709890961569)) (lf 3260743)) (node (node (lf 100066833784994) (lf 8043591158634331406380) (lf 100066833784994) (lf 100066833784994)) (node (lf 1468229559387799623) (lf 8043744298613848326220) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1957999) (lf 6272559594774731063308) (lf 1957999) (lf 1957999)) (lf 3473785))) (node (node (node (lf 11275411588) (lf 116561118134336) (lf 11275411588) (lf 11275411588)) (node (lf 3288719399) (lf 7896071253637961613364) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1130512368053829652) (lf 14698569875) (lf 14698569875)) (node (lf 136905775456473) (lf 7969849215037097885734) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269787) (lf 8855247889082935050268) (lf 1269787) (lf 1269787)) (node (lf 65425170161687) (lf 136351656640566) (lf 65425170161687) (lf 65425170161687)) (node (lf 1558297154224275482) (lf 1130507971215212582) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326235)) (node (node (lf 2617548835) (lf 8264952085320225423400) (lf 2617548835) (lf 2617548835)) (node (lf 12953575611) (lf 8043699256020504772672) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616135) (lf 6124949611188743929864) (lf 61029942616135) (lf 61029942616135)) (lf 3391829)) (node (node (lf 3288670245) (lf 102266124582956) (lf 3288670245) (lf 3288670245)) (node (lf 13691871426) (lf 9150621005030519259220) (lf 13691871426) (lf 13691871426)) (node (lf 1958118) (lf 7969732107153134878732) (lf 1958118) (lf 1958118)) (lf 3506559))) (node (node (node (lf 918828892453707908) (lf 119860458373196) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 91882494649641645491191824) (lf 8265060178308352278580) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406036) (lf 1130514567211335702) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986864191) (lf 8560262124484747264048) (lf 7986864191) (lf 7986864191))) (node (node (lf 981886983818403986) (lf 8486340029205837201436) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120705079) (lf 9150548930943806783542) (lf 8120705079) (lf 8120705079)) (node (lf 15101305037) (lf 1130522265135022122) (lf 15101305037) (lf 15101305037)) (lf 3244331)) (node (node (lf 3020234789) (lf 7822284270745919422504) (lf 3020234789) (lf 3020234789)) (node (lf 12953567408) (lf 9150566950839874437184) (lf 12953567408) (lf 12953567408)) (node (lf 9076870068535266394278) (lf 7453223270889304653832) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490145)) (node (node (lf 97318121808009) (lf 112161729380396) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886871749) (lf 1130485978969063432) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057660081) (lf 7969714097152671875092) (lf 132507057660081) (lf 132507057660081)) (lf 112161460944936)))) (node (node (node (node (lf 872488965) (lf 1474612) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 9150548925446248644652) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1130485979237498892) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 6125057707475405668378) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 6346436651858344083484) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 8855446060660679245876) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 1130493677161185312) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178761) (lf 8781695132953935151192) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 8486457122796149047324) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015911276715) (lf 117660227125306) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018385) (lf 1130512371275055172) (lf 53332690018385) (lf 53332690018385)) (lf 3522875)) (node (node (lf 56628540153895) (lf 8486484150990983086120) (lf 56628540153895) (lf 56628540153895)) (node (lf 5704818693) (lf 123159932829786) (lf 5704818693) (lf 5704818693)) (node (lf 131957033582760) (lf 7674755336560062316552) (lf 131957033582760) (lf 131957033582760)) (lf 3457393))) (node (node (node (lf 11074183301) (lf 126456051843126) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577771) (lf 8855256909476329340980) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107603027) (lf 1130488178797658132) (lf 6107603027) (lf 6107603027)) (node (lf 974935) (lf 8781397866791225835556) (lf 974935) (lf 974935))) (node (node (lf 954862087049461892) (lf 8264916049926136627228) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134152566751380) (lf 7896071254737473241142) (lf 134152566751380) (lf 134152566751380)) (node (lf 136904298930391) (lf 1130494776941264932) (lf 136904298930391) (lf 136904298930391)) (lf 3326223)) (node (node (lf 999903581619568790) (lf 7822194198753371848744) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4094009373) (lf 9150593969139103825978) (lf 4094009373) (lf 4094009373)) (node (lf 1013431976714698912) (lf 1130525566220091472) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260747)) (node (node (lf 126456052375714) (lf 9150395803058917769260) (lf 126456052375714) (lf 126456052375714)) (node (lf 15436669122) (lf 9150593979034708475980) (lf 15436669122) (lf 15436669122)) (node (lf 7584210991) (lf 7305577262904345001996) (lf 7584210991) (lf 7584210991)) (lf 3375485))) (node (node (node (lf 42333143932933) (lf 126456722931776) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228243499) (lf 9150449850652492824628) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 1103503964429336596) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521933528) (lf 8191264187117543702566) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 50031738707987) (lf 100066027552796) (lf 50031738707987) (lf 50031738707987)) (node (lf 135802505322663) (lf 8265060179407863906358) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066955) (lf 1103496269055787046) (lf 122610245066955) (lf 122610245066955)) (lf 3178785)) (node (node (lf 11476967587) (lf 100066832859176) (lf 11476967587) (lf 11476967587)) (node (lf 1581121) (lf 8043735284817523802176) (lf 1581121) (lf 1581121)) (node (lf 13208400242012188368934) (lf 8191020976244990836744) (lf 13208400242012188368934) (lf 13208400242012188368934)) (lf 3539285)) (node (node (lf 7046766629) (lf 8486340038001930223660) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 9150566962934502342742) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 7674638245168773726220) (lf 62129454063665) (lf 62129454063665)) (lf 102265050841116))) (node (node (node (lf 148439304618000) (lf 119860995244116) (lf 148439304618000) (lf 148439304618000)) (node (lf 132503030833321) (lf 7896161325630509187124) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 1130525562327777302) (lf 1761367) (lf 1761367)) (node (lf 210014640652350) (lf 8781532989073698357310) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 33537319477275) (lf 7527136358968959959068) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120606761) (lf 9150566945342316298294) (lf 8120606761) (lf 8120606761)) (node (lf 14832738461) (lf 1130507971886301232) (lf 14832738461) (lf 14832738461)) (lf 3391789)) (node (node (lf 88253503491431971867082756) (lf 8855301938875533361192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 9150666030031676768320) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 6272640657369000624136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)) (node (node (lf 792726454291169416) (lf 126455380754476) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130306155323589) (lf 1130494775062216712) (lf 130306155323589) (lf 130306155323589)) (node (lf 1085498367919390896) (lf 6272640665065582018582) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 131952670539816))))))
set_option maxRecDepth 524288 in
private def p36112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f409c8135036e353c6418c9d00320f7469d84d112ca25544d082d105e619fc4d187cd0cb61a742c087990bc500be7ca865d025e32f47a68cd1058a0b746418f97018e1b04343869f005e07c460c80230d170224023402f8d22087c39f8f4d19a208f467e81590cba3e5416282dd19063e5c06386c10d0e1ba47cf86c30d161a247ce8d43005e3e84011805518313e86331800d06fe0f6c69d83830752349a7cfc01d007205fc15a8c62805f056420083f51a4e34ec017838300193e76162865d05ba320c0978cbd1f2e031c362868f0d723e54348873f047a33f43358665084e024409e8d4f0a7e3ce4291807f041e25ba7cdc55507713e661af81449f2f026c09a8c9c9f2b3d34668873f038207747b98c188cbb3d346688ce9038a19727c8ceef04e519766748f911a1a1974348873f047a33f412e813d0272353c6418f3900fe1ae434786ef059a3d2232ec6910e7e3e44686812f197a19940448c19006204e432e835d1f2709f402a4f919e9a334467481570d22087c334866504d2093410e80111f263e44045805318313e4e79c813d1a9d3e4612b866500fe3d1c35c835f0d1e0d7437782c503493d3639f8691043e1994120824319fa343412a813d025e353c65e8f39011e01fc35c868f0dde3d3467481cb1e8e3d247c7c35f058a0d727a6c73f0d22090467e82431a1a095409e8d4f1e7204e4641812f197a023c03f86b90d1e1b1435a86870e0a04d464e809b043e05747a682731f1b07040db8f8b858a031a7a6c12f197a1cfc34882431e9906567a38f3903293e2601080469f0f07b402a4f8586de09ca7b7c7bb0dd91cfe61d86911f0604bc65e80830cd23e1467e82510e7e04f409c81351a9e320c64e80fd01363ce47b7807f04ba33a40f581b7058a031c36086c30d0e1a2c36f86cf028e141c071473f98761a440978cbd026a327407e8f8519fa19a4128815d19d2097400c80830cc604f409c83dd1a9e320c69d8f390136134439f4f8598761a447c1812f197a020c10f86650cc608ec10e8cd1003200a409a8c9d01fa018c35486870d9a04f409c83dd1a9e320c69d809b09a2038a7c1c6690cca093c7c0c2531eff057c10e4691825e1a427bec7bb0e613dee20a807f0d6a1ae4343868f0e9e1cd4215850507611cfe07186cf0d161adc03f46918d223d2c67e8cbd027a04e409a8d4f1906327479c8f3d01363dec0418089012230ec60c8d43006201cc1ef83f5080234ec69384d10706038c1e886d30f2e1cfa7bdcf6f041601fa7b7c09b1edd3de612a836f011e3dda7abcf570d793dde0a2807f1eeb3d0436f4f73806201527b8c09b00fe3dbe35a86b70d721a1c345868f0dbe1b3c362814701c614140644f6d8d1e3dae351804e9ed306947b3c6c71ecb1e5c3784f63818e011c45dc6c10f761a7a348c8bb0cc63d2c67e86210c2e04f409c8135025e353c6418c9d01361a4469d8ef31a6612bc2438a1a9ec31f3c3d24f5f8122350a7aec03100a53d6e1fa83d89eb31b240ad8f57834a3d5634a86f2917719ac33186210c2e04f409c8135025e353c64e8cbd0a16141c2688f3d1a763bcc1ec84af1176287409283f50a7d3d4e2d38f518fa21e363e1878c9e9f1bcc03f86950d793d361b78d0c9e97199410c41958262353a0c6c18d002206527a4c15b03493d1e1398f4580fe3d0e3828f418f761ad279fc663012609cc38286870d6a01fc20984151e6d1a4664e8cbd1e7a3ce433586650cc613444ee820f117a038c09281230d9e1b4c01c80730d161a441ef86b70e7e0f4403f83830122349c2008d429e7b03e407d80fd18c630ec79dc03900dd3ce63318421083a3cde6998ef31a753cd60ae81b69e67185c307865a9e6305740dc4f2f8faa1e7e2f1869b8d361e7a796c6350cfe3ab675686549e5700dc02a465d8c46185c17441698c5e12f432e416782ce05a43154f29828214a2793c6350d013c9632a86990f613c863188f209e471a743dfc7bf0ccd3c8614b82be9e3f19247894f1d8a521f063ba86998d321f0433346598c5a196278dcee300353c5e3168447097a3c5a78cc6410d013c5e05a84769e2b109c2fd4f138c5a19723d4c7a90c151d663da87589e230afc01f818e9e1f18b42ca86450cb53c363aa87658f9e1d9232cc5950cb13c2e0a885429e13135c783c60b0ed21ed43d44f058cca0c9c19482a5042d1c3e3da870e9e07005400b85489e03187c3088ec49dff1f343e7879882c305840af832a9dfb0cac77dc15f042d3bde27a8ef69df313dc77bc1531deb04bc1bb4ef3871e0f72778c63105793bbe37687bb0e090cae332832a8e431eec3904eed8e6e3bae3cb86c69dd30a6415e4ee78aa63b96333877f0f6a1f12771c16102c618aa253c64b077e129a770c6470a353b7e27b840c9dbb191432f4edb82623b2a76cc09d01753b5e27b84109dab16cc33946618c5a1982769c5a30b3e191432e4ed183ee0152767c1fb00a93b363dd874e895b12b430d84a69d97302c2688c149d930e1c1df4ec78b6618843098ec589fe19ca761c3cb09aa3b0633387651d7f1f3c3df4ebd82ca085275dc7b10efb1f0c3be4eb98cce1c043d087c69d6f18843098eb58b663ace27b86729d630f2c26d4eaf8ae23a9a756c7af1d571f3c3e64ea98896113400d45bf8b7a16fc03f4ea782ca06fa752c505088a1352751c26f0465) (ReplayFast.packedGroup 6 0x3c9a361cf4b04d2198c30f86170d8627ac017873f04b6411c4a186e9129216ec2e485770afe252c779863512763ff409a904a9ffb3d14045808f1ff9412e64585a5192924ee33189430cca24ec335860f0c4618847678055057a00cc01b893708f60cbc148893f209310fc75f504784d227ac39f86c30396075c0f18cbf1f8a2ffa822c1cb19b93ef60e58c889d973b2c5fc49eb8d8609a433186170c4204e409e812f0bae0df47eb85710ad212bc4f58fbd208a250c2858940a08b07941b78cba93d7198c49e89ed13d6142c81cc1e51a951b0e13486650d8640e4821c6230c2e04e41745041806a014a81fc61f0c2e175c2e985970af540f612a825719a540ee001804aa07309a4806869d206f19941ae81b30bad3f3e81a82551e8a3f3c0278c14a06b013c6004fcf884210746048fcf1a51407e210841d203d30fe81a8c3f183a03ec6104c3f820a03f461f5035988632140808c22a067023c61150278d761bc403f85cd0359403e813900f18513f3e7e79012a063198c6798ef319e140be33183d920260f7c816c01f00c940ae3d686ee9293187c30b86e90aee16542dd8948a053070c0e68bfca04f08bc1128cc0a04b1eb43515023a02a199433180c701920b1423f835d06be052428e851b0a123392810c663083e108c80fccdd1de6336a80ec07f1f6a033280ac09b2029406e3e7871ca03315642ae8d30a02f0e242085015826a3222809c6631de60f6461883f51a554046047808b17f5403e1108c24a01b04e439f812f1fad402e66e855d1a5140263de86aa9e8b3d1413a50078cc6322464a855d1de6324a75fc60b0cce3afc3d25005a0021a02801cf272003199c75f87cc9fff3aac3bd4ffd9db62fea7fdc54f1ec3182c7b0877a9ff33b942a747c58f8a199a7fbc03b00dd3ebe7d786ee9feb05441be4ff381fa01fc0328ff18d6a1eec3544fef806201ba7f6c0531fd719ac0188033024d3fa620f84231a511a5e39d869580fe1a5c35f46878dda1bcc34386950d3e1ce47d14fe78096000c0d34fe58d7201fa347c07f0d6a1ae4343868f0d3e1cd47d1cfa300953f8e03f83b30d723f863d6873499ef33ec3298cf69fbf055410e4fdd82b6069a7adc6631eb53f6e0d28fd981363ec67d886f09faf1994311861705d20df41ae4fd5870a3f4e24383b89fa315741d94fcf803e011a7e6c03700a53eee331841f0846340c7798d009f4300cc0294b7b9de634ba39fc73f1f063d2c0178fa1185204bc675808504b619941be8ca306ba0b7409e813518da33e45bd8c8a9f4300bc39f8f830cd619941308fa1025e0df41ae82c505ba04f409a81251f7608947e88425010a08947e68c6718ca0dbc7e74fd1997232647de8fcf81fa22ca7e6c26100fe1ae434786c5018e3f3404d8c989f9b198c06380cb0136121c2d28fcb99263bcc64a4fbb9846307c61c8c21011e10947dd4fc98116078c03f86b50d721a1c347869f0d8a3f1e0238001018d3b3e01a8ece9f533ea403f4fc5806a01527d0c02f0e7e30ac0978fa09f77026c7d94fab8d8a031a7d2c03300a13e86130866506fa32941ae808305ba04f409a8c6f1a1232345bdc42501fa3dc239fc73f00761a4401786690cca04f409c8135025e0df41ae82c51f4a3e840f681ef036617f45bd8c6718de32041b78faa96f73eec212837d16f632946468ceb1806026c13080891f653f0e7da807e96f7096c7e1836f1f7e2dec10f85db00de33ec07c8f789f8732145fd809b01163ece7d9807e9f831eb43624fbb86fa34246a58fbd1f57176c5bdc5c516f53e867d2869102ba00ec310861703723eac12d8fbb0ad612bc0c7821f1f423f0465c8d2f08463efa7e0c42504b63efc656848713093efe047836f1e8d3e866338c7f011e0dbc2128fa09f7b0dbc65c4fbb86fa19a4331861f0c2e17f42ba8ef312fe0dbc7dccca31f6f1694657497f8b7625fa7dac6c51f5f1eb435c4fa586fa1a440ae803b038206e47d58faf0ad601543108617095e19943318fa503c62fec5fc8c09180230541b78423090e2c3c5b480dd1ef13ece35d8fb19dd6031a7d7c1c100aa3eb60f181e5182d3eae6528c8d19d631bc68482610136109406386c50d1e1ae403f808900aa300a7d4c6bd04ee3e9e34a870c9f4b078c5fb4fa3800a0eca7d0c25b1e8d3e7e2d28c769e9b046c79d49a18f761b0239fc6690d220934017813d027204d409789a104c23e7c7a681c11ee61cfa7cfccc318d2321c64f8ccd011e10947b88f9d81f203ec0378039188d3d360178691134209840978135027204f4334824d1e9a32946468c6f1a1210947cb8c03006201cc03780f91ee2024468383f50b4a340a7cbc02301123e560238f8b80fe3d067a0869e9e9b00bc34889a1025e04d409c813d04423e2c332837d06ba0b147a64f8b8cc6023c04985a519663d6c6574f4d84c2198c7a68c8518ce32e404d84250b4a01fc65786b91de61a3c65686c5090e03327a6c2611e9a1c1434386b50b9201fa7a6c2611f0926860978135027204f43328ceb191631b467c8ca304b6026c212808f00fe1ae434786c506fa3e2c1ae46d38f2e1b4a39fc1d703ba300a374c5c5128d1b0e1ae869d825e0df2348c66505a100be33486650d223d3432e802f049a0b460b2821c805f19747a686910cca198c31186170c1e0d0413482bd1f2a00bc1ae827d0502)) (q (ReplayFast.packedGroup 6 0x97c0958c67011201fc35a87bb0e9e19ec64185d30bb217c463d90d58a4610ba839c35f05153dd6640906f0d4315a42eb4199825604dc09a813303321a846338c7118fe022413190b71eea01fc35c87ad0dde3f7c0e38c69212e31b40ad81ad0aaa175c8374fdf8cca3d240d28fdf18d93dd609981350d4231c4131812b18ce02248398c6e8d4304ac02286a11eea4336044901119493dd63508199026604d43118617032e0bb409581371eea07340e38cff1a12329485590b10f2e1b1c37290cb21a2066a7bac1991eea43061318f62a02f19947a481a51fbe328a7b1cfc70ee21bcc0d2800700063d8a350c199026e19943508f7504c6430480b8fc70ee21bcc7a481a521933f7c67c4fc78d4e1b247e350c18d423dd41318199025602240408c231276428c6218ca3012e3ec47a450178d423dd41318199202e1e5c35d86f10356155403f85d7216b109479c50178d423dd40cc9017219642d27d7cfaf035542d60cc8133026a188c30b819705da04ac09b866b0cf6141c65e85d30be214fc56950178dca1b1c3508f75033204cc09a86230c2e065c176812b0cc62594868867b1582066c14185d319793dd60cc8135025604dc33186651292329c68c8089008e1a7c35187bb0f5a1b0437180c70196025428490c88d4304d40e081c703aa43343508cc52182346a350c6a103824334145812b038e075485a8199026604d43118617032e0bb409b8f7521621e5c86890d5202e19ec83c8ccca1ab04ac09b90d32196353c2f78d4aa1a732ec2f78cbca1a3198c33283471561405e0e081c703aa04dc866828b1eea19ac33186690b4a19ec69b8d4b07b20f742fc9016a19f32bc7798caca1971b9436386630cca031c06580950a0a432607b80f9028d3dd6867909719f2432c67d46a183824334145812b038e075485a81370d423dd486490cf999a333c33d85ef19a1433609581c1038e075485a813706be1a847ba90c9198233347a582810ba619ec66850c9826e425c67c8cfb2192432e2f790c6a193425c2e990c78cf633f2862c7970e49430e6519097193d42d60448081011a327c65d8c231966090c7e9c5f9050d3dd60cc812b026e42c43cb86c70dca066c65c8cbb0cf6427c65e419b8cc619940cd46a1833204ac09b81350cc619946538cc50112425c67690b10f2e1b1c372819b818e051404a90b4833304ac09b81350cc6066416a86a1194e34640e081cd038e07540cd819f011233fc6628d1b212e33b4860835f1eea174c68e84250b4a01fc68986b91de60f743d68d1106fe1cd47e94f758bde17e468e8d17084a148c03f8f750291430684b8ced0cd6198c334828b20f217bc2fc8d1d0b4a344c85fc3d9202e0f720ccc12b026a04cc6338c710112098c0cc906720e707347ccc1330256319c09a8c7106d204dc63f90b700fe1ad43dd870504f2176483943c998f641a4641419982663e6460f801f026e31fc85b813518e2098c0958c67011201fc35b87bd0d121ad43dd86df0d3e1aa43318665008e07040cc83c901ee03e40a28063217b0d7c85dc21f05090f26099812b18ce198c00b8095013e0f740068c3d18ee0f2408280649f3304cc09b8c7f216e04d463882630256319c044807f0d6a1eec36f869f127630f401080470382071c6348f991fed42e68518c1ea16f198c20e842118ee3bcc63a46a1825604d4331866505aa25246538089008e1a7c35087bb0f7a1ad436086ab2166095c12e8cff19da3d2c851821d043e30b400a8063216b03e407b50b3826a04ac6538089026e346433190b318aa025c06484871a223bcc689841d00fd42ce09a812b194e022409b8d190cc6199404f80f701f201fc20e8417084240bc689506799fe0b546374f9981f204ac0998c6918ce3e6483350b184ba056c35d86f100fe06b42aa85c70bae3ce46a750af81360c5416a80e1211a3f0436846fb8d7a08443b886faa15b17bc2e850ab8cca330c7bf8ceaa15342a464e509782be425a854c31519f9429e1ee8d02a14b1afc1db873b8e521cea851c665047a0862850d02119d2427e2f785d28dab0d4c07087270ee21b527f8cff100fd3b3603f842f1d9a1ad284ec0890256328284dc099012e32240998c6aa13333ac18a8cfea12f199411d821aa127424c37250538c3e185c8295095862a0382848c0812121311e00f8021188e30747fb8c50a12701243cb86a4a123018c024908fa04a1ab2846c09b018d422e18a8210a113111428284d6a10f04ac0945085843a0942841c089028a031c840cfc10dc541fe39a83b2a0fb188c30b82e48d671d4c39486b28d63018c37d87710d6141ee643907984860a127fbc2431fed1a5634a8752a0ef05041bc50758df600343b88692a0e704cc09b85d320e331fc837c67b19053d0603f8f41009141b60078031025203da835c34106f141a62f885d2a0cf19ac0958285048604a2832c7d10ecf1f0c3b347b38f6a1eca831c6bd00fd4186647813318e11d5e3e18756a0bf0f74689505d8cca087282dc12b06f5416610e8ceca0af19947a481a51fbe322a82ac1b305c9414e2e98576a0a340341be9036a09f18fc2848680a09b344c20f8d1ca08f04ac1bc4ffd8432322a791cf4d06f927ae1108c869277198c332893a9293198c332801f004230b462a893b813e045c07b47cd852a0d3418c471d9e461c72374c7cf0f9a) (q (ReplayFast.packedGroup 6 0x1eec3cb869f0d761bc41a481c1039a071c0ea894921460a2c83c8cc1199e056c12e85ef00fe06b42e38cd0929342ac0ad825d00fe06b47dd85550337175c686419986be06643358141012a04941a2908d0d821eec34f86c70f2e1bc41a481c7039a070436287ad0da2026c07c819b01c6038426886ab21563424104813d21311aae8519079199a330409e90af19890d260448f63008e095c12e82650006008c85581a9214615542eb8cfc868b022404a83451ec6095c12e8c8d2146322a1a2c095038207340e38344833703e404480950cc6066c3cb86c70dca42340658147192a11fc28e8ef30a36324c2438c9883370224352819b00910d1683d8c8c83371bc435d866b0282025409280890cc61994012819b1de60f647ad83f900da347c6908219082a33bc12e807e8337008c0018cc9068a07040e6819a868b02247b181a904c609942aa8d130bae19720cdd0791a0506663358141012a049407c80890cc6322404d908d0d821b1c36287bb0f2e1eb434f86bb0da20384071819919ba0f641fc90b319b106662688ce5027a335c1a283cd00fd025633186230c2e19940998135026e04ac0cc8f7506920254176909d19ae339465090db21d2334c7a5821d043e005407b80f903360da48688cd52196428c3cb8c270d5e018a0cdd0db213a051484186e521361e5c62586af1276018c6134095825604d4334869121e6025420e8425082e108479c90310bae174c2b88cad1a2234ac69485f120263d6c1bd824f1a020da411289e4812b43cc34883491eea04ac09b813502661aac6768ca30112066c03f86b9012a1eb40008faa83371a44651866b0c2e1994310826704b233f467585d70ba617c42b8853f19ea12bc6788523090e0d3c59a40959eea04ac3488ca3011204d467690f30692198c33286b50d721eec3d686a90d3e1b7c3628047018e066c0e0809506be0da407b8ceb01f20a1487f821f00c51aae7e783491eea04d435580011292031c12f8fc28d573f3c87983491eea04d433186650d5603dc00a8017012a0f7406386c10d8e1eec3cb869f0d761cdc023807f0382097c13081b91a2634742aa85711faa34427e7c12b008a022480880811f9e3292355c12b008a43e4866813521f2440407c90f306923dd4095807f0d6a1ae487f87bb0f5a1aac36f86c5044a032c87e8ca4a203097c12a8cfea1f303e48798f75025604dc09a81330cd6185c332862121f23f3c87f807f04be09841078ca71a3a175c2e985f10ae214fc68b84af1a22148c2438b34a1ff0d247ba812b0d6a1ae43dd87ad0dbe1b1406380cb012e43ec87ec509028d43ee611893b18853f3e0958089011a32cc6118f5b1f9e32ba87cc0f9025604d404086ab043e082c03f86b50f761a7c02381c121ef0de414246ab810243cc1a48f75026a018c35686ab0f5a1ef436286b7019601fc23f848704be09846888d1d21eb15c41e150f38d220d247ba812b026e04d468c8cb919f2022412f90f300fe1ad435c87bb0f5a1b7c3628367033543ce348813719f2198c33290f11a6e3bcc1ee8d2f002e0e2420a842301ee349469f8d4f01f200947ad85d3187217c484882251a110d267ba8137026a0d241658d18a1e3106c20f8d2f1a9e43be2b885d6a1db353c67bc5a51a6d0d260cc812b026a198c3328cf7213a335c650901f21b643a46698f4b043a087c00a815f01ee32fc07c83490f7a1aac0318c27214633541b4825903b23d1a1a4c6b70dc201fc1a48144a1d3066486d901f026a335c84e825f1e81436e00f8021184e24ec62550b3804a012280fc663203d33de33186650d2233dc20e8425082e108479c90310bae174c2b88d291a560f7480985f1002e007c68080f7044a03e48484cf78d223dd4095813521b61cc439a87370f761eb43cb86a90d3e1ae43638cf7004643a46538ced2166022413080471a3a07843508d1aa1d7099c67e50e985963dd27e7c5a520d232f267bcf75026a33dc1658cc499ef04d47ba869121ba436c39b87970d8e1cd43d686b90e621eec34f86a9058a04ac09b80450cd205740db81bf038207ac0f78cf721ca169487085d30ae2176430184270596329c8598cff0112082c7e750e78d2219a42ec85fd0ae233c46808cad1a22097c045902d86d209e267bcf75026e04cc331861f0c2e19a433286211de60f641ee84af0aea0f7c00b85d301ee180c67b80f91eb6121c6188081205943961658d1299ef19a4301860f0c2e196c331866507b23d6c218824f0992223c426880f041a33da86dc2c51eea04d486d82cb1f35438e3318cc91de60f74663837f21bf121c1d84f9b8cc6344c77983dd1a2200641bf84871f3606fa86dc6911eea04d486d85a521bb0b2c67650db858a3dd409a90db21ba437c2aa8fd521c215c41658d10a1c30b2c68e50df837e175c0ae8cd0a1bb1a447ba812b026a437c2eb86910aaa3f542b88d11195a437467850df9a3a32f467e90dd84be3e5a86dc1c1036e06f40ae85551faa43646998cd10ad607846a850d98ae21a8466381e11a6141be2aa83b29eeb04cc09b8c7f216e04d4638819918d61a44636825f0256319c044807f0d721eb439a86b50f761a7c7ba8fa320dd435e2aa81b89f47175c2b885551f4631d27bac133026e31fc09a8c71033231ac86b8c6f03ce3dd286bc133026e31fc85b813518e20664635869118da) (ReplayFast.packedGroup 6 0x19ac33186690cca095c12e826519fe33b468e821d0432428c2e98019185a17c413f83dd1a2e103468983e312c13d9604d8345033219ac33186690cca04bc1ae82c51eca32bc2688fd904ae09741328ca5194632f47a590a30ba6308c2f8827f196610341f189909fb33f6480b4f658cc6199477983dd195a0064243821d019a328c363825d1eca3d22811cd19025e32e24b7c345018a188c30b834105da25ba80ac663202a06ac37987710d7a01fc1e685c91a6e353c779903ea02b15542e285d71a9d3f5e332834712b51be616a82630262423436387970de21be480b81c1039a071c65290c3050a056c18a8d1f843e0842625c6c521192abe64c8131190925be16a83471063199441843458332031404a86630c46185c332862119123284097813105da335c67283450d82134466e8ef307ba336c2578019090e0874669831506962aba360c34b21a10d160cc8ca10262339480f80c5025e335c311861705da025464486630cca0d1467485d30bb21b04669821d0432006410f83dd19ba13444a2828119aa022c12c8fa8928b198c3328ac1069a2c42360c095191203140cc8ca1025e335c18a86230c2e0bb433282cb10610d160cc8ca102623394097826b8cf6335a0ccc0950cd6198c332814101120664135813d068a3224672901f1a3e1b04162835d128a33a44b7827d1896334c10e90a3212e00646138125197e0f7407e81dd19ba13444544c4b84c201fc35a86b90f761eb436f86c5204525be80f86650432334c1308f7101f203ec07e8c4b1e76309a4a2cce5028219ac33285d30bde0a042f8828319ce0864670853f03d2334c2918945041a25ba360cd1f033209ac1a2813d19ca407c80a80951912022484690830d821b1c07e87bb0f2e309c36f86bb2146052403f8cd30a460984670906919d1347e1358141018a3f5a4a4c21f1e750d161668089012a3eac1a29027191a321c84b8c8b04ba07447b143459f56022404d908d21061b0436380fd0f761e5c34f86bb0de216f41a289488b7b071c1a4c023008d0d160448345184a425c0e88c2904ba3d8a1a2c1d1069109ae0cc8089012a09ac68f8fab068a323c67f809b211a420c36080f901fa1eec616869f00923fdc0118cc4868b09ac68f8fab033202240a0866504c63d8c0e081c703aa16f410c90af0136423484186c501f203f43d683450e460dec1a9831518523fdc66050af812a199410c8c8d1936322c143815b0bf217bc64b8c9d0832169403f90070d7240ac0d645bd9a3e09ac04482631ec6071c7d580c50c46185c1768199012a198c30f85bd191a321c84b8c8b068a0a042e98c9d2096169477990070afe16ec58245bd8112098c7b181c70282198c04d908d21061b1c36287970f5a0d1435d872306f60a0403f83530ba60c5406e8f750b7a2bf268fc26b0282031404a813f033202246448cd70136423468f90830d8a309c07c80fb0f5a312c3918f3b215e334c12f90bf862a0d4a135c2cd04d542c62eb85950ba542be10f90a30482335465f8259213b07640118273008e3e2e81287089a3f025464481990112199407e81450d561b9418a879719a61abc10c821f003e018a355c09b213603820ccc089018a19941af8199058a0d7468f82d50d56416484e8d170d0a007400f8023004a30b46628d0f00e23fdc1fc90671a26073412b84131f16013a342c095191e026c044866300921a7c3dd86850d820034064837f08fe0f746898385077a344284ec095191e026c0a080c5027e022433190af00921a7c3dd86850d820034064837f08fe0f7428d8d130a3a4272857c01d003e009461684011a1d427604a8c8f0112012434f86a30f761eb434286e3001a051c1c1909d1a1d4166332815502b6416284ec0fb01fa315461680390803100403846ab811203e484e81470dc61eb435186aaa1430e1c1de509d8282025433282c506ba0b54647809b018a04fc331851d0a3611fc06486c10f761a7c355c66b0282025409280f90cca0b141ae82d5191e031409f8503011201240278023038207343559066a137198c36886cf0f5a1ef436286e120f703240a3903d88fe147428d4d1f86be19940cc82c506ba09ae1658cd683330d7c04480c5012a06641a28c89211a1b0436387bb0f2e1aa434f86bb1a3e01fc1358cbf2043008c0ee804684d702241358047003a007c6138ff700de3354120903c84d70254644835f011207041358cd51fee0a14613821f1f87007c7e14d1f8cc6188c30f86172042407c6748ce50bae04f41768cd721a20da41e68cd519ba4284779857a868b022404a866b0cc619a41a28fab1a3e32348138c87212e322c12e8f63038207541458c9b0bf217bc64e90bf2095409e0448095038e055c7b18fc704ca1dc464e86f3204d347e7d583450112423436086c70f761e5c34f86bb0de2347c6158949003e071c0234fab8112073412b8f629a3f423436387970de21b043dd869f0d520d140448d1f1f563d8c02382650006008c7ba902783523f3e2aa85d69f5702240e081c703aa0a14145821f1f9e3eac1328f750bde33ec84b8cce9f9f19940aa8003043a30a47e1c0fd00c53eae37881ad0aaa175c8138f7599fa425c6684d1fa11a1b1c3cb86f90de21aec044815b04ba01fc7b181ad0382155414285d7043e084485885c7062a04f468e434581120d1484686c10d8e)))) (q (q (ReplayFast.packedGroup 6 0x333e2e985d70cd6198c30f86170cca427c2f8857b199e14fc6a08ef3212e148c69c8cfb09a20c5459c48ab832a09ac2eb8555079204b409c8199194e416468c8089106225840e681d519fe427c68d48318cc610742108d131de634420cac26b0ba60f2409681390332065404a866b0cca22ac131825704ba41846538d1919da33fc10c909f214617c413f8d1b024a30b429f8d1703aa20c2455c26b0ba60f2409681390332025433586651912328466b8ce504be09646698cd50432427c85190970be209fc6738125184e32fc29f8ce103c220c607e8523115509ae1e4813904d6171e2e3826504ce335a2e3cce904c63472135c831079204b409c81990cca09ac6748cbd1a3a353c79c807f0d6a1eec34f85c719fa08740af85bd19a1171e04a8c9d1e7201fc35b87bd0dea1b3c331831502b6084410f8f3d01c20394004800109a234ec77983d91a660f7c7f98c3b1eb63dec6a1426b90620664331826b19ca171c20f842316f72dec69b45c78b8e33e4331807f0d721eb439a85a51a6e3bcc1ee8d2f06fe3f422e3c6630cca087400c815502be0f746668d37038e107c4b085550aba0efc697426b90620f2409c85c719b209ac7e18fb9039a071c8554fc3827219ec82c4fb9884a01fc35a87bb0e0a04e44b0867b0cca33b467f8219043e170413a4f5989a2340a66cc3c9027204b42e38425012a33646448c8f190a32340ad81cd06d242ba2e3c425106202543318f5919123ee4645904b00fe169477983dd0d72401c2e38c929f730254332821d212e00640aa8c87038e25842aa855d077e324a7acc3c9025a04e47ac867b194d3d66212883100fe336435a87bb0d520f2409c867b0cca33b410c90a3043e3f0c6164cd9884a20c403f86b90f5a1cd435a87bb0d520f2409681390cc63d3c77983d907ba0f7c1bf8f590712109c7ad8fb919b23f4461880fd205d336666c8c27004a03f40324f598cc60f2409c812d084a01fc7a783dd06fe3bcc35c87ad0e6a3d647dccca11fa232b27acc3c90cc604e4212807f1e9e0f641ef86b50f761d3c33d8d170a4610aa7a7c67b133b16946894831879204b4044808b0102023465e8ca5184632cc8518f5b1f710f260cc81950cca31ac63f83c9216e20c4636821d0032057c63481c7133a320c1328f4f12c2022c04090b918dd3d3e2aa855d077e31d24cec195012a31940cc8c7f0cc619944188c6d043a00641ee8c7709a231ac0af8c69038e086485b83c90cd6175c2e9855512de2584131825718e231bc09785f104fe319c63d853f0a4626724b0cf4f034d20c60ca819918fe42dc63583c904ba20c464185d70ba615544b081a70de61dc435e807f12df022c0468c6f0be231ea4b0c1cd03aa31bc84f8c8090630654635825d033231fc85b8f9f0792198c77983dd18ea0dfc2ae83b30e721dc437981d1034d06660ca813b18d606640e681d518de320484f8c830b8a04ec0ca8c6b0332073463781d51902427c641813d18e2071c634909718da098c0988c670112198c2d285c918ee01fc77983dd0d7231d42e3c37f0f5a41fa0ccc195027604f4638813118ce0d9c0cc4345882601fa0ccc195027631ac1e4813d18e2098c0988c670112198c0cc81a70aaa171c2eb8c6f1906157463a8ef318ee107c03f86b50f761aa41a286f98b4a31b22e3c3c918ce022481f8c830b8e42ba1e4c66502aa056c10e8c6c8333065409d813d18e202546328c6b0262319c044819904c61bcc37687710f761af438283c920ce09e42ec85bf0ba6320a1e4c13b032a04c4633808918d604f463882630de61dc435e807f0cc6187c30b85c91906175c2e985ef0be215ec63d8ef3082631da1a2c095027631940988c670112199410c90a3043e3f0c60f419984c6198c3328fdf0de61bb437787710f761eb435e87050e4601fc1a9831518da087410c8019043e0f741398c7718de107c20983c8832b188c30b80c503320d144b789610682098c16a82ed03a2430c0ca9015010220c409886f9202e308c37790a30f5a328c39190be90630b541318341018a025409f88311a1230e4851908d1eb233e2418c09b05aa098c3328831062a43040d581a50aaa05542eb821d218d430633186f30ee21b2406685090a1625140a78af8a02b0b540e890c09fb3198c20f8423219d06560cc834512de258416a80c50c46185c1a082ed03a2430c131826901163bbc0ca86f91fb2353a37cc2d503a2430c1a0813106f61be27ecc2630cc619947ec8cf9062a2ac480a895a9fb3198c332821d0432006410f83dd1e8e107c69b419584c60b540e8808b1dde430c04a8fd9106219ec33281952152432e10f82189ddf175c2e985550bb23bbc0d550c384c6025455790570de61bb43b887bb0d7a1c1433d8c9d0ba617648618c8d011609e2861c5d3012a17c464b808d1ecb105c03f4961868a074404a8f65191e0d1406286230c2e2582857c265011601fc35a86b90f761eb438286ef04f216e40d3503f84ae175c2e985550bb2069c777ceef04f13d960cc902720460d1404a812f190a07447b2903f04ae09741328ca5194632f47a582810ba540fe04a8c85059a3f627edc21d194525be0cc809512de409c7ed8c8f025e3212813c131027a329a7edc34503a203140cc896f20460d7c1a286230c2e3d944b0c2ed059a25823d3c7c30f4e182a4b0d0591fb6) (ReplayFast.packedGroup 6 0x654348873f0d2a01144bf82d700fe312c35c8ca30f5a1cd42d2883085af107c16b4c4b826204b402281950e7e1a4434a834912fe025403f86bb0f2e1c9433d8aaf19f231fc18a82cb06a525fe04a81950d2232f4854812d0262320c6a78f3900fe1aec3cb872521c20d4a455c22104e50d2604a8195008a1cfc348869506ca0d22418c2d70cc619ec2e286a7026232bc77983dd0d4632b2353c6631a6e3bcc1ee8d2f0d470dfc1d942d78cc63f6421286a285a70b5c1698ebe8d47108c0988b7a8b7f3bcc69b43498d2209b68138ca7191e34746768d19025a31c404d826b8b4a20c403f86b90f5a1cd43318d131f363bcc1628d11090e40720ccc1950d2233b4331802302b200341bf85a520bd01161b78045032a174c39f814106f6066413586910d2a025433186690cca0d241368c9d19fa42a47888b11049e078c7a38f3f079a350c7ad8d3a86933474136c5c303c63d1a135c5d3032a1a44137826d04d6347467685db12fe088468d81ef198909ae136826f043e174c0ca8691012a198c332826b162225a42dd8c9d19fa3cf4110822519a230ec0f78d510bbe350c7bc8f5b079a34ea135c26d04de174c04a81950d2242a410685bf0bb625fc35a8cfb03de1eec660869f069106660a08195008a174c39f837b0d220254331866503320dbc5ba8b17041a33f46458ced0cf6037c06e834d19f204ec8418c6c8333065434880450ba61cfc34a814106f602541b786651f522c5c2e490a91a3901160a08095032a1a4433485d904d6011439f85ff0bfa0dec34a8199043e0934127815d03de3d6c0dc81b70ad60b1413b807f1f521ae41b487ad191e312c13a42779fd234cc20d8d3a84eb346409d8c708333176404a81950d2209d40cc8277003e1a8c11286a7191e03f484846a78cca0da47888fa90b923272351c095027606543488c8b19da31b407e836901361aac1a6908284eb008c0ec80470d461eb43848275205a08846764277832a1a4404a8199027609dc6348cc5190e30947ce8cc1062a1aaa13bc1950c46185c0ae81ef05ce06da0cccccd03de22aa022c26b032a19a4350860304ee1a9c12a8225008a04f40cc8c39009e3d6c34f8d370f7643c4386c6b500fd01160ca86a1008a3eb402782770d4e089412a8669032a1a8430185d70bb2050434f86a30f761eb435a870900fe439c816841b185a1c1e7ad8d128d4f0654350826b0bb21a440228cf919f604f40f3869519da40b47c5903484ef19a40ca86a10c06175c2b8826b0bb21a44386824f1eb609dc67c8cfb19e233cc09e81e708361a547a242778cd2065435086030d221c341278f5b0bae15c413585d9012a0954383813d0d4e09dc1b48c93192a106c7d44707832a175c2b886a1033234bc69b841b1e8909de12a8669032a1a8430186910e1a093c7ad85d90282198c332837b0d4e0da418a8fa904ee2c443848707079a1eb43de8d390d461bd40f3903b04211c360ca86a10bae17640a08691012a1994361837b0d2a1a9c1b489d5069a270c0d9893d03ce326c7888cfa8d4f06543508d1b03ce09d4386804f0ee21a9a788c369062a2752135c141032a1a4404a866b0cd209ac20b8425083a108466c8f392062175c35085710c0634a47ad9013024a093c07e8225116909ae2ec81950d2209ac39f869503c6071a455c60f0c460574788818c84d7065434886a1033209ac0e38695a202096467643c980fe3d1435a87bb0e0a40b46768221198909ae31081950bae15c430b8503027212bc0a086a103321a44332905106fa0d74162826b04aa31b4678848706de25e2135c19500fe1ad435c87bb0f5a1a7c39a8fc91f45071e03f86b50f761c141b78278833301147d64195812a19ac3328199079204e4096826b0ba617640ca81c71912328466b8ce5203e022403f86b50f761c1434a837b19aa0da48168fa903ce087c67382190bda334c29f8ce1062a148c5894695879204b40e38ca1011206540cc8ce5203e01fc35a87bb0e9e09ac2e985d90be2435467041c7832a09ac2eb8555079204b40cc86651156071c65c80891f863dec7e58d0906d240fc0aa815b0d293f2e2e985d70cc6187c30b909f0be215ec69f8ef3082634da7e1c1c704d606640e681d51a12427c6a54f7b80fe1ae43d686ef0cca25847ee90c88d2b087467c41c7832a09ac2eb8555079204b404a8665038e1a54642808919b2341c10e8f4382aa2582683cc8b02b6258266cc663083a10847e54695838e065413585d70aaa174c1e4812d0cc61a543768ccf12c2107421090ce999f022c0468ca50be232ca376c66502aa056c7ed4695838e22ac0ca826b0bae15542e986630c3e185c33280890d2a16042bd83af1de61bb40aa800302b60874818841d1f291bb62ec8961034e105c20e86ed1a6a1eec2f88705205a340a34ac089038e22ac0ca826b0bae15542e9869502ae258420b8cd9213e17c46a046958112071c455819504d6174c2ec83c9025a06646678cd90d2a01fc1b48f4304f133662eb8665083a108466c8369207e05540ad821d2061336668585671a01071e455826b0ba616dc1e4812d033202540e681c703aa3dec7dc8ccf1a1602242f68695082e341a34ac09504d63ee41e4812d0b6e174c7bd81950d2a33627dccc8d213e326a7bdd0d31949336613585d30bb20f240968199199e342c2f690d51a0d)) (q (ReplayFast.packedGroup 6 0x12c000801f0046038464f8f9d1849349e0de8285058a0d7c1a9440180fe1aec3cb87250d721eb439a86b70f7a1bd435a87bb0d3e00941c083b3009615540e081b9037a05541628211217a0d4a1c1c19b0742065434883510d4e01fc35c87ad0e6a04b4098840121da19ec6938d3b19060e0c86f4401826204b40cd83a11a820c540ca869106a21a9c03f86b70f7a1b3c3448401003a0104021803d18c219ec69d8c8319a20e1404d81590019318663f8c611872026c08080e0880304c40cd83a11a82065434883510d4e01fc35b87bd0d9e1004876434980fe1ae43d686c50691100618a83af0cc6185c33286210a06100409684af0cf6320c69d848709a22cca6a0c1950d220254692d04b1939100669280f90802350407e8ecd9f6e32f26a0cc330b4a30ea692c31501ca1344690c67b1a75343659a872e9a170c4c1868ebe966b02540ca8691166a322a655c1950d22328c04a8c8b185203f433d8cf9166b04ec636908d0d560d0c0a24aaf82621cbe33d8cf88d4f097c87543a186a2066c0ca86910cc60f1c1ec83dd07de3d6c1ef83a119fa33bc133868f00fd0e861bf8013002e00641a8819b032a097c03f83a10d1e19ec693468f8d721eb439a86b50f761a7c1bf8019004a012c1d981c121ad0e860ca835104be01fc35c87ad0e6a1ad43dd869f074204c469286a7004a155402581c103710e8604a835104be01fc35a87bb0e5e1aa433581250d1e32ac61180250742019422d80bb187d1a3e12f8351012a1a3c09d8c991a4a2abc61c468f84be0d4404a868f18e6307c6328aaf804a3fca347c09506a2097c03f86b90f5a1b1435a87bb0d3e0d248598c9086a3066c1d781950d2202542118421082a09dc64e8cfd005e353c6a18f5b1a3a04c409d8c3b062a32f464180fd0d55066e02281950d22025433586630cd2174c35085f10336108420d84151a7e33d464b8d411a6a04c409e813b07b20f746598d1718f60e2418a8d2108221aac07c854b1fee332a0cdc0450ba617c42ec85d70aaa065435086910cc6066c1a88cfb1a82097c03f8aaf0d7210b43d683df0e6a0f641d983851a710d460cd85d70aaa02540ca86910cc61a3c59a8351076e0ecc243837f070a0f7463b812d195d0d4639a87370f5a1e5c35c86c700fe097c6518c8b025a31b404d848706a2033259ac1950d22175c2aa819b155e01142e985f10bb2342c0988cf9166a34fa685c68f032a1a442eb855503362abc02285d30be217646518cb3166b097c217807f0a3a1afc39d8c4a8d1f065434880950bae15540cd8aaf0ba617643318b350d1e10bc28e8c4b0e6a1cdc3d687970d721b1c03f825f191633e409d851b18da32ee23f809b0191312e33183b7076611fc1c2851b0d4d1a3e59a819b008a174c2f885d70aaa02540ca86911a7e33d464b813b062a097c63d868f03c21aac66580f901fa3fdc61a4b35832a1a442eb855503362abc02285d30be2176486a8cf504be07a43474aaf8cc61d443a987ad0e521cd435f83b300fe0dfc1c2825f07ba33ca476c5231d99066e02285d30be2175c2aa81950d420ebc04a86910cd6185c33286210336323c6458c9b192e04bc09c813d190a14fc2578c65193207a429184870d1e083c59a419b8bae15540ca86a10336346c09c813d190223b46a5419b8bae15540cd8685155e329c09688ed18e12abe097813918ce07a404d8487009e22ec0644685a04e408a0cdc0450ba617c42ec85d70aaa198c0cd8503027a09d468b809b0d0a0ecc39887370f761e5c3a786c7085e40f40644685800a002c342419b8bae15540cd81e9009e1a7c3dd873107660e14353419b808a174c2f885d90bae15545578139033623b604d88ec955f198c68b8523085e1d443d6873507660dfc1c2905e833701142e985f10bb231ec29181e9085e013c8128750808b065404a8045191a066c67f8139027a1cfc6378d090bae43bc04d85551a021084476c48701923bb41db419b832a1a440228ceb012a323433586690cca0c540cd8fbb1a1a174c35090ef0c063404210841b1a12340c0988f5b194a049461580fd11d9066e0ca8691008a33ac331819b1a023bcc68190ef12ff16946864831862a00241e780e683370654348804519d6097c03f86b90f5a1cd433188311a16066c1d9837f070a429a0cdc5550aae066a418c6b90f5a1b1404a8045191a06543508d0d0cf6342409d8c6f0693026c136c2cb018d01160ca86630cd2011413685d70ba61a842aa85710bb2180c213834904b225fc0968131106201fc35c87ad0e6a2abc6258d4b19023f542438d3907720dfc1ee4c4b83ce1a3a557c095032a1a4412c807f0d6e1ef43678c931a5e33c463a8d31062a026c0f380e71e8a134411290131a5120c63348603084e065434880950cca2abc6498d2f19e2107418a8d2920263d6c4184aaf8cd2180c0ca8691012a1994210841b155e33e469b83151eb630e4418c24f106125fe1a4825904da174c33481950d42180c2eb85710aaa011404a86910cca32146518cbb195a0c540f3868f083632bc7ad824f184620c611289d6869309b40ca85d70ae215540228691204e0d246518ca7195a32e412a81390842319c03f848721490d26022902704da06542eb85710aaa1a44096812f18e21a546888d19090e108434b83b684db011404a81950d221cfc34a826d0692) (q (ReplayFast.packedGroup 6 0x32b46788d1101fa097c6188ff721b23e5c66343518132011404a81950d22199406785bf06a204fc0cd802f04c201fc35a86b90f761eb436f86c507421a8463f8aaf19711a861d081950d220264067809506a204fc0cd802f04c201142df866309a21a847798caf1ee231da350c099195a3dc463a43a1812a06543488099019e0d4409f819b005e198c35083a11a5d1a8606e80f9012a06543488045013216fc0678351027e066c017826100fe1ae43d686c50e6a1adc3de86f50cc613443508ef3195e31dc07d80fd18b230cc7fb8f3b043e3ce2350c0db18ea142c064419b808a065404c85bf0d4243bc0cd8d310ea207a47b64351832a011404c85bf0d220d422dfc6630d4642d469790f10b7d1a8e2e990ef0be234bc20b8d2a86a3033c09c819904be198c03f86b50f761d3c0cd83511a5e1a3e6a783a19de633da1a8c19909a219ec135c6631e6d066e04c8045032a174c87785d90be234bc65690d51a5506663318d111a323bcc2688d12819f40c42688cf8813302540ca869103360d4404c8c9d19163094130807e8133198c351826b0cca2c84351826b0e5e02640678199027a409c3558c7083331a8c3978351033602540ca8691027e00bc0cc807f04c21b1c04d8c6c8333033c351819901361a3a067c6a30e5e0d440cd80db019e04f436383a08d4702640cd81950d2204bc351426b84d61cbc04c8351033602540ca869118c631cc03f8c61027e32462e5802e98e71ad435b87bb0f7a1a7c36780e300020122631c26b0e5e02641a8819b032a1a4406f819900fe1b1c630c13d189733b41308d1c8d8f065434880950cc604fc017826118da33e424384d1019233cc36383dd0f2e0dfc39b83b08333026433186b50d721eec3d686df0d8a0664281813d204e30be83d827483331ae43d686c50d6a1eec36f872f01320254332813f03321a3c557c1451f1e4232347c72f06a206543318c7f09a231dc1ee868f071231ca397c0990336065434881390d4733b468e899d032a1a441a8809903363474676826100fe198c1ee868f0712343a135c0990336065434880d90d460504096812f0d0a31c46768d1d04c209aa351c0cf027a066c067802f0b960e860678139008a03e404c835100fe1ad435c87bb0f5a1a7c362819901fa0e84064848718723fdc666840183ba3e5a1d0cc1f1fee408463441998d0a319c0b9c4870191033e07c809906a2066c02281950d2233b468e8ca704c203f403f8c2d0d6e3fdc3de8cc50d12066204cc3510336011404a81950d220d04353807f0d6e1ef436786f5184a033c0968131074205cc20080e11a1a001c04c809b042230f410f8c911e9a31a41148c1e88030654348809521520c5455743a18742039c04d9070874342a418a872e82e703e40ca869106a2066c353807f184a033c098812d02e61ae43d687350d6e1ef437a86cf008a037468683a1080230bc3518075043e084479c815918d101d633586630cd201bc03a8013007a0f742034c2f9fee1a8e630867b1875100602e810118c219ec63143a1832a1a44022835103361a9c03f8c25019e04b40988d0d080205cc35c87ad0e6a1adc3de86f5068219ac33186691922312c1d08f790d463ce410f8f3b185e0e0c2064f39842205646688ccd0b4a438a625c195008a066c1a0869106a21a9c03f8c25019e04b464881730cd201741288c4b029e0a1414481f30bf5312e0ca804503360d0434883510d4e01fc61280cf025a3244334805d04a2007c0ca869106a2066c353807f0d761e5c39286b90f5a1cd435a87bb0d3e011402581c11a4e15541db850b189534363978cfc9923188c30b81eb05ce3cd2612c3510336065404a86631a820f7434783891921033e0ca869106a2066c353807f0d721eb436286b50f761b7c0678c2519fa34346514c25819e0654348835103361a9c03f86b70f7a1bd43678315184a0382623c3df07b1252601e806e819f033c0ca869106a2066c353807f0d6e1ef437a86cf12920c540738c258012001c108821f1e71252607c81950d220d440cd86a700fe1ad43dd869f008a328c07e8c291fee408466040cf81f20654348835103361a9c03f86b90f5a1cd435b87bd0dea011413480dd019e3cfc7a080030046311c6608c25129208427a0c1950d220d440cd86a71e813de66368c1f18d23cec68fc1591a3d3cfe07e8ca3193e32ae0ac822904211a8e33183d900e230cc2688c3887430654348819b0d4e0d440228041007230a42008c2e87070e241ee40cf81f206541a080950c46185c0ae81eb1fee06e40db8c3f0aaa00fc17380cf0d46006a0b9c1950d220d440cd86a700fe1ae43d686c50d6a1eec36f83a11a820e0c67e8cf3155e328c6558d0d070a1adc3de873d0d121ad43dd869f06a201140ca869101f203ec7fb8c4d198200e4011807107be0f4402580db02e600321c1c19b074235040ca869106a21a9c03f86b70f7a1bd4367831507063de4108821f1e7e00241c280e1195e03e407d80fd18b23cec6194f7983360e846a08315032a1a441a886a700fe1aec3cb87250d6a1eec34f83af008a05540018f790382012a7bcc6910d4e187c30b81b9036e15d416285f920e60d4a79fc38303360e846a083151e730654348835103361a9c03f86bb0f2e1c9435c87ad0e6a1adc3de86cf0d6a1eec34f80450766155469381c103d6) (ReplayFast.packedGroup 6 0x141d84c318cc60f72596c66b0cd201741f1840d0cca17145964c2f8262329259accfd214630ea4b7c61f0c2e25ba599c5d30bae15a4301496f8ba6175c2f7857a8e5f10bc81e83b083b3008c0ec804a8e0f0b547b146d18da234a46788413013234aa368c3af0836105467980991a691afe12c826319a91a861c283b08743026c16a901c85af002c4b04199805e34720cacc33049e03fe1128f1081cb3d5c03f40998c3e185c34885d30bae17b42bd4095a04a012a022c095008a022c040808d013232346108c971eb641a46a04099808a0234040808b032a026409880e520260b5c1d090ed07420114040808d01ca404c04c812f1e9e066433286630d420654022808b011a039416b8099025a320c6a180ff166612042848d490a722ce207fc19503320264096812f07420114045808d01ca0b5c07f86d10f5a1b1465d8c828d4302640978195008a022c04680e505ae0e8418a8d1d0102404c4ce43a1832a0114045808d01ca0b5c04c8131025e1a441a842d78ba643bc68085f11a5506660228081011a03948098099026204bc045819503320b5c1358c2501ca02640988195008a022c040808d05ae09ac34885a5019d0b5e2e990ef05ae34aa072c099026204bc0968045011a02040ca86910cc6185c3328621075e12bc07283a106a21a8418a8b330d8e169435f86a68d8f353c2438c828d43347468b8c2d1eb626721d0c0e5013204c40978045011a02041d086bf0d421a9a35fc6bf0cf630e47ad8d3e8d7f30ec7ad8d428d4f309469d46a1832a1a440228081011a0264098819b01ca16fe26884018b4a353a1d0cd191a2e30b42688706833733e46148cf509a23d6c67940e58c4202640988617025a0ebc257812f008a023404581950d22198c33285d312de03940cd84010be242641d08d088803198c3328d171a7e0c541d0c4871665066e0ca8691008a022c04685d301ca0264098812f01020b5c68b831503350b5e2f88c2b1a123d6c7ac419b813204b402285d312de18840988617075e12bc04686651a7e121c58f40e599d617c467a4099808a02340408089032a1a446518c2319663d6c657809901b7169465e4099808a022466785d2808b065404a8663013201146498ef321de3502022c099008a065434880db01ca04b409781310d4e16fc03f86b70f7a1b3c0cd90ef0cc6066c77983510d8e03fe64180ff1a39066e63a8cf11a2203fe04d831501cd039606d8099032a198c0cd813d02761a9c1d0840101fe3bcc35080e50d9e1ef435b82d700fd039607180e501360c5463846a1832a026409e86a70d221cbc59a807e88030e840cd813b027a036c04c866308021a8435f8ef3185e413404d831501ce172436887ad0d8a438484646bf9a6632b413b841901fa404a350c4010742065404c819b027a1a9c09d80db008a198c03f86b70f7a1b3c37a86bf0d423bcc363cf9f0136039c18a899c8d43344418a86c688030e840ca8099033604f4353813b0d221cbc35043a1832a02640cd813d0d4e1a448778cf101fe344418a83a083370654200819b0132324435344018336065402280990b7e036c348866300fe1adc3de86cf187a04e4017840101c6026c63a8c6d1de63e7a200c66318623bcc0228c471f6e198c77980f9008a03f42d28c331fee10046644c3181f202640228cad01fa30c47fb8401198d311e07c81950d22328c07e8c291fee10046604c3d8d6e1ef437a86cf0cc630f40728351062a34446238d1c987b198c1a886bf187a3444623cef3133930f633183150d8e3bcc61e46bf997a347479e8315043e039c003821086a3343467640df8d7e01fa06dc099032a1a4433180db025e04c40cc80cf01be0d44779826b187b1694612c67b1a6d1aae63f84d118ed09ae6a784d104d50d46699867b1a5d037e0ca809901b604bc3538045026216fc03f86b50f761d3c33185d321de17642f88d2f1a5613442168c471a51036e04c81950cc60d4409e813b01b61a9c06f8c2501fe3bcc87782d7a09a0c5461786ab05ad30be641841f18ed03fe09d813d013206543488cad18ea03fc04d909a984b1a4467890ef0e5d1a9e353825f04c234448778d1c8d4f1a446768cf121de1a9a06fc0db06a204ec09e8099032a1a44331807f0d6e1ef436780ff1de643bc59a80df01c2026c7cf8c8281bf0d4406d8b350d721eb436286b50f761b7c09e85030cc6037c18a8c2f194d2cd635c87ad0d8a1ad43dd86df027a06543488ced166a328a07fcc7519e2344404d909481b70d4409d80dd01fe01f41d080db05af0b5c65e40db832a1a4404c872f00fa036c06e80f9008a03ec07e8c250832107c8098c7718b230cc6948ff71e76332410f802302b2084437b87ad0d1a1b1400680c906fe11fc1de4c25879a09aa557c7ad0d191cbe818841f19f90e8607c8099008a065434885d721de32b467880fd0d8e30c437b8ff70f5a43647b540ff86a204f40ca8691074203fc169c6a7189503fe1a8813d02760e8406e8099008a198c03f86b70d721ef43d686f50d8a1a843638ef31d9a036c06e80f9027604f402281950d2203fc07d80fd0e5e03248468445155e16941698d12955f0b4c68e472f987a307c7fb8f788d8f03e465680fb01fa315c6188ff71e76347c66346a1832a1a4403f86b90f5a1b1463690dd21190e8607c8099008a065434885d721de))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2c6728d3f1a9607241318087197501d631186170cee0bb42eb85550ba641a40228f3f019e04c42ab8689062a239c6358bff19c2328404d80310826024403f86b70f7a1b3c07080f900ea09fc02a48e782620b240ad85d70aaa41a433586630cd219941898ab1035a101c1e686f3007a1dc435e807f00a63dc2344c131008a300467a8ca319a631b4018841301220b547e18cba8aaf19ac3348665081a0494344831506261b1c16a8ce11942155c61346c78cca319c63d8557183d1a2667a8ca319a630a463683e301fa0b5447040cf8c46185c33b82ed20d209d41d78045027e033c34289451eba3b2a342c5d320d2052c1408074819f19ac3348fdb081a033c18a82cb0625033e3318cf519a630a406783e305aa2b7233bc5d320d21994096813b0cee425c8518219043a09fc0088055008a2ffc5f98c15181e2fec7b88bfd04c610741f190068cef04ec834812d04ea0ebc79f907d0cee1a24672815b0d091a2609684d106f22512342c13b025a175c2aa909f20d23f2c65c8d3f1efa352a33bc66b0a7e198c3328cf51946033c67c852315f20d3459c455781fa0f8c47743518cd614fc02286630cca3b2c60a8c0f17f6148c59c43138cc6199455883cb155909d64b782770b8e0c4c6898cd70332344482c83850aba09d4638809b0b4a33b462b9097198a00a400686890f7a1adc399807f1faa020c342427599ae25bc0cc8d110aba185c30f857f0cd6198c062812d04ea329c26885a519da315c85180fd024a24a2189c61712de187c2bf86230cca2b14363896f0b8e185c30f857f04ee19ac311866506260bb41a881310cee2c1410490972146086410e8125043e05542ab88e719b631ac6508c59197e0e1404d80fd0052020c0068aaf00c5239e02282d517ee31d46338c69183e3e342ae8083190207244b04557808a239c5968cdb17fe155c7c68ce6965b239c5968f8d2031239e331866515662bec06e88e6965b01146048bf317f6157407e88e6960b350c7d785a519a519de30b861f0afe011433586630cca30646748c831a663e3416a8d510ab62acc57d90a901ba428c09288e686a3188c30b831305da1b1c4b7861f0afe199468e8ff106a23e3410c867704390c4e363861712de187c2bf8623025a04ec7f88f8d05ca0de44a284d119ca0b2418946c78c2e25bc30f857f0c4619943638ac599ba34ec8058ae105da31dc16a8ab3062a0d1c2dd8cf3158a31fc5824ae182763092363c96f0b8e185c3118b3b05da1b1c0988ae100ba428c5968d431f5e169462c4d438b4a3d0259ac0451f5a3002596c66519d2320c85482d515552b8630b861f0afe09dc3358669081a049459a8ae119c2309c65083e3165a03f41a688e095c319a4335840d1f262b8259ac66519d2320c6a18c3b166a0b541f1831515591b1e311861716760bb44b7861f0afe19ac33486651a3a0d448518219043a10347ed821f02aa1b1c1658ae0967725bc2e382770c46185c096813b1fe22cec1a8909705ca0de44a284d1199a34fc65c90a3202630e259acd43166a3dd465e901387c6021c803c0291fe53f7e008805a9f3f187c30b8f9e9f270b5463d8c1f069a2cb2570c5c50cc62bec1e58ae08d8f320c6a18b351eea34cc04d8fde8cef004433b8fb51f2519de30b861f0afe198c33b8ce919b6339467384d10aae2bea33bc6210c2e12bc331831315f62bbc80c86c71a650c4e33284d109a6353c80c8ab3061b0c4c186867691bb199446d834711b93fc60228c191fd319ec60a4f939f2625127efc38500520f8c0438067001a2abe55786ac9fb719a4335840d0cc619943558c7b183e0f8c595834d15b93f660438fd19fe2019a7e1c1c100a93eee3b886c901993ede1648fb29f371a3c33d8f9a9f6b134435582d519c93ece1658c6a9f5f0b5437c4fad808a3e8e2d28c189a3b0c542df8d1c9f3f01540fe85769e8333f4331861f0c2e1994678857f1e822acc57d8f9d86260c3426986778cee3afa7abc67906160c447ab4d318c46185c17680450cc619945ff8bf7180a3b2c6984f8f81fa30ea59dc5a50c2e187c2bf866b1a66353c2688b3b1f1a14fc7c78d429f370b246744f8f8cc6199418a867b1672148c65e4b3b8cc6199418a867b167633a42ad8d509f1b07f42fc859e9f173d746164f7d83a602444b04f7b9a6a02446574f799a2e02446534f71808a2fec0488c0e9edb00dc02dc1fd00b53cfe79f825f04ba335a79fcf3f19d93dae82985d09e7b3cf403f4f59883643bc6884f3d8d6a1ae43dd87ad0d3e1b1479e46f98df2320a4bfcd0312fe33aa343c687034d3d5e2678ebe8d2b440434a8cea9e9f0b547d94f4199fa15746694f3f84c6334a79ecf8d008d3ce602483b11e6f3df434f4f1199e6425c6644ecd86d22c426a4d07d06ee251636089449a830da44a24d31862a0b545584d1f843233b2599c6691665347633186651641340633185c517d51a3e3318d2f0d1e33e267bd0810291083e213866b0282148c29f820e999f1a7c0274cc78002012a1a7cca704be328a107c6630cca2ce4107834f19d932ee7d7807e992309747a44c7f85020862639c7330f7a1cf25bdc663082e104c5bd4c6383a2318603f86b50f761a7c025800312c1316666990a3184d315e61690a319d9312e04d8c4780fe3ed40644c3d80fe1ad435c87bb0f5a1a7c39a8c338092) (ReplayFast.packedGroup 6 0x1b7c382836f039609e42ec85dd1a2e134e21c851d02910c4e3208ebe861b066467f861f0c2e19a42fe85771a36176c680426b99fe329c66b836f0396416413542758cc6199420e84d11e8e2c4410f820d1a3d03862ec85d281b7036c09880e083930d1c18940ff89a63afa070c0e10d4e03fc07080750c46185c34488e703923394172836505920c3207fc07506ed036e07080750d7e188c30b866506f6036c66e8d031a7632bc1b4808f1a4234dc09d82ed18ee0b5455483150b9216ec67990cb1f51036e03a837b01c2188c30b866504ea04ec17680db043208740cd824101fe32846528cbd18ce0b541b2830c81ff087c311861705da251435f80ff06d2023c1e686c10b763ea2360cce919a21a3e0e18f46861b251426986650619036e311861705da0dec35f897f0d1e036c651468f928a134c3328369011e0f3437c807f0d761e5c392868f0b4a334c16a83a1155218fc685468f99d233f416a90be84eb01d413a88e68b7f198c33285bf162106560ca80310df50c361868aa884eb01d407082751eba3fc2344c1c91a9d09d61bd866b024a09d40e48cb884eb198c332836904ea072461c867781fa240c7ce88ea84eb198c6a78c3b09a203f4481419b8cd219947c0821881c301d40708665043a057c0cd815500221afc3118617025a175c176855501fe014c098812d008a2ffc7658c1520522fdc36081a701360b54860426b811e40fa0cdc07501c2199410e815f02aa00442eb85d301fe066c5578211840201520cdc04517fe2fec808902906d240fa07fc011008a014c60140e180ea188c30b85d70aaa03fc66e8cf3033604b409882ed18ee038469b419b99e6056c68180451816174c2eb837b195e0da40478195207e155c0e78d3881ff174c2eb80750c46185c07f812d02620bb40cd82111eba34c2108c131025a155435f8045180233ac6698cf918da155c268809b05aa33ec36090c1039e06aa0cdc07504ea09ac4ce40ff8ba6175c03a86230c2e0dec0cd813b05da03fc10883151eba01143328bff18062fec5fb836905aa2aa22abc031155d084609d85d70aaa174c35f86890bda1a3a07fc07506f6188c30b85d70ba6066c09d82ed128a155435f866b0cd2199412781250aae17b434783150cee084465080ff184d08460ad82111fba06b40e782d5190108460ad86f30dde1dc43d686bd0dee08441e68225206601fa33bc6230c2e0bb43328cd5194a419c33b8c2a8d1f1afc6758cd3194631b467d8369011e0b540e78eee833701d41bd86690d8e23740188aaf0c06066c3474aaf8b2e0152556c365155127760498f648df701140298c0a832b33cc68186690cca0652135c31500ea1afc33186690cca093c1358225010a277426883cd19ca01fc0ad86fa933b04c4473492986ca24a24b7c369161124a63328b0886871aec03f419b80ea0dec35f88dd0336239c6a484d119720da404783cd00fe1aec3cb87250685239e0e48d0883370174213819b1a91237633586690cca093c09288dd062a239c49484d1197203fc61c49298cc6199458889dd06d2089461148e78cc619946528c2b1a1203f426888f291bb198c6758c29194633e407e836909a2240a363c0450cc619946008c0317f63b2c18a8ecc8d1f07246724343859242fa13ac1c919f109ae61c81c989a2352203ac0450cca01d46478bf90392349410e801100a507266448263192a09a433290690bae3ee464b8555082609ac84b90a3043a321c610815503921b1a135cc9520d2325c20985d70aaa09a47dc8c89008a2fe413580871eba3082135c26303a6341a03ac0450c3e185c332827500ea3014135868f068633b2363c08712c11a3e03a826b133a0662135c075008a301433285d304d6086410e827f075f004402a426b9e7e01d42eb8555213e346c8348d1719ae344c0228c051f16104c82c808703a62582067cf2b1a1d01d613a80450c46187c30b866500ea171c0678c0b19ba09ac1768c7705aa0ebc6798343843a00641a143af99ba34ec30f86170cca0c540ad867b0b9216ec2e28d37156a2acc0d681310aee1bcc2fc87711ef6418a135c075019e2b8469d40cf80ea171c13a866b0c46187c30b8665019e0bb41358131075e425c851821d024a00641a180450cc62ffc5fb8c1917f62ff45f982d5083e00a407e80831fe60f2c47243af84d604c40678075166a3d74311861705da19ac09283af062a16943328ce9197a30ec64182d50cef03f446d43af8cc6199467e8cd3185231b465182d501fa23947ce88da84d7188c30b80cf05da01d413a83af0c3e1994135821d00323fc41a1cfdf0aee0efa135cd0d062a3e6c13540cf80ea09d41d78665025a04ec7f88fed00a60044018821d0cc619946868315019e1a3c33d88f31f1e32f2135c6630cca2ac4067c5a504d501d613a86230c2e41a484f85d70ba615542ec807519ba34e413180cf05da31dc04d82d50686056c7d881ac868719946798f1104320724140827f1fae2572070c2d50136098c3318665062a056c55881ad0a163eec37940cf9a6a0ebc096813b195e3dec69b8b7b11d901d62e9909f20d219ac31186170cd2199433b82ed00ea425c8518219081a0a0413f8945019e04c409280e11f660b546338c81183e31a436380fd03920d0c45140e1928a0c4c06e88dc819f13442eb8555213e41a46668c391f6a)) (q (ReplayFast.packedGroup 6 0x73c66082bd013200cc7f58037189a33bc2078101056a0f9446640cf80b601d402280cf04d6302a067c07500b6038413580ce869f0b2c355426b83e2188c30b8099041f00440db812d05cd073e0f88fc4819f0c548779069039e0d3c022860f0c46185c604826b070a033c0f5865b057a1a1410782858cc619945888b3d05fa2922067d0ef008a302412f8685050a41e410f8bfd02b2422c06786f6869f15a4856426b808a41a4607866b0cc619a43328bf3081a0f8c595820f82623b2a070c0750d22011460081f101c2004401a80370372330467785690a9633ea070c0450d22300404cc1f100a9016e03a869100b602646898ced01c233fc653808f0d221a548778f591a220e140cac07f0d72033e3d6873520de175a04cc05b06f601d434880450132302c0ca8cae813301d402d837b0132033c135820e85a705740c7420f86f61a4434a8ceb19fa328c20f808f06d2083c0188055038207d40f68cfb0bb60f22107cca30cd6198c33281250cee30a2067c07500b60dec04c86910d2a43bc06785d30bb217b4107826b862a09ac0294277811e020c615426b8cd6198c3348665006600c47f58037187e103c47983cb11dd083e6758ca30da233ec047807f0d6a1eec382902d0382076c7e28cc0819f01d402d8b3281331a4402286651802300c5fd831512dd016e02d8d1300ea1a4467680cf01c1016e067809900ea011430f861700b6302c0f8827700b60114605807503e2033c69d869119e60b4c334826b1a6a3dec2fd841900fe083c0f886b70d761ef43cb86f50e4a422c1a790ba841f1a446798045181605540ac81b9199200d4557405b819e026403a861f0c2e083c0f8805b06a2162c13bc42f04d617e413b458b8b4a3d7c65e435183e21a4465180831ee630a202dc0750132033c10781f100b610bc0f883510aaf17e4135442f8cd619a402a8013006200dc1de840f0a2e10d21a8c61f0c2e09de2ba8275875e06e202dc0750d220264067820f05a619a413a826b0bf60d4413b805b0ad6004c1df427784ee01fa1a8c1f10d6e1aec3de87970dea1c941a78285043e422c0aa815903722abc01a85a519a10d3e18a81f106be0a0485f8d27058a2abc00881b684eb07c434882d30cd233f467a841f04ea33c413585fb1fbe0c362b581b884eb198c1c2807f0d6a1ae43dd87ad0e9e1cd413585d90e5d09ae0f883790515083e3488b34819f01d4022906921de174c2eb85d90aaa083c6028d131eb2345c7bc8d1103e20e141d987310f761d3c067842c841f01d404c85d70aaa174c2ec90ef20d21a44331820f19e634d47bd8d2904be105403f86b50d721eec3d6874f0e6a10bc81e83b6841f01d42eb85550ba6176487790690d22036c0f881cf06f20a1410f826b04be09d41078cb3195a021c1c28c23076641e43998c9f0f7a056437a908a841f41a40f88f73041d09d618a825f043e073c2ec807f0d6a1adc3dd87bd0e9e1b3c37a908b000e000c0ac80e707963f442168ccb048630d2135c1cf0d22328c67a8cf101220e141d987310f761d3c21683e11e5633ba107c091010630d20e7c41b082634aa06dc04518023dc46078c0904be104c1c28fe2813301d434880991a2633b468c84d101b603862d2819881b7346420e8045180a07c4653869120d243bc68b8f791a22083c1c2807f0d6e1ef439e83d1019f0f84067409980ea1a4404c8d3719e60c546908045181607c469b8caf0cd61994834853f1a6a148c028803300623fac61f88f4813301d4348809906f2036c65c8cf9062a0d9c2df40dba18e0c5433d85bf06ce32f204cc0750d22183c33186170cca41a404c90ef01b603840f88379050a0a2c10f85d90bde196c13581cf0122328c65c831509a22cf4588830112d909ae3318665196634fc67a84d1062a0d9c58841cf80fe1ae43d687350d6e1ef437a86cf0d6a1eec3a7860f0c2e196c33281cf197233e46a58d2f062a20c41b38b190766162c4b441cf89a2073c86a8ca2839f0c54845800701cd038612f834f19f233d4268820e81b7106c3514099808a300418a835080eb036c09880db013201d464c8c8d1912323c31186170c4203841bb82e51a920d94164850b0a0e2afc5618539025a12a2070cc99191e1afc6468c9713ba1ae43d686ef191209ac64740db8132322464a8075191e1afc646866506f632141b4808f01c2349464e841f00fe1ad43dd870501b63d1c816821f0b723d0c10d40e1811e323c1b48c8901c20f346a080db058a3bba070c0e1011e01fc35d87970e4a1ad43dd870506d219948168fa9043e3ff40e78c9b008a2fe4332820d044a0d4c58b8c21033e155c58a426b9f7a0b2482b42118aaa341a06dc04517f2070c0e78c871d9e326a04cc07501b6344c135813101320114602860f0cc6188c68c84d1061a3b3c7d08cc5057a315415a8826813304c40228c0519fe335c3328d1906ee177413a8ced013208742eb85670022057c1084275883a335c0228c0502b61a9c344815b0396134420e82570c1e198c311861700fe09d44b08f450d72155410f82250f5a173c61686ef0bda3d347a4865b057e0bbc17b8a9a8d4f335c0e58257008a30142ec85cf0aaa2584344c0851f1517760e58d1904ae345c4ee86b90f5a1bbc0968c71059a41640d2426b81b6335c03a8cff04ae329c047826b0332413403f86b50f76) (q (ReplayFast.packedGroup 6 0x72404c80db850607f42e980da8133066c335802d025e04940e486650272016c1ae86630132169432e85d30502076c479820d1179076e7d28c3e8133026465141cf8a12286a0e4c02d027a04e41a0866b0cd20f2c35584d1204633940fb8c39059a41a407e840d11c1016e0228bf717fe0b3402d419ba08600b20ccc7290e81036e2bb802f019f16ec68040998cc6334c61480fd1152074c0e28cfb1d9e330203fc04517f22fec7658bfd17e6026c01480fd0106018c07186a900eb1eec366405b808a2ffc600825d0b4a01d460c402d808a188c30b86690cca016c099809906ee0b9c0168c0b1a26340c63b90e506ca2aa4067869119e6083403f824f049a00c47c340cf80b600b4067812b195d033e01680991a06411466e83770c46185c02d813305ce31dc8728d1306ca19945548259128a023c0678cf31e96087c7df850d026e34da067cf49041a3e42016c05b025600b203fc66513860d1c4e0402d80b6188c30b813305ce02641bb81cf03b607040168ca719fe01fc66b869103da1a546768cc50b4a08840cc8f591f7d01fe1b780d720c2198c33282cd04ae2b0455483cd1f7e087c1068f4b19d900b60ed81c100b602640e786230c2e04cc17383770cd225141e683cb005a1a440f68695049a0ad4067807f193e328c1b282cb0442270a03fc6950c46185c09982e706ee066c49d807e819f19946528ceb0596072203fc2cb00fd00b602d86230c2e04cc173809906ee25141e681db0382073c3328fb70d7e033c0168171026e09ac13b82bd01b63dfc03f40db9942310c80b80971f6101fe332808f06d23d1c03f8aa90d7208343d68c4d0d8a036a15ec05b0cd619a449d8fcd081d09de4a28665194a42ac6848367099e2aa418583110cf23afa135c13318ce31bc0478f9883b7016c04c81cf03b6016a0e7c6230c2e04cc1738377008a30146018bf704d609641b282cb039e257434881cb17fd00b61bd81330c46185c176826b03821afc4a283cd079e0f2c15a8277194a328464f82d50dda405c37987710d7a1a4c03f808521f6025c01642778d7e04cc0cd893b057a023c1b4807f1e8e1ad410f87bb1fde1b7c07c8144833709dc0cd831506d2403c7a343159856330c675822900523f4215eccd518a2330c83381571ed2036a15ac13318ce31bc634808f06d23d1c10f82211e9631b2135c1c1026601143118617180a300c095825906f640445fd81cf06d23d2c348821f05da3d1c1e68d40839f04cc0228c0320222fdc5fd8369039e2fd404b8137182a107403f86b50d721eec3d686df0d8a052406380c9058a14144a241cf808a300460186630cd2199449d8bf3049e08944f6813713aa3d5c60a40db812e031a04cc05b008a02640e781f1180a04ac06d41cf80b604ac02d8045039e026402d81330c46185c17381b7075e036e04c8691008a302c60080db1f4507de2008cf8805b00b400640db8d2243bc8348fcf01b5026602d812b00b6035c022809920c230146898cd7194e09ac0e081f703fa331468d82cd02ae0ad41048f4b18ae09fc0418f6b0b8e0664826855912c10ad666b8f3f19da3d242d286f303321dc483486bd1a2e3de41a2426b808a073e0ed8c04819f033c4a2409980b602640e7805283b701540e7c0330cd6198c332906c83930d9c554820d1385033e1e580cf0596072455d4195806a3b42067cc6b18ce0d9c1648aba813304cc0228bff18162fdc13182d500ea306409b8fe880eb01143329069181e3dc4209807f0d721eb43778fcf035a05540ad821d1801016e022860f0cc6188c30b86690cca01d4348805b191e32545fc8c8b1a4a43bc649841b01323234067819503ea07b4098865b06ee321c12682bd19320d941108285135a19e426789d505220cbc75f4195991a323c311861706ee04b41b28c6505ce0b2c0db895d02ba075c64340cf991a323c3488c8b04be01145fc8c85011e0da406781c103da27ac7a340cf991e3214646836906f601145fc8fc5191a1a446458669190e0934110893d0bae076c2b48c9a8133016c64a80750d2234948778c93070a106c6478c8b04be01145fc9069192e02641358c84813302440ca405b80ea1a44022860f0cc6188c30b866900b602646028d1319da033c67f81cf03ea07b432d8377198a093415e8221050a13440988d18850b26dc513820f85fa27b20e7c09900ea016c3118617025a0b9c0228c0501c30ebc0db40cf808a073c602409980b6050403a86910c1e185c3348099019e0c5410780e103ea07b432d8377049a0ad41428929185d0ad63328d03069e3322142c6230c1e0af418a82b5050a1994666834f86ca08844ea42b59a120a162688284841f033c18a809900b601d434886230c2e1994107812d05ce0ad44bf83510b4a0d3c63b43518cca320c1b282cb15510ad631186170cca0b9c4a281bd0ad204c435582b51a060d3e8728aac856b1994268834f1a1240e44ad420f81320dda070c0cf062a026402d80450cc61994601837701c20d9458840e1808a3b6a067c0750d22026434a80450cd230046758cf3019e07040f68377049a0d947ae86631852403c04289ed079a3d1a067c07500b6188c30b820f008a1a440288c00813301d4067809901c2073e0f8805881c301147d68c0a813301d43488045180207c47b980750d2230a40228c0119e619ac30786230cd2) (ReplayFast.packedGroup 6 0x2ad42304c718202374a637c165037122ee85988bb018d31b60f582d298d705740f581b898d3171434c87d118851c66106871882d705ac0b6862a98cf18ac0b6832a98cb3a9425b85050ece1dd42944c5982ba07bc0dc4c57883a1aea62ac2631fc93146628851f0a4a38ca628ce8d0a4638c2626c23d00e5310e31e867e987f08ec61dc15f042930e600b8c211d5202ea61acc351b2a07447294c3583ca072c0f18d8c985f16345d546e98dd21eba494c44f12511ede2f1869b0f6d30b63ac878e9857419426b4c29807e02fa613c571037d309604b809b1b5d308e021801a98431514326862a983f124c1e14c198b52305e1a08209064930563b58689182716ec2d34247848e01ca607c20d0b7639c22e4c355053e0c92286c50d0b9219f2605c4ff00da04a2604c1350245301e29e854109ee10da602c34120ed300e478833916191d8e5f984b30a122ffc1a087570ec530061658e0297ff10f4259846297fb17042a7855f0cce1dea5f9c43d17e52fee2598bf98a12413c5fbc52917eb1a8c3eb4bf38966413c23187590fa52dee2c88654967b13d43394b3b89ea11d2061c44f09c902f6061800f01792ce62dd867e966b112423a431b865a0c6a599c38f077d2cb623a861b1e252cae2a68b058d9a1e3a570c1711de10eb602083a8874f0e9c00983ac958b177434d85e68f2b1e5435586da956b1a4c3054ab38c8e3c4a558c4ef089211da556c77d0a990c6e1a3831a9553198c3394a4985320b024f5c299057d277632782e693830a0c2fe499d8bba25fe34485ac92df111c23b496d852e0b024b4c6770df9257631886728b5716ec2d5495b82a20de24a2c4f3125124ee33b8742925303bc27248f38a0e1362477c43f0ed2239e3ac846291bb0a0c1be48a98d4e183a418c1850e811f3e059847a8f9719dc3df47c98972118c23080a7073604a42088141084e14aa3e3c44909c51f0e30686728f7b02d416047bb815204423dac28106f91eb6140837a863b0c7480d86d88f571efc148901b06391ea614c83248f4b0a4418e47a1816a0b0a3cbc7b30f1d1e4613e8376821f050c08747638eea41dc29440558ec601541668e548f1710fc26d478989e213a23c3c3d907ba0e2476b4733a0121cca3c0c08d0102022c6ef477f87663cdc025477984b20da41a947778c6206423b8c4f902511db601283b31e6e01223b1c0551c151c962d9840e8dc307e47e941478e4a0a1a031c0630dc2051a3aec44f09da144c2714753831a063c14d82be8e9f021c01583e700cd1d2e27e867287270e4c1c8862a8e930b547b480988dff091c37f47458ed213523a0c2971de11cf600f83e70092423c0324735859a031a398c5ef050d1cbe84981448e5b17dc339472b8102007c02440e7899a039a394c4fb0ce51c9e05d80c301423bc21d8c38107611c962d786728dc34024370471f8de60eaa38dc00f00a51c6638e83168df71bec6484717859a42322f9c5f30ce51c4600c83a88e1b3b8c0c747038c5a19ca380c01503251bfe20180728df71bc432d83028df31d9426a46f7870e0eaa37ac063012a1ab2379c38d071618aa124c03b0492101403946ef849219ca35ec047117642320bfc17f0d7a1bda175d0010cf90b8e171861d05d51bb63298304894f129c25446eb84b240b21d0c26307411b9627f8ef88dbb13f477b46db866e3a8a368c7b50f511b3e3da87628d9b1ed43bf46c78f861d12362c7c30dfd00363d6800c8d831eb43c446bf8f5a1c5a35ec7ad0dd51aee3dd870c8d731cb439546b78e5a1c7a35ac72d0e211aae39687028d4f1cb436e46a38ef21dda34ac7790ed91a4e3bc875c8d231de43a5468d8ef21b6a344c7a10f211a163d087488cf31e843c045c78f9e171a33bc7cf0f15199e3e787868cbf1ca43a9465d8ee21c6a32dc7970e3119663cb86e48c1f1f2c333460b8f92199a2eec7c70ccd173e3d5860a8b8f1e94305400d8d1a00322dfc4fd1e2d05a632381688b1718b476e42c18c620b02193c665064d11de317847689cb198c27244e78cc6139a274c66309d1138e33184e288fb18bc23e44798c5e11e223ac62f08e911ee317847a857f18c415f42c38c620b0a275c62d0cb510be316865e8653199419443258cca0c9220cc66309d500c61e380308803191432c43cf8c623ba21e4c38f077901160228c18875f011460a4351808a304a1a7c045181d0d160228c0a862b01146044311808a301a185c04518050af60228c00856b01145ff4277808a2fea135c04517e908460228bf283ef01145fc41db808a30120e4c045182d066e3d0870081b716cc12640cf84b2023c1b4827281330b54846407f8ee21c9a02dc2cd1ec5015616482cb1c0100c60168135005a066c332835d00623d2c14085d320ba00440978139027a425c851821f00b63e7c0178055019d016e022807f17ed0156016866503360d740188f4b20ba004413e813d008a01547654031805a19940cd813d02720d74097834100b6026401880db039234942e9828300a9036e016812f0336199409c805b06ba187c30b80db005a04bc09c805b1ee602620e4c3cd09a2408c6728cf903ee09740ad9069213e175c69f8d4b0aaa3df204cc02d027a04bc13480991912321464c8c8b1a4a308412e8cd91f72175c04181d304210266335802d025e04940cd86650272016c1ae861f0c2e)))) (q (q (ReplayFast.packedGroup 6 0xa041bb4b2f80220872525c2f3107123c604f80c08f5712e42598b9c8d1f12cc43443f981e213c420883d30755090644284b710f908f63d5884a81e313c41e98241047a0fe41fa806b01e2035c3318209078e087c33980f30a3e1a3c47887ab165d1a3e06b82091bf2341434780a90f5623d2347c135043a00540b2812b018231246208c4518be316c6298c4f04c6024420b83690d1d147e5258d2511a503c611e805d09c2198c0788cb10a3d2abe4918a4785fa240228fc209078e147c52348f1865e0cf4478451f826604d406b8209078e19cc1bb8d050a3e183c68a87ab0d4e043c586451f8c1a18b42ff86030bae15a45578567095e130c0958c0d1eb2147c2928cb6948f233c5238d2586662672658c0f51be93046417881d05ee206a078c23d00ba30440788cb091b723ec17988da9a2b1eac3df88f90cee16aa658c0c119613416197833d066a23aa18ec291063a0442658c4e101ae198c10483c70ce634f46fc8df51962337e19a899c996331e448388eb0b561a247564c79867a02a46494c0d98f2337c6588d151a0a34946064df9826a0dda69ec60d0c5a180c2ff85d70ace04cc09584af08be130c69e4df58426006a69ecf591a79304627086631822005407a821c98a316ac46b4a439192290c52e83330f95117e2588df50a3e1494628845f1bf137d66fa8e8b0a4238ba608c23d18223d127a4c4b909662a4a7a2c6730bfe04ac30686150c5a04d410483c706f6006c0b2821302660bb47ab8f451ebe3d2434c87b105ee332c2c68a3e9ebf0ce419688c69e8b297c7a2858d14b93d6665a85231a893d5e25c8f499eae3d22608c23d018219cc316860d0ba6175c3018555155e159c2b48095026612bc2618c1119c631740108c7c9eaf23641998a4e9e932a9c3e5c7cb0b553d1652f879799961e5c2d64df588be37ec2908df4812b12e44174083811a0252031c08300c52ff62c18bfc8eef19b43bb4737811a1cda02dc1d100b533c612c8cf09e87023c7c2474984c61d2260ac5bb182914ce27a853299ab18bc66a4c2f8b0a30ba39ec0870e791bae04786ea9e83007c8484ee989e63ba23bfc4ff0efd3cfe2c1854e9e6f0d2c78c492989e624a278bc6630cca03dc00b83dd026a00b2699c5631a653c4602183a89df301cc77bc011042d3bbe2ae800a9dd303bc2734edd8ce23b6e0778ed189ca18a41954ecd842e00641eb4ecb8852149a756c32f0bb93a8e134837a9cb305ec11b4e5582a23342729c29f05c938ce134837c965b19c45964e318562153a70ec63f0cf9383e2cc8ca49c1716042754c878b0e321a04bc15d037500861668097018e00840e886c91dd63d5435281ab00f2011a703c299064d1a1e0f58f348017002c3434ce982ae07140d2415b82b633a2701c32d1039300e601832d06662402700c39d0aa1377e19e833f137d31c6054881e804f009c6388e1c9ba713d423b487990f20e744414dcf865608ec77e4d9f90a60bf440f4d9581522fca4c0c39d130136365eb839d178135762c1858d17591bd600f86f49aa31e742f14d4f82ae098c0d24d4b916e0e7445c4d4982be063a6a1c44909c9350631586f31a7f151c00d4d3b8c6a3ab433e4d398ace0efa69bc165042d1bd604086f4913f227c0bb81791159227e44f817b1141347627c8d1c9a6b05740df4d338c32184430f862503e634c60b381b89a5f004c1de4d2b866a34a61478ebe8f8313fc09446a989f611ea29ac43f08c114ae3e0852a834314d43394027820a03ec6e7400d804e025c69480830d5a1aa47e0800d0d7606840634d29820a020c0324d2789fa25ba692c2d51f55348630e84ae998f022c0e682570d76311c34f8cc69a3f09747ee4d1d8b6219ca68dc031068934666cf83e51ab9345e2e387ae9a27189430c84aa8e0f18c4762457d84c61c1a2bcc57d0c3215e2688c4fb12dd343e31a867c8eff16cc0368410870b0e141e8400b8016000c3bf4d0d89e22572685c1411e39342631f90049a0f191c2754d03887a11823b6c3810ed9340632484ea99ff02ec16147778eee0942619c1fd00b103860f880e08e6f1a9439b8c3299fb095c4b04cfb843a0a7c193475182ae09940d340b9817e02e427e8474812b10ac04a875099f315ac62c4cf586ce3dda679c167036d33c61b281e504f1033604d80cc99df1144676c3970c5533ae0508011053602e2674c25d0359339e3188ed499cb0e5c1eb4ce1878e139a66ec14d19a1336e2ee86890b4d3366344876a99af19943394cd5888e334e327862a99a313e429f4ccd889e138c59984ae8a671124299812b09c930562838c150c0a169c7a8867c982b30546604ccb8c6a195222ec45d0aa133263388125024600e40394cc58d221e0a595cb2b0b4d330e14e80af0581330628384d4997f1dec33b85a6997b16cc036824e99730ddc13485e28f3b1b343ce4cb3830a092a657ce110592381a656c295069a320a653c0a708c5329632284ea9947383c1668e58994316640df44bf897e2aca607c34d181d327e1ce8c9d8b9e326e3498460993316dc33f4c97814e049a64ac4f5097625ba649c60f0d4e0442647c43f08c5323610683cb0b591d7e35a875e9917140c26b4c898bba19e42a64c8782ee153a642d0010cfd320e19887189903177434d85e498ff141c26b4c7b889e13a263bc6d10fa5239e47387c498eb) (ReplayFast.packedGroup 6 0x18747b884af1ef2117c0838cb704260ce42534cb78c1632dc34a8d2d125523a61ee8389072a199438186ef1de60f1c1928329051a185430e829f01ae04cc7b884af082201744748a5b11a62a8451e8a95151a0ce431a8cb586963c32474cf81042632d44744f818c1e182c35386950f1623440878a589eff185466b4d099efa0bf45e98bcb0a0e34227becb5f16ce141c8014f7b96e23d5c5b54903867a242447889029eeb3dd413f819104a201743058c790d2a1e2c4814f75849a18040b88f749ef3296c4698aa1152a2a3419c86351e1932de46c8cb71535041e52c8a570a0e18fc08390048ddf1994140824d049e0fec37786151eef0cac09a83249ee319947b84f758b023fe27b9c24f04a209fc0c84f7187ea1cb41274f6b801a13c47b4c0f31da112b609684ac9ecb19142bf4f638c9615fa465c33311953d7e28584d49eb316345364f578c7e3c3628590049c07004c1ee4c6582823192487c90f1c0629123e7c4fb074a1f3a75bc12b0a79243e19a832f161100360068103121d38be17e82ff12f535363e48a5a9a7b004c0c84cdf85fa215a658c2fd05e62af2628c2f31581302e13e82528bc3114400d41038bc2040a5d3c0d70f152b1e29484630282029c60549358c820d2c33f493194aa0bdc51b492b85ee28ea493c0bf024d15962b28aa0924b06cc2bc45e18cca01b427f867301d218542f081248f9310fc27f8d2d0ed21d9c3ac87750f91248627b870282070034081890e92371a4c3c1490f843a241e00c83dc91e310fc25c8d2d1ebe1da2474ce2f11a11f2e25c8ba68f2f04cc17345ab85e62b1a1fcc43f0f1e1e4c3ac86951ead0ade17b8a3e82071f2c658800d1de60f1c2e98102855716342f1421391b20ce452f410384120aac27b82130cca3adc33986150c1a040c47482b7133a0cf449185ab0b1a1e3c3668e30856f183415b83f90f2e12c425a84a512190ade306899d067a24b421f85ab0b761e3c6a687590a16249425284b108c60adc47848e98412243c474899d067a2482474c20907f2241c4958635087e16b43c787930da21a54147878b11d2035c1aa8cfa921f0fe449a45e1825e0c9a081c2ab043e26740818a81119e2a1c54483390b5616ec31a858d0f1e1a243c686cd0faa1e6c2a7850d0cfe178448785e282073adc10f891b0206234446c8c510b1a16ec31a878f0d121e3436687d50f36153c286867f0bc2178c1b0890f8126075c12c8f4682073adc081890f0b5616ec31a87930d121a543ea878b1e1a19fa487c797096212d42528a8a82072a6c21f85ab0f1e1e4c3ac86950f161354081850b08c6243c549491b9532235c21f85ad0f1e1e4c3ac86950f161354081850b08c62a44487c4b109490aae487891b19be267419e89331262249c2d58635087e1e3c15586d099bf34f41fc8f5919bd3d7e3ac8f458566118a66fcc151259243e487882919be3d147acc4b90f2f16343cb4f578f16040c2314f45982a2a6a66fca990acb1594696490799be241a616cc2d08c53c361a08f0781ae0c9a454c8a9022523be4778d2c9d833b0469647cb801a32c43e54ec7851a0c9a756ccd91a5936563c6879b0bc1247631e85c10cf91f2e332862d0ce613dc10483c70f95243e5408a87182a2a0a3e5cead1236365469e8c150f960cf4487491b933a0cf448d891c9a7b26742d6833d0f2634f44954ead94d229b460a8a669d1712c478f4e2f867229626fcc6450ae92eae2dd85c517550ade15b899c9beb13ac3308647098936564ce833d1221246e48d8c15124135162dd85c5154534f634a8d2d887e3302692c4530c55348e21f878b1e1a1182629cc530a9934564968d9517bd34162e28d3a99c7010c1d54cb1801a0c8c65843ef84120fba65bc50702863c7265ac43f0c6a3c1c6604cb184120f1c1f78cdf19610fbe1f7899c99630fe447e4c7d82863192627c30112ad25fe261899c8cdf10c43c3456592fe1daa191c66505020f741ca83970646313c33783f10bfe180c606831f0c5615942eb4c4f8cca313a62ec357064d313e33983570c2a0c9a191c32320b50036278800d00da313c0758c5c98bf12e42334c5d824e139422b821d18b7004405f47a5865e1e92629cb050b59313e27880ef1d8e1392554c5bb0b1a34ea006c00d15511ee634987b9199531261de857e988312c47894aa989e213943098aa8986f16ec7964a438152239a46dc6890faa19fa083ca5b1192295c5f9810717f500360068a4301e6198c27883c7041204cc16881350ce6185430682ed0c5a2674197833d11b5290e2788209078e03cc61b8c41148531162e08c42948726747af8a42988310c4095853e986f04d482348f5867a0cd4482451f86722672006c00d01e608241e3851f133a0cbc19e88f498071a643d88cca965f235c1998a4c92272c142a748f18b5a1e3c366854f118b24542c689128f871ec432a44c389860cf419a89008987233c19c8a5487f30cf44ce43ef94a208f619c88ca81e3050c086400d81e62cbc1fc800d026a10e406b8c0d0412300c11e8a62801b03cc59783f907de03c427883d30cc60f7c3e1800c894f0bdc462400d88722cbc478813309c2198c0958703094e0b44331867318820ef42618d2318ba30dc6968ce31a8a31f465a838108420032620c6630ce618441688ccd1f0217e42f88576894f12c425387aa981b)) (q (ReplayFast.packedGroup 6 0xbf445985c9120922863be878d1c0215342d3889f0b0216dc4e04743915a23341e38743078e228446c866512061c0c2c084dd065624ee30e84ea914323341ce8937066e232448185810b22228414189c10c0616dc21385a712760fa2481c8cd073a240c2a6822b198924de1ce860b0f8a267434886cd07da08a470047bb89e63b6a3a6c39519d9042e08584c301e224da3a3c0a9067a0fb43a3874d0eb21a9c23287bb0876035c272493781520cf41e3893716b21d0c5714c998b3613aa571c5dd0d12182c349860f0d6a13641e383f502f6336c7fc82b90b6e1604304828f08c612c41eb8661072e2f04571864d0ae9317e7058ff896b30cf41e387430bba1a2426c83c7141a336c1fa85b714162abe6728c78926f0cf430786b50152182c34983c7126e25f60bd8ff9057218243298462926f0cf417989370b921d0c4e34937867a1d0c17e89e68e870e7422f43f58b8a169a085c4c309b203c41e3810b07ea1374194832b0682189c14f8a61073a117c19f8ddf135219044be85b70b8a31e44dd445f8c161f1466d86910d9a16dc1f48f790a990fd608580f10cca05641e3860b0d221c0c53e89bf073a01841f641598e06377a085c4c301e20c241e383f509da1374194834108be29841ce8159067e26e431a874309720fa40858f75084e1f44295c5810a3f32642fd415982b2267222fc3090a3e117a1fac4c301e20c241e383f50a56335c30a8325068229841ce8159067e18d43a183ed07d20424213893712fb3d4c33f49378b6e17fc1b983a719511d0e31a87470e861b34755854d0cfe16042c885b7138224da295c3c707ea0c2428fca6102b205fe19f8339135905661ce860b0f8a336c34886cd04c20fb4700854d00c2017c0ac8cab0b2205fa1fac3f508bf147c22f43ef87de3bdc77c852a92eb18b466b493189621982493c6cd1c01241617988ae91ff0a7c1aa832691470d5435cc64d1ca50fd61fa89b1073a16b43c787930d9a1a442a683e90b0216442138603050624da295c0ef124d130e0788ecc88bf26b41fac33f13390fbe00a8216849f0184305869107d903c63328f6b08be0fbc078870309ba0cac15283d7002601c47b9418795120fd45b3410f996224c2078cf6b08be03c41f78187021e2abc467410f9ed6117c07883ef030e130c5318cdf16ce183c087824f17a9043e087829f07e90dc617f897c81e30fbc078824f89da3da2078cf6b08be0fbc078818785020934127803b00e1043e35386b902860ce4195832501ae0d04087837100ba09a412740f187de3dac22f83c701e2061c5bc8933177e0ce42954187830e241417e88d2830f061c52d88ff16b1061e19c82fd0a5629da078c3ef1ed6117c1e3818701e2236448c8909073a0cd445140f181e22d6c52f88ff873a0cf4451c60b0bba1a4433c8f0c81e30ce40a188a30c1e02a435c86a701e2044c06b805d0652093c1a08f7a914729f4295c60b0bba0e74348867907da380c2a8418787de3dac22f84b90a5625d417e88ff073a3dd42c88187114525d6466839d1eea1644450818784fe0934127818700e114ae25c83c70a562944054833d19b6182c60185b705fe1a4c2c085fd18be09fc1ce89748a57050c19c84b9078e14aa7bdc26906e114ae66d852b180616dc7bcc4270b0217ea7bac54d1d76332a7b8c69308cd3c3670083ed1c0705c402e82509a7b3804662ccc507d9348628490029a2b193426584a49a13171466d4d03872e152265bcb5b18fb0bbc5714abb85e62aea629ca5305ee28d24bfc2fd11fd03d622b80f509c9238617988e087df0fbc140835706ed1b1e140897e82171b1c3ab810a94f33c3c53c497f9dea1ed21f7c20908be0f1c4bf83ef04123dac22f83c718a60cd419e88ff0b5a0e743c787930d9a1a4470083ed02e205e402e825304fe228a63cc5951bf1314e10483c713392fa655a8466950710f447349a7873a340a481c8cd073a314a47ac43d11d30e7463a410b88ce042c1f648e58cca0a7c61047778a123c7226cc38f07ad0fbe1e383ef08bf13cc1fdc0ef09ca184c66b43f585de2bb2109c2fb134d041e1778afe818300347b580c107f6093c128827f020e04d41ee81611a79041e19282a51c060642060c00d018210c43bb853e81831994381800d1ed61bbc77983c707ba0e5408380c10986084c25383f5179a2f545748bc50c6a0a3c2228ebe87eb117c1fa44a7894e04d409c8d210655129e19283290c3a04cc257445f9a12117c1a588e315da31f4572445f86962b9a1facb5f1efa141c1a0860b06521a5406b84d884272a0452a8a3715062a24283834b200503060068f6b07ba0e241fa841100ba041c00983950032199438186ef1de60f1c06084a70426117c1a0813502720cac146861d095e3dec472843f1d7e18d43208b0291cb0bf45f44777825604bc19443f5802600641fa8f71049e09fc3bb42138cca1c0c253810708220174109845f068204d409c832b0c3a12bc30587bf0d2a3aac696904f1a2a0bdc577445f894e041c19480d708bd084e253821301ae0ca4195834102721874257860b0f7e1a547558d2d209e2da2253c335120623d222fc21318f2182c34a878b11ca0bdc49642139eea16dc66d4107853e0d6c19240c19ed60f7400b801301820e241ca86650e0600343778ef3078e23a41a0812f026a04e41ad832b0c2a) (q (ReplayFast.packedGroup 6 0x1a142db85c50b022fb4177857903662bfa105c66d042626b452f8a5b0c6a34b428384b90ed61a543b386890fae1dd42d6850d1e4e14a4293820b012233d2109c213137e2a8419b8ec0842710fc31a821313720cdc4ce87bf1d7e08243b2828d07d519b654a8a9b14b226dc25c83371806336c2c085850b220bdc2db8a9712aa249451d4613867624da1b8c3370c15084e69685070d2a1f5c309860a8207017c081828107b203040068cbc820703c402f866d07b20dc43a1893316f2040c65e827f04251d0e02f83c70182003465e827f0d0a34b434a860b066a2d42342cb7705f6268a1b8c6850182003465e827f05fa0dc2358c28d06491a1602f83c7018200340368cbd0f9209fc717466f91e23b02336c05f078e0f64060866d15362a8421f8d2d0a0e1da43b387590eea0254563466d80be0f1c060800d00da32f413f866d0f92313c6a6466d94b20c044aa461386c23c9a270c7651a59110e21883d887db24841ec40f181e203e40ac80c107da110c19e80a9078e13843e2870f133a05ec10482b9051a18461ab83248a43035c19444e1867a0f1c66d85c50b6e0cf448183f10bfe17ec14185811ff205e44a58595128d110e19e80a9078e110c3e2870f0eb225f2221c33d133a08242e4844185e627121f6c3ed01f2056406080f1067a017c33283c7088213dc21889210f8a1b344718a0288830cf405483c719b61f143df85b70b8a1c3c3ac8765088205ec7fc82b90b02182423184b10cc22ea46968ba488833bcc50183dd072e31e44ff43f9944e34b451543ef82f63fe21f6c0f902b20304078833d015223820acc05f07b103d61ee801300de19ba078c0f900be3bcc33283c701ea0f6406083ed067e05646ef83f101e20fd42d3861313750fb61e38cdb0b6e0fb42fd83f119ae230430686110ae90fb62e28a6b0b2a29ba07ac0f900be0f1c1ec80c10f7603d2078c33f136e1e4c1fc8695096203c427b874281eb26743e287bf04121d9431a80f514ce0fae5d3832a84573afc06b828d065503d614686d1087e299a078c9b71a5a26e202fc22b01e216c42d783ef00be03d42d888b902f60cec1e383eb12461f1466d84dd0b8a191448f43eb8ca2291c1af88a68463121c6e340f581ea08ac19e80f100be0f1c118817b07d605ec19e85af176a1f1466d84dd0b8a19145d94231867a16c41e38a191e1e285207ac22b00be03c419e86710b5e16c433683c7046205ec07a83eb80c2177466d8ff903361a142db858107d503d607a817b115e23341e385c909c208245d985ad0b0a244a118c5b113f108ae02f8a6282fb0bf4480410d841216b202fc3c70456017c19d893701e216c42d783ef021a16bc3f1410d8456017c07885af0ce20f1c0bd80a90676267430587c51ff2082434686930e1e1604768897d0572035c304828d0c0e04342318325028212c41a086610a7a40142908bbe82eb08242e4405f845603c42d885af07de05d4118805f01e216c40be8f0f11850fa67b8878282fb03c42d8866d0ce203d41e3830902fa0cd445984e1120905f61ce8cdb0bba26742e586790d0a38041f683e902fa32ac04386b080bf08c41ce80f100be08aa118c0f10b6216bc40541758b620f1c11888b5073a017e3388309078e02a419e874700be0e7466d85dd133a182c2e586790d26380423281751956110422190748d230a7c2e483550c9234dc17242318b5e16c450588b70b8a0cf466d422b81e20f1c4e18b59073a24dc11885ad0456089c69e4231873a1e3c3c986cd0d22380411883ec96b316bc53044e18c9a199447f85c909c23bdc0b588e50035270e4e180f087df19c41f78edc938716c44d7490185e6270a471c17b122d229e491890105e60bfc4718ad9114d2b8e65285d6942b342450a4ad986aa2abe1418376950b1934174497f8596122a46ac3f50b4e2354309c5b70b2a17ea078c0f109e2335c30980f381e61392497c5810b2a153c497877b0cee0fd24bac341200924662e4835508bd245e2a8854f0736160420885fb0c0601742db82690b4e25a411c490392ea280a470c7c50e1e1d644be82fd13c9233e3248c98918325d426c47bb867e26ba3a1c4310a7513662e28aa4898710c42fd445f9a6e394a085c9a905ee26b2078c4c30f7603c4085845f119e22e41e3833b0bba1a241fa891f0f8a1b3426c817b19b6153c2db8743155e248a3a1c5810b22229c4e08a4688bf042c26180f108bd13763668e0b0a9d117e1e384dd0e860cf41e385dd0d120fd4460860b0d22183c355817b19b63fe42db858111c201841f5c3eb0472109c22f48e189b22ecc5578bb4918313641e38a19142a336c32285950b6e33942ba4743936629c4544833f00c2336c30585b70b8a1a4454283eb0b2a3c5226eca63067a183c30586ab0d221d0c46085c909ba23361798ad891830cf430586910c1e1aac45784dd80c20fac213817b19b63fe411c85b709b922be17e8b528e870bf44f485c905e6272226ec58108bf09a4300410b81e2130c3dd810b0e860f1c466874309b2117c19d84dc91430a3c18944dd878e24dc2ee868909b20f1c48c8cdb07ea0f5c2db8917072e31e222fc665078e22dc4618d4b08be0cd438188b309ba1724450832b065222bc3e886270682190433f85b70b8a31e446048cd8f76233419d89030b9224dc4704903867624dc4bf48cd8f76) (ReplayFast.packedGroup 6 0x33222bac6950ae9331613785e2997b0bec4ca4ae9802200545e4496795d2259c21f8af899631e6c3cc878d1d5630643414cab866e297a654c5bb0c8219f215bc2b714b9326e179883a992f23744b24c7f887e135a63cc073024d313e21f8eb0982310fc63f4bed914e297c19b89be97ab12e44364bc9817e282a04aca69012a298a5dfcd9f10e52ed63bf8c109767413c78c8af6972f2f448448bc88f57270c1924241972e1eac1204b97971a2ea425a8b96974f10e42084b7981d223fa5b1c42914c12d8619b8aa0942b28545374b5993620cdc5294b03936e0cdc52c4a57936a0cdc52b4ae38c7618e451c4ac785322af605a82be94f714242838a8a948f29ec54c8a4715430f2c4794a6ba09e2a42523c9bd066e297250ac4b71049282e193812f024527fe25b886881db03b43dd49ef944e422450f49c3854a0a9c00d49c190660bc43f9477f93820d7c3bf82ef108527063bf886289b71efc3b2908909b60f2c5aa49878f7e1d9484484db079621d24bbc3dd081d230619a88c092cf2be456f87bf0eca3ac241ec2f3107925561e58c149297171460c8c42928f18141a085a909ae1486104852092870f2c4fb493d8a122da2499c64d20a924be1778af8925b0d5472949258a163872491c447097a11d2490c3bd0af5247e09e8f0492330bbc57348f38f7e1d942ee86890a0e23cc66080d70c0a16b480284a78412129a483c0d709b524162228f5e915f0a7c45749038b7618fc33f445f86aa1724327845e91e31f142ee870f03360ae411b805d192d162e2cc858a91c7029c0a0812291c3191c2c0842e91ab0a7c32488ae91a7199400d82a51a8123463268918919b0d541bc48c98b5e1c0a460c33b13dd22fe19d817b07e103ce1a5904e801b03cc00683d8917b13f466b48b98676230a45bcaff06962dda457c45f0649229e19a833b13e9227e32685470c55041e0838b76836b189430d81b48f9326e419b8a5a8f77085c195477f85fa0bcc41946ef82f6250a308c60901e106d60da857e894f0d04194400d801a110e31785af09f6335a1fac28f07e31f14078c70f0d9a0ae4078855082b313bc224815881e7003422484ef01e50eb61cd85508647192c315415988ea2ac41c483ac81e30e6c053847a818313bc2248043007e11ea006c77f018200340788f0f064503060ac85af001a18b40608cd686470f1c5c783f50d12177419d89f881eb17141fa8f511885017e3168665053e1924315400d801a03c402f8ef3078e05642d7877f064603d41f88bd314322f5419d899d0c16082434a8cc11d4a10ec2538bca87e3017c2d7832301e23bcc37783dd00320e5c22183f11efe1842221c5af0bae085c2e48443042e17243018283036e184430e857a8887160422146ef80be16bc19186ef07e20f7466b80190c2a184610b86108ddf017c2d7832301e217ec2c086ef08870bcc22146ef8b92241c10b43238b5e0c8c3774793888a283a221c21313910036078885700be1e4c221877f066a1eec1ec84f70b5e03c41e385dd001a19e44718a188f770bf43bf400d8b5e00323c9c0f10efe017c1e3879316be2d9c5b085070e8e2d8c3e485b70f751f262d38f511a1d1eee078805f1de60bcc17f8abd12ee165c49247939de60f1c19a82fd17a62f5428387470c161efc5eb86951d563a946608f37179610ec68a8aec858f12dc163477f81e2298a3a3c3f51ea20fba367c28f193d1ae664d87828ceb10fc21e8bde89c305ec0bc893c82ff05fc45683371191122e19a833d067622ca163c5051d4a1da436786d1058e122a078c05f01e216bc1ec43ed8b02084a081cebf051e2b7a078c10301e2017c33286b907da18b433283d90e8613841f8870289c30f1c3a384e115c617ea270c5810b36227c497854f0ef6138433a474791a6234475688d48e87199476246b9820618b402f8cd707b2030627f80c08d630e7453040f58886395407a4685866a31d233ac2131179040e33a810300be056427b84310a7e0f743c38013029a01ba086c10d06550abe31a8c0319961ec43ab8463055e1e9a33ac10300be0f64218800d801a03043bf806d0712338c12845758fae0fba156c60b1d7e1a4c156846287df171431e867c841710fc63a410381e2017c77983c70206082c1f786850aea10fc3588d2d09aa1e2c1fc80d7067623fc66d87bf160619d414785c68d631dac34a86890c1616b419d82090b92274c14786410b9d15d6513892d067605ec49b8cdb1ff22ef42db85c50b023c0427f8bed19ae18342ba4685878e18d4342843f04560f64358833b0426336c4ce8ebf0b0216442db8209051e27042e489668d6322fc27f8cd70c1a246417989ce8d0b0f1c1ec86850676084c66d85810b2216dc4e089868d0b22f427f8cd70c1a2464337c2f3139919b61ce8aac8acb0d540d986b887df0f1c1f78a9b1542159421f8d2d0a0e08243b486950b921f5c5208f190c820d0435886d087df0f1c5338a69045710fc31a8d2d0a0e1da43b586950da21a243eb828d0b5a305c793421386760fba105c10301e2017c77983c70416084c115866d13ea2de419d8ec08cdb10fc31a866f13de0cec470850d855a3afa115c43f066a336c4ce87bf04121d9426a878b0cea08aa109c21313da2ddc19d817b0c6a23843e286cd055a0fae22e8ebe84273bcc1e3833505fa289c0bd8cdb1ff2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x191c27e84bd124610bc1cd8814901b0cdc2ee867910fe38040bd8a6887eb16fc0568bc907ea20340e78a1b136e18fc19a900506820d2c46a89cc901b0cdc40648158b023222406c6990fa22cb4469883b11aa0d04827888687eb29645ab89ed16d20cec0bd893d0c7e177480286790682380446a83f48b7f02e4056829910a628fc4c385bf0a0e21941e58aa10e8e0cdc40a8817101a1004258810c968b0f2c49b49878a0e261c5508337102e0f2c3a38f0f1029261e2838875101618fc2228337130e394c8024a3f979202b451f85bf10ee214c14c8b45066e177443f867915c238025a2ca3f179202b442985bf0c8e284427585811ee12a8e0538171058128fe4298bc9165a234c41d896f86b62352470c1ef09d5234e1a586411df24012235c507064a0cac1a080d7200a116e30284d6817302b45e480b910d632044a18c1481732d2c60a83cb168902b65e484ff0cca232405c846b1126238443080ad102e116c283833706e21a6447985210d2a1f442d28c111e6e035c574828d053e0fb451f40ad8cca13fc46488170a0e191c33284ff119218b419b86990bba1f4433c83ef1106111c25e892312de02b4059839b07461544469817b1545238627f8665119211ac40b866509fe232405c85bf05322f24235889311c20dc434a888316bb387460848e18cca13fc464886108d72d74470846b1ee630b2640c337185b1a643df87d10eca19dc4a3c5070b761a0c4a3867c96bb2f24408846b11c213fc5e483370b76336c36d817b14cd23862358bc910d6202414c84ff182a2b8436d446b900e2f2405c846b169623842dd852112270cec52845218a0e1a643df87d10eca19dc3418c110b520d0429048e18c8e13fc3168b47088e12f4491896f015a02cc1d188d314a22d342c1821288d7279405c85bf17922d2c2838b470b7611ac34c87bf0fa21d94766868288d72f245a58507053216ec658846b11c208b62f18223045a244c2d448e191c202e2235c5bb179213fc05c85bf1696141c5a3843f0532191c31684b108d6035c77b446b88d60cac63380a7041210ec61685a88db70f1c13783370c1e1aac11c805d0db6177433c85510b4a0e6c7bd8c8092eb353457785bb11aa0d04341480f80ba0e6c1e38f7a817302e406b866509fe23245e48975102e073c4088e91101d25d605c80d71792199427f88c916ba0cdc34c87bf0fa21d9473c8f051e6e224c84484d715ea18144ba88d49e0b141c2848bdc9cf30cdc3df87650d321f445968e79066e1a643e88d4d110d2d7633284ff1192218449e8b5d0d321efc3e887651e0a39e626b86051cf13c165b48d4d8c7e39e25aec66509fe2324430893d0676216c5ae8e9114ad2d7614c893d10b63a446a682bf016a2d72748c63f21121a543eb8e798b7619f2505c5bb0b51073e28381ce8f9f18fc3208a3887db05ec47840b9941602e430e829f0f9e214c17783ed085d1f3e50580b90c520a6414f84ff054a199446484c50f9e064c1448053138232860ff8ca1040d2cb62838a6b8a12221a49ec5071279282e50583411e09282e5e480b90532199427f88c90a360a242e98a51135e29ec19b8a0b200229aa505c5bb04de39e2235c123025e3c1205cc4ff064e1eec33288c908d604bc092862d002a282c0088efd165a0f3c05c84050e85236e46d85a8965b13fc19387bb065605b433288c908d6017c09781250c5a319c32282891a6e3bf45e4851b0cae19cc7788201080a2cb44e0c9c105de0bec3f74b2d8ba229ec6a28e9088d72f2427f8a0b0f76006400a845908d211ac3dd801909fe2f2421c83dd165a101a748ce911c92152c7504f8d82f608dc7c6854e9f1f14644944c678cca319c3dd4bc981de3e1c31487bb00223bf422b844909e60f3c5e44f8d8d561e127c5cbf313693e1e077891f12893e1627980ef1c0e247c09784e71f030ff40924f7f82ee1fb21f6c3ed10053df63ce85e69ef7109c204419f833e399241cc2ef107135060778d4095d32ba43dd4d4d887e353277bcef709ad353626b87690d2a1d643058d4d0966203c19b88589a9b10fc6a6446588ca246c2a64a05940a3de619d817b18bd0fd65a58b4714a2279455c84f308920cec0bd83f49eeb0cec4034927924e1f127b9c335066e26ba309ca5110aa0f2c30989e49ee321941ce854d0cf2177419b88089a4705c41e7410d87960e7429a8d230eb6035c344810c96072a2c53a8b0311e93dae52a821313d12d6619a8b5892f727b40bb897a9ebf19943dd832b002a3d7a7b4c2990cca02ac08c87bb06563d7e00c845902d53d4e1ce85351236154a3c1c39d1c021e0c33c86930bba118421e8d149e2b029c25884629e1b004400a8c78817f048c0928039017d3c060778d4a9df30cdc40847a38f46149a77bce2f0ed13b763498d4c990309bc19b8c809db711443154ecd9ca63042760ce2f0f893ab6283843f053212e471787690fa630447938e5381ae0d047034e2f8eb2353270ec0d71a81382e31a83371e3a380e1b390049a9b34242314d3d866e34f26a5c2991a833bf41e74d3d8b7609bc6404d2d8eca135a68acb69066e286a684c0a7057d29a6534882716c329445b089ae98f302fc63c4cf595de0bc44cb499595ce0bc44ca491d8a1224724c8cadd05e226423d1c6a30f4533b601e812699cb2fac57d8b7319c716ec49a4cdf825e) (ReplayFast.packedGroup 6 0x3cfc54e45bf952a0cec51044dd8cca13fc4648bc907ea1a4400682991a963bc415f80d702e2029c05a811506f20d0444884db15e22f845e286410b7610fc33f87d10efa1d5c2a784630b0224c226dc63f088a142c615868087eb2f2400684db0e020fd446a83410f922e7a1fac00d1792136c38083f50e8e16fc26e87bf05de1d9456f8af1079624122dfca95147a2a341a58f5687eb003426d8bc909fe0fd446a83410b7d03b600a80ec8b7f13fc33288c90e021b142df87c99eae2222380c8c10f9116fe54a8a2117ce16fc460817b04de16ec11c46c596e22dac52d863f0a16230480243f58cca23241fa42398fa21f543be86c50f1a1a6c2a882390b4e203c2f241618c7e1114285816087eb1d1c1fa89b91442287438089ce87eb0cdc1fa87bf1d5619dc60985bb0db624d40bd8a3c8e8f2dc45b58a5b15861c0631f8445118234a22dfcbdb12062f9a26ec92f1529136e5e4800d0c5a0a6426e85bf09fa2174409837111221a5426d86491ed20afa26dc3370532387426d45bf85322af414c800d10ba204c19b87010c923bc40b88ff90b0216fa380c00d1792137442e866506e20cdc34a87031122136c06b8cdf1c0d136e3df8eab12ce136c6278f370a162ee226dc4db1789137614c8abd0cca13fc4648bc9001a21744b78d4b09ba035c5108a13139e287451485bb126a10fc2858c2a8b7f131421744dd801a2f2427f86651192217427f8337053217743df86891d56137477881710db6304a26ecb0117ce2f8426dc50b1e6d0fd658082ef153d0eb651e8ca9153d057e7a885a8815b217419b8812801b00340af80ad0d220fd41d686470cca20543df87c50eca136c2838c2d1542137421f8c1101ae0f944208613106d137650284ff1192220a26dc4dd02f620421d6c3f5015a00340c9815f0d22199440a87bf0eca299c2838c2d15420eb421f8c1101ae28cc1f2c6990fa2190478c8ebf06823b1a1d6ca870c2629c2006c15f015a0eb42df851b00190ace1478683033710ec078400d8cca00346168aa111e603fc446861310e9003644385dd033619e434c87d105521a44332863f0a1219f426d88930c2600341598991031a1bbc2a88e4707ca169411b88108ddf05e437745bf9f0e18a4056815f0d2203bc19383410d321f4482787bf0cee0cac104899d129616a41e385bb1dd2140c78c85bf1e1e2bca341c28f0c861b421d6c15f015a19941d683f514f61a0c30986990fa21c041f78f0f152d1c0655088f301fe29ca341c6910f9e1a643df87d10eca19f42dd8a991522100622280ff19810eb60af80ad0d220a646a582bf01de04541bc83410d061a643e88b2d0e8d0586147816082bf057c19d880882bf02b40af881f0327191c31682991a963bc415f84eb022a04641be8cd703f217d4143415f815a0fd428d84010d06057c283869103260cec1d6800d0e0205e445e89cb1282190415948bd8a0e18fc15987ea8e03141c3808a0713960f2c3208e4705660632380c5070c7e0acc0c689431c8d0eb631685b5117a1c020c9c6910a0e1f3c0c9893d05661fb40bb880083271a443e7850711a60034159818d03250ace46e82830b3605041bb8661068212c4152cbf70d01064e72383cb1041057e1fa84010d06146c056866509fe2324348897502bd058663b8ca882bf199427f88c90e02141c34888d30676248c70785d1102e141c27f85bb1c920acc6fe80b303260a940b0815f064a045408b834106fa09a41d649239246205a380c6910e0225d6158893d927a16ec6a289bd02ee383c4ac493d8f9e141c33e87d10f1a16a411388008e03141c34888d30676205c2dd89231c1e174472482b31bfa30a401f87009247248c4a089cb0c822032491c63f101a1faa469c5070d221f3c4698e0f0ba23514724867d0fa21df43b3854f0b0213ac30e8efd01ae422441248d38f9e1fb4416880d8b76163c33e87639ffe153a341c0ad0d2218b414c8d4b1de20afc06b8171023202d408a811719ae0df434185b50bea37d2341c66511920df413483790682141c1d685bf0fa21d9c63f8b968b7f413c78c8af4875b141c60a85bb078e1a0c65885e50fa2109c3be83ad081110061fa84010b7d12ce5458a8114ea12cc4d34747a09e3c64577461389fe23222dfca67067627f226dcca912e910061fa80ad0c5a0a646a58ef1057e045c0b880a7023202d408a8cd706f20df41a08269080216d42fa84eb0c662cb434087d10efa136c700887e89b72edc3b18bb08803199446488930b7629ac3418cb10fa217943be878d084e15442d3839b078e10221fac0ad01de3e1c3148c5c86c72fec4718bf2817316a47a88682815b02b42df83f501720d8c550886486c72d6419a8b6081732f2405680b90b7e0fd41b18401154220543098b52880302b42df83f51eea2d844f3833b14a50d8e26d880d1542141c19a833714ae291c1e587471d4a26ec34a876708021f5c3ba84b1209e0d8c294480d89b62d6434c87d10a0e3cdc47980ff15b6281c3248b590d321f441f78f7911a503fe3df87650d321f4431f904f2112203407f48d394f2291a26dc4db13ca2a8419d8a57079618fc2228ea50ed21dac34a86d10d121f5c14685ad182e413a26dc50713ce2d54529863f088a0cec80284db1d7e20361a080d71d8d0fd65e48811179202b42df83f516960cdc5c0880d102b)) (q (ReplayFast.packedGroup 6 0x2d7c5b4897d087a14321f7c0ef06b60c9a1b1c3e506c61364413436387ca209c0af83e501de13cc193834106c626d44d984b717f2238c7c5436381de0cac1048327068213cc1b185dd20061a242818ce10b590d8e19b8a5706c629521f6c15f07ca0fb40af83e5123621d21f6c4d910e9057e1f2800d010a14840af862f088e13f42838a6f07da035c501817b06761f1430586950c22135a1f6c3270656319c1a082090c66192c34090050fa20cec3c68a2d0b8a16a20cdc77f105d057e29084cd010a13f400683e507da057c2e488ff1a6e035c496861b0c9a141c0cd83ef0d2a27bc26b817b067618241f843ef8fae182c19d83ef1459066e2838a93154a15d4844415f8a42021427e800d07ca100406b815f08762bdc50f828f0c8205ec19d87c503363afa0afc5071526136c84483410ed60c94344820902bd1006283832706560d041048bb30fa21f4c3c6869902be0cec4e98a1f088a0e7a0afca410b5a057c1e58401154d10ee26684450df110062218a7c87db1484266808509fa00341f28401114e1f143df87650a0e11ac10483ed01ae27bc26b817b087618421f6c6990fa20c9c1a08f570d02287c30383ec880326fc52f8a930d9a0dc434a84008b27204c44a4521801a021444a84d988923e1a1f2cabd010a0f9443344d5896e221a22ecb6f066e287a1fccb77066e289a1f5c1810312006a1f2cd411d5a21aa1d6c64f115d0ca61a088ae810b00345d483ad001a1b541f28085137e0ca43148615053e274c7c38a27087e0e7c3b4878f0fa60fe44a383cb145e0acc5064329801a204c513843f0a0e0ca406b8c110ed21dac34a86890fae252c516839f11a2274a1cfc28f0c821b42194c8ff064e274c1a0828f0c8231dc78c40858daa0eb41cf829f0c2a0a34314800d07d60ca40bd833b0bba19e430786b50572117407c89271d7e190431e8aff010a23cc2d28520865305ec19d80ef09e60fb4104832911e2210a1f5c00d148219047c38a9b087e141c36887690f1e1f4c26a894707962a9c1598a7c873f0f9436a83ad1026003407c839f0b92082469b83eb06761a643df892f0fa219dc4a5808487d723fc06b85c904122a6c608876b0d1216a445184d8873f003407c8923067605ec34c860f0f7e177449787d10d6a1d9433b867912960214104846b15fe0a3c32083eb057102160bd833b0bba19e42a8839f0f7e19dc30786ab042616a472c82330b76021403286ad0d8207942c94923801a29ba40ac2690465204e0778c5c87cb003440c8923001a1b541d683e5051a0a7c40986cd0f7e1d9460880d7087e205475f84ff11e6148432085a507da29021f2c00d0daa0eb436687bf0cee1d9434c87d11246252c49783e5102a2ef453e8bc10a42304423582130c9a16dc06b8d370b0215dc0b687ba87cb003436a83ad12461b343df876507ca035c6088ba487cb003436a83ad12460f92497caa1124e05ec54d48158d9a204c5a2881516b50f9619384ff06b60cac10483270d9a183c3558813025e10fc283812507ca017472c8a409247248c495c6291f0d248e1d6891b89e603bc57446cd914e32aa1d6c6cd0759240e2d784108d9b240c5bc800d0daa0a64318891b0a0e0f3c0b88efd01ae30443b486950d9a1f5c7008843195221ec159889c92370034780889487d30e741f48e00922f16ec2c7822692071b5400688191e020a64006890306e21a545ae8894920b11446104903801a218a478c34109e603bc320828f067623c480282090a063b420afc5bb02be32a246ac3370b1a234e5708ff8918305f408548bd8b1a089a43ac83705fa24aa41bcc5114b1205663e8a7c9027041c54d480f887e38ba233c39d124e2a8c2334227844e1a643df8ff90f3619dc2f182210b5108b64e482f31365089e116879b0efa1e342a782270b511f262c688828e8f164426e4745880e0f1c48b470185e62bba37cc701067627bc37c89d28e031f1430586830d2a422457f46f98d061da236ac00d11091b163218d2a8b9705ec19d8927157516fe68b865489bb195475d854e87eb163432a87b10efa1d5c2a78aa308c50eb60068898858f0f2c16342b38b5e1d0a149c39d1705064e48d855082071be43bd40ad96ae2da44bd839d087a1ae4700400d801a040c1498103001a064c14c8647015a3bc40b88c5e8527204c149882902f6191c62f4293867620a2138c6db19b505862cc82bf1e2a10ba08cc58f04e235442a74103979200341fa869102c2046414982b3020628745788a8d177205ec320828f07961f1475f893708762f1427e80f0820718fc222850b1d86040c53b42b38566287419d8a8c85671a442858829088a0cec50489cf07961a0c3a24293952a28845ed8af90b7e05ec31f828f056613f43628ebe823305845e483f5001a18b414c8d4b057e035c05a8119022a335c1be83790b6a17d41a086610962224426d8bb9021a2f120b0c00d17920fd434884ff0cca232426e81610e020c2407c835f0f7e3aac1498af1151a2f84320828f0b7632a475f84cf19b50a4e3df87651d5618fc222850b1eae3afc1d6867d09ae0a4c14785cb0da91c0654a8a2117b62be40bd863f05670a3c3e28ebf05661b1621e8bcc82c316fc0b089b9151a2a7c362850b0b76089c0af83ac82c30cec50e89cf02c228a2362ca8d153e1f3c28583ad101a1f444ab877d1c1e) (q (ReplayFast.packedGroup 6 0x16bc3838bed086208dc07f84f9094e2a4c5e58a1f08bb05ec22e44a797da148411bc05d07f2289c5ef8a9b0c7e03a40bd832706560d0410482371f1a1bf42c08eab0a3d11762d78c750bba0e6c33c874487f716bc1fd800c846b003427c82350b5a16e407f845d16fe28bc2538be488bb16ec22e863f0859117650f8b6f08ba089a2dcc00d09f22ddc1fc8a2717be2fbc137863f0b7616e454d817b047219fc1a0832504121e542d445b997be18fc51383f916ee003427c8271068203a419342718b7609bc33f8ae10471089e1388c750a96089a2d6c00d01de0c9c1958341041214541ad8ee9078e16b434487d509ce19fc293c5bb175d139e31f864115ed08d600684f9179628645b38bd90c7e0cdc137823517a6142c293817102f63bc454444b38b5e100621887871dbd0fee27c851507f508d600684f901de0cac1048515029a3ba409283c700ba16b44b4823482c300340b084f90cca2324200446b801a054427c8d4b017d100620086330c8a11ac5cd8bab08591006266862d1ebe035c43885bb080221a2253c3370a4111ae2dd842d13f603c45cc442d8a16100433e80d70fa2135419544018c7e142c2228c2b0cf90586332800d09f223240b08813080219145d189fd01e22e82200c401102105864b7816088032e8c27585810b76089a0b0c665001a13e4464870308020584322842c88770d2c8008c44885b10b44fe83370d3217743e8868912963392216cb7513da03c45b94161801a199427c88c90e0610045a5842d02c20bbc19a89cd15fa05ec2dd827082c3003433284f911922d2c21d89cd15fa2bbc51d8371122e03c421e869312ca058457d443b801a199427c88c9169610ec302843d17ba34541a584438b76321221dc00d0cca13e44648811066e0dc434c86930fa2118c05382bf19c62a62216c00d09f2199438188c912de10045e88a1116be2b9c2dd8337200224d2200c0ed001a13e40778f85029a02fa1f8c68315990fb61ce8b80879b27244f486c5141d08ae5818a8082fb10fc3c940ff887e11145e540f18b0616e4113408599b23ac2006c17d010a003407f829f1079003607f829f051a18a4042817d001a1844220400d82fa021407f829f001a12e4525400d82fa03c4006808501fe0a7c220842d193505f61e680fe8217254c46e8a8681e3042c04280ff053e0a34314822b079a03bc27984e9078e24a4281844102f60cec078878f0fa605f21e6c299103d08ae07f810b1252140c042822b0972219a115c0ef09e618a427483c704550b1e17f84e684570a6415380bf1e521dd43b9878d1d5605f62d684a71e4d003604280ff053e00343bf829f0532206c14c83f08217042c07f86291f0e021414f8441079a326a085c0ff0c523e1c042829f053200340be8a7b021626dc4d48a1515520b1a085c0ff053218a40858f8714f605f414f808515c600344138a15096e2aa44168443058e1fb451c8a350796319446e417d81fe18a47c38085053e0a6430a828d001a0fb453d822b136e2aa40be82b3137908ae53d8ae3080213640be82b3105905f6571817d146e28d41e5822a82fb11ac21f822b0f4e0f2c3b087d102fa29ca200ca811516136421e8a990b9e0acc34984b282fb25fc78c410b887613f404280ff053e0a34314810b117e05f2085c08501fe0a7c14c810b0876197c04280ff053e0a640068875142a100221dc43b0cbe021407f829f053221d40be83cd8426194c1e6443b8cbe021407f829f053200341f68a7b0876042a32fc92b01fd02160068819001a03fc1468299010a18a4417861189fa22fa290c50b0a41181e325862b0aeb151469f45278b7609bc11c867c8a4311143058f570d2a0d0478384d68a1b227c00d40ff81fe21b226dcedd06e10f961d1847a875b010c1d4815f8032063a07fc15f01fe0f941078808839f201c17b880281ff0f940e7815f001a03fc1d6842d09b5141649f88dd142d136e22f8440885b141c19d8d0b09b50f3617e8507155203e419d869911e62a8478e8775079a149c0488145085a197c37343ad85fa141c7ba90030efe0d041d644e793a2237449c44db8a0e18d40bd833b0d32183c47990030fa21aac1a0867d06ea169440a40ff89b603fc5bc844081ff0cec47980ff10d1136e17e89e505fe141c19d82f3042623cc801858501fe0d045b6897912662afa26cc5bb11790b1e31a882d08862094163882089ab08243c685a8896f05dc3a3446b94fe29c4163c445058d0f961f2881e8877382c40e44018c5e2b8c1f88a3114720cdc28284451e4a3b0c2c68c5305660ada1f8c2f714a1083e3298212839f083c0e7845f07e2083c4098c9b02bd0fc61f2820f1026209a0e7c20f02be0f941f884d9104e135464d83550b9234dc496864d0c6a0bfc20084dd02f6073c6828a22880316142c6899f155e2faa1f8c20f02be0f944098a670876172469b892d0c1a1934200863508d6073c1f88a2288d705ec19d84dd0b0a16345e78beb124e0acc5dd443b8cde100419d843b0c6a05ec26e858d05fe0bcc57e8aaf12c910ee1a08d210e010fc62e285851a750fb625b8f4914fd0d8e3d887af0f1a3aac2d68f27078e140c273420f841e057c1f28f8f07da209a107c363041e13640af83ed85fa2d2a107c15f0c6a0d8c1f683ef07e2083a200c4b709722f0a1f8c33b0f8a1c3c305869305fa) (ReplayFast.packedGroup 6 0x26a2142c65105090abe056819301da219c08c83370656043415782fd14c2003415985af08621834194432b832602b4076886702320c4c08c82fd14cd0ca634c83290655064e4f280ad01da219c0c9811906262d2c0868855001a0acc2d784310c1a22bc1a0832b12261a62195c6350f621f442958654832704640c381190626003441b8193021a172c6294193887e13e42188a510676117208cc631056604646a08193102204344054193866e064c19b8877156a119a08ccd410c620acc08c885a86430d6c457431387f610b2157c2f705fa28ca113c66f136d061e48089ac8233043442a40ed815a04640768187044e05b419b82fd0c6a3d64792422794ba2d9411389f3067610fc31a82ac830f03b40568119020e089c0c3843f0b1a136415789ac82db0bf44de40ed823202b400684f901de0c9c3dd832b01da0d040b682091a6e0174153831305fa18d41b188db056e332c2db8d450b0219342bb431394ba27cc19d8eb91cb10a9e2c68c36830f2d942c68f6a823302b46a08187023109c61f58ef0844f2dd42dd858d1e5a332c1a087b109aa0c920c9c43f1d81061e0c98187102e064c0c383370f8a203c449418791aa061c408419390c213644f681878c6a10fc1fa41618b761edc665411981fe285c4f481078b1a300c1b08c3681ff136444140bf82c20492056c00d023218a4146861505320a7c05680bf056603fc5c98235020e05440c3843f0446064c64e817b0c82274a111c39d1711061e57f82f111ba268a083ca7d14822a6c1ce843f0c82327207fc61505660a7c14c8bed073e061c07f8223087e041c45089d28447289c22f8bbc81ff2fb407f410782f6064c1ce8cb6817f04640568615001a13e433280bf07f103fe53e89bf168a2a6a05fc29f05320a3400680bf044603fc083800d044609c2083ca1915122bb45ec8bd306760c4c2dd869919b61f442678ca881ff003405f8223053e0a6427c8bed030e03fc083843f14062ebc1138b5082c313e4339840319a103fe5f68a5f154e26fc54d843f044d02fe14f8615051a18a400684f90cca05840a88673017e05d4006815109f2139c5d280ff0b8e173c3aa869508c6029c3e081230806035c6458e5482eb03bc7c084e8817f00340a8829909f22f2c05f8bd301fe142c0ba40bf85320a9c07780be82c30a7c14c828d02c208ae14f877e82c3297c5448aa7152629042dd843d0c7e0dc2056c00d097e058400684f90cca1c0c2da829f05320a9c30a80ad02a2237405f80d7064203bc115837b0e5a0fc472a843f0a06135c3b487590a6a05f61ce8864815b058400684f90cca1c0c2da80ad053e1874275859b138102b60b0800d09f2199438185b5053e0a641538615051a02b40a888dd017e035c19080ef04560dec1f8872d087e395428187cf1e1102b60b0839f05320a7c146817d015a10fc3e786b119390e7e14c82a70c52003427c80ef09d20f5c0098c7882fb058430e829f053224ac0be80ac846b14544a24161801a12fc00682a702c20544235832106f10586006829f05320a3411a816108c20e7c24a83cd13c9125630e8f78873f0e7c4d7446194ce20ec177885a879b0cd421f87c513f61a0c4e2439f887e29945198a510c860cdc75f4235853e0a6411a437198ee24d20bec17d1ef229fc52a8a370f9e0cdc65a4235904620e45a3417d82fa0f344d9416189f21994381861d0c5203bc4a284e907fa04942988f1282330dc408c8161046a0e7c0748460891b12cc72a445f82f6249a1cfc00d04460e7c0868b8887f316d4339439f87f2289c5de87c5124e1d640bd846715350dc60b082351109088e28989288233058411a82230232204c5c98271974a10fc5018a6f06761f141cf845f15ad088e08c8b93140600344098b790c620acc5d2843f09f219944ae815104e2109c20187c1014e118c3ad86930d121a6c3058baf0b76179411185a884e310fc006815109f239542a18503091a125463380d709ae1a543eb8baf19522b5a08cca031f1e221408c800d086216bc3328707174a2fb427c82708327064c29a4271887e1174537411994063e3c442811917da003427c8b5104e210fc5d782278b76089a138cf8f174903b6076800d09f21eec62d81268233280c08c842716a234f45d7411984e22d4408c843f09b50466327863101da003427c866517de16ec08c89a3057e3bc477e83eb022e33bc379840884e3003427c8b5104e210fc1b886930d2a118c05382c102e23bf406b878b0db62eba138c337116e2bfc5f7864104e1147e19b8641069609c211ac4bf001904660bb811882c3058411a4461801a054427c87bb065604940088c4d06f910b600684f901de3c343dd43f187e2264c53f82f115c90fc6222850b09ae1da41f88a62845708ac2168cf5151510b61f6843d08c21d6c33c85510dde299a115c995150102b60568bc314362edc545817b0f0502b600684f90cca1c0c2da842d087a147c46783ed015a1a14115451f887a18fc28f822b1a562b7419a88e88a3f2d5c56086cf14b110b65af8a811232233c65e423581d2003427c8efd0f763bc47864161801a13e40b0823502a210b4218853f096703a448f442d846a164c2168b9c894f34b43df41758c7e2f6454485bb0cfa1f443e9878d0d0616a40ba8aec885b18fc293842c846f1d5c6534235801a08d41fd84b30cca)))) (q (q (ReplayFast.packedGroup 6 0x19be1b982048cbf13bc339465385960b24702464384d20dda308c571037106467908190891718f45fe419b80da066a0bfc48b02fd125627684948bcb13bc59a440b803230e2204c40b0ce210222e7c2c91a9d172e12c90631f4e33c22e3c6f10d4a3f9a004c7371dd6032400480011e7116fe13f8185040d16e60c28ef089af037426b45ad853a0afa2d5c185079d16a60a185288b271ba466545358a0e3c62295c0d1077e12aa293c2a306c514860a888dc8a3f04bc01645058c4e186417341198c6a0462273c1510ee1136e326857a85fb0a0c17e4121825e048226ac64f1db5133e14b8c208637083418d4233841a08ca24ac51301850c2e1858495042112de3258d24896710f45ca44a5827a0c9a117c22f1cde37841148e42845f1294110822f1bb912966eb82251c8112762278cd2892b3d2c361822505791186092812908c2027c09a8041005a12361c4801a88d72c8c25c8b1c88cf0a0410e824c88c3006409a8c310059117e23d845d8c520afa229c2e902720b92220c22113c910b6218807287f7121c62543f5852e334a075c0eb09c90fc64c18bf313110fbe5668ad309722b5a17ec4350c0508e611c82fc879b0d1c555439f870e0ca21bdc9ff10d90dc65b3834716610d8e3278d24865702ac00d432985360a7400d42a385420a8a190c49d092218aa151c2a300350c4e5ea886685fb2c641a68ac881ff03fc43142c78c9e114c151862a856f2cb4448850b11110ace3478866855f1424283899684730d2c1a38ab6846b03ac274422b9622142c58741e5986a07a40f281d31b01083e27c8702839f0284051862a833713fc392416d9b4e3d046f34161868e311207fcb47096a216205fc0ad017e003427c84b1045502fe05684b1001a13e40b080bf01fe066c0b6823513ca0bf44d7419b815a12c405f80ff055e073c14f819b04723c7c10742af8c5e0a7c1574235853e08d426c82fd14d908d611a863514a205ec2a7877b1d5619dc5a785bb18322ce211cc0ff0c5e02fc14f8239055f111c32780e918cd08e605f8239055e227211cc2b3066e066c00680bf039e0a7c27c826f055e16e4537817b0b762e7411c8924856702fc5a882af9d1602b20cdc0ff017e05b614f8abc81ff02fc07f829f03360abc15b89e502da27943278635056622bc1a08442856f205c403858d11a60ace2dd863506d60d841558eff16710abe26c8870833702b40cd80be81ff02b407f80be841f2fb42dc8521143d03fe0cd80ff02e9073e14f83ee81ff03fc25a84d91119066e2588f1f10e502fe05684b1001a13e405f8161886205342a140bf817e05844608161017e02b426c820f14d905860b081cf017d058600684f9053205820bac9f9096a27ea05fc175017e066a0c3c3a3003502fe31680be82eb18c405f416190e220d428f885282173bec3d440ad801a13e433280ad0c5e042c0c381510ce60b1c0b085b5119a05d4006815105e60bfc46e87ee82eb00340a8862f09f2199415b84bb15c60df41bc88dd0e5a0d0472a85030d021f4c3d98b7b129d0586006818702a2233400684f9015a061c0a886650c5e19cc0ba82af09760b1c0858161050b0bcc41a4161856600340a88f5915c619543d78eab06fa0de4134834102c20a147934175889205d2163c187015a003415784c110e50ade006815109f219942a1872d06f90abe00684f90457054411542ad895604ec25242859532142c54842358b1a2d3a116c58d1401061e0068187029a003427c822b896614f2113c4f90ce502fe07480be830f042c00680ad09822efa08cc63f0c7a2f8a05fc00d09f2199448f814d017d043e30e8f12821b0e1c1e0410b958e02b2083c5910b1a2632076c0f5175902b600680ed02a202b40838629051a185414c829f021e0acc11a810b021a18d4113843f193a0e744e382f3136104361598119087e043421f8635096e32741ce83128233209c19d817b05e6249c56e410b853205442ec829f021626cc17f8504821f199400684f901da041c30a8673053e0a64146862902a202b42da81750456043c0c38635087e171c75f89af0eaa3d12087c151021e10fc08c810d867618d475f4107801a03b40a880ad020e204c14285d916f20ab41168227021a0b1c4d4410d85e60be408642ad9026003408582af087e18d425b810d06760ab2086c10d001a054415b831391ba254215bc00d08621232157c1510c6a12dc64b82f3104d042e0a88635096e042c46e8962821717640a882f302150a160768107015a2de41428441135d0a165bc828509b22b52142c2f302331364536410f82320bcc0878a98845708b41428aeb045628da142c2f309b22a1a115c17b0b1a064e31a84dc830f043c512411995fa043e2c68c3702c20d0475141079de203a477e40ed821e03b414f82990c2a0a340568107056604640c382fd030e314c1ce8193136e26a421f863b1939064e19b8b4510e9061e0c385cb1201061e52c8a3114a610fc31d8c9e82331854159839e820f03b414f8299015a046417e8187020e26f20c3c2fd09b20ada08cc10f01da0a7c14c828d0c5202b43288119128a140c1158aa914b904660c38837087e0464109858d0b55046652e8a310b1a18ec2df410f815a03b414c829f021d03b607680ad10ce04641898193055e0a14086832105fa26c2190c1190566183417e82f70642) (ReplayFast.packedGroup 6 0x31406b813f00f2354c60e8c1b054600640ae849f1b660f140f085731f2e059c20f83951b810a8e04d8dbb00f2354c1a4841f1b820a8c6d9802303c20b2c35e435b8bb609e2151c38f1aa6307460d8261058a22ec6de80431d921234151856f06c60ef2130c1411b761a1c6dc837506d20b2c41940799aa601e4130826704b636dc6dd8db9027204d409e8dad184a371c1ad8db300460784023869f134203240b9847f102e36fa1adc68706b630fa1d9cc4b1e7a11fc01290a11b790e06132855918c1077e097813d1b621f3c6e341c383be15c40e141df88fe00641e281c3838636fa0d2c1dd1b650516046878c81c337240f98db8818f00d46d88091018e15542ae855b1b96372409e8dc7026a121c6d78c4b01bf095c8568db8818f055c0d486f11dd6070c065407f806a36c40708dc3082a02440728db500fe07040ef81d71b9236e47b680511b7a00441c081b90aaa15a41d98dcb0e76099c06f407f806a36c420a809101ca36d416583670682069406386c91f8201fc32e86e307720c141818149028a36dc158852302ca110406b834304b236e40f88cfb036d110608886d91d56406c3d2835304ce343a063c0cb018e121c18e8c24834b00d46d880911dd6196432d908d028a0c0c19e8c9281cb0b2c0ab81c504c60392070c2cb01c236d40ab81c504c606943a486f11b5e3bac0658487063b04dc6e340e1806a36c41a080e11b7a3cac0e081f103ea36e41ba8441011e0964165836702e2087c12580cf04121c24382870b1f821afc3908659211a0c0c1a9814505620c72220cdc905960d9c55c81c105960d9c0d984411b6e3af418487790e46431435f870b060a1bac2c48b4c81c30b2c01a8db106ce0d040b880e112da173c0fa85571b720dd412c8db903ae25340b884e102f6092c7df8c6f084615a46e540e1806a03841ba8ab88ea30b2c6d640cd8cf6372a01acfcd006a372482087b2806b03346df812f006a36ea066c0cd1b6a07d43a8801300a1170e0098052819b01640978dbb03fa36e4164812d0b8636b201ac0351b6a033402c481199d236ca2a5cdb31b92152c4084813966637022e1c25906ca204c6a9808b00b6078c6da8fc71f4e09e42ec8fc90b86372c2b885d4902709a4098904100a601646e380130cf60efc6e585670ae208022e7c54b1b9103367678db30382173c3788eeb059204ac0968813019a36ba0d6c2d51fca407481580070359206e21c8dc2902f42843d940cd819a36b240ac41711d91d462b583be8de7096435d43b984be3f9213ac3c91b8108c63798c22838704f41184035806a372c2b481f504e900d66198db900a63f346de8813006a36cc0e18db503ea01620e1c1c30772157439c8f550ea1204e0968dad026208c2408cfcd1b79203e3f78dba900f42346d743b98aba0e0421183b88fdf19ec6e347d98b5e3322189c31310e51f567788f210e3300fc05d406381fa00a4291806289470cc414a871889331264247862a893f127c25181668953034c32784a881d713cc07547d3884a1aea3e7c4251f2d1f061c483aa8ca7194c65143cd879a20ca3ddc7fd0fe6050c3ec44e189c22532347c337067222d2013c0270d1d1ee62d98ec48f6f06cc1024101820237423d9cdb30a9636f23cacd7f0b4a363a3c9c44f08311e3e2d887028ec311543b0478d8a4605223c5c899085221ea380c70110691e1e2bf85a08f0705dc4d940ef81de23fa17fc2ff0fe91dfe1a388508a7b054429e47739ec215323b8c1bf03fd1dae2c688708ed319041a6833319091d8e3b18b388e9718bc3a542db8afe33cc16d862a89bf124c1e44395872a137c1ee47618f12138e09b84e284670cc4119471180221c423a3c03900ed149e293801a8aa707740f18f7d0aa5129609b84a48e8b27c41068b148e6f19c4092465f8c5e198c32f4103887e0e742a683cb02051cbe1a68295062d1ca627e847a820b041407d8dcc8e4b108c777467d841a2c6c1e58b208097020402540df8122037a283c1b30401116e2838eab0eca116c33e470f8b361982241c4831b691a3e6e28df101fa37da241cded01fa37ca0f3c1e7009d109e3178b3c821304240a084f5084e11c429e805d0fc204dc09244278212017427387e083ef3c5c0fb41098e1e04241ff866909ea0504317837d0e5a10da084c4f51f9a03f40a0810908e214f4317813703ee19ca084c1051f9a13d4317826b0ce61c3c0a0842702120ffc24187250b621a3c438472590ca01844044483992a041407e814109ea21cc260853d08ee04ec1c58137077a37bc6f58df1090621a2387c14109ea150c260870f10e50c6614a83188e370bcc416470f828213d429f8503021241ac801470185e6207a37eccf7018d1be612a82788ddf392c2d28e5a8dd31c6c06a46e7871e0f120c6c18d05a61a5e14b803f057d0b5e34b82d707651b6e7ae81fe8dab16c412646d1813a0352367c93b1de11b3621e84b50f72118a362c0b51e411b0e0b887408d8318a430e84a882eb05d440c44cf8c62133a35ac5c10a9e1a843be83410f3632e2321c64316710aae2e08f3f0f3a0aaa358c2c90d411ab61ac8374832f0d040cb82e48c870d0432146a1988a3ffc79f40938126105c7a3469b8cc6343234acd950b4d1a3e2c68e3315891a2620d86a08d0b13bc6a146838b5e1ca2340c081003e1af233fc0890e5d)) (q (ReplayFast.packedGroup 6 0x8c6da8421090e05cc66383fb1dd636e412e86a51b6e16f40038db2809b000c6e480231b6a098c0268dad027604b46e38db1011201d46dc85f906ce01f436f84d280fb315c35d8dc1084a10846e58dbf00f30e3c69c4075809a36b40968db1011204ec6e380031b92008c6da81cd06d201d40a4851d0872008c6da82630bb217b43758dcb0fa61c1203ac04d1b5a04b46d880890276371c0118db504c61b7c32c86bb0b8e10842aa80791b7d01360118db505aa098c026831d1b62022402d404d804636d43648f5503a2008c6da82d5000637242be8d4f1922022c6d980479b6e36e4003c23b0dc1000e0118db503aa001c0448db1025a04ac0978dad1b5e36ec16a831d0e923bac00186a50099001e00380231b6a07540238dbf0ab60b5c1318dbb03c2096a023c0231b6a07540038c1d18360e046e580751b8a01f485985bd008e36f46d9801d000642841c38ec90c96123c2aa856d0c56258467e89c304ba36e461f8db680fb008c6da869f204a268462a8dbb027204d46d687171b5d01d60118db503aa01d46e3804f0d3e40944d08c551b7604e409a8dad09023094064407b82d60872003c0231b6a075403d80751b8e10846df8007199d01d60118db5027604f46d6857d1b75001e7b78075134201f40118db5018a155468f81a7035636dc0aa8007019636b416a8dbb027a371c064841d08fe09d2065c133027636bc6e3841d1b820e3c10e83dd0612039a062c9a100f6008c6da80c51b7601e46e3813b0afa36b2062c139026a04f46d68c251b8e032420e847f0dce370203cc41d1025008e0d281b11342032c6dc81f303e237246a980c5038e008c6dd8dc70d4a409432c80cf1b6202241b38149028a14746e184390be2372c03c84251fc9033e09687510639032e065808f011603366d880351aa503160d889a1018a069409c813504b636b46128dbf01c203246e581c3184d032e065836f06ca36c40978dba819706c44d081a501961c2438590250cb2008c6a9803503ea36c46e48149019e03346df40cf8a3a00d46d8825b1b7605946e38523019e370c2ec843882cb04ec09b8dad184a09b2067c4210b9503360d280c5019a15c46e580e1032103360df8019077d032e13480c5034a032c06780cd1b7e05946d982070ad63a9c6db8255115505960ae81ef184e37240ec8dca819b033c6a98023204a06c44d081a50196096c6dd825904e603340f78dc9038e371c2108fe4819b354c13481b10e4203140d28db3040e0a8c11082cb1b6e36b4753813b0ad203346e340cf8362268406281a5019600d40fa81ed1b6237246d981d91b96079c6db81651d5e36fc12d8dbb019e087c10b425b827204d409e8dad184a05cc6e341b1818a0694065869f0dbe1c140118d53006a07c40f68db11b7236cc1b7808f029214740d88ea71b6e079e12a82211e8506c606581a503ea37240f88db9006a36c41b7808f0362079c13d86f9043e085c6db41e78bb2177c40d41d984b60d6a011c1a5004637240f981ef1b7236cc04581d88047069406581e71b7207ac6d980230099079e04581e6818b069413c8d5304c207ac0f78db91b92022c062869f03cd031613c81a504c207bc6e481c71b8e354c0f58db901160b144d08349063a36ec6d886ad06ca03146d680d310b2143c379426184f2354c16280cb1b66008c026869f13420d246dd8279034a36cc1a98db903e637246a98023058a032c4d0831d1b6202241b380c50d1636b435280d30cb2196c0a486ed060a1474130431d825a04ac18e435384f2354c01182c50196022c023869f0e4226841a482a31b750d2609c8135063b201c6d642a381160d9412c909d06a6087c11082a284f3069401a81f10d5a09e2151cdb706123af213cc0351b6236e41b7885284c319442648dc484bf01646a941e19dd61a9402741a581961fd2028cd2f00a1032e0e080cb03820162065cd5303c237240658c590349032e0f08dc90ad2372c06581919b5a04e409d880e819707846e485691b9615ac6df842304be032c6e3813d0262064212fcd53036e05740d24191832236c2065cdbf090e155416280cb0d961cec0b341e183d2354a0efceed0195071e09d813d026236b40628db082cf121c1db40e18382059c09780e11b61059e0e08dbb04ce059c01a81f503e236c46e48db906d2176c04782cb04f21c247e0908d1b5e19ec18e41679b76059c6d881310fdd059e6a98dbb04ce07040a080c51b9207cc0f78db906ea36cc1b48f9703c2173442f40e1827a371c0e38d5300f203840ef8166838f10940fa81f11b9236e412d85db011e071a070c13d1b8e109409a8daf184a354c044807907f60ecc6df407984b601e407041e19aa603147cb8dc9084615ac6df41918382354c0d280c51b92354c044815d04c233e462c8dbf0aaa15a46e584230eda36f40218190818b354c0f48dbb059603146e58d53011207846d980230d7a011c6d7869f026e26846e380cb08fe121c87a8dbe83c303146e58d53011236ec12f8dbf03c2013c6e3869f026e268440340c59aa602240628daf026e203a12fc261058a354c044814102ba36ec2b8861118d607046dc83751f8e0da442f8fa70cba0c142c48cf083c302242438421187a0024133825904be370c6e58db91b6e17c40f5823b050d03166dd8079018a36fc211834882cf05746d940c58282) (q (ReplayFast.packedGroup 6 0x3f120b3c48703be059a1d2c64f0956344c31086290749019e20983e308561acc03343a589aa149a1d0c4190a010e56331862b070b115c22a801a8703150c098853a86f705c4350436f86660cbc46c4369899205621b2c18505850d8e25a8882849f093c399874e86b7142c5464353865e22c216ec2dd037d0d2e1798822869328bc3508a2c86871f9c054882c863b04e409690f6861718ac15f80a304610c261bd887284af095c6398688860b18a4225844d07d61ef216bc01718610b5630e86270aed0ae62068949080d05ae22280dd02d5017602e824a8567145c25442a39eb229ba150ceab188509ee43087ff05f620b213cc4310c0507ce0f982d1049509d644b886102861f9a139c75f057109b624b81330185098e24a85131d6d01ee30e861500f50986597832f067a23e203dc6230c5201ea12fc12109d1029605280f684b718bc34141678842059a12cc3d30ec1095e20d8384812313dc048424f882a0ec211dc5b30d35088627d83e4842b3e0c185404b85021b5200fc01f0095080627787c68143046c05041fd8b62119a0fac63107e907c6331849c833b067443941e78542227a0f0c387072211ea0ecc03f1e3507362d8874a838f071c00640f38a1203cc5fa85a8838f16cc3a141c3827a256a0d8c0dd094d06b627c8f0a83570d943cf41a989f214f20d3c5b319ad06963228f128183198c22480c10e19068e2dd85c517e1067643384b510d10666159886c832b13ec23a4051853e0d5402888fe832334c4174410f821e3bc20b9c4c10cc105ae1e580850b4d059628584d682af0a543d3415582f61df42a741458bd619ca09bc13711660cb44584137866e0cc4475412189c603da08fcd9907c6365a075c83505ea214a014c01f005200ac6ba40158022005405d40e7816202ac2ba40e580821c7a071c981130503862cc8d0081bf104427883dd0811033e1ce8464819b028c2f040cb852e133c28640c78b62197a062c4e318f5028601c80708133145407540918c1a185c76a408f80320852046c5b10fb1003e00a800f031d022e27d88c880ff16bc759407d874a1aa203cc6970e8101d62d9825280cb0a5c3a08f2106ee0b9401f8c6c80a319243cb404f83e60dda026c33f049d011e1068e72806f062c05b82c0806b3bc416180a10072047c03884fb0175008e1e6834b069a2112002c417010e0f8c26880e30dae1b4c0cc86af07a20014032401d826a0482005cc2f1aba2eba004c18d0d0d001e1ee83d709e21392001c56f0ae618aa000c0031b8600042098dc1082e371c0038dbf0012137c6e24009804636d40018dc30002105c6e3813d1b7604ec6d682d5026236c409b8c25001614941b386fc8003000c6e1800b001200d46d880011aa600746dd81391b5a04f46e38523026a30946d780231b6a0b3438b86fd0d920dbc7aa8db9032a36cc0ab81c5035100760018dc3001600240008d53006a36c40118db504c60d0c32c801d1b5a04ec6e3852306ce052200ec0231b6a000c6e1800b04c6001c6df82d5035a32ec23f81c100a100060018dc3001600240118db5000237240ea8c6104c636ec09c81351b5a36bc027869f13421c5a000c0071b7e008c6da80011b96159c06f80031b86002c004802318c636d2000c0031b86002c0038dbf004636d41328fe5204a42cc0248dbd003a00041c383bd0dee0ea423f8d11188e126c6d640358006370c00580231b6a00d4096812f1aa636b480a8dba8017023404880cc801315540048d53000e36fc2e183be801315540038dbf004636d400483bf070e36f401281d11f2900260118db504c6068c0ce8dbb03c20d22003c0231b6a001c6d681391b76098c0018dc3025a36c404880091aa61054005855d006e372a005c1d1001500de0018dc3000e36b40968db10122008c6da81391b76098c09d8dc7102a17642aa85d48013008c6da80031b86001c6d6812d1b62024420a81391b76098c7f2902b1fc2011c02982c5006e1ba46de847f0761001e0018dc3082a008c6da80071b62024400484871b8e04f409b8dbb184a098c7a74047804636d482080591b6607046a740098006370c0038db1012210540238dbb026a36bc62580231b6a095c6dc80471b76000c6e180071b62105404880091aa6008c6da81951b66071416680c6808f000c6e180071b62105404880091aa6008c6da8263035a156c6e48ecf00fe36ca003c0031b8610540118db5006a04ac098812f1aa636bc6e38dbb011a121c1d040038006354c0238db9032a001c2a540478046000c6a980072082011c1348200808f000c12f40078006354c01a8db1004636d460e8c1b008e36e412b808f000d011e0fe85f9050e10e475a8436800f011c6e3804d000d011e023813b1b59011e09b8daf027a36ec0118db505aa02647b38046809b108403a8dbe808f008c6da80031aa63b3c40840078006354c7678db30686418c7758f55008e001c6d64047804636d409c8dbb059233a2003c0031aa63b3c6d980231b6a001c612813501ca36ea003c0230e6a36d2001c0231b6a01346dd8139026a36b46d780031dd61c5a001c0031b9201346dd813d1b8e04bc6d88089000e36fc03a80231b6a1a942de8db3008e0d0a03ac425083a372c03c8dc0808f008c6da825d04ae011a003c04d1b7604d46d7812f1b62022409e8dc7027236b461280031b92) (ReplayFast.packedGroup 6 0x6cc326827284f31604141850720821eda139c29708a503de04f80f68363111428581b084c70a7c1aa879711fd08f63ea801501a20e9211bc0af003502a621e80a904e6118a116c1af0302080a111c3eb0e81082611e88fd067a29420d4c76b0351070e4f582991de206040c485ab0c62199406681c30c0e039c05781128387033419141a98e0221c406483cf02e218d42a787630ef60d0433b87a90412282a0abc4510c0d044e14c8ef103123bf44f5809f01750376754846481b30d5c3d540c990e6013602684570226030e557812f11b9025619980dc80eb16bc13c405d841a236a026c8730e021dac41a8075108e01740268157096215f4331844909de2ac42f280af04be05641fb895c80eb1dac41a804d016a13f402e807502ad017611b805d012a0cbc40f40958902017602684fd106a02d4423833100ba01d6258842307620f8c23b847d00860c14036875280bb02d402e8a0106ca044a02ec34d054d0136439804d0186013441a80d9009a20d438d809500ba01d441a81a90192300a0d4c09500ba01d429a40c386962b3203ac04d018601d406cc2f3054501d602680950186300c17980751769030e02680950952300c0d48bb4812b0134487805d09ae0cbc5368a3305460d3461b80758962066c04a405d890201360e1804d175e2b5c594834d0c82110a026c0d90f92088c03a81c309a618d4462858d0952041c17b84a70a462e6c1a687bf0c1e401480d86a70a061f3406b80c30f2613c41e3805d10f22e1c0268a0081b3088c0e18075180608b406c8acd12162e442dd876881b301d411181c3180608b425884b507da03243e582631735032638e834d052a12d425c8635099a1f3439780d707de1a643b480d9200a1c4c21285c105f214443b78fc12056032468f82d887df155c24a891087db12c41f78acf04c713b4131422d89622c7423584b509da098c58f42238ed6088c1f684568447300c0e1c23700ea070c594832d06622d44501849f0662280c56b834d0c822ebc5c9823b04462ab43e88b388387070c2c0810709a615cc198849d0459070e03a884709a212c40e1857689a3134456684d91721134631a83310cc618c427184d109b228043dc8b8689b30d3461b44d181f2198c268850e80eb136403a88470a6b15f441a40dd81ba14d22bec34d0f7e406c18c886b01ba1f8229ac71d0f99136603a8237908e0ccc3f0407588ae01d408384d309520d341f6876b17262ebc5d28587087e0cc450184d906ca08dc3e8407580ea14d45c98ad70afa2ca229ac07508ae0fb460141578c763c9203ac45707da01d45d78ad716522e941a68331140613640ab87d087db12c40e1c19b062506a625883ef0337070c0d440758a6a18ec32a87b10f5e3aac0cd811307da01d229acccb0b121ec226cc6411671055e5c9843f0eae1d9c5568c8f0736121c053815687db16241a6819b8ece1d5c58e8b2716422ab4336843f191e0e6c58d80a702ae13644eb415789fe066a03ac33102ae2e2c4fe8aad04fa061403a83ec82af055c4fc853504fa3fd45c64157887e055a2c4c7670eae2b345558ad10a1e2ab4198843f191e13fc1cd89c5014e066a2c3cb9315ae15f65d282950c8241222bbc853065a211a287cacd15aa143c56545578aae242a2b9c4d3065a129a292c46f057d137e29284df14890bb614f8325064e31bc09982ec8287050c03088a88ae30bec40f44e189c2214a2b6c2ef10a5021606e84450109159e0e6800c862f010c7544085810a3232089c5671069017613e81851de21e441b2837d051a0d040538141062e044c104805c8acf0be43fa447b888e181a206c47b081a1134225818b0306006a0b5cb9d171224540b58ba488fb13f4093411f823e34641f083e71ab5049e843812687c713f423b847d08960ea41f1803d210d1496197833b13ad0f8e1f183a8891b1234584833713ad134e2698b28880704d4097852519ba100c39b455b98e21f82160c015058115662c885851315155e48a84b512190bbe41a82ef103d0bd617a87f48a9b07e42ff454b9a3a02b211ec335047914365d78b89090e14345d441a78d1e23f419f89e4817f069c05f453d96a20cd45374527898a3c7a292c43719b9148e31c843d052a3afa287c58d073a143c27145138b661c0a287c6050d721532286c4291d11138e33687c289c3207c17d87f489031204555419b80da066c09383c7120d137e198832f135d135e19788ca83db07b42a744d59e3e3c5479044d38b1a2c9a268c9c50f72237a128c5b300da0942267c6c31ff112a656a858d15ad129e5a7858d16a107b60f6878487970f2c595449f8b02041c24ec18504fa0b0c7d08206892f04741be448d86620cb44f2448784462e4a240c2f31489119e2d78ed688cb0e8c0ca432b81620caa22bc85310e60bdc41a411f823e3562220c5830d69103620682c0885702d43de86290e51108e05a87bd0c5211da210cd8b038a35ea0d8c3330361107e2d7895c883b18fc3b1441b823a1ed220bc6291ba51036314847a87f702d41d8407580da01d21fac0b508ba1ca21f2c5b112b90f8e0208cec87a3263c2c38bac879b010c3a943c583463a1a1dcce4f03a236421dbc6270c3a188c3148cf30af50ece58d8429164d0ec627e847c86b729ec1ad8a9484670d641bc41ed8d5608ca083c107175e163c4c741df83da))))) (q (q (q (ReplayFast.packedGroup 6 0x143a17cc7f510e60be441a41a1886217dc0d0866307b2346a0a4c03f0e1901260248e291c5616947134089930a260c366898e809302240a486e3204a1cac02480251bb10b2e37782cb195e16946ff43f187e2072e30681cb03a2364a306cd8903c639420b3c167059a0b2470641679802395a0afc61d0a1d02460af83aa806718c404886510646131c0ce81670c1a120431c8ef10586188c30e86270066125231cc1c106be0aa40ef81fb03020614089821b0acd183630681668bff005c00980ba8b130adc74e4167812206a42c480910ca20674263832302ce14162e881f397563a7a0b3c5550ca2067426383230902385c1a88631058a3c8414b85a9044207cc05180030a0a3a541a081670b25162604885798ca2167402685a28acf385c73482cd0b110b562e982d481230244439448185a20a5c2f643d58ba615e200fcda7003e379a110c2970c9a08821dcc851103232b442141f38c6217fa048c1f30c1a159c6528d0109d618747788097012207a60f287f4812318c433084eb0c2e18747788df5057e00fc05d809f077232942e88dcf012214dc4ae8245001d0246275861d1de230fc65282bf007e02ec00b8df51a02025c30685cf012212041ea81d38fea07a40e943b9834214e41be82450b9d074e31c81d30ca907a60f481d1077239b42d28e608cf707740e88e251baa38f471c8e1f01fa1cf233bcd771afa16946b9466d83ba074471f8e370b4a38ea02dc78100b507b642481ed1015159e2c088710ace219a32ec3591e69196665f854e883b263420e8984859f257c4c682cf0ec50fc61f8898483e7383c0f9849d01e119563ca8d8484cf363c1338d8283e7383c0f980f181e221c20a4c08902910c1e10a837680030004352865b060d190e0208043058518ee0fc84d28c7336846c885a51b5500063c0801f1f12000231ac5b500de1022317d04100a602dc161461588e215661d185588c2310cc138c4fb089a065423b83a3015e01f603e82708c1b3e947e282c28c0f1a1c0db8ef119d60b0a2ecc631053227ac25d85d88c0b04bc2e746038c4e0e6225dc6270a8a12ea2ffcf210b5219340e7456790d218fc2b340f190de03c44044567887a159c2c345f195aa2c9c6568a008bcf1e8c2f345ed9de20afc01f8ed88adf15bc17445eb81b6168a2f0c6490bbf0d6403245db983e0e622ecc4690c55127e24f82c283e709f41b285ab030a07cc39345cf850e0df22e1c4f708620e02067c43d019d138e27184088acf1df43d3854f051a2b822acc07d057d0ab626582ac8817102c05d43438686220a276c32d066e276213fc9e706622c2a126c5b104fe0932129c631044d093612682531d4e1b6a03ec62900f912062768480894f19942b340bf89fe02fa1e8c55907a10026140800888cf0cc425344618862119a211c4fd084509662788258863f19ac230407b863e01ea2d6c631019516a614b87d48aa707a42a940c18c5e0302062c44f018900260fc800887df0fbc44d426584ca1c92110c35905c901ce05a822100e5127e020872685a31b442d680d481b716ac13e80db0b52170c168849e8973202425a8337066212e458945cd816a349a2e5c337065a20122e3c809066e214a25ac4b513d20cc458644b5866e0cb44ed4305909612d4426404d860a06141e7804c83e700e401981f303fd170e13e8365030a1e8405b85a900e207ca2c8c64b0c4e164419445bd843a094206dc18501b60b442d4c5b9030a07fc7ae807b1965169e313861d0ba615fa2a3c3d704bd013618288310099127e0c2849f19650c16139854684430c14110852a8a8f0c9402644bb8a8e12ea2c8c3bb0afd163e32681b308a5034614b864d03660ba431880d1120a0faa0d4c6510351163629583a307e901f614d823700fa0ca22c4ce730df639a22c3c5bb0f361f4432185e2889b18a42268585889609c22bec959065e25c22bbc861066a20b22b9c4450f4d01ce27c81511fea256c295827d002601cc2abc135024913660948483848601ca1b1c36311190fb626c88ad0662231a1dbc615076d04161f68337065a277a080c483020a040470d454b8bae180229ac283040e34d4102452b8a2a06240c085108a530c741bc8523827a12ba28acef1058602c4194451186520cac15f4481829e1202192c299079e0c9409a8efc864b0a641e78efb0649143e77882bf001e1c62283c2170a0d0b0614d82c08a0f0d5c3d444e3802601ba26cc33f066626aa269c69d06ed0136328804c864709e43288323035113463288456864709e4328845701860c8a23dc62f08f5130e19484bb846e0afa254c4a9065a0cdc4f044a993e60cc458b40a9867a02a2085c3570215129e19f833b118d127e7ae8206892b073c05d4129807600fc09444818a2a14fa159c44709760aca23ecde51b4a38543408e2088d70d6419c44438c9e14aa212c12f1819102e78181ce87ef19942a543ef910212d444542d98bae0b621f6c9f106622c521f1c33d14850d9e14b87d5058f3c0c16342f786ce14a209bc13705ee0ccc19f89d487630064009818e869b04cc171427984f21614437434b852e1d040c682e48673052c1bc425f889213bc12f809f09d109e613c83238b221fd2180c013081508de05b823685ef0ce409b42f386021fd216cc5af09850a9e1958f208547189425084da84f31dac13c8d9f04e7) (ReplayFast.packedGroup 6 0x3c3c00280070c6200442758d010c2e187404b808b057e02dc238846f00ee0ec46a484350a963c3c27586170116051401080d90a8d00861e08ee107b60adc04087f480230004787800507620f040008005008e001c0108657018218c428d82b7075e00441d883af01160f6c787818f0bc202dc01d809713d6117c61d80a58fea02042f786dd06f902060408d8b023e36746d4855d170902060e88e5f1cd61694726401180223b8c2348752808f17e42694001800a03c40028047034a020405280010f6e081a000c0cf000e02040c0818903de08842618387000a011c138807705a216041cd81a506121844052804d03820d7c15480db057e0004146888f1ac6366c24484850ee5036e0038047034a0c24040804d019e06040c481ef0442130c1c48271000a01dc25d82d10b0202940e0835102e218c415d830b0c66036c100813106ea0d043b1889c81b7001406d850701ed036e28d8166819f001c0028047034a0c2404080a5009a06040c4835102e218c407d82bb019e081422684bb098606540018398819f160448a8a03067e3fe2052c1a503d60884050c10b0191020602381a5061200140508081008606941af82a9020e168c1698d49044207941688566814300141434081808e001c0d285e5020e168c1674047800a1324707804700f718141bb4047800a132470782868043010c2388752800b001c06d80210e820f3c02380050b3e033a014c10f019100160038021058602dc778829b008e1d0406d800509ea00a426085eb036e0b52002c00700420b0c05b80471de2036c04086710b6600a4002837d06ee028403d824a805318a43a0810f08ea168c052400580423bc414d8741000e036c0db8047000a0f242d340058042011c00382c308e2020411f80b70b6601c4778829b0e82036c0db8433079e087c12f80050ba6040408681c503ba361c6ab82671b0a047c20980291fb104363368676800b001c01080810ce20f3c778862919860484161825f08e202dc2d9807105361d0406d81b7008e10cc168821f06e6146c00287f482031ff43fb87ff12aa1fea002c67b00090206778829b079e4214778829b058602dc31180470e82036c0db8071006a0b5428985a280431b1c0038081004205c406d86310b3e05cc1e881c9167a09141bb83411e620402040c0210316060c0b8800701b61b1c2cf808109860e2411784c9021a3404122809703ca262c220898c81030204269426586121412117c66107a20c32086c4c91e6608ba040c00701b600842cf82451fee31ac68d822f0cc20f44186810d061217446f38da71cd23a5474f808103a20992186c5e5059f0c2415b851b1d3908be26484eb0e0618742924021800e00841e4822f0d8e062c0c184c3002e0e247548b3b0982036c2f58107039216b479a83d4845f008400381830316130c1c484d305023fdc11741958bca06541ec422f848a08bc32f83d8845f13ec5d3410183ca1072052c39f076d00862698183000e036c1408021194a041c0e480a5040d03ee22e8478814b001c3188f21052e0c0411b402789f6103a010c2450502001c06d85a30c8a3c4c010847108da009c15f40219fee001c140824501b6168c3228f13098208bc32f85810aaa060c0b8830d036e346c38185d908de00841b982d10a360adc329883480430afc05282d10a360de41a082b70042040407d81d1059d03ee204811f1ad235bc6af80fb0fc504060808d8b1cba1cf46ed40219cc637ec6d180211c250c363228f131e4208842348d33061a0e6411b422f886613ec30a840e840f06a443941cb90e221bc2e0806282cf0adc70a8e67059a11f2095c74101fb0f3c064409b836e3d92031c847106a1da43f040058842018c0e28d771ac235946b58d55000a35e2031cd711ada355c6b380631b0d001604d80fd000900ce0cc83f0800f001c01980499f420b0a019c00705821d0401980490506081c2cb87708093001c1e78048819f1b3c0644049800e0124367804b8e820322024c007079e001c024810f033a012c160821b019e1d0424082c31e9a04ac11781b703961faa095c10f0e8216041b986070255012602480ce808301041d540cf800e1d04019837d1de20b0c2fa85ef0c0e188c30e8627014e1c9c4ae8013019e043c62485a0819f160426284f7019d012e0038033008f012c606807b1de1001e8208047000e1094330819d06a200cc3188167155e0a0c0c48113040a032479085a90f6e0b7c781849482cf011c00384250cc2059a212c033098e13ac6528d010c3a14d42874007800e109401943a183da3c8406441ed814e033a0b3c50f05320a5c064415f93d60322023c0471dea001a067c86910ce033c4324049829e1312023c581000e00cc141828106e617d4004848105c6011c024819d0257059c0af40df8256037c1eb83a082bf210c3ee8803067e300a024c15f1e25011e26384c50a6e143c013c6230e05001e2fb80330f6a0df41bc89eb057e3fdc03d81350c3a001c27584c7033a009c3f487df0fb60c8c02340078bee0afc146803313d60de409a834106fa3fdc3da85f90c1a001c09e8540800f0afc311837d0bea2574318807f0a3a17e42f785810c520de403d82691e42237479a89eb0f6a05c41af852d0ea60f3400981ed000e047c02481d10fe918362628199004e1f7c64187da8bef00cc46e82bb0f6a)) (q (ReplayFast.packedGroup 6 0xcc1d38711016a108c18b847680cf00040cd800f0b46167403380fd030a15e400683b8809708640b740259b4e3a3c71a80250cfd011e0d48072807b00040cd8047000200f431881c7001e012c04080c900ce002c1324081808e000401e8631038e0fec0ce835109fe339c0078107019209940c68220809700f40008631038e012a023c001007a18c40e3800f0b46167403380c8807b0004007803d086e06b201ec63100020fec0ce8351007a19cc007804700e606a413c8e8f010212742da40819b4e1d04071808903c6091473b407388661432023c00f0b4616740338206807b003c00083fb033a000427c843309e60adc28d8e99005206a413c8741008e0b3a014c78b175d003e007800100e600f43218f0f005213141d383ab1fea256c30980190712346c1ac81be805300cc05a80290f42185415f859b075a188c3c7403d8002131c26480b509ce00f430a83a9070e02d427e81510246148404083ad026a1eb2040c0b509ce00f41d4838d1e42148438881b70f7a2924311861d03fa109c2168247005615ec2a54073801e00040398f130c2e187430982bf016a0e9a039c00f000201cc04380b50846020423b4087801e06741d38351083d01ce0078001006713f427f83a6801f003c0198073010e3c3c1e140878002131c05a81e1077901ce0198631001e00040398f0f07ea13140a885211fea256c1ac81bd034204f429f40738002131c2648073016a10ac394815109ce103430d86210c4a112c094842d04b625741698247005624842a54033806600040cd866107ea1b1c0068087019202240a588dc81133c840538661033a063411083d11b4e39a40e88088810f0004019866107ea06743638741015a0322019c00f00020fd40cd819906a225742fa8377068216bc1f2808701163c3c3878f1f1e26025c30e8d090065022e00083f5033600342c083a0810f18c4007800108561d04087819d06a20f942f981ad01070034064400f800213f427c84c5000213e427f867101160bf404586c70cc2020c00084fd09f213fc279866b0c62021c00783b108b2026c03c80ca8137146c0cc82cf056e3a346d28f3501c60754733408b81163c84049c9eb057e187478980c88117160400084ff09fa07b2043c3d1059d020e087812a81031884225804304b60ea2003c87110ca10a44364001800e18bc000407182e2016e438844110dd00a627586610c3a11c415f400588522b4a000c005079e1d04161800700520002015c5e90f0d00863188cf28003001c00080051de218a459d84c102550016000802100e200140108007000200ac02183ad00de016a015c0010056001c00280811676186c78980a081030004003802b09820be2015c021000e00040028f21011600ac02d83ad00e3053c46e405b8b5e197c200402b80020014003802b1676186c2ef402b804200040028f210116118400381710962130401588dd155e0a0c03385310a720d5409a868500e218042db805b064605ac594405b80b621cc31b886e80e3000400380210056237409684c109620a5c0b8858103de0ba4319805b89ba21ca015c0070002130401080051e42022c230807909ea18c40c683b11a9208842e485a107a2151c1ed81e9039205140e94021800a016c00380010042010c01584f50102060413884c300e216d41c4895d042200b4084821506e609da040c02b0c623cd476981730352263c14381e480b7001c0108f21015e0014000804300563c7c27a804700b60604033800b039225740c385b480cf06cc110405b800e00140008021008600ac78f80471e42022c27a8631075a06340838d49044207242e8895d07fe150c0968bab1cda39d470c8dab028e097402d402b89ea11c415f86230c2a0202010c007000200140158b3b089a2cec225861b1e2613d4033845f016e352401040679676186c27a845f057602dc229815d1d5100ae003802b0002130400280a08057026c003800109ea117c002808b014a130427a851d0c62030404183c9081216d466b895d0cbe30ec188834f04220af41a2802b010e19f40334083838214740498221001617445d58e9b1d2e3a4c6f48dab07ce10540158082812707041af81eb1a6e06cc1be800b0ba22eac2988e9b1bd239d473d8ea104aa089404940c18a3a0ec4083818d039208844ae83c10ba216d41ef8bab1d363a5c7498de91cda36ac20a802b03a2020a052c0010a7208ca04dc0070002130402385a303f20ddc1ab80c881173fdc79140478b4616740f78220805311c401440018002011c3a083cf0052001c1618ef10c46132423786cf0e0617d42694047800e0004778829b058602dc00284c30c46011c23983a3010316d44ae404780020f3c3a08029000a132402380779c1e03c2023c0011de2001c16180b7000a18c4311846f0ce610e402383c90c69011e00084c90d9e167c778829b0e82189c008c5d30135000600080c30002001c00884c906120d4412d8005075a011c00380110992001407d822f016e0b4c6a483b104420082023c001000e0044264830906a2096c00283b11e2200442d080050762001c26480fb016e0b4c6a48221016e008606c80c88023000478780110b36233c29a401180023c3c0028007002219847898f1f0c36185c30e80970762022c15f83c1016e0ea403b8d490bca11d477083db086a0adc05240118002) (q (ReplayFast.packedGroup 6 0x1bc1418215155d00860088623057e3bc401f800109a61a1c68d802102d20b5c05d40298b460222010c0110cca032200fc02d068a0854343803080230004318801f0c8e05a427580110e823c8403c829700e1004600f80110042107c01482810dca1ed2014c0010c8e326420f8169006a00a4372837c8053000432384eb02d2326428786291e1e16bc34d85f9014202b477984e28043000400f864715660044010802909e209b428c8ccc806b190c048849e8053007c00081690042191c27580110b3e00d4014863b093d00d628981850b6600d460540298002007c32384eb0042167c00880010c8e13ac21c803d025e0ddc0fc8131025a0b0c7788f3b005100f632384eb06fa0de40fc813905863bc479d813d005318a42048ef3095d0086000801f0c8e13ac0b480110c6200a411d8021057e3bc40728015031600f4024854507ba034402140218022007c000802904762acc2588169053200840c5864300d60b0c053843908120f1c02d886d00f623bc435407b959a242c04a8b8a80b72c8c59088ef1639008600086471c1e18a401085d30b2100a6707828700f5007e00f86c700b61d0400f818310620004327829700f23c843188029019a025c2f68190812f193c04b80c08053016c3a0801f10620044000864f052e3c84318844709f602bc21c809c803f000402d829700f23c843a080110c62007c12d84cb1db2000a00fc01f0052016a00fc05b0002193c008801f04b6036414b850e81b30a5c46e85970366019a00fc05b052e01e43a080010c62007c169818f0b462a1415181e681430a0405040d19fee10e4204405b80b60be204ecee3029208c431581d90b660e5c203405b81fa06140c0850701910046000863100221d047908079052e193c02d81691a0201c624a85ed05d207bc2b18f3080b70004008864f052e18c402d8393077e000400887411e4201e402d80710c9e025e14b8631092a17b42b74071852e193c3188393088e02bc0ec405b802201e479080010182004402d800100e2193c14b8631088e034c0c840718002004403c8f2101820a5c25d8cd480b7004400f805a80cf19bc172405b80220274014c0710e81007e3a080d10001004604e8001003e191c27580110052016c2cf80011566124c247864709d605a4219863100ce0eec1d38097025e0ddc7fb8287048a037c38140978b9e062c194405b813a007c00880290002191c31d84ea8053000432384eb02d20b0c3938013077e383c2b58001058605a405383cf156612c40148433000e025c0ee81d11c79001656a8005159500a6071898312d622941998be88023007c04e80110052016c26940cf90ce0fa4432405b9e6a000432384eb02d2016c122859f0e06140422780cf0a3212ba067c5a70bd9016e000864709d6167c79a864709d605a428786270e6215fa014c01102e2007c04e8e0f00b5004600f80010c8e13ac04e80290b3e3bc4313816905820042065c6470e6213aa014c16905861c9c0098ef10c520b04650827d0c8e16d41eb87030a02146425781330831007e06584d3003e0274219859d019e05c4343800b035200a45d78bad15ae1ac473240cf9de2080c14d81be8197032c00f40979af207146c3401f803e025a065c0010386032204bc09d008f132c1898046803f057c04b829b013a000411b80cb0376007a065c3bb0b460eda04bcef1015e02dc000809d08f6025c00f409d813a00043238c991e1e05a426982810a1e18a414e80ad00260ec467f40ad85020efc050409d8002134c1418281013a1d047908297015a143a060c2970c62132c11e40ad8c9e18c42238148814b192c2ba857e81430c742948131095d0276269828305f1000e32782e902ba0e94066839300060efa04dc6631de619ac30b86210a5e3d6c25781330249022608381c8810f1734189835080e713e439685171ca9019e2b084988093192c05d80cd092a02742b084ae808f0e9c023403d896e055c00d401f87a2168421981a9003e2b5c014819f1759007e0d4898e801f410402440018002003c82082c28003003c00080b100a5003e000801f00ce13fc03984c502a2256c6048001001e007c01e806700e61314058808912b63fd40438243050e07e42758617041e022e09e8402810f000400f806700e6131427f808712b502264ad8ff502a213fc28a83cf1de2006410e86290c46189c128820f026a049414386ff080a0ff470785db0a7d01ce30a83f480cf000403380731fea13e40a882c309b2139a039c001016200f4033895b1fea13e40a880730906155a043c1510aad01ce4ad8ff502a23bc4311820f048e04d439b40678002007c26284fd016a0fd43d082bf0c4625741248126808704f41bb403d803e0004264815109f2256c26380b51811007e000801f03363c4c30e82bf016a066430d8f1f05a2043c0d28661001e167c0e081ef03f20df41bb811d022a046c09e84e502cd007e000803d00e602040cd830906a204ac0218067001e0eac00b838b071202242d6800b003e04cc09d87890b11007e033800103360c240448f21001e00f4095804300e602041d5801707160d442d6800b058a0d7c15480871c2e070418187150cb62684352908d003e045c7114089801e081a043c03d0256010c00080730102066c1848067001e03e40838091043e01b40b64081816a1562039c03d0002) (ReplayFast.packedGroup 6 0x1752041c4b507d20206276827e80fb2e3c5c88b4708762b3203dc26f055501e62ce800b078901864fa806116b501de4738073991e12ca036c5d1175620247228e710452378a035c1bf0405012659b8c83143d00c62a685fa8043003c024800100420a641e789eb0b720624012806b0e1e00c405d809f064e12940978c0680633c4c30d86610b020f3c0b884f508ea0e6c018406b80420a644f583cf0312012401284c10176027c2dc8efc80872104350883e80430084012858b0e1e072a010c043004a0124707802100d6166c16c406b80ee0092031c001004500860128049097e000409b84b10042219c43288f510d100860008021030a018c0878456804301240318021082e0afa010c063009213d4000835d015e02dc039847500d60ea40328389005a01b401087030e1e16d2039c6290b0901c6000806d897e115a035c3a300f90086268802080270f0c0094063809213040124049809216e414c800f0087010c031406582b2097a024c049022601240328093001e0004268806d0e1e01aa036c00106ba13440a98631004601b40ed858b0ba2043c0c480bb1e06073c32381991c5a3a142dd827480db206442884a310850196024803d00c7018c2dd887080930c94000806500921c3c268806b90a2210c14a84d100462064641885080cf3bc430e8c990049019619280490002115c2c580f08093000425880c9097a21a4429883510da03cc3f0404788660d74011886510ce001c1ce8e7c8087061412685970b7d00f626284cb0c8e3262018c1a71dcd00ae0008e0f08ad00a61448770804b000422b40218fd2223c44a885110f6021440c401f8cea239a009c3d90731004612c801a801328bc5a18cad160d0006007800080070e4c25540018022004c000835912b50006000801300221b14790874100060074680801f03f200841408009076230c468d402180261d0400080110d8a000c00e8d011e42007c055807903f2167c010821f0306090c00d82110776009418f83890a3d009618a847f0622093c21c834e8043198c1d882d307ba346a00fc30702360df2001c01100263c8400f800308360f92001c01f00263c84000864f052e01e43a0863100062acc64c82d302921244174400380260004327801f00ca01e414b80110d8a18c438f8f210e8203e41af83130996008400182d302920ba415183d1004a39a46d38e8f023a074420f80e28007004c000864f052e01e479087410c62237406c818100ce0b7400140218002004c327801f00ca0d040088f21052e01e43a086310042063c16981490b42058c17484a1005606d44ae85ef092d00862c0801100261b142658313052e00043278631003e1d040b88f210a56237406c8451072633bc0a0811d022a12b4274841f0a06010c2c982a50c7a2eb200fc01300f20a5c00080110d8a18c401088311e4202ac01a89050b3e340400f40218026000432785de803f174418984cb0062002c0f9401380220004009815103363fd400f86231de2145c3438e550136346a00fc0110002004c4ad8ff50c62089c039808a8027000400880130c460afc05a801d1a0e3bc400f85b9006a3cd4010859f05021ed408d83068043187c1dd90b11ec5007e00080110026188c15f80b5003a02c4778866b0cc6185c33486210042326404883b10052046c00f897707b100a67878c99000202b41be4021800200440098623057e02d400e8d071de2052c1be81f90b9d007626580868027004400e801302961ed2009c0110002004c00e8d07006a00a4228859f0776052c32380208027007410f801101f2000401a80170026032414c8ac7079e16ac01883130996011c0838f351b4e39a403681d10dea379a01ac5150306062c28840298022000429581850b7209f424e801908a21e8430e8028806318c42d1859d02ae14aa00ec01d0022052c1be4029994207fc156856b0b3900760088001003a341c041401d805200d4008801d057e00c4053800102e217d4383800d01922acc01dc4b1019d0076008803500520aec14183b1065200ec00e8338806b00a40188687002200043188035057e02ac058803d031e058c17c8ab31a0e12642cf87310149010e5cf8b8d1ea62e0a01ec011057e02c4055868702e20004318852b03f2055c683800b0626132c73481a9175a2b5c3588bae806b00a4018829905360aec01e818f08720f3401d803508121fd40218865023e17c40038552806b187414c803500520a641e381710b0201242f8405b959a303c58e40498b761962021c17d10cd00fe1498b8c807b0a6430e81f9006b13ac0644031802213f405a83f50c86020424181268053004400087a105863bc4053802905060ce409c814b027a04d4360808d09621c1c40487f502ee033a014c0111de2187431482c301620f3c0008631019213ac0148cf30b3e032c2c8402980223bc430e83cf019213ac2c082691c1e052c1bc834110122eac2f885e30f361e6434c8eab06623114592402186f204e429140118022053c119802906ae00440108000805300440a78378804312fc06440118002004430b86231de20084014816909d617b44ee82e903de1972014c021002200a40188359181900c601883590c2e0d2a014c011005200840088623057e3bc401f883100de0c1c331861f03d6346c0fc8ef30392136c00540318c460afc778803f030a)))) (q (q (ReplayFast.packedGroup 6 0x2c7fc402396823cfc5a1401596622cdc5ff8b3e800f005400282970e82008c0028831000e1d040b886c500120004012401386e2004a012c487002e0092011c64909d607bc2294007800e00561e78181053216e40144007800a001c32480230cc60a5c3188067006200ec0c4840a800f008c00280070056019c14b8631002a00cc036402b800a193c0118663052e18c40188066800f00240008005106204dc003819d090e019c0538be91725001e0118663000200144188297001218c4033825f078e0da4018803b02e200ac17082df03d607bc2eb80070c02002c0d18658800f019412f83c7014e14cc003402b89de112402d40078a5e04fc06b81370c161efc346901b000e0444030877f01d9008e002883100ce1d1c011802b0c9e0a5c318803f0e8216a42f681df03d60b1c10a89dc807f001414b85ed05d1008e0158169000a00ac0008831026e002479080a70566008a015c005005600f6324829708a6238401d402b800200240028831026e04640158b9d174a00e628582ea8063151c3a6825e804b3b942a8402390c6206443d87e902862262004c00910620012004c04d000a002400dc297079e06040144009800a09e401280470046002436284fb0c9e16bc14b86311e4202dc05780311f4201bc00d83a3081e1d0467781c90bf207bc10a82e48037006c1f581af00aa08b2018cf21015e02dc27d86c504460e8c037890280130004012800504f2011c00e80090972133a00ec5af052e10c40188ef0801300140118025008e16bc13c82970ca20024778803d0e0e00740fd8d468013008c01280470b5e001401e8009006718c4335836680130a5c3188f210bfe00540048041007e25dc01c80ba80470094023800500661b1427d804b08620e0403c80b7004601bc2304079800a009421885af12da00c62eb80308097011c00280330ca2132414b8f2100e206bc22986190302012a038c0b701ba08da019c025008e19440008033048210c427b807080ab17e40ff400d80de0032023c005000201543628137008d01560028279052e0004318803b02e2060403c8f21014e01f402a84b509720414040807b0b8a0e742e583cb10b501f613c80831ff101ee0f88d030eb901e601d8171000a09e4328819d032501c632884b101fe05d41f783050a760d1c2e2820d0a0602e2036c1f11a060312035c34d064d019e790800480c707ac0f785fc80b7016c171813b02661a1202dc135027a1392012c03b02e2000400280250d8a069c13c8ff8804b001414b858f000a09e40008025079e05c42e38ff8804b001400082790066009432782971de205c402a84a90086041202ac005008f0a5c13c88d280871a840cb848a808309642a481f0804b0094691865101fe05d41b1807b07dd00fe0518442804b194418280ff02ea0d8c1f781610b82009201dc741000900ce00282971de205c413c8192805b111c23282371a2100ae2e28bac8053085c7bb40259dfe3312011c471001100861c182b8802f00b4012400d88623b5c3e082b8801317fc020400791f6242418d88c2800b00840028631000e0034004807f0c2e188c64c82bf016a131c2e14009800a001c00481710002115c2cd870f193205cc30e82bf014e00ea009c4b518d22f5a004c067000f001c14c8021000a16e43328631040e083c05f85b4800f00842958005000e008422a8098800f001401984bf0056008427c800706ca0afc0938623041e16d41fe840507860272003c005006612fc000802b004202d400385b90046004c33084eb0c3618641e184b10032086c2e8835d002e0e6c2468009041621aa00bc399078e03d443740138c6200840028033000e00041ae84bf001e00ac2dc8ef102e2008c0ed820f0b6a006410d8013002e03540218ef103de01542e882cb059a38242d28e10802713e43a683f3029a195c2a140078042003c00c802b00020aec00980070051004e00280330042189c31484bf016a00ac1d38012806700ac2e8800109a20d7411c8078805b0cc419b8b18801b01c4002c021000a0a642dc800c800b0084002852a804b278c19689f4800b000401080050116115a002c085000a0084012802b00c62eac000835d0032001c74385f10b0621ba012c00100c600140108019000e00ac2c0808f091a024c000835d0042001c0368f5d005100265c8805b13f1001e0c285bc800b00ac0048387000e00841fa8001011a0e4400c808500c600140c2806a800b10cc1ae821b1756123404d860f1cfe3a0c27984e90d6e00fc00280d706320eca003c001010a025c011843306ba2eac0038e8280130084000835d008e00b4004863100650026044804700320214010800107ea02742dc8ef1057e086c0b880a7004a002403e842f0c3618641cc407d86ba12c4262808308fe008c5d58095013601f47408e7f099a0e7412b40258a8a02440124009800213440d1823906ba027473f85b91de236341bd8008811300041ae8047005a00843188089006700cc1d380b506ca0fe2044c581008e000404e85b901110276314860281370d742198bab012a3a0c73f8e7107c219f44fb40978b320092035c00f00d5011e010838907ea00041c48046812b12345d58cda812705c47fc40918b3237e2042c085004a326432285d6811b0e3c295408b8e1e326430e82bf016a00f2044cef102e212347fc40858056) (ReplayFast.packedGroup 6 0x64235801c804710fc259401d80a2192478984b1097e007400d4019800a192478984c1097e0084028846b0031004614b80108043208c17d88568037182c349855b00ed006643f884b0fca06c443e401782f21e0a009c6491e260004260802909d50046011850e801f1fec41382fb10b5003653282fb169100160038741000205c40028d010b2a160443788530b8a3fe41b08020800b003400380050a4e192400884eb0e82060c0c58f21019a11fc007800b00020b1401480e7006a07d402f837f07760c5410e82bd10e215541da87391eaa056c15a85690b760112004c88d109e006c3f34007801613840058d010b0201443fa881f02f200fc7fc400580121b140008153001a003c3168297006e001422586491e4202bc3a081710032002c0098301000e23940fb8277043a13ac0b482bd0b02146c7fc830f075e0db411540138c9200e2004c00d0012005c009803a802f002c009803d0c9213ac2ca8f13096216c40b4802b002e0bb4253865f06821eec01740178016004c01e87ed001605a432484eb0b2a00ac78984b10ff2005c33184ef0f1d005e3f987f10ff600b414885728027192427585951e2612c4005826300b221b40b480c70f6a050460683410086005c009404394f60a9431e863f151d005e28d82b7002e0ebc0e6402f855e0a92015c63d0c7e2662004c00d0012002c01e803b0c92310400581690056253c19a89728013002444b80091e3e12c43248263105a004c197884e801321b40058d010b023c7c258864902d2098c0178009002600fc532863f0a12203201fc32f108d004e0b4803f10d100260bc81d7008e00242d98b630b761a542f383c70a0608041ad40098cbe146c53d80090e96004c0214047807e2992017c169005e26944cd857d007d00be0b4894f005e0cbc4b5404380ae0eba01fc5090c7e1ddc6029004805f1a644c2863f0b0d009e14b802700470a5c3a08f2101620b4c229400d801a008c01f80431a0216040058047005e202419b8ff8805f192478984c51a02165414b850f052e192431687411e420ec47e280b106563524169816305ca0ba424d83210cca175c15e82b5062a00bc2ae8744808f0034011803f1a02160436288530d1e3fe2021c02510e2245c404403f801a00ec012402b92e600ac3fc403d8ffa217417d8828807715c4429402382e21d0401140398372114a00fc63d0c7e2f1a006c00108d6340400585810d22007c0068ff8804b002c3fa40238016007e00f87eb02f22002008cd010b3e002e001800b004a0044467853d119e000c56c88dd029600f2008c00300222efc0128011000615dc0128011004600e407080031a8a20741b0836b1056160c7978c4280730094070829f0c920cd4158804310bd008e001890e80230094001800b0046004401c827d0f223fd41aa803c802300940018e0f002211ac130800d0f220d0401f80088073377c01d835512b622e446c40238046009401c80030016377c01d88ff0aca011c07488d8808f23fc06b800b06760ac451588c3145e28b40778f3f0b82289c22d877a80730094001805109bd00960128359008200946808379025a00e2020c00b10e500461aa8791002100e602782e2806316ec01c4025804a233c070886f10e2160c31e85c10062214a01cc63f007100fe158832f067a1a8447b403d86de293c19e88fa807700ec4df8331149d00ee19d832f13c500ce21e83e2805b1dd43e8802c806317740d58c84805b142417b904e805718fc2848e030eed007e0bd8f7e8017007c000802b00162022015c81f04f2084a00fc8531b3e000c179400b80160004005800305e6214a003c663000d002e005801f1b3d004e03480128053193414b86310b5217b40518a8505ce15a42b5856305b60a2c39f40279de217b479882e8804b000c5df402386b21e42010c54f05421dea00fc27d0d3a1e4200ec0170011006e14880a8802f0cf419787de802b053c356401389fa02cc0934011853e0d542e48d3700d500361f68467067a0d4a005c2ff103d002626b8a44800f0e142d64005806e3bc40c184c28007000c13980048007001401e8005000620c400d40038c6200340088013000a0a5c79087410c9e02c40c08009000e0a9c06684cb00a6021c0698002800f0074003400980020024002874102e220c400b800a80270044003800d0012000400288311e421d0405380b102e2060400a8021048214ac00984ff070a0f4c11a4013802e007c00940218b5e1d0414b82530052185c2294015834600545bf8b43145e04641a3805c802b00544fa8b7d16323cfc1068b05141500560d18015004204641a388da8043068c00a8347041a0d2200acb4113c6008c2c1879d19890046003858d001b0094008800d0076001414b82bf0312193c00385af000218c420585ed007e277481b8062801b00440128001000a20c4004800700ce029c01d8189001a090400a400d8b5e13dc0064015826e1f143ac80150026218c1a388e7150618240244011804a004403380050e8202dc01081eb0302193c00385af052e20c4318802d046e1854037802701a6175c677900d13b90086002864f052e034c1744011800e00ec0c0818900ce02bc0088067007606240c080051062009400384fb0b5e00ac218806f00421042015c4c900e100a60f581ef00e900960008005106204dc01d81710017)) (q (ReplayFast.packedGroup 4 0x554404401390ce10f43d3400780220024275864710d219842588ca510e221bc0038c4510da0d044ad81730fc200cc43340118012003e000881e80130014004856c801b17043208eab0cce3114164855e801700141774009800a002400180eb12bd002600182f5000a000c0758972800f21a4438891d10dd001602086490c5a002c0028f1309d613040048007052e00342ca80111e42004c058874101ce060c1ca40098c9200142758f13098218b400580090b2a0034012800f002a00ec2d882810f6a3fd402c85370ce602f42ad826a802b12fc00586491e2613042758595001a12c4316801500a20fdc0bf801a802b008c40f880910de211c643863d05223d82007c00b0c92001425f8f13098213ac0048595001a00942c0802110fe014400782810029003e00b8a63001e111443e400f90960a4400f8ffa801b0a5c013803903061d02004c649000a13ac2c08f13098212c425f80091e42029c3a0817110ce00343ad86790a9d003603984d48013001401286491e26130425884bf00160064006827b00a211ac011834308c61d543b28009001e2a62004c1790011003e5488a4d02ca235a006c005097e009400c86491e2613ac0058581096218b400e800f005200ac05f800d10ca142c081402b801a243c01840298412006a00ec005004a) (q (ReplayFast.packedGroup 2 0x2c0618852800b001c0068005050a21ca006c0070012000400281a914dd001e004800f000e160400288710022383c41a886f001a1dec71887be8023001441a82f10fe9001e00288710022001c3e887d70d4613ac32388690c66185c33084b1194a20d4437828f002605cc43685091d96219427d85130b06) (ReplayFast.packedGroup 0 0xc00480010022207a001c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36112 : (runProg 6 (evenMask 217) (s36112,get4 s36112 0) p36112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h79 h87 h94 h100 h114 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4001 u12 12) u36 36) u76 76) u100 100)
  have u5 := (R (R (R (R Z4003 u12 12) u36 36) u76 76) u100 100)
  have u50 := (R (R (R (R (R Z4843 u12 12) u36 36) u76 76) u100 100) u114 114)
  have u53 := (R (R (R (R (R Z4845 u12 12) u36 36) u76 76) u100 100) u117 117)
  have u63 := (R (R (R (R (R Z4848 u12 12) u36 36) u76 76) u100 100) u127 127)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36112 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4768 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1018 u92 92),(R (R Z5255 u36 36) u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1963,Z5984,Z1963,Z1963⟩,⟨(R Z2929 u128 128),Z7221,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4863 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1223,Z5374,Z1223,Z1223⟩,⟨Z2196,Z6228,Z2196,Z2196⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7781,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,Z4981,Z657,Z657⟩,⟨(R u28 Z1412 28),Z5491,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2396,Z6508,Z2396,Z2396⟩,Z3531⟩,⟨⟨Z892,(R (R Z5127 u36 36) u100 100),Z892,Z892⟩,⟨(R u1 Z1663 1),(R (R Z5655 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6807,Z2666,Z2666⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4788 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,Z5285,Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z6040,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),Z7392,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4905,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5401,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,Z6300,Z2230,Z2230⟩,⟨Z3352,Z7852,Z3352,Z3352⟩⟩,⟨⟨(R Z699 u94 94),Z5018,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1485,(R (R Z5524 u36 36) u100 100),Z1485,Z1485⟩,⟨Z2461,Z6612,Z2461,Z2461⟩,Z3606⟩,⟨⟨Z928,Z5169,Z928,Z928⟩,⟨(R Z1734 u36 36),(R (R Z5682 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6872,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4810 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z5325,Z1108,Z1108⟩,⟨(R u57 Z2091 57),Z6110,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7508,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z491,Z4932,Z491,Z491⟩,⟨(R Z1339 u94 94),Z5435,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2280,Z6356,Z2280,Z2280⟩,Z3422⟩,⟨⟨Z758,Z5064,Z758,Z758⟩,⟨Z1553,Z5579,Z1553,Z1553⟩,⟨(R Z2505 u128 128),Z6684,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3670⟩,⟨⟨Z970,Z5208,Z970,Z970⟩,⟨(R (R Z1815 u67 67) u100 100),Z5745,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u63 Z2830 63),Z6895,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3874⟩⟩,⟨⟨⟨Z267,(R (R Z4835 u12 12) u76 76),Z267,Z267⟩,⟨(R u7 Z1145 7),(R (R Z5352 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6160,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7621,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z4955,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1387,Z5459,Z1387,Z1387⟩,⟨Z2339,Z6432,Z2339,Z2339⟩,Z3470⟩,⟨⟨(R u65 Z845 65),Z5091,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u28 Z1607 28),Z5610,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2642,Z6750,Z2642,Z2642⟩,Z3718⟩,⟨⟨Z986,Z5232,Z986,Z986⟩,⟨Z1925,Z5799,Z1925,Z1925⟩,⟨(R (R Z2899 u54 54) u64 64),Z6988,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R (R (R Z4739 u12 12) u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z4772 u12 12) u36 36) u76 76) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,Z5261,Z1023,Z1023⟩,⟨Z1972,Z6004,Z1972,Z1972⟩,⟨(R u57 Z2947 57),Z7229,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4869 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5380,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2209,Z6244,Z2209,Z2209⟩,⟨Z3319,Z7808,Z3319,Z3319⟩⟩,⟨⟨Z666,Z4989,Z666,Z666⟩,⟨Z1447,(R (R Z5509 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u63 Z2407 63),Z6524,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3547⟩,⟨⟨Z904,(R (R Z5131 u36 36) u100 100),Z904,Z904⟩,⟨(R u65 Z1692 65),(R (R Z5661 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,Z6814,Z2671,Z2671⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4792 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,Z5295,Z1082,Z1082⟩,⟨Z2044,Z6056,Z2044,Z2044⟩,⟨(R u121 Z2963 121),Z7417,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z459,Z4913,Z459,Z459⟩,⟨Z1288,Z5418,Z1288,Z1288⟩,⟨Z2238,Z6318,Z2238,Z2238⟩,Z3372⟩,⟨⟨(R Z704 u94 94),Z5031,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1497 u94 94),(R (R Z5530 u36 36) u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6632,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3613⟩,⟨⟨(R Z941 u3 3),Z5193,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5691 u36 36) u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R (R u53 (R Z2741 u49 49) 53) u54 54) u61 61),Z6882,(R (R (R u53 (R Z2741 u49 49) 53) u54 54) u61 61),(R (R (R u53 (R Z2741 u49 49) 53) u54 54) u61 61)⟩,Z3837⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R (R Z4815 u12 12) u76 76),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨Z1121,Z5332,Z1121,Z1121⟩,⟨(R u121 Z2115 121),Z6118,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),Z7565,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z4939,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u28 Z1346 28),Z5441,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6380,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3428⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z5070,(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1558,(R (R Z5589 u36 36) u100 100),Z1558,Z1558⟩,⟨(R (R Z2556 u114 114) u117 117),Z6700,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3675⟩,⟨⟨Z974,Z5212,Z974,Z974⟩,⟨(R u53 Z1877 53),Z5758,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u63 (R u53 Z2839 53) 63),Z6899,(R u63 (R u53 Z2839 53) 63),(R u63 (R u53 Z2839 53) 63)⟩,Z3878⟩⟩,⟨⟨⟨Z290,(R (R (R (R Z4840 u12 12) u36 36) u76 76) u100 100),Z290,Z290⟩,⟨Z1182,(R (R Z5356 u36 36) u100 100),Z1182,Z1182⟩,⟨Z2166,Z6180,Z2166,Z2166⟩,⟨(R u126 Z3197 126),Z7628,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u79 Z628 79),Z4963,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R Z1391 u92 92),Z5466,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2346,Z6448,Z2346,Z2346⟩,Z3488⟩,⟨⟨(R u65 Z853 65),Z5102,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1614,Z5617,Z1614,Z1614⟩,⟨Z2646,Z6776,Z2646,Z2646⟩,Z3737⟩,⟨⟨(R u28 Z990 28),Z5237,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5821,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2905,Z7036,Z2905,Z2905⟩,(R (R Z4749 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4776 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1044 u5 5),Z5269,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1976,Z6014,Z1976,Z1976⟩,⟨(R u121 Z2951 121),Z7264,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4876 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),Z5387,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z6264,Z2219,Z2219⟩,⟨Z3324,Z7816,Z3324,Z3324⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4995 u36 36) u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1458,Z5513,Z1458,Z1458⟩,⟨(R Z2423 u15 15),Z6576,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3570⟩,⟨⟨(R Z914 u114 114),Z5140,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1700 65),(R (R Z5669 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u50 Z2681 50),Z6827,(R u50 Z2681 50),(R u50 Z2681 50)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4799 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1093,Z5314,Z1093,Z1093⟩,⟨Z2070,Z6076,Z2070,Z2070⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7464,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z483,Z4923,Z483,Z483⟩,⟨(R u28 Z1299 28),Z5423,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2242,Z6330,Z2242,Z2242⟩,Z3378⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5039,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u62 Z1509 62),Z5549,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2487,Z6648,Z2487,Z2487⟩,Z3642⟩,⟨⟨Z947,Z5197,Z947,Z947⟩,⟨(R (R Z1787 u3 3) u36 36),Z5709,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u126 Z2813 126),Z6886,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3859⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R (R Z4824 u12 12) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R Z1127 u94 94),(R (R Z5340 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),Z6128,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,Z7584,Z3071,Z3071⟩⟩,⟨⟨Z535,Z4944,Z535,Z535⟩,⟨(R u28 Z1351 28),(R (R Z5446 u36 36) u100 100),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2310,Z6400,Z2310,Z2310⟩,Z3445⟩,⟨⟨Z800,Z5077,Z800,Z800⟩,⟨(R u63 Z1571 63),(R (R Z5596 u36 36) u100 100),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R (R u50 (R Z2585 u49 49) 50) u54 54) u58 58),Z6712,(R (R (R u50 (R Z2585 u49 49) 50) u54 54) u58 58),(R (R (R u50 (R Z2585 u49 49) 50) u54 54) u58 58)⟩,Z3691⟩,⟨⟨(R u28 Z978 28),Z5219,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1893 u5 5),Z5765,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6933,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R (R Z4846 u12 12) u36 36) u76 76) u100 100),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1200,Z5363,Z1200,Z1200⟩,⟨Z2177,Z6200,Z2177,Z2177⟩,⟨(R u126 Z3207 126),Z7659,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u79 Z638 79),Z4969,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u28 Z1396 28),Z5474,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2382 126),Z6468,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3503⟩,⟨⟨Z864,Z5112,Z864,Z864⟩,⟨(R Z1630 u64 64),Z5625,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2658,Z6793,Z2658,Z2658⟩,Z3756⟩,⟨⟨Z1002,Z5242,Z1002,Z1002⟩,⟨Z1952,Z5866,Z1952,Z1952⟩,⟨Z2914,Z7064,Z2914,Z2914⟩,(R (R Z4754 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4782 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5275,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1987 7),Z6028,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z7292,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4887 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5394,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,Z6284,Z2223,Z2223⟩,⟨Z3331,Z7843,Z3331,Z3331⟩⟩,⟨⟨Z685,Z5010,Z685,Z685⟩,⟨(R Z1470 u61 61),Z5519,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u79 Z2440 79),Z6592,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3585⟩,⟨⟨Z919,Z5160,Z919,Z919⟩,⟨Z1706,(R (R Z5675 u36 36) u100 100),Z1706,Z1706⟩,⟨Z2701,Z6858,Z2701,Z2701⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4803 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1102 u54 54),Z5318,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6092,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u57 Z3021 57),Z7493,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z487 u76 76),Z4927,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1313 u58 58),(R (R Z5431 u36 36) u100 100),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2254,Z6340,Z2254,Z2254⟩,Z3385⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5058,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u62 Z1516 62),Z5559,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2498,Z6668,Z2498,Z2498⟩,Z3649⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5201,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R Z1791 u3 3),Z5718,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u53 Z2826 53),Z6890,(R u53 Z2826 53),(R u53 Z2826 53)⟩,Z3863⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R Z4829 u12 12) u76 76),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u7 Z1137 7),Z5344,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2131,Z6148,Z2131,Z2131⟩,⟨(R Z3118 u128 128),Z7602,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z605,Z4950,Z605,Z605⟩,⟨Z1367,Z5454,Z1367,Z1367⟩,⟨(R (R Z2319 u46 46) u61 61),Z6420,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3451⟩,⟨⟨(R u1 Z817 1),Z5085,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u79 Z1585 79),Z5601,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2620,Z6723,Z2620,Z2620⟩,Z3710⟩,⟨⟨Z982,Z5224,Z982,Z982⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5786,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z2878,Z6963,Z2878,Z2878⟩,(R (R Z4733 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4856 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1207,Z5368,Z1207,Z1207⟩,⟨Z2186,Z6214,Z2186,Z2186⟩,⟨(R u63 Z3230 63),Z7731,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z652,Z4976,Z652,Z652⟩,⟨(R u28 Z1403 28),Z5481,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2390 126),Z6484,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3522⟩,⟨⟨(R u50 Z879 50),Z5118,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5636,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2662,Z6801,Z2662,Z2662⟩,Z3763⟩,⟨⟨Z1009,(R (R Z5248 u36 36) u100 100),Z1009,Z1009⟩,⟨Z1957,Z5968,Z1957,Z1957⟩,⟨Z2923,Z7079,Z2923,Z2923⟩,(R (R Z4759 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4769 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1020 u92 92),(R (R Z5256 u36 36) u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1966,Z5988,Z1966,Z1966⟩,⟨(R Z2930 u128 128),Z7223,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4865 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1226,Z5375,Z1226,Z1226⟩,⟨Z2198,Z6232,Z2198,Z2198⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7790,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z658,Z4983,Z658,Z658⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5492,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2401,Z6512,Z2401,Z2401⟩,Z3534⟩,⟨⟨Z895,(R (R Z5128 u36 36) u100 100),Z895,Z895⟩,⟨(R u1 Z1666 1),(R (R Z5656 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u50 Z2667 50),Z6809,(R u50 Z2667 50),(R u50 Z2667 50)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4789 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1078,Z5287,Z1078,Z1078⟩,⟨(R u7 Z1996 7),Z6044,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),Z7393,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4908,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5409,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2232,Z6304,Z2232,Z2232⟩,Z3353⟩,⟨⟨(R Z701 u94 94),Z5019,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1487,(R (R Z5525 u36 36) u100 100),Z1487,Z1487⟩,⟨Z2463,Z6614,Z2463,Z2463⟩,Z3609⟩,⟨⟨Z935,Z5170,Z935,Z935⟩,⟨Z1743,(R (R Z5684 u36 36) u100 100),Z1743,Z1743⟩,⟨(R (R Z2718 u100 100) u114 114),Z6875,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4811 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z5327,Z1114,Z1114⟩,⟨(R u57 Z2093 57),Z6112,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3034 57),Z7518,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4935,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5436,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2289 u100 100),Z6360,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3424⟩,⟨⟨Z774,Z5065,Z774,Z774⟩,⟨Z1554,Z5584,Z1554,Z1554⟩,⟨(R Z2506 u128 128),Z6688,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3671⟩,⟨⟨Z971,Z5209,Z971,Z971⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5753,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u63 Z2833 63),Z6896,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3875⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4836 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u7 Z1146 7),(R (R Z5353 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6168,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7624,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z4956,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R Z1388 u92 92),Z5462,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2342,Z6434,Z2342,Z2342⟩,Z3471⟩,⟨⟨(R u65 Z847 65),Z5092,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1609,Z5612,Z1609,Z1609⟩,⟨Z2643,Z6760,Z2643,Z2643⟩,Z3719⟩,⟨⟨(R u28 Z987 28),Z5233,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1928,Z5809,Z1928,Z1928⟩,⟨(R (R Z2900 u54 54) u64 64),Z7008,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4740 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4773 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1027 53),Z5263,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1973,Z6008,Z1973,Z1973⟩,⟨(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u61 61),Z7259,(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4871 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1233 u72 72) u87 87),Z5382,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2212,Z6248,Z2212,Z2212⟩,⟨Z3320,Z7809,Z3320,Z3320⟩⟩,⟨⟨Z669,(R (R Z4992 u36 36) u100 100),Z669,Z669⟩,⟨Z1449,Z5510,Z1449,Z1449⟩,⟨(R u63 Z2413 63),Z6528,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3548⟩,⟨⟨Z907,(R (R Z5133 u36 36) u100 100),Z907,Z907⟩,⟨(R u65 Z1694 65),(R (R Z5664 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2675,Z6815,Z2675,Z2675⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4794 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1084,Z5296,Z1084,Z1084⟩,⟨(R Z2052 u36 36),Z6060,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2964 121),Z7422,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z472,Z4914,Z472,Z472⟩,⟨(R u28 Z1289 28),(R (R Z5419 u36 36) u100 100),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2239,Z6320,Z2239,Z2239⟩,Z3373⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5033,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R Z1498 u94 94),Z5534,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6636,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3619⟩,⟨⟨(R Z942 u3 3),Z5194,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5699 u36 36) u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R (R u53 Z2743 53) u54 54) u61 61),Z6883,(R (R (R u53 Z2743 53) u54 54) u61 61),(R (R (R u53 Z2743 53) u54 54) u61 61)⟩,Z3840⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z4816 u12 12) u76 76),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R Z1123 u94 94),Z5333,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),Z6120,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z7569,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z4940 u36 36) u100 100),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u28 Z1347 28),(R (R Z5443 u36 36) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6384,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3430⟩,⟨⟨(R u79 Z787 79),Z5071,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u63 Z1560 63),(R (R Z5590 u36 36) u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u50 Z2576 50),Z6704,(R u50 Z2576 50),(R u50 Z2576 50)⟩,Z3677⟩,⟨⟨(R u28 Z975 28),Z5213,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u53 Z1879 53),Z5759,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u63 (R u53 Z2840 53) 63),Z6900,(R u63 (R u53 Z2840 53) 63),(R u63 (R u53 Z2840 53) 63)⟩,Z3879⟩⟩,⟨⟨⟨Z292,(R (R (R (R Z4841 u12 12) u36 36) u76 76) u100 100),Z292,Z292⟩,⟨Z1187,(R (R Z5358 u36 36) u100 100),Z1187,Z1187⟩,⟨Z2171,Z6184,Z2171,Z2171⟩,⟨(R u126 Z3198 126),Z7631,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u79 Z629 79),Z4966,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R Z1392 u92 92),Z5470,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2347,Z6452,Z2347,Z2347⟩,Z3491⟩,⟨⟨(R u65 Z854 65),(R (R Z5103 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u28 Z1617 28),Z5618,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2649,Z6779,Z2649,Z2649⟩,Z3738⟩,⟨⟨Z997,Z5238,Z997,Z997⟩,⟨(R (R Z1948 u46 46) u54 54),Z5829,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2908,Z7037,Z2908,Z2908⟩,(R (R Z4751 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4777 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1054,Z5270,Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z6016,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z7284,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4880 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1245 57),Z5388,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2220,Z6268,Z2220,Z2220⟩,⟨Z3325,Z7817,Z3325,Z3325⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4999 u36 36) u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1459,Z5514,Z1459,Z1459⟩,⟨Z2428,Z6580,Z2428,Z2428⟩,Z3574⟩,⟨⟨(R Z915 u114 114),Z5148,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1701 65),(R (R Z5670 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2691 u36 36),Z6835,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4800 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1098 u54 54),(R (R Z5315 u36 36) u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6080,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3018,Z7465,Z3018,Z3018⟩⟩,⟨⟨Z484,Z4924,Z484,Z484⟩,⟨(R u28 Z1300 28),Z5426,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2243,Z6332,Z2243,Z2243⟩,Z3380⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5040,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u62 Z1510 62),Z5551,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2489,Z6652,Z2489,Z2489⟩,Z3644⟩,⟨⟨Z952,Z5198,Z952,Z952⟩,⟨(R (R Z1788 u3 3) u36 36),Z5712,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u126 Z2818 126),Z6887,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3860⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z4826 u12 12) u36 36) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R Z1128 u94 94),Z5341,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2125 121),Z6134,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u28 Z3091 28),Z7586,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u79 Z538 79),Z4945,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1353,(R (R Z5447 u36 36) u100 100),Z1353,Z1353⟩,⟨Z2313,Z6404,Z2313,Z2313⟩,Z3446⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5078,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1574 u15 15),Z5598,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R (R (R u50 Z2586 50) u54 54) u58 58),Z6713,(R (R (R u50 Z2586 50) u54 54) u58 58),(R (R (R u50 Z2586 50) u54 54) u58 58)⟩,Z3696⟩,⟨⟨(R u28 Z979 28),Z5220,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1902,Z5766,Z1902,Z1902⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6942,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R (R Z4847 u12 12) u36 36) u76 76) u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1203,Z5364,Z1203,Z1203⟩,⟨Z2180,Z6204,Z2180,Z2180⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7683,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u79 Z641 79),Z4971,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u28 Z1398 28),Z5476,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2384 126),Z6472,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3505⟩,⟨⟨(R u50 Z868 50),(R (R Z5115 u36 36) u100 100),(R u50 Z868 50),(R u50 Z868 50)⟩,⟨Z1640,Z5627,Z1640,Z1640⟩,⟨Z2659,Z6794,Z2659,Z2659⟩,Z3758⟩,⟨⟨Z1003,Z5244,Z1003,Z1003⟩,⟨Z1953,Z5956,Z1953,Z1953⟩,⟨Z2916,Z7069,Z2916,Z2916⟩,(R (R Z4755 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4784 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5277,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1990 7),Z6030,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7294,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4896 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5395,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z6288,Z2224,Z2224⟩,⟨Z3335,Z7848,Z3335,Z3335⟩⟩,⟨⟨Z689,Z5013,Z689,Z689⟩,⟨(R Z1471 u61 61),(R (R Z5521 u36 36) u100 100),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6596,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3586⟩,⟨⟨Z922,Z5162,Z922,Z922⟩,⟨Z1712,(R (R Z5677 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2710,Z6865,Z2710,Z2710⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4805 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z5319,Z1103,Z1103⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7495,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4928,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1322,Z5432,Z1322,Z1322⟩,⟨Z2269,Z6344,Z2269,Z2269⟩,Z3386⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5059,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u62 Z1518 62),Z5561,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2501 u128 128),Z6672,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3651⟩,⟨⟨(R Z967 u67 67),Z5203,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1805,Z5727,Z1805,Z1805⟩,⟨(R u63 (R u53 Z2827 53) 63),Z6892,(R u63 (R u53 Z2827 53) 63),(R u63 (R u53 Z2827 53) 63)⟩,Z3866⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z4830 u12 12) u76 76),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u7 Z1139 7),Z5345,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6150,Z2136,Z2136⟩,⟨(R (R Z3119 u92 92) u128 128),Z7604,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z606,Z4952,Z606,Z606⟩,⟨Z1378,Z5455,Z1378,Z1378⟩,⟨(R (R Z2320 u46 46) u61 61),Z6424,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3456⟩,⟨⟨(R u1 Z823 1),Z5088,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u79 Z1591 79),Z5606,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2623,Z6725,Z2623,Z2623⟩,Z3712⟩,⟨⟨Z983,Z5225,Z983,Z983⟩,⟨(R (R Z1922 u69 69) u117 117),Z5789,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2885,Z6968,Z2885,Z2885⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4857 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1208,Z5370,Z1208,Z1208⟩,⟨Z2187,Z6216,Z2187,Z2187⟩,⟨(R u63 Z3231 63),Z7732,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z653,Z4977,Z653,Z653⟩,⟨(R u28 Z1405 28),Z5483,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u126 Z2391 126),Z6488,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3524⟩,⟨⟨(R u50 Z882 50),Z5119,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5644,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2663,Z6803,Z2663,Z2663⟩,Z3775⟩,⟨⟨Z1012,(R (R Z5249 u36 36) u100 100),Z1012,Z1012⟩,⟨Z1959,Z5972,Z1959,Z1959⟩,⟨(R Z2925 u128 128),Z7164,(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R (R Z4760 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4770 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1021 u92 92),Z5258,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1969,Z5996,Z1969,Z1969⟩,⟨(R u57 Z2940 57),Z7224,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4866 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1229 u72 72) u87 87),Z5377,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2204,Z6236,Z2204,Z2204⟩,⟨Z3317,Z7793,Z3317,Z3317⟩⟩,⟨⟨Z663,Z4984,Z663,Z663⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5500,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2402,Z6514,Z2402,Z2402⟩,Z3545⟩,⟨⟨Z901,(R (R Z5129 u36 36) u100 100),Z901,Z901⟩,⟨(R u1 Z1672 1),(R (R Z5658 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u50 Z2668 50),Z6812,(R u50 Z2668 50),(R u50 Z2668 50)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4790 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,Z5289,Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6048,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7398,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4909 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5410,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,Z6308,Z2236,Z2236⟩,Z3355⟩,⟨⟨(R Z702 u94 94),Z5027,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1495 u94 94),(R (R Z5527 u36 36) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2472,Z6620,Z2472,Z2472⟩,Z3610⟩,⟨⟨(R Z938 u3 3),Z5175,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1756,(R (R Z5685 u36 36) u100 100),Z1756,Z1756⟩,⟨(R u53 Z2735 53),Z6878,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3833⟩⟩,⟨⟨⟨Z141,(R (R Z4813 u12 12) u76 76),Z141,Z141⟩,⟨Z1115,(R (R Z5328 u36 36) u100 100),Z1115,Z1115⟩,⟨(R u57 Z2095 57),Z6114,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z7538,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,Z4937,Z493,Z493⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨(R (R Z2290 u76 76) u100 100),Z6368,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3425⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z5066,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1555,(R (R Z5587 u36 36) u100 100),Z1555,Z1555⟩,⟨(R u121 Z2547 121),Z6690,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3672⟩,⟨⟨(R u28 Z972 28),(R (R Z5210 u36 36) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5754,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u63 (R u53 Z2836 53) 63),Z6897,(R u63 (R u53 Z2836 53) 63),(R u63 (R u53 Z2836 53) 63)⟩,Z3876⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R (R (R Z4838 u12 12) u36 36) u76 76) u100 100),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u7 Z1148 7),(R (R Z5354 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6172,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7625,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),Z4958,(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R Z1389 u92 92),Z5464,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2344,Z6440,Z2344,Z2344⟩,Z3472⟩,⟨⟨(R u65 Z849 65),Z5094,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u28 Z1611 28),Z5614,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2644,Z6765,Z2644,Z2644⟩,Z3733⟩,⟨⟨(R u28 Z988 28),(R (R Z5235 u36 36) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1931,Z5814,Z1931,Z1931⟩,⟨(R (R Z2902 u54 54) u64 64),Z7031,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4741 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4774 u12 12) u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u53 Z1032 53),Z5266,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1974,Z6010,Z1974,Z1974⟩,⟨(R u121 Z2949 121),Z7261,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4873 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,Z5383,Z1235,Z1235⟩,⟨Z2216,Z6252,Z2216,Z2216⟩,⟨Z3321,Z7812,Z3321,Z3321⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4993 u36 36) u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1450,Z5511,Z1450,Z1450⟩,⟨(R u63 Z2415 63),Z6532,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3550⟩,⟨⟨(R Z912 u114 114),(R (R Z5135 u36 36) u100 100),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u65 Z1695 65),(R (R Z5665 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u50 Z2677 50),Z6816,(R u50 Z2677 50),(R u50 Z2677 50)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4796 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1087,Z5305,Z1087,Z1087⟩,⟨(R Z2053 u36 36),Z6068,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7457,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z473,Z4921,Z473,Z473⟩,⟨(R u28 Z1291 28),Z5420,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2240,Z6324,Z2240,Z2240⟩,Z3375⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5034,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u62 Z1504 62),Z5537,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2481,Z6638,Z2481,Z2481⟩,Z3620⟩,⟨⟨(R Z943 u3 3),Z5195,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5700 u36 36) u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R (R u53 (R Z2744 u49 49) 53) u54 54) u61 61),Z6884,(R (R (R u53 (R Z2744 u49 49) 53) u54 54) u61 61),(R (R (R u53 (R Z2744 u49 49) 53) u54 54) u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),(R (R Z4817 u12 12) u76 76),(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨(R Z1124 u94 94),Z5337,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),Z6124,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z7575,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4941,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u28 Z1349 28),(R (R Z5444 u36 36) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2295,Z6392,Z2295,Z2295⟩,Z3441⟩,⟨⟨(R u79 Z788 79),Z5075,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u63 Z1566 63),(R (R Z5593 u36 36) u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R u50 (R Z2581 u49 49) 50) u54 54) u58 58),Z6706,(R (R (R u50 (R Z2581 u49 49) 50) u54 54) u58 58),(R (R (R u50 (R Z2581 u49 49) 50) u54 54) u58 58)⟩,Z3679⟩,⟨⟨Z976,Z5214,Z976,Z976⟩,⟨(R u53 Z1885 53),Z5761,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u63 Z2842 63),Z6919,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3880⟩⟩,⟨⟨⟨Z293,(R (R (R (R Z4842 u12 12) u36 36) u76 76) u100 100),Z293,Z293⟩,⟨Z1195,(R (R Z5360 u36 36) u100 100),Z1195,Z1195⟩,⟨Z2173,Z6188,Z2173,Z2173⟩,⟨(R u126 Z3204 126),Z7632,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z631,(R (R Z4967 u36 36) u100 100),Z631,Z631⟩,⟨Z1393,Z5471,Z1393,Z1393⟩,⟨(R u126 Z2377 126),Z6460,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3498⟩,⟨⟨(R u65 Z856 65),Z5107,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u28 Z1618 28),Z5620,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2651,Z6780,Z2651,Z2651⟩,Z3739⟩,⟨⟨Z999,Z5239,Z999,Z999⟩,⟨(R (R Z1949 u46 46) u54 54),Z5830,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2910,Z7055,Z2910,Z2910⟩,(R (R Z4752 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4779 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5272,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1984 7),Z6020,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),Z7287,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R (R Z4881 u12 12) u76 76),Z387,Z387⟩,⟨(R u57 Z1248 57),Z5390,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2221,Z6272,Z2221,Z2221⟩,⟨Z3326,Z7828,Z3326,Z3326⟩⟩,⟨⟨Z679,(R (R Z5000 u36 36) u100 100),Z679,Z679⟩,⟨Z1461,Z5516,Z1461,Z1461⟩,⟨(R u79 Z2431 79),Z6582,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3581⟩,⟨⟨(R Z916 u114 114),Z5149,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1703 65),(R (R Z5672 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2697,Z6837,Z2697,Z2697⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4801 u12 12) u36 36) u76 76) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1100 u54 54),Z5316,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6084,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7484,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z485,(R (R Z4925 u36 36) u100 100),Z485,Z485⟩,⟨(R u28 Z1302 28),Z5428,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2245,Z6334,Z2245,Z2245⟩,Z3382⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5054,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u62 Z1513 62),Z5552,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2491,Z6656,Z2491,Z2491⟩,Z3645⟩,⟨⟨Z958,Z5199,Z958,Z958⟩,⟨(R (R Z1789 u3 3) u36 36),Z5715,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6888,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,Z3861⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z4827 u12 12) u76 76),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u7 Z1132 7),Z5342,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z6136,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7599,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4947,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1358,(R (R Z5451 u36 36) u100 100),Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z6408,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3447⟩,⟨⟨Z811,Z5080,Z811,Z811⟩,⟨Z1580,Z5599,Z1580,Z1580⟩,⟨Z2613,Z6717,Z2613,Z2613⟩,Z3707⟩,⟨⟨Z980,Z5222,Z980,Z980⟩,⟨(R (R Z1919 u69 69) u103 103),Z5772,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6946,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4850 u12 12) u76 76),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1205,Z5365,Z1205,Z1205⟩,⟨Z2183,Z6208,Z2183,Z2183⟩,⟨(R u63 Z3228 63),Z7687,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z644,Z4972,Z644,Z644⟩,⟨(R u28 Z1399 28),Z5478,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 Z2386 126),Z6476,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩,⟨⟨(R u50 Z873 50),Z5116,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5629,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2660,Z6798,Z2660,Z2660⟩,Z3759⟩,⟨⟨Z1006,Z5245,Z1006,Z1006⟩,⟨Z1954,Z5960,Z1954,Z1954⟩,⟨Z2917,Z7077,Z2917,Z2917⟩,(R (R (R (R Z4756 u12 12) u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4786 u12 12) u76 76),Z35,Z35⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5278,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1992 7),Z6032,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7303,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4901 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5398,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,Z6292,Z2225,Z2225⟩,⟨Z3341,Z7849,Z3341,Z3341⟩⟩,⟨⟨Z691,Z5014,Z691,Z691⟩,⟨(R Z1472 u61 61),(R (R Z5522 u36 36) u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,Z3589⟩,⟨⟨Z924,Z5165,Z924,Z924⟩,⟨(R u50 Z1729 50),(R (R Z5678 u36 36) u100 100),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6866,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4806 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z5320,Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z6104,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7496,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z489 u76 76),Z4929,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5433,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2271,Z6348,Z2271,Z2271⟩,Z3388⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5060,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u62 Z1519 62),Z5564,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2503 u128 128),Z6674,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3663⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5205,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5730,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u53 Z2828 53),Z6893,(R u53 Z2828 53),(R u53 Z2828 53)⟩,Z3868⟩⟩,⟨⟨⟨Z247,(R (R Z4831 u12 12) u76 76),Z247,Z247⟩,⟨(R u7 Z1141 7),Z5349,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z6154,Z2145,Z2145⟩,⟨(R (R Z3120 u92 92) u128 128),Z7609,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z609,Z4953,Z609,Z609⟩,⟨Z1384,Z5456,Z1384,Z1384⟩,⟨Z2330,Z6428,Z2330,Z2330⟩,Z3458⟩,⟨⟨(R u65 Z840 65),Z5089,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5608,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2632,Z6726,Z2632,Z2632⟩,Z3713⟩,⟨⟨(R u28 Z984 28),Z5227,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5793,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2888,Z6978,Z2888,Z2888⟩,(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4859 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1219,Z5371,Z1219,Z1219⟩,⟨Z2188,Z6218,Z2188,Z2188⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7771,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,(R (R Z4979 u36 36) u100 100),Z654,Z654⟩,⟨(R u28 Z1407 28),Z5485,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2393 126),Z6492,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3527⟩,⟨⟨(R u50 Z884 50),Z5120,(R u50 Z884 50),(R u50 Z884 50)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5645,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2664,Z6805,Z2664,Z2664⟩,Z3776⟩,⟨⟨Z1015,(R (R Z5250 u36 36) u100 100),Z1015,Z1015⟩,⟨Z1960,Z5976,Z1960,Z1960⟩,⟨(R Z2926 u128 128),Z7171,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z4761 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4771 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1022 u92 92),Z5259,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1971,Z6000,Z1971,Z1971⟩,⟨(R u57 Z2941 57),Z7226,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4868 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1231 u72 72) u87 87),Z5379,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2207,Z6240,Z2207,Z2207⟩,⟨Z3318,Z7796,Z3318,Z3318⟩⟩,⟨⟨Z664,Z4988,Z664,Z664⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5506,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u63 Z2404 63),Z6516,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3546⟩,⟨⟨Z902,(R (R Z5130 u36 36) u100 100),Z902,Z902⟩,⟨(R u65 Z1689 65),(R (R Z5660 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u50 Z2670 50),Z6813,(R u50 Z2670 50),(R u50 Z2670 50)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4791 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1081,Z5290,Z1081,Z1081⟩,⟨Z2030,Z6052,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z7411,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,Z4911,Z440,Z440⟩,⟨(R u121 Z1280 121),Z5415,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,Z6316,Z2237,Z2237⟩,Z3357⟩,⟨⟨(R Z703 u94 94),Z5029,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1496 u94 94),(R (R Z5529 u36 36) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6628,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3611⟩,⟨⟨(R Z940 u3 3),Z5176,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5690 u36 36) u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R (R u53 (R Z2740 u49 49) 53) u54 54) u61 61),Z6879,(R (R (R u53 (R Z2740 u49 49) 53) u54 54) u61 61),(R (R (R u53 (R Z2740 u49 49) 53) u54 54) u61 61)⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R (R (R Z4814 u12 12) u36 36) u76 76) u100 100),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1118,Z5330,Z1118,Z1118⟩,⟨(R u121 Z2112 121),Z6116,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),Z7554,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z4938,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u28 Z1344 28),Z5440,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6376,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3427⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5068,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R u63 Z1557 63),(R (R Z5588 u36 36) u100 100),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2548 121),Z6696,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3674⟩,⟨⟨Z973,Z5211,Z973,Z973⟩,⟨Z1871,Z5756,Z1871,Z1871⟩,⟨(R u53 Z2837 53),Z6898,(R u53 Z2837 53),(R u53 Z2837 53)⟩,Z3877⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R (R (R Z4839 u12 12) u36 36) u76 76) u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u7 Z1149 7),(R (R Z5355 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6176,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),Z7627,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z4961,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R Z1390 u92 92),Z5465,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2345,Z6444,Z2345,Z2345⟩,Z3475⟩,⟨⟨(R u65 Z851 65),Z5095,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u28 Z1612 28),Z5615,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2645,Z6766,Z2645,Z2645⟩,Z3735⟩,⟨⟨Z989,Z5236,Z989,Z989⟩,⟨Z1937,Z5820,Z1937,Z1937⟩,⟨(R (R Z2904 u54 54) u64 64),Z7032,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4748 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4775 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),Z5268,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1975,Z6012,Z1975,Z1975⟩,⟨(R u121 Z2950 121),Z7262,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4874 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),Z5385,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z6260,Z2217,Z2217⟩,⟨Z3322,Z7813,Z3322,Z3322⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4994 u36 36) u100 100),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1455,Z5512,Z1455,Z1455⟩,⟨(R u63 Z2418 63),Z6572,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3566⟩,⟨⟨(R Z913 u114 114),(R (R Z5136 u36 36) u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1698 65),(R (R Z5667 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u50 Z2679 50),Z6817,(R u50 Z2679 50),(R u50 Z2679 50)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4797 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,Z5310,Z1088,Z1088⟩,⟨(R Z2055 u36 36),Z6072,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7463,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z476,Z4922,Z476,Z476⟩,⟨Z1294,Z5422,Z1294,Z1294⟩,⟨Z2241,Z6328,Z2241,Z2241⟩,Z3376⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5037,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u62 Z1507 62),Z5544,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2485,Z6644,Z2485,Z2485⟩,Z3632⟩,⟨⟨Z945,(R (R Z5196 u36 36) u100 100),Z945,Z945⟩,⟨Z1765,(R (R Z5705 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u126 Z2812 126),Z6885,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3858⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),(R (R Z4823 u12 12) u76 76),(R (R (R Z166 u3 3) u12 12) u36 36),(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨(R Z1126 u94 94),Z5338,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2121 121),Z6126,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),Z7576,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4942,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u28 Z1350 28),(R (R Z5445 u36 36) u100 100),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2306,Z6396,Z2306,Z2306⟩,Z3443⟩,⟨⟨(R u79 Z794 79),(R (R Z5076 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u63 Z1568 63),(R (R Z5595 u36 36) u100 100),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R (R u50 (R Z2582 u49 49) 50) u54 54) u58 58),Z6708,(R (R (R u50 (R Z2582 u49 49) 50) u54 54) u58 58),(R (R (R u50 (R Z2582 u49 49) 50) u54 54) u58 58)⟩,Z3689⟩,⟨⟨Z977,Z5215,Z977,Z977⟩,⟨(R u53 Z1888 53),Z5763,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6928,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R (R Z4844 u12 12) u36 36) u76 76) u100 100),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1197,(R (R Z5361 u36 36) u100 100),Z1197,Z1197⟩,⟨Z2175,Z6192,Z2175,Z2175⟩,⟨(R u126 Z3205 126),Z7639,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z635,Z4968,Z635,Z635⟩,⟨(R u28 Z1395 28),Z5473,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2380 126),Z6464,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3501⟩,⟨⟨Z859,Z5108,Z859,Z859⟩,⟨(R u28 Z1623 28),Z5623,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2655,Z6790,Z2655,Z2655⟩,Z3753⟩,⟨⟨Z1000,Z5240,Z1000,Z1000⟩,⟨Z1951,Z5835,Z1951,Z1951⟩,⟨Z2911,Z7061,Z2911,Z2911⟩,(R (R Z4753 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4781 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5274,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1986 7),Z6024,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),Z7288,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4886 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5392,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2222,Z6276,Z2222,Z2222⟩,⟨Z3328,Z7832,Z3328,Z3328⟩⟩,⟨⟨Z683,Z5007,Z683,Z683⟩,⟨(R Z1469 u61 61),Z5518,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u79 Z2434 79),Z6584,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3583⟩,⟨⟨Z917,Z5157,Z917,Z917⟩,⟨(R u65 Z1704 65),(R (R Z5673 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2699,Z6857,Z2699,Z2699⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4802 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1101 u54 54),Z5317,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6086,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u57 Z3020 57),Z7489,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z486,Z4926,Z486,Z486⟩,⟨Z1305,Z5429,Z1305,Z1305⟩,⟨Z2248,Z6338,Z2248,Z2248⟩,Z3384⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5057,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u62 Z1515 62),Z5557,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2493,Z6664,Z2493,Z2493⟩,Z3647⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5200,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R (R Z1790 u3 3) u36 36),Z5717,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2825,Z6889,Z2825,Z2825⟩,Z3862⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R (R Z4828 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R u7 Z1135 7),Z5343,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6144,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3105,Z7601,Z3105,Z3105⟩⟩,⟨⟨Z599,Z4949,Z599,Z599⟩,⟨Z1360,(R (R Z5452 u36 36) u100 100),Z1360,Z1360⟩,⟨(R (R Z2318 u46 46) u61 61),Z6416,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3449⟩,⟨⟨(R u1 Z814 1),Z5081,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u79 Z1582 79),Z5600,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2619,Z6718,Z2619,Z2619⟩,Z3708⟩,⟨⟨(R u28 Z981 28),(R (R Z5223 u36 36) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5781,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6955,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z3885⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4851 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1206,Z5366,Z1206,Z1206⟩,⟨Z2185,Z6212,Z2185,Z2185⟩,⟨(R u63 Z3229 63),Z7728,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z650 u69 69),Z4974,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u28 Z1401 28),Z5479,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2388 126),Z6480,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3521⟩,⟨⟨(R u50 Z877 50),Z5117,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5630,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2661,Z6800,Z2661,Z2661⟩,Z3762⟩,⟨⟨Z1008,(R (R Z5247 u36 36) u100 100),Z1008,Z1008⟩,⟨Z1956,Z5964,Z1956,Z1956⟩,⟨Z2920,Z7078,Z2920,Z2920⟩,(R (R Z4757 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4787 u12 12) u36 36) u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,Z5283,Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6036,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),Z7307,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4904,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z5400,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,Z6296,Z2226,Z2226⟩,⟨Z3351,Z7851,Z3351,Z3351⟩⟩,⟨⟨Z696,Z5016,Z696,Z696⟩,⟨Z1484,(R (R Z5523 u36 36) u100 100),Z1484,Z1484⟩,⟨Z2459,Z6604,Z2459,Z2459⟩,Z3596⟩,⟨⟨Z926,Z5167,Z926,Z926⟩,⟨(R u50 Z1732 50),(R (R Z5680 u36 36) u100 100),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6869,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4808 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,Z5324,Z1106,Z1106⟩,⟨(R u57 Z2089 57),Z6108,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7500,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z490 u76 76),Z4930,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5434,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2274,Z6352,Z2274,Z2274⟩,Z3390⟩,⟨⟨(R u79 Z754 79),Z5063,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u62 Z1520 62),Z5570,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2504 u128 128),Z6680,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3666⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5206,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5736,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u53 Z2829 53),Z6894,(R u53 Z2829 53),(R u53 Z2829 53)⟩,Z3873⟩⟩,⟨⟨⟨Z265,(R (R Z4833 u12 12) u76 76),Z265,Z265⟩,⟨(R u7 Z1143 7),Z5350,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z6158,Z2151,Z2151⟩,⟨(R Z3121 u92 92),Z7620,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z618,(R (R Z4954 u36 36) u100 100),Z618,Z618⟩,⟨Z1385,Z5457,Z1385,Z1385⟩,⟨Z2332,Z6430,Z2332,Z2332⟩,Z3469⟩,⟨⟨(R u65 Z843 65),(R (R Z5090 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1606,Z5609,Z1606,Z1606⟩,⟨(R Z2635 u49 49),Z6745,(R Z2635 u49 49),(R Z2635 u49 49)⟩,Z3715⟩,⟨⟨(R u28 Z985 28),Z5230,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1924,Z5794,Z1924,Z1924⟩,⟨Z2897,Z6987,Z2897,Z2897⟩,(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R (R Z4860 u12 12) u76 76),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15)⟩,⟨Z1221,Z5373,Z1221,Z1221⟩,⟨Z2189,Z6224,Z2189,Z2189⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7775,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z655,Z4980,Z655,Z655⟩,⟨(R u28 Z1409 28),Z5486,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2394 126),Z6500,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3528⟩,⟨⟨Z885,Z5124,Z885,Z885⟩,⟨Z1659,Z5650,Z1659,Z1659⟩,⟨Z2665,Z6806,Z2665,Z2665⟩,Z3778⟩,⟨⟨(R Z1017 u92 92),(R (R Z5253 u36 36) u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1962,Z5980,Z1962,Z1962⟩,⟨(R Z2928 u128 128),Z7215,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R (R Z4765 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36112 ok36112)
