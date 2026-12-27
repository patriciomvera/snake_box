import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s27958 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008900882584829996) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 1053954471044661324) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 7969930279830390702118) (lf 119311307530437) (lf 119311307530437)) (lf 3277079)) (node (node (lf 1712269) (lf 126458065109076) (lf 1712269) (lf 1712269)) (node (lf 34638307581975) (lf 1103469879031496716) (lf 34638307581975) (lf 34638307581975)) (lf 14832853149) (lf 3408215)) (node (node (lf 120409073885339) (lf 8855473083357955145782) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 1103489672657010736) (lf 14161584323) (lf 14161584323)) (lf 16577781959) (lf 12885426183)) (node (node (lf 10773096719422698307588) (lf 1053947873035321408) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128657491853515) (lf 1044939576281907208) (lf 128657491853515) (lf 128657491853515)) (lf 1859763) (lf 94569274638376))) (node (node (node (lf 4630585349) (lf 131953610063926) (lf 4630585349) (lf 4630585349)) (node (lf 792728653582860428) (lf 8855419057754612645974) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610110881991) (lf 1044953872617635888) (lf 122610110881991) (lf 122610110881991)) (lf 3227943)) (node (node (lf 10403111059) (lf 14630715482) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 1103492969312894996) (lf 34638576115739) (lf 34638576115739)) (lf 1843297) (lf 3375461)) (node (node (lf 88521223397517) (lf 1053944574500208698) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 1103492972534120516) (lf 55531042086981) (lf 55531042086981)) (lf 15772442827) (lf 774704905868115996)) (node (node (lf 127004935774371) (lf 981901273039798344) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724033677) (lf 7453160222693544607756) (lf 114912724033677) (lf 114912724033677)) (lf 2023639) (lf 7527109343968265453608))) (node (node (node (lf 188423) (lf 116561118134336) (lf 188423) (lf 188423)) (node (lf 62126769446953) (lf 8855473103149164445786) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287348809) (lf 1044953874765119568) (lf 53332287348809) (lf 53332287348809)) (lf 3473723)) (node (node (lf 1237015) (lf 7084387493895012302902) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 792721503602212896) (lf 4362575931) (lf 4362575931)) (lf 1013431976714764496) (lf 3375473)) (node (node (lf 1297071879269629980) (lf 1053944575440011322) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 98531217785703672605851654) (lf 1103500669920936016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1974385) (lf 7527091322972686172188)) (node (node (lf 2751766537) (lf 1053962166686400584) (lf 2751766537) (lf 2751766537)) (node (lf 62127843418185) (lf 7453367393773962166294) (lf 62127843418185) (lf 62127843418185)) (lf 2023647) (lf 92367030616104))) (node (node (node (lf 9887652997285959254020) (lf 15704342600) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3959873587) (lf 1103469878763061256) (lf 3959873587) (lf 3959873587)) (lf 12765696389844703002650) (lf 3162443)) (node (node (lf 10805747849) (lf 100063611781174) (lf 10805747849) (lf 10805747849)) (node (lf 35738356162593) (lf 134705745002532) (lf 35738356162593) (lf 35738356162593)) (lf 55531981545509) (lf 3449251)) (node (node (lf 3422855203) (lf 8265096213702441074752) (lf 3422855203) (lf 3422855203)) (node (lf 48933703852041) (lf 1044919785072312328) (lf 48933703852041) (lf 48933703852041)) (lf 974947) (lf 1008892084880998428)) (node (node (lf 1044931881915957384) (lf 128650914381896) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6107586627) (lf 1044953871543894048) (lf 6107586627) (lf 6107586627)) (lf 3178761) (lf 837764096744439852)))) (node (node (node (node (lf 548899) (lf 1080958476622889004) (lf 548899) (lf 548899)) (node (lf 33538124898341) (lf 963886875201421396) (lf 33538124898341) (lf 33538124898341)) (node (lf 9003002018649834406084) (lf 7305703380186586021930) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3473693)) (node (node (lf 1450145) (lf 119861129461846) (lf 1450145) (lf 1450145)) (node (lf 1107989974220161174) (lf 1103489670241091596) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 14832804045) (lf 3440987)) (node (node (lf 119859250954395) (lf 7527136375461634375738) (lf 119859250954395) (lf 119859250954395)) (node (lf 15235342531) (lf 1103496269726875696) (lf 15235342531) (lf 15235342531)) (lf 16108036326) (lf 14227767303)) (node (node (lf 94569275629730) (lf 8855491103254022799424) (lf 94569275629730) (lf 94569275629730)) (node (lf 44535388921869) (lf 7969876220142187741192) (lf 44535388921869) (lf 44535388921869)) (lf 991349) (lf 11274879016))) (node (node (node (lf 2483200005) (lf 112162668904506) (lf 2483200005) (lf 2483200005)) (node (lf 1062946280693858444) (lf 1035945568885309526) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976533143) (lf 1044943978355015748) (lf 122609976533143) (lf 122609976533143)) (lf 3244331)) (node (node (lf 7748434236364146507923) (lf 131956428636256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 1103478675795738646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 53332287299617) (lf 3506533)) (node (node (lf 990879889489084556) (lf 8043735281518988918842) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926090784102505085681668) (lf 134705745264708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16175177963) (lf 10469572636)) (node (node (lf 126455112851618) (lf 1053958868151468104) (lf 126455112851618) (lf 126455112851618)) (node (lf 8707800064226900869260) (lf 7674566187574735667212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577650871) (lf 837761896379007016))) (node (node (node (lf 1188972292462395396) (lf 12885721152) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 106114751766697) (lf 123153356193888) (lf 106114751766697) (lf 106114751766697)) (lf 66526963769429) (lf 3408193)) (node (node (lf 10256777044239291965446) (lf 7896071254737473241142) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575901) (lf 1103492970118201376) (lf 4362575901) (lf 4362575901)) (lf 1013430876934635680) (lf 3482023)) (node (node (lf 12953329821) (lf 981890277923422272) (lf 12953329821) (lf 12953329821)) (node (lf 126458200121538) (lf 127557308473424) (lf 126458200121538) (lf 126458200121538)) (lf 16175177961) (lf 8043618171436002656284)) (node (node (lf 128104447402149) (lf 1035951066443415624) (lf 128104447402149) (lf 128104447402149)) (node (lf 12396716465226540220488) (lf 7969714100451206758426) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 16510599358) (lf 105564659515436))) (node (node (node (lf 13758472325) (lf 117661435084876) (lf 13758472325) (lf 13758472325)) (node (lf 12550856883) (lf 1103478674856214536) (lf 12550856883) (lf 12550856883)) (lf 121510733373595) (lf 3440973)) (node (node (lf 87970997764232) (lf 7896161326730020814902) (lf 87970997764232) (lf 87970997764232)) (node (lf 4362477601) (lf 1103489671985922086) (lf 4362477601) (lf 4362477601)) (lf 1603345245796859940) (lf 3219847)) (node (node (lf 12013838499) (lf 8043744292016778559552) (lf 12013838499) (lf 12013838499)) (node (lf 50033081294923) (lf 7969714090555602108424) (lf 50033081294923) (lf 50033081294923)) (lf 1007699) (lf 1080949679992668188)) (node (node (lf 58827831894059) (lf 954875279242330188) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 7305676355290286866468) (lf 14295916739) (lf 14295916739)) (lf 3293449) (lf 864785694508711980)))) (node (node (node (node (lf 1597573) (lf 112162400469046) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 8855419056655101018196) (lf 33538124849165) (lf 33538124849165)) (node (lf 9003002018649834291348) (lf 7969849220534656024624) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211553)) (node (node (lf 1543675923) (lf 128657222615126) (lf 1543675923) (lf 1543675923)) (node (lf 8120705079) (lf 1103500665357533196) (lf 8120705079) (lf 8120705079)) (lf 1826911) (lf 3318163)) (node (node (lf 18143888236565) (lf 864793391090106426) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 134705745100848) (lf 1613893) (lf 1613893)) (lf 1925227) (lf 983051)) (node (node (lf 1368103) (lf 963882476215304264) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104460) (lf 1044943974328483848) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2023543) (lf 119858042454056))) (node (node (node (lf 10000375941) (lf 123157785346106) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 1035945570093285462) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 1044953873959813188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211569)) (node (node (lf 10537312403) (lf 16107044964) (lf 10537312403) (lf 10537312403)) (node (lf 105015911276699) (lf 1103500666028621846) (lf 105015911276699) (lf 105015911276699)) (lf 1585320401054597152) (lf 3424615)) (node (node (lf 2214846487) (lf 963872582892437562) (lf 2214846487) (lf 2214846487)) (node (lf 954875284410613892) (lf 1103500669249847366) (lf 954875284410613892) (lf 954875284410613892)) (lf 16175177901) (lf 123155772080156)) (node (node (lf 26940786663461) (lf 1008923970718318664) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 7969687075554907602964) (lf 5436465227) (lf 5436465227)) (lf 1007675) (lf 92365688209448))) (node (node (node (lf 1188989886728839174) (lf 12885884992) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 132504104607917) (lf 126451891093604) (lf 132504104607917) (lf 132504104607917)) (lf 14564384981) (lf 3162439)) (node (node (lf 118209782145171) (lf 954863182198407222) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691405495) (lf 134705744969760) (lf 106115691405495) (lf 106115691405495)) (lf 6778806339) (lf 3424627)) (node (node (lf 123708011454621) (lf 1053947873035092032) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964805) (lf 134705745477726) (lf 48933166964805) (lf 48933166964805)) (lf 16175145137) (lf 7527136358968959959068)) (node (node (lf 97318121808009) (lf 126450683117640) (lf 97318121808009) (lf 97318121808009)) (node (lf 16174948557) (lf 1044949473094664218) (lf 16174948557) (lf 16174948557)) (lf 3260675) (lf 117659287601196))) (node (node (node (lf 112710479093893) (lf 126457528238156) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824083) (lf 1103492968507588616) (lf 12550824083) (lf 12550824083)) (lf 999920078253867210) (lf 3244369)) (node (node (lf 118757994446984) (lf 8855392018564662329398) (lf 118757994446984) (lf 118757994446984)) (node (lf 12953567408) (lf 134705745018918) (lf 12953567408) (lf 12953567408)) (lf 13208400238163494748198) (lf 3441021)) (node (node (lf 15235080355) (lf 963875881427320896) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 7674593206973476683784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023669) (lf 8855401011470265925660)) (node (node (lf 129204227498147) (lf 963882478497087564) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430134419) (lf 1044943976207532068) (lf 14430134419) (lf 14430134419)) (lf 3162383) (lf 94564711465004)))) (node (node (node (node (lf 106663500726404) (lf 123157516910646) (lf 106663500726404) (lf 106663500726404)) (node (lf 95119232770189) (lf 116556286427220) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 1044943977012838448) (lf 52232641372183) (lf 52232641372183)) (lf 3227941)) (node (node (lf 10134659219) (lf 14630551642) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 1103478675661520916) (lf 1531963) (lf 1531963)) (lf 15101321435) (lf 3473761)) (node (node (lf 10478020867438799962132) (lf 981886979388538938) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 46734412161093) (lf 1103496270666399806) (lf 46734412161093) (lf 46734412161093)) (lf 13355992207350703931434) (lf 1080983764853276683)) (node (node (lf 88859811084653856798556166) (lf 1035940071326974024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 1044953869933281288) (lf 121510062301387) (lf 121510062301387)) (lf 7986798679) (lf 128654135607336))) (node (node (node (lf 13221666949) (lf 131953878499386) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446959) (lf 8634085152666482901082) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777753) (lf 1044949476047454278) (lf 1777753) (lf 1777753)) (lf 3178809)) (node (node (lf 14295474325) (lf 15436021862) (lf 14295474325) (lf 14295474325)) (node (lf 104466155454618) (lf 1103490770692259866) (lf 104466155454618) (lf 104466155454618)) (lf 123710025179297) (lf 3441003)) (node (node (lf 4228112407) (lf 1008908577824047162) (lf 4228112407) (lf 4228112407)) (node (lf 116561924366468) (lf 1103496271471706186) (lf 116561924366468) (lf 116561924366468)) (lf 1974507) (lf 131951865233436)) (node (node (lf 26940786663433) (lf 117655797940296) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 1044923084546768918) (lf 6375989323) (lf 6375989323)) (lf 2007277) (lf 918826689671823400))) (node (node (node (lf 352267) (lf 14630469704) (lf 352267) (lf 352267)) (node (lf 16174686377) (lf 134704670924888) (lf 16174686377) (lf 16174686377)) (lf 1794139) (lf 3342663)) (node (node (lf 14563860629) (lf 100062269603894) (lf 14563860629) (lf 14563860629)) (node (lf 105565935583414) (lf 1103489671851704356) (lf 105565935583414) (lf 105565935583414)) (lf 15504007331) (lf 3252619)) (node (node (lf 15101075617) (lf 8265060184905422045248) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964745) (lf 7674476113383164837896) (lf 48933166964745) (lf 48933166964745)) (lf 1085497268139327664) (lf 918820090991411228)) (node (node (lf 792726454291169416) (lf 1053968763756265544) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5839167571) (lf 7674737335355692335136) (lf 5839167571) (lf 5839167571)) (lf 3416479) (lf 126455380754476))) (node (node (node (lf 9961593105864873558022) (lf 117661971955796) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 3691405335) (lf 1103503963624030216) (lf 3691405335) (lf 3691405335)) (lf 999919527894007962) (lf 3424597)) (node (node (lf 32437539397651) (lf 8855401025763917086774) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 1103500667370799146) (lf 1597507) (lf 1597507)) (lf 15638257863) (lf 3383707)) (node (node (lf 1351717) (lf 8855419045659984740416) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 7231916385199915925512) (lf 129207314784459) (lf 129207314784459)) (lf 2023651) (lf 8855473069064303984668)) (node (node (lf 128654404575394) (lf 1008918474770874444) (lf 128654404575394) (lf 128654404575394)) (node (lf 12544308436063486623812) (lf 1044931881713664038) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3195157) (lf 954857687056285740))))) (node (node (node (node (node (lf 286725) (lf 94566053871660) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 1080976068808933452) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 1044949473899970598) (lf 117112149942421) (lf 117112149942421)) (lf 3293463)) (node (node (lf 1319049) (lf 128657088397396) (lf 1319049) (lf 1319049)) (node (lf 100617327796375) (lf 792710508083281932) (lf 100617327796375) (lf 100617327796375)) (lf 15101305045) (lf 3424599)) (node (node (lf 120409073868947) (lf 1035927977907241014) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 1103490772168654896) (lf 15235326147) (lf 15235326147)) (lf 15503777959) (lf 12885426187)) (node (node (lf 95119098552483) (lf 105561170149440) (lf 95119098552483) (lf 95119098552483)) (node (lf 128657491845314) (lf 7305793433487435923464) (lf 128657491845314) (lf 128657491845314)) (lf 1728691) (lf 100066832859176))) (node (node (node (lf 1409392645) (lf 12214796342) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693907620) (lf 981902374564741206) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110881943) (lf 1044942878440718398) (lf 122610110881943) (lf 122610110881943)) (lf 3260711)) (node (node (lf 14161207443) (lf 15033204832) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 1103496267847827476) (lf 34638576050203) (lf 34638576050203)) (lf 53332690018385) (lf 3391845)) (node (node (lf 86322065875085) (lf 1080966172667084858) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412128261) (lf 1103496271069052996) (lf 46734412128261) (lf 46734412128261)) (lf 15772442795) (lf 100066027552796)) (node (node (lf 127005875314855) (lf 1008922871206674504) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886822541) (lf 7674521151578461880332) (lf 130305886822541) (lf 130305886822541)) (lf 2023607) (lf 7822257249148155150376))) (node (node (node (lf 319495) (lf 117660629778496) (lf 319495) (lf 319495)) (node (lf 11215908654132681343016) (lf 1035947769116541018) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 66526963769431) (lf 1044957173300052048) (lf 66526963769431) (lf 66526963769431)) (lf 3506491)) (node (node (lf 10256632915856606773254) (lf 8043618185729653817398) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094124077) (lf 1103486373048336416) (lf 4094124077) (lf 4094124077)) (lf 1013431976714764448) (lf 3408241)) (node (node (lf 1297089471455674396) (lf 918839882200711232) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 127008023044291) (lf 972891876976427088) (lf 127008023044291) (lf 127008023044291)) (lf 24696987728) (lf 8043600157037493141532)) (node (node (lf 3288670217) (lf 1080983764853276744) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192781) (lf 7674728322658879438870) (lf 62128917192781) (lf 62128917192781)) (lf 2023615) (lf 1053934679835361320))) (node (node (node (lf 9887797112474035109892) (lf 16107044936) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3691405331) (lf 1103472077786349576) (lf 3691405331) (lf 3691405331)) (lf 12765696389844702937114) (lf 3244363)) (node (node (lf 14563942549) (lf 8043699250522946633782) (lf 14563942549) (lf 14563942549)) (node (lf 4362575921) (lf 127554355683364) (lf 4362575921) (lf 4362575921)) (lf 1603345245797105732) (lf 3473785)) (node (node (lf 2886000675) (lf 954868680830386240) (lf 2886000675) (lf 2886000675)) (node (lf 12101460473106039095364) (lf 7231844327605877866504) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 974931) (lf 85768618442780)) (node (node (lf 1044931881915941000) (lf 131949449314376) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6107586579) (lf 1044957170078826528) (lf 6107586579) (lf 6107586579)) (lf 3211529) (lf 864785691287486508)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102266795671606) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 963886876543598676) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406036) (lf 7969849217236121141290) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3490077)) (node (node (lf 1712289) (lf 123159664394326) (lf 1712289) (lf 1712289)) (node (lf 1107986125593821334) (lf 1103490769752735756) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14832803997) (lf 3473755)) (node (node (lf 981886983818403986) (lf 8043645209526441345082) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161633475) (lf 936845487771353136) (lf 14161633475) (lf 14161633475)) (lf 131957033582760) (lf 14227767307)) (node (node (lf 92370051022980) (lf 1053947873974894656) (lf 92370051022980) (lf 92370051022980)) (node (lf 42336231399437) (lf 1044942874816839688) (lf 42336231399437) (lf 42336231399437)) (lf 958565) (lf 112161460944936))) (node (node (node (lf 4630814725) (lf 116560715481146) (lf 4630814725) (lf 4630814725)) (node (lf 3288719403) (lf 1053959967663226966) (lf 3288719403) (lf 3288719403)) (node (lf 135804653068439) (lf 1044946177378304068) (lf 135804653068439) (lf 135804653068439)) (lf 3457325)) (node (node (lf 1220629) (lf 15033368672) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 1103489670912180246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1585320401457315920) (lf 3539301)) (node (node (lf 990878240020267148) (lf 954865383637680186) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289283) (lf 1103492972668338246) (lf 117111747289283) (lf 117111747289283)) (lf 15906726093) (lf 112160655638556)) (node (node (lf 126456052383911) (lf 1080980466318344264) (lf 126456052383911) (lf 126456052383911)) (node (lf 8707854109071898132620) (lf 7969714092754625363980) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1693419988264583256) (lf 8633913988392851816488))) (node (node (node (lf 1188989884648439812) (lf 126456722931776) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879686313) (lf 1035951067651424352) (lf 11879686313) (lf 11879686313)) (lf 66526426865737) (lf 3522881)) (node (node (lf 12282159251) (lf 8043645207327418089526) (lf 12282159251) (lf 12282159251)) (node (lf 4094009373) (lf 1103496268653133856) (lf 4094009373) (lf 4094009373)) (lf 1859683) (lf 3506545)) (node (node (lf 15100813469) (lf 1008911876090298432) (lf 15100813469) (lf 15100813469)) (node (lf 15436792007) (lf 1103503968992739416) (lf 15436792007) (lf 15436792007)) (lf 16175177937) (lf 837755299309240348)) (node (node (lf 97318121824393) (lf 1053965465221333064) (lf 97318121824393) (lf 97318121824393)) (node (lf 12396716473473078771788) (lf 7453340374375221149722) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 3162371) (lf 11543314476))) (node (node (node (lf 11611119757) (lf 119860458373196) (lf 11611119757) (lf 11611119757)) (node (lf 12282388643) (lf 1103486371437723656) (lf 12282388643) (lf 12282388643)) (lf 122610245066907) (lf 3457357)) (node (node (lf 972865490509791368) (lf 8043735279319965663286) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11806208975238779502624) (lf 1103490771497566246) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1892455) (lf 3375485)) (node (node (lf 15235063971) (lf 8265105220901695832128) (lf 15235063971) (lf 15235063971)) (node (lf 58829174317131) (lf 1044923083607244808) (lf 58829174317131) (lf 58829174317131)) (lf 811091) (lf 85769960620060)) (node (node (lf 58827831861283) (lf 8043744298613848326220) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916691) (lf 1044931881579446308) (lf 14295916691) (lf 14295916691)) (lf 3195149) (lf 918828887084433452)))) (node (node (node (node (lf 1335443) (lf 116560447045686) (lf 1335443) (lf 1335443)) (node (lf 11068316686594672508964) (lf 981901275053113428) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1761367) (lf 7674728336952530599984) (lf 1761367) (lf 1761367)) (lf 3244321)) (node (node (lf 1812111379) (lf 131955757547606) (lf 1812111379) (lf 1812111379)) (node (lf 8120623145) (lf 134705744805900) (lf 8120623145) (lf 8120623145)) (lf 53332690034775) (lf 3342687)) (node (node (lf 18143888236557) (lf 918836583665827898) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530236715075) (lf 127555160989744) (lf 55530236715075) (lf 55530236715075)) (lf 1630370142498865226) (lf 116553870278663)) (node (node (lf 30239724216359) (lf 981896874993221704) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495237412451287052) (lf 7674755336560062316552) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8121147495) (lf 123156577386536))) (node (node (node (lf 11074117765) (lf 12483067962) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 8855491115348650704982) (lf 4228243499) (lf 4228243499)) (node (lf 9076770979996205891734) (lf 1044957172494745668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244337)) (node (node (lf 14295408787) (lf 983140) (lf 14295408787) (lf 14295408787)) (node (lf 105015911211163) (lf 134705744887830) (lf 105015911211163) (lf 105015911211163)) (lf 123710025212121) (lf 3457383)) (node (node (lf 4228128799) (lf 981886980059775034) (lf 4228128799) (lf 4228128799)) (node (lf 112163408068740) (lf 1103503967784779846) (lf 112163408068740) (lf 112163408068740)) (lf 15906480301) (lf 10469802012)) (node (node (lf 2751782949) (lf 117654455763016) (lf 2751782949) (lf 2751782949)) (node (lf 5436465223) (lf 7969714097152671875092) (lf 5436465223) (lf 5436465223)) (lf 1007677) (lf 1080956277062434856))) (node (node (node (lf 11342520453) (lf 13690830920) (lf 11342520453) (lf 11342520453)) (node (lf 16174686381) (lf 128650914381924) (lf 16174686381) (lf 16174686381)) (lf 15101272279) (lf 3227975)) (node (node (lf 117659959222418) (lf 963870381587365942) (lf 117659959222418) (lf 117659959222418)) (node (lf 12953575611) (lf 127554087247904) (lf 12953575611) (lf 12953575611)) (lf 7181492323) (lf 3473779)) (node (node (lf 1581217) (lf 1080969471201968192) (lf 1581217) (lf 1581217)) (node (lf 40136939708425) (lf 127558247997534) (lf 40136939708425) (lf 40136939708425)) (lf 16174948529) (lf 8043645193033766928412)) (node (node (lf 128104984289445) (lf 128649974808648) (lf 128104984289445) (lf 128104984289445)) (node (lf 16175079633) (lf 7305793446681575456800) (lf 16175079633) (lf 16175079633)) (lf 3293443) (lf 119858310889516))) (node (node (node (lf 112711552835717) (lf 128656551526476) (lf 112711552835717) (lf 112711552835717)) (node (lf 837769598262853778) (lf 936823497136144392) (lf 837769598262853778) (lf 837769598262853778)) (lf 999920078253867162) (lf 3342673)) (node (node (lf 118757994430600) (lf 954863184614424630) (lf 118757994430600) (lf 118757994430600)) (node (lf 12953567392) (lf 1103489672254357546) (lf 12953567392) (lf 12953567392)) (lf 1612353544697462822) (lf 3473789)) (node (node (lf 12013887651) (lf 981890278594658368) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233316286277107722) (lf 7969741112153366380552) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 2007267) (lf 8855419025868775440412)) (node (node (lf 129205167038635) (lf 8855419052257054507084) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698569923) (lf 1044949473765752868) (lf 14698569923) (lf 14698569923)) (lf 3211535) (lf 1035922479140896812)))) (node (node (node (node (lf 872488965) (lf 12214632502) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 1053958869091172436) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151174) (lf 8191264192615101841456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3309861)) (node (node (lf 10403094675) (lf 126458467762266) (lf 10403094675) (lf 10403094675)) (node (lf 34638710399003) (lf 1103486372243030036) (lf 34638710399003) (lf 34638710399003)) (lf 15101321431) (lf 3490145)) (node (node (lf 10478020867438799962124) (lf 1008908577555415098) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 55530505183301) (lf 134705745215550) (lf 55530505183301) (lf 55530505183301)) (lf 15906726091) (lf 92369446043676)) (node (node (lf 88859811120682653817520134) (lf 1080976068271767624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323595) (lf 1044957168468213768) (lf 130306155323595) (lf 130306155323595)) (lf 7986798647) (lf 131952670539816))) (node (node (node (lf 13221798021) (lf 12483231802) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 8855446081551400173658) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 1044953874094030918) (lf 53332287348821) (lf 53332287348821)) (lf 3359035)) (node (node (lf 14295408773) (lf 131957099724906) (lf 14295408773) (lf 14295408773)) (node (lf 104466155389082) (lf 134705744920602) (lf 104466155389082) (lf 104466155389082)) (lf 123710025113761) (lf 3457387)) (node (node (lf 6375596055) (lf 1053944574500438074) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 134705745313866) (lf 1630279) (lf 1630279)) (lf 1974503) (lf 10469965852)) (node (node (lf 2751782921) (lf 1008926169741606984) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 1044926383081701398) (lf 6375989319) (lf 6375989319)) (lf 2007261) (lf 954855486690852904))) (node (node (node (lf 614411) (lf 15033172040) (lf 614411) (lf 614411)) (node (lf 16174817457) (lf 1103458883646619656) (lf 16174817457) (lf 16174817457)) (lf 52232909840411) (lf 3408201)) (node (node (lf 10805764233) (lf 1035927976699035702) (lf 10805764233) (lf 10805764233)) (node (lf 1581121) (lf 1103490771363348516) (lf 1581121) (lf 1581121)) (lf 15772442819) (lf 3375481)) (node (node (lf 1335331) (lf 8486421113790339317824) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 1044912088490803208) (lf 48933703852101) (lf 48933703852101)) (lf 958563) (lf 954848888547246108)) (node (node (lf 1044931881915957412) (lf 1080990361923141704) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6107603027) (lf 7969885240535582031904) (lf 6107603027) (lf 6107603027)) (lf 3482023) (lf 128654404042796))) (node (node (node (lf 1155209) (lf 119860995244116) (lf 1155209) (lf 1155209)) (node (lf 4228309031) (lf 134705744773128) (lf 4228309031) (lf 4228309031)) (lf 15101305051) (lf 3473749)) (node (node (lf 50031738724379) (lf 963870383869182006) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 134705745051690) (lf 4765294659) (lf 4765294659)) (lf 15638257831) (lf 94562832187399)) (node (node (lf 55528357404707) (lf 981890279936835648) (lf 55528357404707) (lf 55528357404707)) (node (lf 129207314768067) (lf 7674638242969750470664) (lf 129207314768067) (lf 129207314768067)) (lf 2023635) (lf 8855491083462813499420)) (node (node (lf 128655344107691) (lf 112158239916108) (lf 128655344107691) (lf 128655344107691)) (node (lf 12544308436063486623764) (lf 1044939578295173158) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3162391) (lf 8855401020266358947884))))) (node (node (node (node (node (lf 548869) (lf 1035922480349102124) (lf 548869) (lf 548869)) (node (lf 33538393350187) (lf 8043744303011894837332) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311307415701) (lf 1044953871946547238) (lf 119311307415701) (lf 119311307415701)) (lf 3326231)) (node (node (lf 1450121) (lf 131955623329876) (lf 1450121) (lf 1450121)) (node (lf 855784546461073558) (lf 1103478675124649996) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101305037) (lf 3359067)) (node (node (lf 102265051635858) (lf 8855491097756464660534) (lf 102265051635858) (lf 102265051635858)) (node (lf 13624729795) (lf 1103492971191943216) (lf 13624729795) (lf 13624729795)) (lf 9076843046387410583718) (lf 13690830855)) (node (node (lf 95119098552453) (lf 8634112159970596012096) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679437) (lf 7453367386077380771848) (lf 1679437) (lf 1679437)) (lf 1108019663920054450) (lf 102265856147496))) (node (node (node (lf 2483134469) (lf 105565599039546) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907596) (lf 1008923970986836054) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441649815) (lf 7674737355146901635140) (lf 119311441649815) (lf 119311441649815)) (lf 3309863)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 134705744871444) (lf 32439015923739) (lf 32439015923739)) (lf 53332690018337) (lf 3424613)) (node (node (lf 720662262378037388) (lf 102262635036730) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505150469) (lf 1103500669115629636) (lf 55530505150469) (lf 55530505150469)) (lf 15772246187) (lf 102265050841116)) (node (node (lf 127005875298467) (lf 116554944118856) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898132676) (lf 6125012663782550487052) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577781975) (lf 8043618178033072422952))) (node (node (node (lf 581639) (lf 119859653066816) (lf 581639) (lf 581639)) (node (lf 11216124826914795126824) (lf 8855491117547673960538) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 66526426882121) (lf 1044957173836922968) (lf 66526426882121) (lf 66526426882121)) (lf 3522875)) (node (node (lf 10256777031044682629126) (lf 8633913996089433210934) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094124061) (lf 1103489671583268896) (lf 4094124061) (lf 4094124061)) (lf 1013431976714698912) (lf 3441009)) (node (node (lf 1297089473536073758) (lf 954868679756546112) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 14362927298) (lf 1103503968455868496) (lf 14362927298) (lf 14362927298)) (lf 24696987696) (lf 8855256896282189807644)) (node (node (lf 97318121824421) (lf 119854821228616) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192777) (lf 1044942875756363798) (lf 62128917192777) (lf 62128917192777)) (lf 16577716415) (lf 100067101294636))) (node (node (node (lf 9887797121270128132100) (lf 983112) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3959840803) (lf 1103473177297993736) (lf 3959840803) (lf 3959840803)) (lf 12765696388194831515674) (lf 3375437)) (node (node (lf 14563844233) (lf 8855355989767643299894) (lf 14563844233) (lf 14563844233)) (node (lf 4362575905) (lf 1103475378334548006) (lf 4362575905) (lf 4362575905)) (lf 1603345245797105700) (lf 3506553)) (node (node (lf 11208532131) (lf 8855392024062220468288) (lf 11208532131) (lf 11208532131)) (node (lf 12101460473106039078920) (lf 7305631303900850290696) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 974899) (lf 1035913683047874588)) (node (node (lf 1400875) (lf 8043735291414593568844) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 1044926384021225508) (lf 14430150867) (lf 14430150867)) (lf 3227913) (lf 864785693166534700)))) (node (node (node (node (lf 1204357) (lf 105565330604086) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 8486484175180238897236) (lf 33538393350181) (lf 33538393350181)) (node (lf 9002984002601856041108) (lf 7674728333653995716650) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3522845)) (node (node (lf 1712305) (lf 14362116182) (lf 1712305) (lf 1712305)) (node (lf 1107989974220062870) (lf 936825696159399948) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 14832738461) (lf 3490139)) (node (node (lf 119859250946194) (lf 864793389747929146) (lf 119859250946194) (lf 119859250946194)) (node (lf 15235375299) (lf 1103500667773452336) (lf 15235375299) (lf 15235375299)) (lf 15638249640) (lf 819211)) (node (node (lf 94569074278532) (lf 1080969471739166784) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388872717) (lf 7674737322161552801800) (lf 44535388872717) (lf 44535388872717)) (lf 958549) (lf 116559507521576))) (node (node (node (lf 11074084997) (lf 117660227125306) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 117655798054998) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061571270) (lf 7969930296323065118788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522861)) (node (node (lf 46731190509573) (lf 15435874404) (lf 46731190509573) (lf 46731190509573)) (node (lf 94905178124557991190806554) (lf 1103490770423824406) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1585320401457315872) (lf 3359079)) (node (node (lf 990879889489035404) (lf 8043744288718243676218) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747289221) (lf 936857581996605510) (lf 117111747289221) (lf 117111747289221)) (lf 15906726061) (lf 116558702215196)) (node (node (lf 126456052375714) (lf 116556286296136) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854107422429315212) (lf 1044942875085275148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1007723) (lf 918826688061177896))) (node (node (node (lf 9740205152082650513412) (lf 128655746220096) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132503030833321) (lf 1053965466160939104) (lf 132503030833321) (lf 132503030833321)) (lf 66526963769417) (lf 3547567)) (node (node (lf 14429642899) (lf 8855301946572114755638) (lf 14429642899) (lf 14429642899)) (node (lf 1564735) (lf 1103500666699710496) (lf 1564735) (lf 1564735)) (lf 6913040483) (lf 3359091)) (node (node (lf 12953329821) (lf 105559827742784) (lf 12953329821) (lf 12953329821)) (node (lf 126458200121538) (lf 134705745428568) (lf 126458200121538) (lf 126458200121538)) (lf 16175177905) (lf 8855274910680699322396)) (node (node (lf 128104984289447) (lf 1080987063388209224) (lf 128104984289447) (lf 128104984289447)) (node (lf 132506252353741) (lf 7969876230037792391194) (lf 132506252353741) (lf 132506252353741)) (lf 3187075) (lf 112161729380396))) (node (node (node (lf 13758603405) (lf 123158993305676) (lf 13758603405) (lf 13758603405)) (node (lf 12282388627) (lf 1103489669972656136) (lf 12282388627) (lf 12282388627)) (lf 122610245001371) (lf 3490125)) (node (node (lf 118757994446996) (lf 8265096208204882935862) (lf 118757994446996) (lf 118757994446996)) (node (lf 106115691323553) (lf 1103496269055787046) (lf 106115691323553) (lf 106115691323553)) (lf 1612353544697692230) (lf 3391869)) (node (node (lf 11476983971) (lf 963875880085143616) (lf 11476983971) (lf 11476983971)) (node (lf 58829040083011) (lf 1044925282630533128) (lf 58829040083011) (lf 58829040083011)) (lf 679987) (lf 8855355975473992138780)) (node (node (lf 90068884478223274941366282) (lf 963882477154910284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698602707) (lf 7969849213937586257956) (lf 14698602707) (lf 14698602707)) (lf 3244301) (lf 981879282807144492)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (node (lf 11068316686594672508940) (lf 1008922871475208276) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 52232775721031) (lf 7969876242132420296752) (lf 52232775721031) (lf 52232775721031)) (lf 3277089)) (node (node (lf 3422724115) (lf 14362280022) (lf 3422724115) (lf 3422724115)) (node (lf 8120705065) (lf 127552745070604) (lf 8120705065) (lf 8120705065)) (lf 12913153249393488019486) (lf 3408225)) (node (node (lf 15944730714125) (lf 954865381221662778) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505150531) (lf 1103490773108179006) (lf 55530505150531) (lf 55530505150531)) (lf 1630370142498865194) (lf 116553870278667)) (node (node (lf 56628540153895) (lf 1008918473160097864) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061920055308) (lf 7969930263337716285448) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 8121147479) (lf 11275108392))) (node (node (node (lf 13221601413) (lf 126456320278586) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 1080981566367072342) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061472918) (lf 7674755370644922777670) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309873)) (node (node (lf 117108525670547) (lf 128658296356966) (lf 117108525670547) (lf 117108525670547)) (node (lf 102816351084699) (lf 127553416159254) (lf 102816351084699) (lf 102816351084699)) (lf 123710025212065) (lf 3359083)) (node (node (lf 6375612447) (lf 8634058113476532584506) (lf 6375612447) (lf 6375612447)) (node (lf 116561454579844) (lf 134705745281094) (lf 116561454579844) (lf 116561454579844)) (lf 1080994218401956012) (lf 126454307012636)) (node (node (lf 22542605918217) (lf 1035945568885194824) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 1044949472692011028) (lf 6376005711) (lf 6376005711)) (lf 958525) (lf 92367030386728))) (node (node (node (lf 1384585) (lf 14227767368) (lf 1384585) (lf 1384585)) (node (lf 12953460905) (lf 1080990362460094566) (lf 12953460905) (lf 12953460905)) (lf 15101272277) (lf 3260743)) (node (node (lf 10805764245) (lf 981884780365283382) (lf 10805764245) (lf 10805764245)) (node (lf 12953575607) (lf 1103473179177041956) (lf 12953575607) (lf 12953575607)) (lf 15772475619) (lf 3506547)) (node (node (lf 1843361) (lf 105561169920064) (lf 1843361) (lf 1843361)) (node (lf 48933703852103) (lf 7231754255613330292744) (lf 48933703852103) (lf 48933703852103)) (lf 132507057856721) (lf 864776897073512476)) (node (node (lf 128104447385737) (lf 131948912345160) (lf 128104447385737) (lf 128104447385737)) (node (lf 131956429430988) (lf 7674728328156437577760) (lf 131956429430988) (lf 131956429430988)) (lf 3318163) (lf 123156845821996))) (node (node (node (lf 112711552966797) (lf 131955086458956) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 1103496267042521096) (lf 1499191) (lf 1499191)) (lf 999920078253801626) (lf 3375445)) (node (node (lf 1269787) (lf 8043744286519220420662) (lf 1269787) (lf 1269787)) (node (lf 106115624206496) (lf 1103490771766001706) (lf 106115624206496) (lf 106115624206496)) (lf 15638257891) (lf 3506557)) (node (node (lf 15235113123) (lf 8486484164185122619456) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 1044926382142177288) (lf 120410282221763) (lf 120410282221763)) (lf 2007251) (lf 1008892086491807772)) (node (node (lf 129205167022243) (lf 981896877006602316) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698569875) (lf 1044953871812329508) (lf 14698569875) (lf 14698569875)) (lf 3244303) (lf 1053936877918814252)))) (node (node (node (node (lf 1409359877) (lf 126456051843126) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577765) (lf 1080980466855444564) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151126) (lf 7969930285327948841008) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162407)) (node (node (lf 12013707411) (lf 128657491050586) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487963) (lf 1103489670777962516) (lf 33539064487963) (lf 33539064487963)) (lf 14967070935) (lf 3514795)) (node (node (lf 10478020865789331144716) (lf 102261292859450) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 55531042054213) (lf 127556100513854) (lf 55531042054213) (lf 55531042054213)) (lf 15906726059) (lf 94568469331996)) (node (node (lf 88859811120685952419553286) (lf 112158239719496) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713566560397) (lf 7969660049559096819724) (lf 112713566560397) (lf 112713566560397)) (lf 7986667575) (lf 11275272232))) (node (node (node (lf 7231862348606289805445) (lf 12885491776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 62125695672361) (lf 1035947767908565082) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106603593) (lf 7969930299621600002122) (lf 48934106603593) (lf 48934106603593)) (lf 3391803)) (node (node (lf 117108525670533) (lf 15704457322) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816283967642) (lf 792721503199559712) (lf 102816283967642) (lf 102816283967642)) (lf 123709890961617) (lf 3506539)) (node (node (lf 1318945) (lf 102262635266106) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 127556905820234) (lf 56630687899719) (lf 56630687899719)) (lf 1925351) (lf 7084369465202851627036)) (node (node (lf 3288670245) (lf 119853479051336) (lf 3288670245) (lf 3288670245)) (node (lf 1712209) (lf 1044931880639922198) (lf 1712209) (lf 1712209)) (lf 1941725) (lf 954855488033030184))) (node (node (node (lf 1155085) (lf 819272) (lf 1155085) (lf 1155085)) (node (lf 1080969475564863656) (lf 1103463281693196296) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 50033349713947) (lf 3457353)) (node (node (lf 14563942551) (lf 1053942375476953142) (lf 14563942551) (lf 14563942551)) (node (lf 4362592305) (lf 1103496268921569316) (lf 4362592305) (lf 4362592305)) (lf 15772442787) (lf 3408249)) (node (node (lf 2617548835) (lf 8855355995265201438784) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 1044916486537379848) (lf 44535120437257) (lf 44535120437257)) (lf 958547) (lf 963856087936204828)) (node (node (lf 8560081976655523119240) (lf 126451891093576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6107619411) (lf 7969930276531855818784) (lf 6107619411) (lf 6107619411)) (lf 3514795) (lf 11543707692))) (node (node (node (lf 1319053) (lf 123159530176596) (lf 1319053) (lf 1319053)) (node (lf 4228309015) (lf 1103464381473275916) (lf 4228309015) (lf 4228309015)) (lf 14832853205) (lf 3490133)) (node (node (lf 102814874558611) (lf 8855419040162426601526) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 127554758336554) (lf 13356277955) (lf 13356277955)) (lf 128108608413863) (lf 12214255623)) (node (node (lf 55528357437477) (lf 1008911876358930496) (lf 55528357437477) (lf 55528357437477)) (node (lf 119860459299010) (lf 7969786148149640167432) (lf 119860459299010) (lf 119860459299010)) (lf 2023603) (lf 1053928082765594652)) (node (node (lf 1053944578930204834) (lf 8634112166567665778764) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12544308434414017740820) (lf 7674728331454972461094) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211543) (lf 963864886311043116))))) (node (node (node (node (node (lf 286739) (lf 1053936878858616876) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 8265105231896812109908) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 1044957170481479718) (lf 121510330671253) (lf 121510330671253)) (lf 3391773)) (node (node (lf 1712265) (lf 14228062292) (lf 1712265) (lf 1712265)) (node (lf 1107989974220161190) (lf 792710508485935116) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101304989) (lf 3391835)) (node (node (lf 119857237680274) (lf 864793387868880954) (lf 119857237680274) (lf 119857237680274)) (node (lf 14161600707) (lf 936845487368699952) (lf 14161600707) (lf 14161600707)) (lf 132506789404841) (lf 13690830859)) (node (node (lf 774711505958748292) (lf 8855473088855513284672) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535388921925) (lf 7674728314962298044424) (lf 44535388921925) (lf 44535388921925)) (lf 2007157) (lf 105564391079976))) (node (node (node (lf 4630618117) (lf 12482838586) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 1008923972329013334) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 118211661586583) (lf 7969885260326791331908) (lf 118211661586583) (lf 118211661586583)) (lf 3195179)) (node (node (lf 14161240211) (lf 128657893703776) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 1103472078725873686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 53332689952801) (lf 3457381)) (node (node (lf 990879889489084564) (lf 918836586618650682) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042021381) (lf 1103503967650562116) (lf 55531042021381) (lf 55531042021381)) (lf 1062978719843958954) (lf 105563585773596)) (node (node (lf 100066833784994) (lf 1035944469373550664) (lf 100066833784994) (lf 100066833784994)) (node (lf 8117504253868195217548) (lf 7969687071156861091852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577781943) (lf 8264979106917989695528))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333678120) (lf 1053962167626055770) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 53332287332425) (lf 3350935)) (node (node (lf 10256777044238822162438) (lf 864791188845625398) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575917) (lf 1103490771094913056) (lf 4362575917) (lf 4362575917)) (lf 1013431976446263456) (lf 3457393)) (node (node (lf 1319069) (lf 963875879145504832) (lf 1319069) (lf 1319069)) (node (lf 15436669122) (lf 134705745363024) (lf 15436669122) (lf 15436669122)) (lf 202317723467824) (lf 837755297430192156)) (node (node (lf 92919941079177) (lf 123152013983816) (lf 92919941079177) (lf 92919941079177)) (node (lf 12396644407632502292552) (lf 7674755344256643710998) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 1827007) (lf 102266124582956))) (node (node (node (lf 11610988677) (lf 116561923440716) (lf 11610988677) (lf 11610988677)) (node (lf 11289668611578869858322) (lf 1103475376321282056) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 122610379350219) (lf 3391821)) (node (node (lf 14563942537) (lf 918834387595395126) (lf 14563942537) (lf 14563942537)) (node (lf 35738221944865) (lf 1103478676869480486) (lf 35738221944865) (lf 35738221944865)) (lf 13134604253569890156580) (lf 3187075)) (node (node (lf 11476967587) (lf 954868682172563520) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 7674566185375712411656) (lf 1663051) (lf 1663051)) (lf 1007715) (lf 1053928081825792028)) (node (node (lf 58827831877675) (lf 8855392030659290234956) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 7231889378995314442276) (lf 14698586323) (lf 14698586323)) (lf 3260681) (lf 8855301941074556616748)))) (node (node (node (node (lf 1335429) (lf 12214403126) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 8634058127770183745620) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002017000365523092) (lf 1044942877098541098) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178785)) (node (node (lf 936845490254872712) (lf 126458199326806) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 4362526761) (lf 1103496267310956556) (lf 4362526761) (lf 4362526761)) (lf 8265136760400524181660) (lf 3539291)) (node (node (lf 1286173) (lf 8855301948771138011194) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 1103503966308384816) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16108036264) (lf 983047)) (node (node (lf 94569275629700) (lf 954875276826345544) (lf 94569275629700) (lf 94569275629700)) (node (lf 1495239061920104516) (lf 7969885227341442498568) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2007253) (lf 117659019165736))) (node (node (node (lf 13221568645) (lf 119859250413626) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 8855473100950141190230) (lf 4228259887) (lf 4228259887)) (node (lf 8191327264458147414166) (lf 1044949475913236548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178801)) (node (node (lf 1243008891726479364) (lf 15704342628) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015911276715) (lf 1103496267982045206) (lf 105015911276715) (lf 105015911276715)) (lf 1585320401457250336) (lf 3408231)) (node (node (lf 2214846491) (lf 8855401027962940342330) (lf 2214846491) (lf 2214846491)) (node (lf 116561924366530) (lf 1103496271203270726) (lf 116561924366530) (lf 116561924366530)) (lf 16175177933) (lf 117658213859356)) (node (node (lf 1384489) (lf 981902372551442504) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 1044949472155140108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1007707) (lf 954855485617012776))) (node (node (node (lf 9740205152082650513412) (lf 131954281152576) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953460909) (lf 1080987063925211232) (lf 12953460909) (lf 12953460909)) (lf 123709622509781) (lf 3178821)) (node (node (lf 14429905047) (lf 918834384642572342) (lf 14429905047) (lf 14429905047)) (node (lf 35738356244535) (lf 972865488697360416) (lf 35738356244535) (lf 35738356244535)) (lf 7181475939) (lf 3391859)) (node (node (lf 15100813469) (lf 1035933474257174592) (lf 15100813469) (lf 15100813469)) (node (lf 44535120453701) (lf 127557845344344) (lf 44535120453701) (lf 44535120453701)) (lf 16175145169) (lf 864776895194464284)) (node (node (lf 128104447402121) (lf 123153356161096) (lf 128104447402121) (lf 128104447402121)) (node (lf 15101206733) (lf 1044942876024799258) (lf 15101206733) (lf 15101206733)) (lf 3227907) (lf 116559775957036))) (node (node (node (lf 13758734477) (lf 13691027532) (lf 13758734477) (lf 13758734477)) (node (lf 12550824099) (lf 1103490769484300296) (lf 12550824099) (lf 12550824099)) (lf 120410684874907) (lf 3178833)) (node (node (lf 118757323341960) (lf 8634031089679745056822) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115624206496) (lf 1103500667102363686) (lf 106115624206496) (lf 106115624206496)) (lf 1612353544697692198) (lf 3416479)) (node (node (lf 12013854883) (lf 8855401031261475225664) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 7231871349203642138632) (lf 58829979623499) (lf 58829979623499)) (lf 111830139851395718072385586) (lf 918820093944234012)) (node (node (lf 102815948431523) (lf 8855401037858544992332) (lf 102815948431523) (lf 102815948431523)) (node (lf 14430134467) (lf 7674728330355460833316) (lf 14430134467) (lf 14430134467)) (lf 3326221) (lf 1008900880974020652)))) (node (node (node (node (lf 1597603) (lf 119858981978166) (lf 1597603) (lf 1597603)) (node (lf 11068316686594672459788) (lf 1008922872817385556) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 52232775720983) (lf 7969885249331675054128) (lf 52232775720983) (lf 52232775720983)) (lf 3195173)) (node (node (lf 1812127763) (lf 123159932829786) (lf 1812127763) (lf 1812127763)) (node (lf 171528109342760) (lf 1103469879568367636) (lf 171528109342760) (lf 171528109342760)) (lf 123710025195735) (lf 3440993)) (node (node (lf 18143888187405) (lf 963872580610621498) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 1103492972131467326) (lf 55531042021443) (lf 55531042021443)) (lf 1630370142498668586) (lf 1080983764853276679)) (node (node (lf 88858040197222780681601030) (lf 112156897542216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082885) (lf 1044949471886704648) (lf 114912724082885) (lf 114912724082885)) (lf 8121147447) (lf 126455112319016))) (node (node (node (lf 11074183301) (lf 128655343566906) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 8486511200076538052698) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 7969930297422576746566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277107)) (node (node (lf 10537312389) (lf 131956831289446) (lf 10537312389) (lf 10537312389)) (node (lf 104466155454634) (lf 1103469879971020826) (lf 104466155454634) (lf 104466155454634)) (lf 123710025179345) (lf 3391851)) (node (node (lf 2080595991) (lf 981886981401952314) (lf 2080595991) (lf 2080595991)) (node (lf 954875284410613892) (lf 127556637384774) (lf 954875284410613892) (lf 954875284410613892)) (lf 16175161575) (lf 128653330300956)) (node (node (lf 3288670247) (lf 1053959967663112264) (lf 3288670247) (lf 3288670247)) (node (lf 5302214727) (lf 1044953870738587668) (lf 5302214727) (lf 5302214727)) (lf 208915397509180) (lf 7822338313941447966760))) (node (node (node (lf 106507) (lf 14362001480) (lf 106507) (lf 106507)) (node (lf 132504104607913) (lf 134700912828448) (lf 132504104607913) (lf 132504104607913)) (lf 123159866687700) (lf 3293511)) (node (node (lf 10134659209) (lf 1008906378532159542) (lf 10134659209) (lf 10134659209)) (node (lf 12819325111) (lf 1103478676735262756) (lf 12819325111) (lf 12819325111)) (lf 15504007363) (lf 3539315)) (node (node (lf 15101075617) (lf 8043699256020504772672) (lf 15101075617) (lf 15101075617)) (node (lf 44535120453641) (lf 7453115184498247565320) (lf 44535120453641) (lf 44535120453641)) (lf 132506789224625) (lf 8855301932278463594524)) (node (node (lf 128104984289417) (lf 8053882952) (lf 128104984289417) (lf 128104984289417)) (node (lf 1728595) (lf 7969876233336327274528) (lf 1728595) (lf 1728595)) (lf 3326211) (lf 11543543852))) (node (node (node (lf 918828892453707908) (lf 13691191372) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3691405351) (lf 1103500665089097736) (lf 3691405351) (lf 3691405351)) (lf 990912328639266970) (lf 3391829)) (node (node (lf 32437673631771) (lf 8486466144289054965814) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953452704) (lf 1103496269324222506) (lf 12953452704) (lf 12953452704)) (lf 16577798375) (lf 3539325)) (node (node (lf 8338730055520019054755) (lf 8634058116775067467840) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206375243971) (lf 7305676339897124077576) (lf 129206375243971) (lf 129206375243971)) (lf 2007219) (lf 85769960849436)) (node (node (lf 102266125508770) (lf 1008918473428697164) (lf 102266125508770) (lf 102266125508770)) (node (lf 8043744303020015894674) (lf 7305676356389798494246) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293455) (lf 918828890037256236)))) (node (node (node (node (lf 2483101701) (lf 128655075131446) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 8486484176279750525014) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511405016791359471638) (lf 1044949474571059248) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211559)) (node (node (lf 14161191059) (lf 131956025983066) (lf 14161191059) (lf 14161191059)) (node (lf 33539064422427) (lf 1103490770289606676) (lf 33539064422427) (lf 33539064422427)) (lf 123160269373654) (lf 3539297)) (node (node (lf 88521223397525) (lf 1035930175722291258) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530236715013) (lf 1103490773510832196) (lf 55530236715013) (lf 55530236715013)) (lf 130307900137643) (lf 774704902646890524)) (node (node (lf 100616656707747) (lf 963886874261880904) (lf 100616656707747) (lf 100616656707747)) (node (lf 130306155323589) (lf 7231799293808627335180) (lf 130306155323589) (lf 130306155323589)) (lf 2023655) (lf 7084387486198430908456))) (node (node (node (lf 73735) (lf 112163071557696) (lf 73735) (lf 73735)) (node (lf 62126769446957) (lf 8634112174264247173210) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882133) (lf 1044949476315889738) (lf 66526426882133) (lf 66526426882133)) (lf 3440955)) (node (node (lf 954848892909928580) (lf 16107110512) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855786745484361882) (lf 1103478676466827296) (lf 855786745484361882) (lf 855786745484361882)) (lf 123709622460577) (lf 3285391)) (node (node (lf 53330676293661) (lf 1035930176930496570) (lf 53330676293661) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 972891876573773904) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16108044518) (lf 819740898920677404)) (node (node (lf 26940786647049) (lf 1035947767908483144) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750395977) (lf 1044939577221431318) (lf 53331750395977) (lf 53331750395977)) (lf 16376496348) (lf 1008898683561574440))) (node (node (node (lf 42334217805837) (lf 15435874376) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 1103464381204840456) (lf 1466419) (lf 1466419)) (lf 12765696389844703002698) (lf 3490121)) (node (node (lf 14563860617) (lf 1080963973643829302) (lf 14563860617) (lf 14563860617)) (node (lf 4362592289) (lf 1103500666968145956) (lf 4362592289) (lf 4362592289)) (lf 1053968771877191842) (lf 3424633)) (node (node (lf 2885984291) (lf 7896161332227578953792) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 1044917586049024008) (lf 48933166948361) (lf 48933166948361)) (lf 1007735) (lf 981870486714122268)) (node (node (lf 1044928033423917192) (lf 1080992560946430024) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5839151123) (lf 1044949473497317408) (lf 5839151123) (lf 5839151123)) (lf 3383707) (lf 837764093523214380))) (node (node (node (lf 1450125) (lf 14227898452) (lf 1450125) (lf 1450125)) (node (lf 3691307031) (lf 1103466580496564236) (lf 3691307031) (lf 3691307031)) (lf 14832853197) (lf 3359063)) (node (node (lf 120407060603027) (lf 1008906380142968886) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 1103486374122078256) (lf 13624713411) (lf 13624713411)) (lf 15504007367) (lf 12214255627)) (node (node (lf 55528357404677) (lf 1008911877701107776) (lf 55528357404677) (lf 55528357404677)) (node (lf 128656552321218) (lf 1044931879700398088) (lf 128656552321218) (lf 128656552321218)) (lf 1859795) (lf 1080949680529866780)) (node (node (lf 128655344099490) (lf 1035940072535146572) (lf 128655344099490) (lf 128655344099490)) (node (lf 12544308436063486509076) (lf 7969876236634862157862) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3227927) (lf 981879284820557868))))))
set_option maxRecDepth 524288 in
private def p27958 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc0c180858483db00a40af81ed0302186431443e1845a06c4012820f07c11b5e33686d4851b0c641fc4285850a15f414646d1802234121f0c05719b50ca61f08328809b0114026442f885e10c2123c22f048d1b2602b8cec8d7f25ac62546bb80ae33d235ac36118fd012601f8048809f00fc027404b807e012a28bc5ad0a2d14662d685188a2b16b428a45138b5a144a231c5af08c5117e2d7845e89cf162c27341978086065a032c05700c907b602c81ec868301141a0406180ae01821b8c05b06e10cfe022833e8337010c0cd4199808606620cec0430339031602080c4818f010406340c9808203221b9c05b06e5018e02b80628d630f0c1c743ff8b1a0ffa1fec58d07f90fee2c683fa854f16c415344658b5e1192230c5af08c10ab62d882ac855716c415542a98b620aa21fcc58d07f113a62c584e889c7162c27144e58b161392352c6e10da11a7637086b08d071b8434146678dc21a92330c6ef0ccd181e37786068b9f1b642e746198db218622f8c6e70be1172e37385ca8c9b1b9c330464b8c9a192a322c64d0c8918b6326862c8c1b1934306469b8d3a1a6a346c69d0d1919f634e867c8cdb1a74336465f8d3a197a305c69d0c151ace36486ba8d5b1b24359466b8d9219aa32ec6c90cb91a9e36486a68baf1be42eb46938df21ad2348c6f90d59191e32386928ce7191c339461b8d22186a133c6bf04cd185635f86148c2f1ba430b45b78dee16da36ac6f50b6d1b4e37985b68adf1b5c2b746cd8daa15ba31bc6d30add175e366856e84cf18dc133400b8bae002a2e9c5d3001517462e8800a8b9f173c00545cb8b96002a0a0c03f0281025e04b804119a533a62d78ce88817163c20544118b1e1042206c58f081910262c78408881f163c2074d0d860a0d120a0c1410091342e26d80189a1314ac2df462b8d9218aa683c5330749341600b818c818706e40614137826e09fc0614d03802a003419a4d018136006267fc0cb015133f603f80890259336632885e080a300fc0284005807e001203cc07919b20312002c04b000a0cfa67dc45309910f1e1ae83c699f3055c17a4cf78502030a67ac01b00c933ce33783c899970a8414d8c668ce3179433846cf854a319a2f8c5f100f1189637786cf0add180e01f81b5003e0122123c2e1048d030e01f80c30d2218940cb80070006332a061c03f0bd2180c061460f80f2183c0a24cf182ce089232cc6470cb133be019821902ce061a0a0c613028133b601f8061009633ae2f285ec99d30f7424984608c7b1bbc31e4ce789fa0d2a672c149024d338e229889099c304f417945dd8bba19f266fcc8d09591a1e37786868dbf1b8436f45f78bee01e233bc6ef0ced18ee0a4812c8c4f0aa42efc5df0c7517ce0f680790be6189a310c6d90c41184e30985e58db21792668c0430372334266ec6f90c7517ae37485ea98cf15bc2db8c670d99335e2728cc98ade332435046f182d6139232bc6f10b6d18760a882f682c7010c0b145d581b60bda2e6c20f0489013630e86250b9a17542f08657009917d62fa8078809b335c02646538db2194a0b1c1630331030e02480010185336e03082430c6317ac37486308bff1b642ff4cd98bfe1b642fa46358baa18d266bc005068117ee37385fa9987012403c8cc30bc133560a482f68bf317e430e4cd3826e030a668c01d0091333e1748242999b1b9c30e46518dce19422f9c6e90be5183e661860e9997030c02486118bf617e637385e0815f050405786110dd217e2664c6f90d99331e02080c28d6f00a40c0418f8dde1ada0c4c189001e063a662c0a10219330e37385f0998305940d446c78a8a176e2ed86c6997f055c17b4cbd8b52033c135828882e311341e28c8e82df05bc0b885848bbb17743724cbb8b1e16fa65cc0cf051532de03683ae98e7164c2d546ed81f604622ecc5d90dda31ca65ac5ab0b1232ce65486dc8bbf177c375c6eb0b6d32c665584aa995f166419e841a994716dc2578ca30dd932b62568cab8d2a32a62ec86ed0b6d329e0b48018994b19dc651c6ef0d2932862c783e508a2122c05c840a8da31b442b746798dc219e264fc08b05ed327633a86858df21a1264dc6850df21b6a33fc6f90cfd326615c82bb04de07e264bc5490b7d3256009801509bd324e246806d029e04a2327c17503f10ca61ed83e30652002c32786e70b953246295847f06f20e92647c5ab0956323636f86e10d2d322e2c6843d07b20fe2644c00d002a0cc2643c2bd02ce07e2642c2d30571320e182837c9903127c2d0843298ff0d545c846018d7e180263ec58b09d205ae2db86a50dc21bc20b4c16902d61612217c5a5068e10ba63dc48507550f2e1d883ca98f312141d74c778a6616fa21ac4350af610ba63ac2fd068d31c62998c7098e716242db4c718aea31be24685be98db16bc1b78c6b88be31a62db868518cf1be43754c658b5e0dbc28b4c638dba1a8e37786a298c315d462fc53318bb12142df4c5b8b0615ec0d1828a98b316bc1b784648eaf029c083474d8eae0b04164874c8eaf1d5c162890e98af0fa41f5801898ab08fc2a34c538b62098416782c1054d31460b681ac989f16bc24983dd08bd311e22083bf188d25ae4b58443088a252a4b5c947089a25aa626c443088a235a625c97112fe11044aa45ab8b1216aa624c3c1078a27e2623c33d06c5) (q (ReplayFast.packedGroup 6 0x4a4696809b02191dce22985de8edb1dcc632876c921f114c260490580fa3362313c5df1a260b3424d85650abe162423d8da501ea189a480c9010a7a241247cc521061a0dfa3b8c44f1c22377406a8e288bbf164c2ca85970b2223e451785df144212642e48e59059a0b5c29e896f125e28cc160847b0b1215942af85610b6e1bac32286930552144c07a836708e9177e2c98595145e165c47c8589121e25bc3b882cd05ae24bc160853d0bbd1fee0a78e5a8bbf28cc2b2855f0ac2177c3fd8c6513de14cc4c34c658abe15841b789898da61acc28946438c861a3423047718b2a15842b185910aca165c2c9890f12de28bc47c85890b92124429e8771125e09a45198459056e0ae40f280f5131227bc62c8c651ccf1acc3454989879e26240fc806f0a6625e24c4c1a5050d1dc651982c118da27bc4c385330ff61dc46fc4987879e28cc22c87711bf21fec037897999b231ea3b8c0f501f6324c3b8490f91f2233616a8e228fcf23f46898987119a14f416b8989121e144c28a836f06ce079c4ae87e7090a0f3c0378533075523f668988fd05aa261c4bc853d1a46399c4c448fd920223f429e8d23120a399e1b385129ccb1b7435184e29cc70fa41994e61863a397e26784e29cbb033c2d48e569cb7121c2624e598b460b542e44e5787da11c46ce84369cab0c6c2714e53888e394618e8d849c9f0de41d64e4d899a138c725c38f1c9319b43544e478da619ac1ca4d97899e365c2894e45899e1a8434985128daf1b5c3584e4389a6144a720c53300ea089271fc2f1046e151271ec6670d8938ee0b58daa9c73199c2724e3798e6318c6d54e358cfe1072719c17d09d138c6240812897870f042a14ba3899a162c6334b9f97862e8c1c38b9e97870e241c58bc29c5f0f147004e2d878632c2715c15701d938a61f2849b1c4f16842184e2584ae32fa711c15705e5388619084e29c3f0c84366c6cd1c3b19f41fc4e1b891a0eaa70cc4cd09d9385e0f38e15899e1452709c5b10da93846241844f1af1383e1b785129c1b0dbc22f4e0b87b60fea704c36f0a31381e1f384769c0b006c02444f589ea1612701c3bd1c031b4c6ffc5db0a8537f629685270ae616fa6fdc531044937e60f382ab0a2a37de35986409beb1b4c35384e29be716246f8c6c70da537be0be8daa9bdb133c2724d5b9ab614526f5c5b10586177a68ac5b11a2937a62d885de9bcf0fb424e84789bcb055c6ee4de3810a0bda6f0c0fb0c4d377e36e85aa9bbb126c26146bb99d61aea6edc14905e537662ee83fa9ac7358c32b4d8b9b160fe26ebc5af195137562c485ab0dba2eae3518ca90ace13923ddc11517551ede0b681a88f5f1eec3db831b0f5d374e06783e5081231d421945df83ce177a0bac17302ea16126e8c58502ea0af26e7c4a3092937366e68b7f03762fe26e6c1b703862dd26e5c3ed1ac9372626784e69b8f165c2d54dc58bb61b8a6e1c50303590186675806080f3010403c4dc1807600626dfc4d70b4e16126dec24f0a6636ee03782249b7302840694db788420d2a6dac2b305b136ce1688269056d36c62468075025936be0ab84831b3536b604684c89b57133427245b587b210ec1fd45b38b6a16cc66bc4cd19ad35362458d4c9b53120c2df4da7890610226d2c3ed08e5368e04d81049b430f9c2044d9f8a5216fa6cec305068d366e2648d99811a0bda6cbc4e31b2b199c35c466580720cca19cc66507250cbe19780110671364e11f8d91878a363e36985db0a8d36361ce82ff0661362e33e86d49b1311f41f3840a9b0f0de46914d858cee1a8c271856b07f1360e1f3840e9b031bac34985169aff033c2d484369afb0f942064d7b8da61acc28c4d7987ca102a6bbc5a9019e0a226bac1f3057935ce24884729ae315dc2df4d6f82a20bca6b6c47f06f211c26b5c4811ac9199634986649ad31a542554d678b52033c22884309acb04042394d638cf20fea6b0c25705ed357e30685b69abb02f42074d5b8d261baa6acc44907f60fe40558311025a0ebc09e83bd0961355e1f384709aab15c42df4d538aea16fa6a8c14f1a9f0f4c2624d4d8172102a6a5c07d0989352621c85aa9a8f094417b4d4584a20bd2659ccb30b55350e0f982b69a8319ac3454d3f84920bc269ec3c3072134ee09f811a9a73124c6748ce18d0e1a5467084ac9a6f133c28c4d358a5a16fa699c3db08c9061e00681869a6311fc23b4d2f8d5a18da66cc38107060bfc63c4341868233640274d2d890e04b22a9c5530a7d34ae1f684709a5302840824d278a660eb2692c46b0ead331e09c8281198d348e1f6847b092e11c2690c0d3084603ca08fc09b023e0412013c027071a0192685c1050212029c23846f380721bca280c4dd1a1513fe27f85010b09347e26f85849a3b122465d4d1b891616fa68cc49b09810c1e18483070b09345e1f284089a2b09843134d138b42126c2e44d118a56149a687c4890b7d34162978c6e99eb02640694cf3803a012260dc5c7183533b618083348bbf177c1534cdb85fa0d1263fc4290695184e17e8c7e8287184c0a1409784fe025a669c489081531fe2148344989718042e846f985fa10841a246f7802e0cca37ac5f119e51bce20283348ddf05a40c642fb85f60d02374c64b0b6d1b9e0b584e68dc31a1422f46d985fa0cca314c2fd0669186629682248603) (ReplayFast.packedGroup 6 0x360428b83830e72063c185830d05fe01bc3618ef10b760ebc767c3bd0a8532ce75982d306ce079416b8ed3117a3b3c75d8ebf113a207c22485af0b2e32ca781c4cd1be93c061e28a409dff1b0c2a14efd89a635ea77dc3c50a853be61e28860933f110c226899e9def00641388ef587e2161264ec3db193a34ca779c2931031327664e83f89b2b133c6ca84e29dd3361436e4ea780760cd2235c25303de31c41c180111dd2005405f82ff061a0c2c777821903163a9c7798ef5073215640ea845701de034c16b846a9deb0e0c17f83d1075d3bce1e883af0b761684778c585055e1722777c06f04513bb609f8cac9dd70a5438d4c9b993616aa774cc7107063b8e00a81069d7f3b0475f4ea7879a3362638cc711d4d3b8622483fe98e33b8c7708c7100ea11fc0f2836703fe059c1148237049602341d783111d36145c35c818f0cce1b0c72f854511613a6e4268e9b117939b673680f09dcf1e14772c29310153b8e638807503fe059c12782288dd31ba41754ee198e201d477081fe9b2b365428c4ee182ce094c1144c7188fe040463884729dbf0cf42764ed9863a322a753cea71db13b760b888609db719f43728c729db311fc76bcd5308e51ce639c82c9109d3b56148881a9da716242c688869da300ec1144ecf91461cc445388470b16133c1648d7a9d9b19141554d7b8b5a35ea765c13f148120e639c82c5107138e671c86b89d93111c22489d69d8f3a74762c825058a1c9a761c84905921cca760c72d0592210275fc87f11063af62c58ea29d771cdc164884c9d7304fc08c4ea79d4e3ac275bc73b05221c8a75ac25105e13ace2e4859f00993ac60ff8eaf802604124c6c13f13193ab642688bd1d570a4440f4ea9909e208414888be9d4f11fc1598df89d4b2b445a884a7168d3a8e2d684cf1af53a862d885ad106d3a7e224843b11293a7616482c10e493a6e14a87989d331e64149881e9b0316b46c04e97888e11244324e8f906e0b1439b4e4d901e0a444324df98b7e15c42e4492f890e24ba09bc1bb026d373e18d8e4c98cb0b0c6fc4987876a373a4aec45112b9030e11680c28d6b0ef435a46ed858a1bb2032c52d18c90096012806492df25bc4c34e4f88fe393a6f2c4531bc91b2600d86c89cf712047474dcb88fa39ea031c02300c50d0624683408c9f12046e545238a46193a74ac033031935961c0837f07ce0bfc20741fd87020dfc00b830b1aca07f2749c33308113a462b584649d1f040423a4e8d8b7a3a2e0808e8988e6160c15e4e8783f2005c1bf4e85878612aa741c45509813a062be82b69cff055c2614e7d82a2396a73dc1011c5139e62be8c849cef09a41434e75877a1322739c5950b5539c636185449cdf160c1454e6d99ea03ca026c5250a7d0026004804c9cd705740d981969cd316841f6849d08592f2624e8da4975b00dc05f4a2f86423722510c2cb0fb91eee51787bb17912396241840a8d6b0d5c510423184622e5c35a8b98846308c447247ad86420c743d649fd93fa0c6c4ec4061975a2e2c00d806086d7029c1b54e2987ce11ca707c5850602374e26c80189b8b13e41a3416d82da07e2030c061009135a62d0842c99ef1c6c38e817d0e6532ae0b281ac98cb07cc1114bd58c2e187a5e9c48d02592e9e244840e96ff15d42b8843696c70f6c1fc4b598d2a12c2522c6dd0cee322a520ccab096128ce2368106897b12f42df4a2f822e04445d34a2198520d7461c477982721de2508c47f0755018e08b806293e72d8c5b3834f16c927be6e285428287050c0244065841e01922eec5dd0b5501e63028647092900060dc822d0be201e42f080010091261e614835f187525be1a9835918612596597835d163d08c61ac83571881058e118816292bb16a46e9490197220d445c548fd8a6216fa1c5cb9307162d62213c101084d23c65e9835717a9239661c836118751f9e2eb86da8ef715fc2bc84328e8b1d145ba4779846a33da3b9c4891af10d062998075075d0026004800306811db626684e28e9b0f641fc474583622dfa38cc4810202049a38bc2d305e9195624085be8c4f05e46d545f59ca635a2002c5e70caa0d5c002404d809a06622efc57f0b0605da235c1ff084f09a415c436d873a0bfc1be436b88d604320d3c16f034d0c8e186858483d30bfc01c80188147028c21380d281ef03dc41c85df0b2e344c16b882081ef177c6898597053203dc16281e9090e1d1416a874c83d303dc16082990bbe126c6898323109e39640f4432381ee0b042ef8d130b2e0c8c47282d512b90c8e2cb85df1a2603dc160877106d6164c2b1856106461ae433c836d0b9f112c146436d91be0b544a9436b91e20b544b24323893623f43f38e591c1e240207bc2990bbe126c2c9862701ee0dac191877886d7177c689859301ee189c52082cd0aca157c2c48de081ef177c68980f70c4e0a6416685650abe162429e8a4506d637843bd436b89360c8e243814f130e13120f4c48505b203e60ac83cf098903de31385df1a260b342b285630abe15842c4877309061214243896f0eda27bc38b871913e616dc37586d50c8a1a4c33e82a70552144c0f581e901ee03e41b6836b0bea173c19180ad07f927be24284870eda15942af8de08ee7177c24d89ef0ee613024f7c5df0936022c3b984c2930f053c040892e92df284463289e6925f))) (q (q (ReplayFast.packedGroup 6 0x3d0c09f86670c16046408d80ab0416103c1888dc89f3b1cec42880f51f3e21dc455805f0daa182c69d4f958b4a16127bec1a31ef90e4e1088dcb07261c9c1488f530e450e4e7c882111b963e5c1f3847d08e60d9c1c98f951092162479c4f958b1211f41b38f951e72228c741c3cd1d053e562c485ad0daa182c32b86df07ce11f423980f51d7e163c1b38eb90156102c2078439065a0a4479c881b18e609a478e88ac87273e5c2c480f50b5a0d9c7cf86d50c1619b47ce83931a763ce47ca4393907e0e4c3e44f9f86fe005c00884551a013e763ea886d0727017c1c9811d062202ac2074f9590de017c3eb4f938a6232ea7c8c53104223e1e23e8cba9e3b169c7074ead8872102a6a5c47d07ce00ec01b840e920b162c7c342118422241215fc269057d34de2218f92920b24144438841120a3d4c78e4905920a0844186cf531d5908461088d4b061a0e02482c2111f2a34dc7c8852f090a24142624f9b9c3a397a7ccc31d1cc2387670e86a89f2f3d8438e82c70e4d3e561088f91061a3e546a5c2d31d02352c1c14f9584223e447ca84cf061a14bc29d858d06ce0e0c17f8f390a263d8435c86df07a232dc28b873108923e5a65bc48d196d3e5e28b8c730e690c36297830c9f2b16b47a9853b0b1a0d9c45188b3113222b440d844907b6134c2c98f93111a16842e482d31ed53e4e2498c4f0d121a0c352827908393e4610883809f1f3d5c43b4f8d8642362a7c5c447063a0fe27c4c3db1b153e161908d849edb0b4475bc1a31d6d3af63ca829310353a3616386d49a97005c0fc4d37879a0e024c4c1f9056d08466a582111ea63a1c1698f208cd30c6c42a42119a9614bc29883670a7607f410886690e6d08466a58989042107f62de81fd1d19084674382d30a5e3d4c29d853106ce3db42d6821110ee22cc7c28850842316b475e8f571d460b1c10887271a6e07947464ebd8e66212474682c703ca3af27b6cf690fb93a1e29785311d0e3a02517c1e51a6d26266a583670b5a14ec2c6852f0a6228bc16589891d463db27a7c2d31d012626087858d1e9e079474082d3131128be29887dd0a623d4c7b482d30a9a0bc2108c3210d721af4333866d145e08441c94f85858e3a8a6cac57b0b91352e6a58d949ebf21047a988130522221a6fcc6e30d5a13b26a5cf5f08fe3cfc6a58f850e6e11fc79f8df90e3a1c9c16387330b1a3e1e1b38f389f0b3d7c6a58df91ea63ab46fc8f610b1a11fc79f853b06ce3ce44c44f838b2620727c0c25705e13dfe22688549efb09a47bdc5a7051511be23785849b1716346c54f1180da3c427bcc3ed1eef16a406784309eeb0f342624f7384b60bda7b7c16d1ced3d7e6a58f6f1bf23d7c7608367110621fc7b8c58b1e713d7e6a58f5f0b1a3dbc6fc872b0e3a1cdc399872706420b1c7b14f6f890207f47454f5f9a9637e429d83671ebe19a643987db115e22d4190805f099a0e4c7ae86689ebf0d9c7b0810f0b1a14ec7b68f5f131316b44568ec309a626227b6c86f0f9a0b2c79c4f6b852221227b4c7c505221f227b3c03300ed3a8e190858d0daa195c751866d0cce0e4c1058a2e9d171204745432386160c8a7b2c2910f893d8e26785ad1be93d8616582c90f913d7e19084cf0b5a16346fa4f5d8cce138a774c667145d3ade2d38e769a97352c6cacf531bf23c826a5cf531bf23ab46ca8f411a9637e477487271b2a3d046a58ee91ea63ada6a5c47b04a60f4c6a582249dd336546fc853b061a3d744288847109220fc425844906423ba46394f5d9ea614ec1b382c90b5a16347af8f5d089232a414886dd18e620727aec5ad0b1a228c7ae886c9ebf16b42c688b310ee3d7636a86d3064219b435383931b9205e402e82269eb70ef42604f5985261e1a7abc83f052220427aac2950f153afe1fa810308e536566fc8d949b9f0efc6e74df985a637e42e484691cf136560f2830d1e820d9c29d8f531d7e3d0c75e8ebb1d8634dc35c8d950cce0b2472f8321107d3af62c68f4f1d7a31c27a9c2d71ea3168c2e44f4f915e3bf44564f4d87b2358a7a5c3210e9936563958733064236527a4c2691b7d3d1e182837e9e8b16b46544f439166145c75e88bc9e83120479fc1011dad3cf63ce828f10453a0674085c89e7735c415e4f378b5a133c378430d861a3cda79cc5ad099e262279bc2531b753cd622285aa9e6725043be80fb148d3cc62d085849e5f0b143944f2d895a323664685aa9a03102420582ff1a013cae41382c110793576244832d1ab93ca635c86671cbd3c9e2c4858b1165047e08f84c29e13133476f4c719d562132186cc71061a3c22792c151125d3c8e14a878c9e2700440c5430d9e260c32790c8871e3f210478ec29110253c6e76a8848996732cc4234f19863a219278bc8a11e2b211414888169e2701d42468df905663c460a381289e1f15842d54d59891a1b7437286770d363562786c31106810c36638830d1e113c2e2d2842c9d2306cc277455d8cfa1aa22adce910ab6157428c8e6708c93a463758d7b0d0a3a42784c1ff002e0e0a39ac7350592212a783c4490896272a782c44908962732778c2891d6702840834d8185222072659c291103131e614888208e730b5c755446b85a63aca186c46b18e20c3228bc73b05922142186c30d07060bfc1e7806f18f10c366598ed31d660b4c0f283670b86) (ReplayFast.packedGroup 6 0x82445085c582020ae42c783e71b9617146e8497b92f60b1c3ff49778b5232e2168c52f075d082610488a305a208244bb8fc501ea040451c8449191616847e1849108920b4c507889899170b4c44c8d39111928e6104887e92ef0b4410488491e9e3b52168c8b30413322c7f6820905a20b4c3ea8a390e12229a44fccc91b551c261028fbb11510b4610487d504120b446458fed1472211c45384cf0b161c24659470b899e162c6ad47099f6607941638d5a85a322ac104cc8b1fda168410487090e16227c4bb8fc51f860b4407a849108921f4c3e28ff50b2e326a4bbc5a10f920a446d987c4913f0b4c16b8f688e1708243848c8b0e16227c4bb8fed0b423f846d98449058e162c65486dd18e60a4440f8d810a76081463c489f8e1608243848c8b1fda16847e184911f8a03d4224889f141f33847fa489f9fc222747dd8205113d25de2d08db3109a3fb42248977101a165c81f470b84121c246458fed05a60b5c78a870b08920b1c7c4831d1f411c2e1048c8b1fda1c2416982d71e2a0f6c169884d203e20f2384cc8b1fda082445088bd07b6407c43242058b16081465486eb1e6e1b0c349854504063852104cc8b1fda16844438f291f8a0b4c7e180f509220b443e78813141e165c43d87090e16405c0b888830b16081436a8f391ec63cdc346836f005605ec1948460840b081436186a3031e37b41048e14a02f3eec4424f299e5216846d98f1e9e530b5c78f4e8d9e523852645cff71e9e3f6c81e901719163d3c7b28fdf1d1a3f84224900a9d1b04047da84491d5604047da85ad1eca04047da8fdf2015322e80b903d2082291c2c587dd112a228474f88bd058e3a342498ea30cfa1a346568ff510ee16d409e80f5091a322a820d017207a1f7444a8e9f117a0b1c1ec85ad1b160c847888876a02f405c81e88511e9e25dc22487c9109a3f7c81fcc630b5632d410486dd031e385280bd03d202e2142774c58b0b5a3ba280bc449202d1f9e3f385aaa02f04047da884d1fbe210c2d683d9196a405c7888fe2a07b221c7a78f1e98c716ac6318deca07719fc36d4fbb84b63eea81cc321063a266a81bc4390cfa2d8a819c321206535066a0838e9e23040478846e18dc21a8281ac1011f8940ce18e89949d4716b47514fd180263f425e9c07117a540c607a81268beb111c2fa502f8cbe1aa2816c6670d2d106e249841a887710ec7a54fc990920b1c3eb4ea386de3a8a71cc3dd1f9108361e18a40840b133c2a28205041a38e470a4fa38b163d8a6e8cdd11f4540ae223831d16c537c611f82c71be140a671e8546a04f0c747c445f5878a17d277fc3c51ca63bfa7cdc447063a0f6c7cd4f11891a3c42812ce670a25381e24581011c0d408e29d884aa0430c8472f4ee99dd2195a64ec2c70f9528be1b7832116c6327433d80f50d6628bc15e501f888e3e624d1c321134540762ce8c66869b0c1c1a6501b8b163cda80cc55d09d1405e1908f9aa02b167420e4e8d8b5a3a32809d005095540461f78f30a01f08fc1638d8ea01b0fbc2c2500b858e32d2804c23f1be131a66348ff4a00f1a1423050058d361b2a801c0350255390e1b78e42a00308fc2a246c18d221b027ffc2c710a1322e05581268bbb16542ee8c8a9ffb0c646454c7998f2213a7fdc3bd092212aa7fcc1491ac119ae2238319077e0fe41c7866b0cf53fde1698dda9feb0f6c2304ff3824e01f40954ff187b6316251cc5af0b5a28e27f7c5631b153fb624e864e9fd7214416387dc9eb33fac1488f589fd71e0c14a880c941f16bc2d68a0e9eff08f46c74be191fe111c470496197c22582622cc4510ca22ac2238886988b311474b8f7e988b216c225887c97c311344a248ed91da112c46b4a27847e363a4d1c3d91b15267e4d18e9f133e3faa50bcc4117c2129c6224a079f9e0ada4d1c9a31362289a4d1ca07142e11144d149b1887e112c4d84a27939e10f45134feb941611044d64fe987860f144294fe79fce113422088949fcf21947f2c44310ad3f8e3e682c7107d3f862d785ad11393f7e2cb859510293f763e582c710793f6e65988aa9e7b3cf44284fd98fb60b1c4264fd78f0e0b1c3c04fd59f9e0ae27e9c3e51e613f4607e8fa29f9f09bc13880189cf339e47e14fcd85a60bca7e5c3c518a9291e2d785ad148d3f262498c6c92ef16bc2d689769f8f0e0c1d64fc585a63262291c2b70a4616127e1c2d30b913f06375868518b13efe17f837e9f7b0efc22684aa9f77053417a4fb9817218ea7d7c3d708113dbe1a2850488cb03d42324db384d23eba168c2d11b6616a47b74fb781ea3ed613482d705713ece13482d7056d3e262d78f889e9f09a4743c2d70b463eba69dc2d105e511ae2358f4e82330464743430d8b5e32d208cc21108fa163c69d811906193ec61ee845e9a37163c68d4faf9ede0ada7d6c5a71f5713642c2411982323a1e74383809f530a543c74fa589123e927d3c84b058e1f626c0cd8110953e96038832d075d3e8e0fc82bc9f430a444074f9f891602e42074f9d877e12aa7c8c44d09ca3d0e63185aa9d0f0844687c58f0a5e343a741c581056d0466108847d0232163c69dcd3b0b7d36be22a8dae9a770b4c743439380be34ea08dc44d10a504661088dcb1f220f9c23e8473072603d42d683671e4e1f747cb8f9d1d061cec45988511e4e16b445586570daa)) (q (ReplayFast.packedGroup 6 0xd74010804a8007188c2f3804900060662830c02d194d417e2c58ca89757162c5d5505388f6414a82ec3191f11416e2298ddca0b3154c177433180720cc282bc111070e2f72472c45511c90bae163823f05d541562d882c5195139fe22a8e7ea0a712642625051827e12b2827c96f17310346068834708653f667d78fd8a09b032c145504b8b4e068c7b7504981ce04b280fc147203d411e0cf8176a08b0544696504387b60ff24b3c5a70a0902d67e780b491db23b44b3504187ce0fac08640b58916315c05a8018a07f006407e8fd4a07b09a44bb500d8b52403267fc0b119fd40ee41e82950f11084e0f38212a06b0b043e34d5b9ab610fc2258946a0631e2422687929deb169477a501f821a04a280ec1e7054d061e0098186a02f0bfc00c40c581220312803cfe70fb90c2e185837c91db23b422690068a27160c2c08512a01703340754f5f86fe11da05acf5f016a03f405480dd024d401e46888d7089223823dac7b50f7a111c3df4fff8b4e3ebc2c24f239a4203a2608cfa91085302e791884097db30445f6820318153f9e41d81e711793f662d48ef49f5f09ac7d74fd1819a03a278fc3ed1e3d3f0681d8cae9f5f09b400c41218242048c0794001808600027b4c3bf09613d9614a87849ebf122c62b8019016a102a7a7c10d025510d60678f77086a0fbc1a34f3f80ea386a79ec0cf05092f862c1828692cf2f84479496192c225544b3844712fd25864b0844b0892252a79cc09d013e161279bc48d1a4d3c7e24084709e3322ac3c98295108d3b761df8edc925f053c035892e9e233d6479e4edd8632111c6164ea390a222fc120879c9d0f01ac1124e678a5a268a72dc3f306fd387e449844510c535ae6b5844b087e215a6b5c855088a21e26adc945088a257a649cc931aa3112c21f89ae9927281422289a087370e6c2df47f7863a3d8a3e9c1fd04120f3c1048439090e1f9a0fec7d3041207f47a787f698f3133c72a47f7890e328405c814b0fee36e4093451983ca1462517c10108ed282e10489a3890e16fa3fbc0b901d914661b385188fcf053c26447d3841211540fe4513861e3f3a1fbc4cf0a2507f61048a0b07ee07f41348c71192607f4134857704be0fdc3f38d050fee16b426789a30b163d5c1908a2f0fa61f141ed85970d9928be1638ea31e29268e2c58845101a20fc1ed85971c3d1fde10485830c9d1f9e0fe826907ee1f9c7b2820518f11f9e64981fd04d2097c2c183f70412193c42283db099e16b42c5880d0b2e1f9a0fec9a307ee3d3c6498c711e9e07f478a8a2f04121fdc7ab4c939e9e324a3fbc52f0fed324e78f83f693470fdc4d18f4f18f1268e0fe83f7192635444d182911e9e207a4d1c2050fa60f6c4d142058b5a08126a8c7cf047e08246a8849b1ebd354643c85950d8f16ac36386e2992707f4420884d108a0f6c7cc883c990b165465a4a0f8642283a384c4531a310fde1fb82090e1228e62438a2388a6284e0a58ddc8e131c2450582088e1309a412f85831fd608243278a470b16228445e889510461c24267901c93473e643e5464f893235aa1fbc8bd110e284c4d183f70412193c4504a1b85a6344a327c4970c9d284e1fb820909360f3c72d814b0411174680386ea84cf099c2e84a0f863a26724bdc31d1c651fe61908a0e8fef0f34036897887ef082450583f712f6284c3fc8807145e1fda509c97b07ee1c242d78a131436262c50082c71f19284e4bd83f7110e268e517887692f70fdc0fe897b148e284c51189a313e9283e18e89928b8b121c6a843f783fa08247e885c50b5e28e450782d3056e07e400b83cf07ee0e0c03685230b7231ea51cc5711a0a22f43ee8205117d283e2e288870fba3ffc78c8f88941705447e6470987b60f7450545c5914207f610484870202126473d8f3f192607f2104c7091146356c1048a39206a15f479b4209841232841048a390b8a283c3848c8508862232642c899190a223251cca390e12283c1348f1a94733a1c50787091e35283e45987099472229c5078a390faa399c2d6826919660b4c3844e67915628e651c8a0f117a09a440f85970afa0a4442682d31f8612447dd8edd117528e66ad8a3899c3176c7e54a39941e15f451c90351e6d28e651c8a0f04d23da41048e671472283c1348f151fce3382733ca0f0b060404240820908ee02e47884ce58a26399c2314a39841232842c58a0f04be09a42d684cf041228e481a8ce49e6f127c7e14ce58916208c44a859d11420f74352868919d203d405c8ce49e23122c207812b073a359251cc2090916283c2c18a391142040423b8f1101723592794c5ad1f813b562d285851ba7135c6e94dd1819e3df26d9c4d9034214126c9c3111f5d34e6445844510b5283e7fb8a0f1e9e3f6a69bc32b081d326e4488ca11105322e8188ce8941f3fdc5074c85990a0b4c07a8d38941f283c6458ca11fcd322e6228a0f993616bc507858b1a6e3f6442686d50d1a08246508291103e322c4484d379a6e356e65082089a6f3d3c64d8a0f04123da4670cfdf0b5e3384805880c99c3163c7ef84cf0b5e162c148884309260f7469b836f1eae341442781711079326e7fb8f4f0412283c2e28f14941f08246508ff7141d322e7db8ce8941f283c51cc5af0412163c2c588bd0fba214444a8fff09260f7463688771a0a22fc6c98864941f) (ReplayFast.packedGroup 6 0xcd455982f90122312c3114abf81561e3c553cf110c23033c55342df810a16ec00282df098a3924055858f01e603a422b8425019e18442dd84c517f2216c55f8ea497f32afc5acca7b21f62d1a55fc55104aa143a2f3c5e710790b7e00280ab05be0214079842301d12aa606f8b4c85bf0014055884305e60b7c553c08501d10b7e05585bb05be049c53fc72f00fe29fa16fc2d51b710b7616f82dd157d02b653082e914d100165548aa7000a0224724813d0b1e221c45f8155028e054c041807d11561cec4288b59015a2d045868a7715220f141e1823f04821aec0274b598b1e221c459845310ca2d644554aa982a60014432858f110e051c28b88b30b0e0c7429c8f6311792a9e00288948c73283c44340c786ae0d748774005811239242dc8153000a210c41e80c70ab22d345a3884f08a60a5e1e28846818f054c0028843011239242b88577221a06bc30882751972033c14b81c9039e068c31c8aa70bf601f487280c71551184641e88490b1e21042f3c80d0b2e441a002c153011204f4724858f0522179c2a080050c223c8440a880f10362074229881916b30f147298b58903b2d041e290f3196518462878509221603748808b0c800b179c1488295011239243088fa9169a037400246119c92184440e880f169a2d1c53ec453078a206240ec0cf000918463c48b4d168e0f142298792800b392400245e785220a540448e490b72179c2ac88930f3620840678005969a039c002817903c5179e2c785e71f5221e444688571126141c4478593215e14e444845e7852215c42bb85e7104218068828cb88bcf054c88682910b1e141c2f38f21101e206c2fec81d0b2642bc29c881e8bcf02240a9910d0a0e0a4414a85710aee32e406781c9039e01f45538029018e29a455486110091031e2dc822914fa024406385fd0c0217ac2f38cf314b6083c01287d917f21f5a53ec5b90452297c53e8cf3041e178c3eb85eb0b7208a453e8025041e2fe43ec4aa794c643f4553510d8ae215dc788850d09f632e2885c5710aee441414551098a7242bc4265107863a431a882c50f03461422881c88b11260f1442b510189d606bc2b8857704ea068c577828b045a067406d8ccd14ee178467950ff8b1e055c22b50fd99e618460488611018d00165a38ae1156629ec04880c70c02179c002804b21df43bc59a50fb86ae2cd287bc3571661439e2a8850e9c93392486f478d90260a4c3c650e58122031a724ce4902ae439c21c90f721ca3c4287bce4902ae439c60888949c9310e405590f701e50e561ca8e4909d143e62c78879019e204a87bc4390b76429c86f4cf7822e33da87ac02d0316059c0c485b900f6021411245578aae143a879c5bb1bb943c60a884c2999333242714ddd9a32022c6ee50ef965200ec86d50e780aa439a876c35f06c22c8a875c15d033308b40cc50e989f21422873c58f087202ac0798155188943962ba90e389363dda590c36f164143861e990d2a1bf163c6224ec994323b245244a158896285286ec9c71d92269250ac44d1429436e2c78628a1b316ec67e50d780fe04b286ac07b01e5434e0aa84c899cb0dbc67250d1849608a2867c06b0451433611b8f369a7f0b5469f50cb85a60bc2864c2d71d6d368e6d18d3084270b0c10950c79b0a377a37bc00f0ded43160188076982b0d7460a4fd99fb20062861c2d520530bcc04482f0838707040e1902909d143061bc8e7a9e3b3ebc78e50bf87da0c2a5fcc4cd0f96395435390bf17f21f5285fd0bf07521f3a5fcc6e317f211343ee50bf899a1f2c72a86a70dc61f2c5fc844b0fb92fe663987dc8e8b2fe43a28b6c97f32fe40dc81b517d52fe65f281bf17f142f616a90bb82a60bba85cc3e5216f16a40678432991f16542498c8ea16b115420850b388f6121c08350b18b7a08926b3c3e51acd1b861ed84cf0642138c1b786e0a15f39842258f42a15b3844241844f215700e42044e0d87ba3832237c46f057928ce29681f305760adc2c080a51466149a04fc09b013e11ca854c48b081d2f862bd8be0976714940fc4bb1976206cc0de8bf897632fac0db8be48ab716b42ad4ab78982022c2614a818b1a32a253fca81156e045c53f4a81822a04445404b9d973a2ec40898bb2a14f021c26450a582fa22ca851c81b02fa1f1284dc01f213536a62c78da8a14305d40fb509f8566342a84ec459020d426e0df8048a133165c2ca88d2a12f120c22a84c8a12300348485095802a00342958332a12709841545091802a0cca847c017002a09cc180508d86f234c2845c47b093211ca844c2370a8d421e23e8bc89b33055c24d8d99098d421606780f0895b124c2565083a0fe3ebc4bb50818076063283fc4d7068614126eac58b1baa15842af86f0a0fb160c2be8430a0f70f0418d90798a8638f42715077863a112c83acf4309d134be69784eca0e71b8c639507186f611c279bc4cf0d4e1acc79b84e4a0df00ec80b4f1f893a3c7a004c22d0011031609d8417018941b6249906b8786328a714c47d1c5141a6292837ea0cf03ec674506586a630ba66fc44d19be31ca831c6e30b5515e62c08579051537666ec85aa9e6f38540bc81e504453ae61648eb8800b0ecc00240c384fe030a727c0751e6d28be2408a2e9b4314ac727477188fa36821d4c4830ee10e9e1d485bd074d188e09880c48097)))) (q (q (q (ReplayFast.packedGroup 6 0x16546ec454d8a9a16fa658c441092632c25e0c3e706f2368c2074b858b5a36423dcc4fb03550e265c3838917091ebe5cf8bc08f5b1eb43d787b897cf0c1c1a241438262050a3d8c85d10a60c8442a47af8f5e1eb418c87b0840f083c1038be68f5b1eb43d74ced806a33b283cc59f0b91392e16c85c89bf30e1c6584cc3807e06e41168cc29bef195c2b384e29927111419e8df918e5145628a8df7054d2db62988f86947f026c0834a3d8636133c7258e5486db149c1b6822694772b0c0dd81b316d9287e00b81f6941b112465a4a058a5a07cc11349eb8786150a4f2d0b30b7d25a62978c5c925b2dac2538b9a91eb0f941f4904a84a314c4128855891d70cb45d3475387ca35e485c8409017602cc1a18f1c851b0fbc1a18432805b00dc01680ee81ef283429d80f7051a225a2e7c53304510a362cb828d11aa0a342e7855f0b121d4c24d8f5312320b0422988e382aa380c2634753851a16544d745cf8b2a165c2e788f5119a25a23a1c4830991173e2cb88d5093639644a4428d8b2a165c2b1855f0b1224b42438483090a1d0c47183c10a8638043618677051a126c3a985cf11d50a362ca8563140a324c14647539ea6396448582c50ea5238e4f5895711c61d2616a8d128e8724b42428483090e165c2af85890e8628f43a447438e86238c1648a1e8e93157c2c48f530e9238041e089e5089628ea3a4c2c905821d2251dc5630abe362c18c886a925b24b4487c49b121d24b6496859512d216542cb88cd11e924b651f892d1a2628ea496c5950b2e41e447a82d7125941e62e3890f921e022c82d4a3f8abe16241608e03146e28f624d8a3b8b2a222251bc1550989287e1e08e00941b28ec2c98a37147e164c2ca8a1f075228342b189bf08963e6451e4a3b8a7a164c44d40f781ee28ea279c33d09e52e3e5c4835d171d2b3e09f8acf1599383626690789a830dbc6a08e0ca1e70c442f350ef88a235e27a5c43f1e9537260bc8dc8a1cb092417b50d9858e417a86bc52d03e6149a812c3791a213f5600c8c57065642a27e8c52b0a6608227d5c5af18d316346344f3f8a663cfa027c165032d0086010835d009d3e561158f949f530d5c0274f958406091217dc3b3069e0bea7a1c4fb0a113b2e17e8dc49d4b06e40274e7189f236da6f4c17503fd370600b83468be3140c1a44469826608bc2f8419786023702003c007032d0136292804d06fe0e0400b846911fa07e227bc3971f7d13d627b84f49b1b01ac0964b9584b2156404381e297132e545c4835718592e561a78353172924d62d689349a4f079c3854cfb85860b1c4124cf7835632ac0f14cb98b5210c249ac5af0b6224d2659c48d0749312e016816503152fe687b8b4097cb033c22b4031806202fa5cec0350b1e3632587c039017d2bfe5948ad1806a436a566c2c91d952b0e5f281c116e92afe2c282af0a4d2ace05281048e8f0b24160874695530d5c1a78b8a954f003c53fc01706691bb609f86ec94fb0f947ca4a57858209841678de8903b0f0c25843fb87b210fc1fd47bb8f762e72374c2c10dd1206e1b7902508bd1bf60d181e08c370f7423045d38ba6186c0c046f9802e005413946118b3e3eaa300c5950bcd17f600a83f3020a34c22f3cf431cbd161e2998c6e85bf02e46d842dd85ba07bc50342dd8032040c7ea429786560dd4693421183e60194048c07f044d00a61658ca8800b001472480ab0052225404882dd11560b7c16d829704210b7e01488951c920014055809110a20b7c44a80ab0c210b7e16e88ab0156095412d80850a1e03a47e88d211d490b762dd8cfa852f16ec09f90d70e750846048858f110e22cc5668a571596114c4558865077e0f1418e8877117e08441268aa68423163c44385bb0b0e15d43ee8feb195a3e246c58491114215ac238837906ce22f41088fe71af502462c78887116616e417b885105ba024414b8453115621941e2831d117e156488682df158a2b0c2e385e701d202b42128357158d179e2b8858f0aea014c06f8629086d0b7e17484a715fe171c5874297961a0ba45664029800a3924014829705ee210c0488fa9111a163c43c85bb10ae0c742f382e9159a2b1422b84c50df20b7c56345e78b1e21e44468857063a0bdc42180911f5216ec5868b0108ae131437c8b0305bf0d5c02a80ac852f001401482f7015616e414b8849052a0a4404887951036033c300885d01da156422988b1078a228a14bc0050052392417b80ab0b7616e414b8f11019e03a487a807b221a2b840968229152633dc568429785ee16e416f855916222b445a38b4d05d2114c41e8297109d0b7e17b858f0c023c842fe85e705be02422fec2f70b1e3c8428385fd107a20342cb91088bfb0bdc2fe46018ae215dc65c80cf039e03a22fec2910b1e3c842fe880e85bf0a4416f8821101e0a4453e881c85bf15c42bb860081232b2c1748b0880530014055823705be0b6c148802901e603a487c809108a610940678cb31036203c5ac85511042188e7298e7081230b7c1488815000a02ac01480e901e60b6c14a8abf0b7615c42bb858f10ae115c2628091050e068c0e68db716b1024605582d7093243646628a7e80530b6c14a8abf1c9215c42bb8053039607440eb802915520a2a014c29105b639242c78f2110361bfc37e880f063a2d345788ad115c22ca406f815d0052) (ReplayFast.packedGroup 6 0x1ce441b466b8966229c17388bb0a7622d445e85a10b9212443358cdf10c119ae43084b3114e326c44188af0fb60ab4426813f0e6e0b9c45d88bd063a37646c88873077e19ac1728d6e9bb322bc64d8883063a22f43ed82ad109a12cc453813f0e6e082475091131add3646297831d027a36c403a80ab04a63b84114867b0cfa05e435386e51e1e139a6b7cfef1419326e45787db055a213425988a7027e1cdc17388bb117a163c2458ca11122165487888610b561b745208d0510e5290635185891caa159c6544a278956117c1de836719651f6e156884d0966229c09f8737117a110c2248c9a85cf12cc4538ef90e3222f425988a705ce220c2248589055a21343ed8a2705c60ba45204a279bb222d438c88bd0966229c173888308921624156884d1d360a4440f81a3144e16ac2ca8891207a20dc1608d9110c1289e45788bd0966229c173888308921b743718f850bb621cc2a383bd115e1c6445e84b3114e0b9c4418449055a35bc6c28f0d1d751f6e38c84b3117a1624156884d0fb6444c5134dd9917a12cc45382e71106112463986dd224a218244ec3d91ab11c6645e84b3114e0b9c44184490abe15a47f08ea11bb216ac05586e50d361c6488d42398472151238cc2ad109a12cc453813d027e1c6439b42e7917a162425988a7055a2134173889107ca114465087371d7604fc44e8873078627bc7f08ca309223ddc75549ef893a11f47348f471aad22761f288bd0b1212cc45384f710c211341e290890abe2902173c8bd0966229c156884d088616542d586e30dca176c34d8edb0e6e27bc43983c3113a12c42a38ea105ce32d24f7c4b3114e22f422185950b561b9434d8edb0e6e22f42d586e50d361b8c2ed84b3114e0ab4426905913dd3b6e25988a7117a110c156884d027e446a6e5c237077a151a44ec8bd0b2a12cc45384430b561b9434d83c3191e12ac44e84911b95311e8178c469d6b133421d855d1c4119ae18c84b3114e0ab442685691fc23a8433583f906ce19dc34a8f9d0962124409f8e7b0e6d3a3e2988d1a93df12c462a813d05be1f6a31ec58704110ab645e863d055a22442ca84b3114e110c74788bb13de16aa6e3c5ab1b7b448c371463d8966229c7478ef911750ab675a88bd22423b6c39b84b3224e169488082ad113a18f4889911d196918f625988a70a6601d468d888307b6356488f42ad917a3b6c39b9121091a12cc7f683ed093a11cc41b85c91cb203d4166881f1b8e098436e863d21260ab46de9112a24f3a3c29f51259ca622ba890c873224222f2891c5db13d5448688f86e30bb63a3c45d84b313d6229a88fc5ab223b165c861881e9db73b6c8808d6f1d1e22ec25988a710c20f1434a86dd0956124472c881f1b8e22f276dc10f1db542ee169824f2175446e77c84b09d1f22bc75a8e8f1d42445e169825b05e13a3e45e9117112216547478cb4a22f22f47479101222d36f60f28dbca20316847f091011d4144664579117a0be1b74639853b116944562c98cb49d6b44544304e8f8966444c75a911705a63a3a88bc4b3222605246a351158966229c22688bc9cff39fc3a650f1896623f48895089862222bc82eccb50b56159c732505989663be4453505781ea11da75bc1a502ed35be82f88ae896712cc45e4d499cfe3b62259cd6f1d363adc0a580550966220c22a8799817203ca259c7991d6e35bc74d849900aa052c259889d093622441ee85951fc2162421f8d63195202ac36e8d4901e53ec622a8d4c9d6f35bc4268291103e168c3cc84991d6e1e6424c889d0e6e126c44883dd0b2a124441b80fb08c21a2443086df1e693bc62d18eb79f6a09a416b8ef09adf12cc3cc8499113a126c44883dd1fc216242488d6f0e6e3a6488288369d3303ec2e84d6f829635bc17b82d504aa3a62259c4b31f62052c75b8fcd05ee20dc12782c30fb53ade4268e9b05820a4441b881f05ae3adc29f4fb19d763b6e8828e8e9a0f34346834e73869e38626f0c48721e1338e84482f68f3322f43cc8ce30f32165421c845510c2220c2d58e730db91e6655b8483090e11ec4418fe1113a16340aa84c70f323aec2598e0311751e6639b8e59103e1e6416682d3106e3a3c1308de08f3341e482c44b3917a3b6c2598799156d3b6e21c853b116a3ec4439886108a6115445e889111063b6c7fe416b8b1605aa7e0c349187505ae266816b1ca93ec62598f7582aa12d23ccc79910c2120c243848508f6220c75d8873113a112c82e47998966396440f82931c4a1e6273fc55d09c530de2418e7e896b12147ba44b387a612cc8708439117a124424c849b0a76227444888b507ba3f02259c8bd0922120c243848508f612cc25a88830e6e21cc44e83db0936224421f8c370dba19dc343874d07f63ec482b84609f8330dc7e088609ce719dc76c88ae986f126c7398890971f2e3c61b51138fb60b0c165883704121cda888c03b14fe0632887c32f066a00d463d4e118b1616344d245f38112156227bc4890811016602c85f2885f0f9c708844f092e348c17f84f7085e0354263510d8df20c1a885c1ad03b1442603d80e8a20f04446564c6f8a5631ba882c2d320513de624e8f78a20312747e150fd8b62098431250fb893a11fc72e50f9893a0fb46b643c987660f2287bc44318c540e6188860093cf122c09649aba07226ac18d89e69b47)) (q (ReplayFast.packedGroup 6 0x269c2c985bf15762cec58d845d05420a6c5d14b1d8a5a2bf61908ae3965216fa569c5091c22010448e89d50b7e2aec59d8b2916360e1c14d8e00956b2ad42dc852d214216842cf8abe958330cc615845b179d2afe432885510be1ec442e86e910ad2ad619785bf0b8e14f42848b3b15762d44594845b137a1fe44d04a0f83e63a0c86b49e58116023456046119ada43042bf8304894f11fc63b43098d864002182c47f06f2409484f8474808301048a9415f935a283c4eb404182be010473c8305093a267c29c89e4860b0c142dd85bd02be010473c91490a7a129c21c899f07da168473485c91b3a0d1c1848abe894f14e4308430582be010473c84a70872267c1f6849d1cd211c4182853d068d129e0af80411cf2129c24e845714b2367c4f2c04102be115c29e8ab4894f14e40af80411cf2279429e8509156a2d4c22b85a121f2395c72e83d501ba2d2456984a71fb52ad62848b4e8c23057c29e80410a122d3c22b85a1229e1722290cb9f20e20062119c47b093215fc290847082bf39e424c853d22923d4c23d8ebf0a7214248a78b531a26034c1a58ab5166e106442b41399cf63d0428f8e8a808321944f2883d10ba39e48a983e708fa010420783111b1210e40af885f09aa04e20afc5671cca31ca09cd1491cf20f9c2c7859f0b0a09a47d040778a021612020ce7908fa0f9c2c7914901760164020849d08a2421c73488911a023674137861080b311f424c8455156d010673c847d07ce454c8aa84771cf2454c85c80bb229204041f3858f0b5a455486b91570b0a09bc13482b1056a33d429c902507aa14f403b818d0a1206b455a8b4915c62bf454a8b1d167a010409c83b102be08cc1058058a2af39e48aa85c11121455673c80bb22920dec5c18fcf03ea453c15b51538b5a0ab2331c499156d17962f28662a0d30fcc834515182aa414a8a7d14f22920b5c726514f93ca20f2652d051194a16d273cc5af10b127968829148809b3f0c2b8857b05a641e47408e79020611ec23889e508d614bc02643f587ea041266fc5a1093a263466f853d1cad453616a8ddaa297126426151498b62209a82cc47f1a1103f607e90588ba30b242e84c6b8b5e31aa5aac32b09ed0e261c48b549dbf134c76f5147862231f20d8c1b114c945166cf8208a2870d4c5ec5141863a35262668d489b0711f46c1513f87660cfa89ec5af0cad44ee03a85cea2730b046c84f4d8b1a3d325ddc27d04f62eea5dfcbbf17f544de21f874ca26b07d415e50038072400a6b8c52d1ae235d2899c58b1e0544c63eb82cb0e6544be1f38756872b0c6c1ca512d84aa431a832c6b5172e419461c512b849e431a894c2c3058a1c7a5c8d0a10a4d2aa618d90748d6b1ad45548b90a21336e4884512782f23752892c7b71ced448e2458410a1ef163c79c840310c1310e29c820897c7163c4cf8b4c842718b410944a997c612a46214125824a08240864fd9986230ec1a78c40989707fc11241c7838e312a3bdc5a908661dec2c18fd8a01b315c2074fd9a01a3f625e3cb83081902a608480a89743165487b4b9f87ea0fcc00c47af973e1ebc5d0838d178d44862d78f02a23f10fc88a4e9d8e4e3a747cb81f31f661c8c1488516a23b20fc164872aa2370b1439d511980aa444e0aa808ea20307cc30c50f187ea02a2559c2b1156500261ab8008a18f054c17b50b989b613745c14ffb99223fec6b650ad85a60ada844c11911211fbe22584490fdd2ee609a813b177141fe83f908917bd01060208043177542262518a16977f09fc5df507f894a285a82cc0b10249411e1f68430a05f16f43f34d5f9abe3ae27d6c4cd1ca93e760f884dd208d3dde2d184990b913d6e2488f5b071d3d5602a81d89e3b067c0ef482f8b5e16c44174f0f8b164152786c3c510c918c674c8563196917361e18546804b009431885cc9e130f948778451115e2e0c17e84089df316247b14ee1878a2b3276dc5a10936392a755c015002202fa737c3470ef5190e32190929bf300ec3144dd98306061400c4c8999122c3a6d2c3e51b4d364616790929ae73d5441f4d5791461ccc09f8848931b0fb424e8bc90b4234a4218477f949e26343bf48f991f211c269bce5719bf108c6948da4998f03d46b94ca787da127484385a1112234a421b8e570a7a3d1a64dc57d0aee160c6f44c27903211344074b8f971e1cc2612c10508ed2e3e1628830971302940854b8789260f0c6a04b83816602ec00c4a7d81963c7231ecc6f0c7922ee2c78a7c852f11f414b45fd86ea17f245ac4891a6d22be22890b8914f169483f40f9890a03e2448c47d1aad220e1f290ac8d9b16343664393858e0e4a439c26b1f59218601b8ca68bff121426440078bfe18840038cc68bef010409c85f6909b00dc0c64837806a0bfc1ce83328fb711b41c147398af639ba39bc73717120d641aa8351170d1cde39b873906be0d6c5c64739984a0d845c14737971e309a374c4cd087e39fa346c5b10dd119ae1908449218d0b9e2c4844905cd12ce2c48657196a199c2b08e5488bf11347ce86950d2e1a8c36f8f0f1ca90b9e1ed86d51f121a346fc845e855b22f425988a7055a224422185950b560b9c45d88610dc61ab4457853b1e1222d2156c8bd055a213433588610522207c39b82d71d4222f425988a7089a0b9c88c88ba8e6f22f4156884d0582) (ReplayFast.packedGroup 6 0x8e20c0c3db0082164c633826504be0a5421c859300821b4c35685a304ea13bc0c882870b8e06047828239890a2ada0c0c6d30bb608e48048e6b17aa0602109c213053a0a9429e894e854b0a4429e89dc853b14f446d421387b60104266821304c2166c7958c668427010446388e10582164c5068cb511ae10fc76d88d282172534085853d13a1042e4ea89d70b2624741608041141a32d470089c7087210fc1de84851a3226ca062c2130d55002e0058852814f0b0c80e400b814e0a9414e853b10ba002c4d089c50ff226fc2c986e90cd626bc4dd849b07a6056422984c6801721747088539018a26b44d385931352133c1b787130e2a0b6c14d83f707020c5419286b90d7a199c34e866d1b5613b4277815d02160f741f1800b0cb2096c19f913f07760e4467280fb0eb60f8460d8fba82170104085881a818b0c2c06289e086170f6c190829b064201044ec84cd0b261ba4664866b136e09844e5874911b90a7615280a71c220a744de89a10ff2252416085391ec62702173c4491add0a7615280a705ce0c2c42a853b0642384414e82c106420a6c0208f0313b10c2e29c80a685cf0a940538e11008226944eb894d07b60b0429c89d306de3ca429d89d10b26134c3678efc854b029c48e8915123214e406289208547093c66a410b8d4a12441308e5911a1029e4298855014e217408589c3018a277a085ce11014e042c42e8321054627144e08f631cbe0b0416286a90d4625243af867d0d86430c7a588d5135e165c33589bb09360a82151c0a710ba0c8414d82ac85433b3c3fd429fa052171c2438ab6853b254414dc36f1b2d042e490891d123203161b783211b2d029e29e885310aa0a6c4138509198a03d4197885d06422ca45e2829d053e26fc4ee80c51c42132c2b0866b1392121c0858b89014e3cc455f429f864203d4020876d13260a7c0628948853b33141908bc501ea0a8414e80a702190a861908b2901ea010414f89bf13ba0f6c0628e210ac219ac4e482a11b1610e421f8ddd13690a8616185bf0a5a1fca14fc32101ea1db435386e3018a27143748c73089226bc21c8d9913750316354867d0d421a141ed8d3316c611841fe8369082e04ec06286050c8e12544c384a107aa30ba14ec041053a26fc4ee894f07b60b046c58c69087210fc2488e2713690a76020876d13261a84354895512921a1433e86e907b611845b1894708721244713429b8a7a214c42a829d0a120a7c1eb832f1c220a6c1518321179e0c2c15289c305422ad456042a38af601044eb89d10b261da488f9115141a26cc21c89c70936366421a8e4a85370a74284829f0aea0f5c1978e1105ce0c841518bcf0a3a010414d89dd1b1610fc22489b51bca272228ec0410a3a44cc4a7451d8082264c6c589bf13ba10fc22480fb136a2724511876485cf34d43f842a38a1238441618f2b0b7e14b43f887f306420a6e14d8bce853f0cbc48e891512320c8448d830b15810a7629e8853053e2154284832f1c220104151836719061fb41908bcf0a3a147c1ed83210fd603ec173829b05391fb67088041137a24744eb89d107b61da488a911f18d610e44d984911ad11da64e889d513ae0b143b18487138e11246de8c72854714241978e1105460c845e782a51386147e49189e313b603ec2c987690cd6121c4e642a586420104152851d923227144df8593226619ac16289bb090e1d7a152c321179e30ac1ed8ac108b6246c07d82a505360b9e3b2848707aa27241e18c2e85370104266876d22660a6c35042a58642010414e89dd0eca253c24382c105ce272214ec0410eda264c35382a520e6255214dc041053a0a6c2eb8c230b26166c16a88e0854b2584243874e8547142402089bd123a275c4e882a3129a0a942438763058a445488f84391b3226ca152c9d507aa271c1e18449187e2f44639845b0dca1a6c74242a38b2601041609115223e283421c89b30522271c87188d8853f214c29e82a319060cbc0208509054a24644de89a1137e1fe45e79133053e149460742a590aa147c284832f1c2201041ed851d1246278c4ed89d51356164c2668bcf181e0a94664451d87b6147c2848367065e3844020885d06422f3c60787eb053e1b5c28e89c90daa3e24635866d08723d6a3f5c321124a247c48d86e90eda245c35485a1206e10b228fc51f10aa14241978afd10b91f8e16182c10fc5117612a8cbe8547117429e80411bfa0a8c4ce8913131e1fac4cc82c30b2632d45068439087e26546ee8990854737f429e832f00821fb428487f110aa0c846078ac1179e246c1518ab58b8e308a48dc321124a247c2c9866b0dd2246c24d89168fe3010448e89a50fe2275c4e882c30b26447c88a8a0d136610e46ee89c693270b04899451d808244ca22ecab50a7a010422e851d133a244c4c787eb1332164c1618cb5141a10fc4ca8d131321147655a845d0a391fb648c89bd134226fc3f687f9058644ca28ec53d065e14244c988550642147457142a18082248c4f189db0542164c2668cc89327010448e89a50fe2275c4e882c30b26447c50689b31a26271a22ec52d0a7a1424708804108ba264c4ce8913131e265c4cc83db0b2613342df8abb19962c6a22ec53d0a120cbc020845d123226f44d089bf0ff2308c5e7829b22651176296853d0a120cbc569852d0a7a010458e8915135a))) (q (q (ReplayFast.packedGroup 6 0x267c0f686050e9326e43ac89468c0b21940f686f2864b115c4cf8e11064a1d2430286c90eb31d743a7c2c90cc51d2602089d5129a271c3b189970e2704fc164820c83db215c154851f0016267c43283d91fa2165433185ab107a32740f6885a8a3f21744cf851e864b0f5419789e3133a057c19289ce85530aa438988568e2b12646b6471390ca1bce2ca843f107a010439482c919691b2621f851e8acb38444aa815f13c21dac1648f628553217400582a9092a15d42dc83cf0fce10e42b281fd00ea193c4bc4565879e052c65b806d1a5a0eac1bb86f2892b31dc63787d28553002c15484990202193c73d90691d110aa642b885d055212542df851f087210fc8178ab7138a26740af89e1077a12446a0451f90a61184432449587020cbc005814f092a10fc4e2899d02be2c844f0449587b20cbc08781fd0402363403580ab092a368c0af449595122c9407286c914d90aa629e8abe82a305e480d414d8932422c72d84748017215400582a908fe05440a6874900160544154814d0a3e1254413886510b6215c7978564829b147c0a882a90a5e002c23f87131e3e14ec1ba8d9d07a205340368cb71cd21bcc096471380160aa40a8851f06d212544138e11133e219414e80410cae1b7c6398715067d147e00582a908fe0544389851f0e93127429d86ce8a3f002c0a882a90a3e3cac3a4471380160aa40a88f2b0a3e1c4c3a4c74910c91c4e1f685a1093a3c7c29d8d9d0e251d2642d871590ae159602085951419147e24c8f74855321540a882a90877096c86342a982a2209c005843b0a3e21742b286e90a760aa21c8cc7307210aa60208e110cae1b7c3a48715055225823a4ce1102be3d8c4f042a985521c56639899908ca2722374c2c1058a1d3a367c5a11a6e263221dc8270016159436786e908760fb42d0871488771f8c4cf87b108751ba600581510aca1b3c24085310b7e15d42b886e90e2b127478f8f470e2735fc72546e9865e267c22b87b116491b3e0a8800b0d7b12642e245658a72054221dc0411b160f6442b42a7899a166444f42039a1611d20a8c86502a2218a0f6c0751ab105460a8885d104e002c0f68203054e124424e899f0cc6215442d90c3213216ac36e86e51b0a1a6c18884ab077a3cbc1a0829c854f311472c82a708fe010465a86630b2e0fb487c8471120a2372153c855054e165c40742a790b616ac797829d0a660a9a101c1ed00160544413843b040612742b2849d0cc70104323ccb50b2a215a2b2c2c10fc60b144a2894b128e14cc3a783d90b2a01d46ac85aa88772584154c2910c8d080e0f6800b02a238441018826854f01d436e8d590d4636142b5831109ca0d040bc808d0451080e1018439133e16847bc8e4a84073cac23f83e30b2215942ca85c9059a01043758cdd055203d45e4885683db002c0a8849901f22154005815108fe07b421c866283db002c41381511e56217423f8e110082126437586d31baa32d466e85db0ac616442b28d630b920b342a282a9054e08ac0de80f5040607b4482847482a3215421d832f02a20f5435e899d13c6057c4e783c3225a143c61746bd82a210ec42e88271c22010423c844920661af47b191331e0e14f44e446bd88920b0c16287ef05461d8223cc46110a5054621d800b093205444f18e5911be0a4c89687b282a3002c21d86590872126472c885d1c22054423c899d02be01046c586570ad6199c71044798082195c65a866708f1196623d866288f315842cb8e21119d0546005843b10ba209c162886508f612640a88439087e37746f0875c82a3126472c8461119e1d642cb81511cfa16ac1de86e30bb6338a230c32108c2042a21dc85510ba147c302843b1336278c4e68f0508c910ee41382c10016384402086570dd619e466e8659133a057c4e786d7078610ec1b389b91e3e0fb424e876b08f22b3407a8d910c8d19660208e110cae199c1488647196a15843d884e28c8f10e44cf8f7911d918164a1895512c211944a5451f801621747088f2b0a3e010432b866708f6214c3318e210872158465a451f904e3844020815f12aa264c32b89dd0cce14f472f89e08a3b1b0c4f544ed85d2207224ac49902ae12d2232c3210cd611862b085631c3a138a192c3c31859042e7c28dde80170c94005810b0a5e0f4412d81530ab214ec6b0850c87fb1234036901e87c7010465a43e182a6351a192c32510a90e46020853b0fe6349c4ec433f8a762722192c33f02163cac622832486d3094c89d8e4102ce14e40ff412b80ea393c095836708c90cfe005810b1e560c9424283cd0872434a192c04110ca2a0436e8c73062b14ec42f42a5879a14bc03a8f3f0a72336214ec2c30f9503160628dec821721544328e110016042c14e886300821b4c2ed82a506170b5471f42a58082203c2cb8a0d196a216c21c843f090a377442b429d8216209c42c82c50586002c1ed87cb0e5214cc03a8f2510b631146ac85ab0b2e40a416a880e8217042c42a42658a6601d4113410b821620f2109c5db219a1512085c863104e0b04708800b0216217410985330082384480487ca84270b0402086d30bb640242a28237055a3cdc3e5410b821621620c0c29111bd042e708800b0216060429e885e8303209c1098f2b10ca010436986a70eda0c9c6d584cd19521b7463984390302356c4b082398936) (ReplayFast.packedGroup 6 0x1d3a015c85d0b120c5410f8041104e0c2c29c8e590a76124431d854d053a03ec37586d31d321a1466e86a70ad615b423182ab00b600ac63282ac805715ac37d87f50fe607ac672876d065200ac272454d843e0c5431d853900820a742a6871f1a4e1d9a2a6c21f05aa002c2c7848b0a9a0bc231dc2d50a7614c469f8d450a1a17ce04585f286170c54185880e8c1b14ec286456f862a15bc0058859093230da2b7c21f062a060442e8749104e002c2c7821f090623f489483a921321f2c407860d0e5218ec07d82610b1201042b782ac8c770f7442b460d8a72087a2b7c4cf03ce15ba0c0c2d50301181612d90bc862b219418a883c87c73a3c3024315862a162402083e30ec60b5c1348f531aee216c248849f0eb6147c77687288c0b163c245914487c7087c0058391890611548704315907a2174005821f0c7616242c780410c1a18143e5882707c61ca418a802908fa3e1c36e8d9f0a5e329c3ad839087c7328442b875b0b2a0f8a302c00b09060ea430286628c1b2174005821f0c7614c474787590e52209c7c383158082162442d8ca90dba1b4c35385b70c1a0c5442c8c730eda1bb43ae8439062202ac6be47598016087c74784830752198e22a811f0b121ca43ef88268c771d64747863a8adf3b342b742ef84aa0bba10fc86310ca198c10f830b852644b43c4421f8cc6217410f80410b161b4c2ed830b101d087e331821f1e5e4414413474f85261e22349c6a10d263852374c2371be5198e41e88630fde087c28f8f270cc61ba400580410ec609a416b8d7710ca1fc43ad874e8fe3120c70081551ce91fbe10f87288cc7198c41e474787ca3b52331c86510c6002c10f86e90e5221743f7858b0c7601043b1885b027e198c6b38747092212247f48ca28cc7002c10f86e910ba1fbc3ad86628fdf047c41387290752120c2c587df8082216442b80fb07ba17442488ab68ea716f411447478b1e1d4c4ae411f89060f9c6c4908b0932047a374c83d0872087c005872908a21d3c4324663843e18ec33146cf91d60062323c49d0d9d18ee3a386e9120d0e2e0c18c4a843f087c3238fcd0292191a1c4c38907160e1c1c68b56843f191c005821f074702e4245858f0b7e0e8c24583e707d6052408681268747122c85483a30c75087e323800b0916163c2df821f0a6a02e42458149025a1f7c03f85c305e91f7e2458149024e41042458149025a163c2df90a90dee425401a850100fe161417a82d504e5087e00580b90c8e002c245858f0b7e0524096821f05ed1876046861c8ebf093c30e46bf88863212323c00b0ebe191c3ef87eb04121dac65080b909161fbc4aa89470d7e252c4a48595092616ac79686dd027a1a1c64547ef8fbe002c3f58ca1193a1d72323c863107a1f7c00587eb091602e465080410c8e10e46a68d8922460fa419980351e4e3274096813d0eb626744e789b920da27123f6c4931945191e3ef800b1942327432347eb81721f9e245814b08aa04b43f1c08109911f7e431800b01721f7c0a38db08fbf002c3af87b1017232842c787b30fbe10e46a691230af6160c1f583e906221bdc1998197006a28143ad899d139e27144dc8b8713c11f7e432800b19421ec442d88571fd2323c42c47b3891604047038d711ac91ec605c848b029636323b5c3791c0d1da66e583408ecb423c19947639c9a20f23b0cd5d1fa91d7e0058ca11e561d243aec04110ca215c3ad8c848c8f010432388648eb73f9442d40918122088a3acc7e3120e0b1c3ef47498c0a002a39fc57f11e91c260ed808503bd053e3fd814f0d930204696460589163ec405c84550296130c1b581268303096c67c400b801644140c0456585961f2a19fcd25020e09c429142a585a6388a026c4990099060642a883d054a3114432800b030215941528e110c0a0cfc2978fed091a0f440368cb707560bfc29c83828c0b181442e433f8a3e0cfa302c85b08ca214a19fc0410cae32a436f8695052231cc3028491067e414429d87648c0b14ec7a988da8acb0a940058e110aca181443245659c9a127e16b8f53084e127a152c83d10ca0604708800b10ba0a942b283cd090a1c24302c51f008232a436e8857207610fc6398e4d2192217a2b2c51f0082195c33c88531e96215c24d84530a7610d47264479887e165408542a590ba0604005848702960a9482d853b157d0aa616b8d12854b1af415285390fa506060c0885483db136c8084181907a21940c081ed001638441548c450082195c36f86c8855311e428f418183021214154451f85921ca20c0c1ed0936147c32c8181129a254c4a1894906420a6c4a8853d129e1cfc70641818a3e11e40f680410302275c0af876b0aca0b2429e913313b90606005849b1ea638440c0849b1ea6010430282c911c51cfe1de86f382aa131a302c2910e7d147e22981ec88f3219428f8487188a147c42e848d08f1147e41e88650552311442e82a90a3e07b400580410c0a32d42c9885f1c9a432481d460580163f447f686050fa601d442d885907b63564364cc731c9a40ec6e8885e8c0b32740f98fb31c99147e154885d10ca311423c432584d20b5c6bb42a9921e07b602081ed0552147c4cf832508fe1d2430289550ed6273c4e282c9150204fc34a84ac8c0b1bcc3a4451f90ae07b4242885d0d922192154c1ed091a121c28f41ed8552)) (q (ReplayFast.packedGroup 6 0x264c3b147b39fb626dc78d87b3031e16b44de8fa3196a0c442ca89f7102926f63d984890b1e31dc39249bb937a20323d9c5ad031e16244e487b3137a272a3d9c7b31fb63d5c78d84651e411ece4e4818f0b5a162465080b913763a3c3d986570dbe20547ef8c4d0b551ece160881510322044410880b0f660f0c4d78816937716b42c489bb13971b4c3538f571e3631e43b149c9831e20324d4c3c318a9263636e86df0d4626a2335c47b2295063e6388291031d176623f898c853b0c444e5418f8bb2063c14e866b04722722335c5d9031e1234511818f19420a742d685970e4a19aa4a2c1471b190a762ec818f13c20a7411cc45304710a762cb894513b23b144ed845107ca1224205891d053a27524fbc45107ca13da4f0c18f0b2e32847908f6b13bf42bc3b149c99f2e25164e4859708a20f942448409062225124edcec1215e15b24e4c5ad0b2e19aa14ec48907ca10241888597053a25167ed8f6b0ec611342f3466b93923f6a07ec075091a14bc1b482530cd6051c1e88e41006603f40b389c08bb30a447c785d90b2e3dac4a28f2108961d8a4a2c5e702160c6c4a245d98bb20ea40c745d98bb23f6c4dbc44d0ec525ae7ed84491e4119ae12990ce8bb317642cb8fdb1ed63c843358f568bb3165c2ec818f1942165c2d586dd0d4626da0c7c291031d254e434844510a51fd68288cc71d711c064a98879088621f22ebc4450015174e05c89d517050c7e1888d82862724842c2426389a6324a0c7c597031e3dac79090af1079063e7b587010e06210c0c78727052625ac24184550b5a165c2c48763088a180463185ab06220c6c18f83130dba1b6c2048f8f0d461fd42eb815b04c60ca42e945d78b5a133c2718d930bad2766376875492d7063c2cb896b0ec61c9c7b585890b561b744ed87c90dc61a8c63c89d91f1e3aa4299821293b716b401449d98b561b7435185ad18f239841948f8f1e421f242448f92936f15b44db8ec293ab09bc0f789d3947e0af20c7c18f0b2e210c41e8f6b088a42bc79080b908aa43cc89149d18636179a4e6ce632245272e0bc876893932834790418f92d6165c0c785d98b561b742d685d88a33124c51341fd87ce3d7a0c7c5970b561b740c786a31ed6133c6318e5f02f20c440fe85190ec631e47c749c786223e8a398c2c90e612716044913a93870efc43a42a189320a824e0c341202e3cfa4dfc78702fa1f223b4c769227526f6164872293770b1c3e249b99cd2367448349b798f244724dac3c513ed07f60fe8f6a936339cc2a147258e4a3e5a3a7c4550e9d11962248464892b123424a49af8886323a490c57d12411c662d68718935b0abc64d48b587d222d24d5c5b11d3126a62c58df6934f16bc65849a58b52420a385c5ad0e15268623f8bc0842314b41084601888a18024cdc4531b3126666c088b8932b166476f41fd83fa250a28cc2650a32393a268c31309a2138a4c9d0af0ac63e624c8c44b0015263e2988da8930f112c22288e892f314cc03790d091ab0dfc46a49218b06248484543318b0a0c04201833080e301c401e4935888a40e208fc11f12692586149882092ab1f3c16388408e4b08244a141a183421c9246fc8df109123162d885ad11891f1e24d84c68e4b07bc0bb471d8f8e1c74161872492a711244d8495182ae03ca4a7d12f0579252e67b81e08f5716c42d687aa9293165c7c148f78b2623da4a3c83305861f5a4a1ccfb206a1f223e3c2cb058a1f1a47bc5950b2e23da47cc47b11f124ee03e8224924b23546c449238a663472490c4991566172219fc59f05a63f14026833f1f85247e2458ca1017205240969109024d1d1e2c78746923b11441f2848916aa246e5c190ee8d93052c364902e8e53126c07c45658aca1ca21fcc56907f123e62bf849911f124662ca8593111d245e125891580aa078a489c24f19f100ce019803702590fc60a3812c81a30fc40684907893a34aa482cb9f08e1238e62b88e291eb055c6cd48ed81ae1ce2471cb8311c903462d480d091c304fc7b442518116094246fc2c110652376126806491b711ec2df48d984a6156231dc5b10c75235e04380f08e8711540ab874291ab0f9c23e8c25013611da469cc570b0923462c783e70b09233e3c48018918f163c62b8ffe913f03741454857858220aa42ac5b90ab1206e3c48d008ff312243fa840b08120cac5c147f589120fa462b8b83065a10423f9c4d90afe135c5c1840a8fe311fc508847100d22e7a3f7d0b31a9d079e11181e704491f7e1d28ced07551e660a380b701d11d8644187608f1342ac20547679106113c3b0c3331b491d7606e84c48eb70b24776475981721d8237dc3e70df51d3e0a587988e9309b4826442785ae109a38fc0ff21e11bee2c78d4b0ddd1bb616488488cc712446b3463b8b5a24ea302c2cd0a2915be24483a48adb147c41e454d85922a02231d1471b4d0fbe1f78ed4885f113c6d243298596417a185c497208d0aae03a848d02510a766c3842e843f092465f412b891a04aa0f5c22502d2079e019818a8057162c6fa400b90ca0c540059117043d002e18a821f0c0a00ac2b7885d0b12002c02081eb021e0a742b288270dd6337440782610f9621641f3847d06160ab426781e71af60aac1b39056861701042cb8cdf0eb632d214ec21f00162db442c41eb843e0c5440787291ff2) (ReplayFast.packedGroup 6 0x11842cb8c1b0e81159662585651bbd1b1e3638cd9133614f46b5896099b310ec442887516af254c00546c79b5e10ec5ab8cbf046e20ac4a48cd90d8d26c64d88c7910e133664cd8d6a925316ac65a86dd0b5e16c44998e5112512d5e21d850900aa09540f141a183060682140c3e716ad07f623e81fc81a30054068400983720022003c281000d10de26c84369927163c7e94b5587d22d522e8c5af0ba126ae2c59120854f162c1534611858a26aa1d9c5c70c2100261d98008939335cc43b4235892241fa003c235000d1eae2ca8c928f4b27241bf47a18b5e16c43d587a50f4214b47c34ccb999621d23eac1f314663a023e6c7d50f9a11943e74ccb915211944424cc99fe20ab2663c23d0b99331618d800a8acb308c7288564872b017c1ca45dd889617725f2c13d17c9323e81d895388960c641fc4905a02e241242ccfe1196a3bc4763411f91aa047c76389190b12323c36986b30bb60ab470f885912a5323e08f8c8e85bb0b5c16e8ef099632e0c6c14ca787ca11445e34c9d8906257264dce9b0b5a322c647cec71969322e2d182d7224a3eca1fcc58907f21b742d5855f1fdd0fe633b83f898f7454c65a4c719f2e32d2634c0cf08a603ba492c7cf0e9a1f4246ac9251b121dc417f88d498cf122c00680bd1e9d31762458fb897cb03cc5f280e8886f09ac75b43ef87de00642c18343086d2e260728b88989b31d485b4c29893a396260fc2d51225230e2d785b11185258638c8cb51fbe266c60f482b92c21e6a396c72d20aa20aa50dcc290b5e20bc43d8a1b1aa1312e2b2844b1845312680580188f273bcc3c94c37a0620a4c61347c585261f12616c293102130ae29c82ac90b71f2c22687d4905b0f047f4885a904f209c222882c985310e40ab866a98471f3c165872c983f162465a8ca90b2e204428e881890c722a422688628237046c4364c1d90be1134452485997862164721885e98370b2c3e64c179a7211347f246bb8d7638123d3c0d301dd03b604180ec87f30fe465444ff8f6e024227ac4f509fd04360868ff286db07c41b645518aa21e9a609cc130b0930561e78bd700fa17fa609c17718ad24062288d7c8f53002c1a389008eaf1d5c75984308f4f153c04746938d2637b23d1c1691a3d1e863d187a90f4e11943d04c0f878a3dfa464c16b0015230646490671181240e60788fb0b32240a607c59b0b3a28c2603ca490eee04fc4c14c0398ae2392600c49318d52ffe4dd853d13a92ff61e289a697af0f3c63d4bd5863a002a4dac3c11369057e4f4815e8dcf162c373493986de373a3a5c90d127204fc3a54bcf84b20f4c88c490b8b5e16c44854911865e002c4cf845707aa24423f1c07d0fc525062d885ad1281201e4038fa3100527f62d586dd0d4613a46318dab13f910d624d845308692f06480800a97370a2c06b81de96e302240ec4a298b2a164c5144715899607da323c08107490c1623e8646846712641198715060a3652290c49908f62dc42904a4d8a5631724f9c52b1a391df64c5877d1736357c52648f193e623c41ae9142973f0c443b441a189b206825cdc98b05921df250ecbd717ba0d745b44911943a27a461647e192221f825ccc55f20b92e3606980e8943f014c0ec491185860b1c48847e18fc20b043f4476189b6287c3b04b8980f641225c3c05501e52df639b81d516e5285686e8a151d912dee02a815501e12dce7ec8b73185e0d546144b7386b60d4461c4b1b9636078a50cc67b0cfa1a9c37285ab0ac2138a4f4c9e916e628625bcc055129507de0fb8d1096e70c6418e89fa93d30c6c18e89e8933b31244ce4b7188f63afa5b7c4cd0de3162c3784b57802a11f41bd8c24926f16bc2d88936926716bc2d889328ec30ddc688444f983e06dc601442f889e10bc17e876096a7078c27e81d8956b2ad421b4ac19892280c1df8a4e956b03642164a3f958228fa057c0af156a0d7c1b08c12956b2dec1ad8b78815f2ad45be4093812602ba10bc2cb00be085a480c901209d0fbe77a83ef00310eee1dd83b5171922ee26a88ba939f273c5a9835f06b62e5a5a9cb8b06c230ba5a7c3a51b3a419259ecb7d183a0d5c60b49cf986231041ae8b98933b278c4ce83c3139d2c86245848d065d2c766878332963713ec0ec425184a2351a57ec48907592b4e39b800a95832b045b8835f17f92b061b0835b16dd28766248a03143a3b745274abf8a6e1432506cb9b0376301a27fc4ff14192aee01c8334956b305460e4a3f96e62ffc1ae8c0094470d2c1874a1391ee32d225ec4bd079e14d2506d0650015277e7228dec92df0f144ef490192de2402062c17d0189053623d814c93c30efc50149dfa026151a3fbc58b0fed276e18e90191db127662c686d30d4e0c74271856b1b15275623d89bd0932272e101837f029a272600a8104937b0b5c7bb49bb879e45420fec3e703fa0bfc23b49b784d217f47d7496b9b7e374c7ff47b3920e2f241ba80ff0031098e2ca82628ec716c46c7418f98e23c6c3b18f210f66063c2c489b71eae26f44b587b308a612140c78a13137526f640a859513bd26de78d832120423e8c35489bb0cfa052c2438f4b126b416c40a47639e36063c3d98935137616b42c48fa319520c4436e842f102a16542d584450ec524d622a8ca10172205489189350ec525ae3fb87628f671ecc790896b1e36))))) (q (q (q (ReplayFast.packedGroup 6 0x46c2b688c519b232d47ef88c5023611fc483836700163dc44ec88ee8adb336487c853d142616c440542a5854a046c242856d02ae002c22289348adb046c2b68691879e1d0a2b6c56d103e1a444618cd9023612140ab800b20b632d43fb859511d115b608d86c713e61ca42b646c799b21a4446181570236121482d853d14251a4608d849901f1181e295848913ee35e448e90b903060db2300c72d1ca2002a2d9c71d04ed15b64c3800a8a433b3c648451f80de28121d9c8cb11821cf21cac1f5140d0c563e587cf063a2492165c48907ce0de44d08c250622004c38a84e284ef162c4178ca884af0de41d98a0e8237095c7ab825704ee20442cb82a902f2046c12b82770a7a0b2a08dc2ad0236318a165c871099a21b44088597055205e47c8885284ef095c4088597055205e46d7886720ee214a12bc25705220b6c0c7827705963f6c3e2880e8597095c14882db031e09dc40782db12a61e1479083a90ac909de16d82c91d39095e12b82a902f220342cb82771fb60b2c28f8ea8859720342cb8315204509de12b880d0b2e3d640c782cb055205e41ca8f611d8e06140c1852d0a7a14846d48d811e2a3b042668dab07b61a842d9869104ee13ba1cac2571eb2063c1548179072a06140c1853d1b02133437885af0b623c5c2908824872b0b2c12b82c50552063c7b387c900be14f40bc8d81099a1bc42848a94858b14e40c7425785960e541628257220a3b9a12bc395058a15b4154817904ae323412490cb171e20e440585970a3f30b46e3425784ae432c5c7871d1016147c2cb8835062b133418a43958ada337c2b682a902f20e541248600872b15b415481790c0e37540058863105a0e5442d46078ada0aa40bc82570c03432c005831b0f8a31f42d888308adb15b4162860102ae3f347734601843e0a9438e456d8e820aa40bc8dd5143631f419086688ac71bdc840451f8a0e094218acf9100150b2e3938723052644b438d42a9855221bc18a82a90596147c761888d1146355c22186bf041a16b461588b08a3f0b2c1548ec30c020c5444685950a3e32d42d785b1085d147e222885c885f22644de8832862b147c165818f0ac60c5415485890e660ab41648f450d2a10bc4518d6709223ef442e451f855215b416583150a3e158c2c487331146355c30084511ace124442e83bf089a2b3c651808b1685180615482cb1e3515b62b182a9059610bc78d4563862a0aa4399887f05921b1a28fc6ed1d3910d60cf8976862b0b2c15487550dda0c542c48f1b1ace1244217897d129a3ef422686970d361b7c2d5855f0da90c5616582a90eaa1bb44b1895312990aa61658315223a0c5421a82c905521cbc2b1851e85530b2c18a843505923a7475d856d055231e439886a9077e113434d82e5096110d61658315086a210c2b6856385960c547638f97063618041088eba886b0b2c18a8f971d8e0aa442384651d82084475d856d077e117c51e849106ce0dbc448884485530b2c18a878305523b1a18ac563062a10d460b889700161d44395886d10d204fc2ca8f2d0b56124424986dd0dca21ac303869b08fa0f9c44887f5096202ac1e2840f10ea0bfc29c837e8ea30b2c18a883e8ac70c5421a87830b1232e46b38491093a158c395886d023621ac09f85af1959158e3c182cb062a32e46b38435093a002c2488d730b121d444ac8957089a16bc65a85630b2618444ad90c9121132e618a8435188a002c4338c1d863a0fe221ac315183a115421a800b0cb221a44358595088a0c3260ec435062a225e4338853184621a221ac2cb062a1e0c22980cf1ae6126c65c8c5b08691e864cf88cc862b1e8416583150f421e0c61b8d67119a002c18d87c51df2127444b82ad0b5e05ac259c53d18390c5660b84b30629323e4238465108130de62288cc911f211c35f88428f430b2c3c187a1085e168c189831506361e1477c8889055a16bc0b5853d111d1e863d082cb186d1f1e22987c6986f323c60547a18f060b2c5d58c370f4221e261bc95306292eae0678b5788a62dea217c42f115d0c4e2c783e711f20c4a3c1c2cb031e1e0c7cb82111d8d274622c8c828f070b2c3c18fdb1f1e1f147d082cb0f063f6c7c787c510791e0e16587831f1e0ea42b287a180161e1622284b28f070b2c7c78b571e411596421829110290b2e861912d1d7a430c896878b0f420b2c1498723058a441440542cb8aca44b43d087830e36165c16282cb0f0a1e0410882ad001630dc4e84b998a7a0ab23e2c44d09651e86861912d0aca16243c9878b173220ac1e187c5220a38042d88ee50f411f16415878b0f26338c14990a30f8a2eac3618cc699c7441467185b10f09338e41587930b121476654851c99bf30dc4664b998a76430c5cc469d899a199c34e8e911b552e662b2912d12921e2c61b8b99196932f679e8cbd03510bc616a825505e1336640582c50e453236882871c989716c43784c2d889a002a5ccc55f0b561b745208040896712cc18d8b98841b1624106881d0abe3232466ccc5131a002c2d5855f09651596466856498470c742ee4c1b87ba1842363c95310b915960ab86c70ac926460438e6c92c33af43c6878b1fbe042c21f878f052620522b2c5651d7a1e343c5899108c11e2e616878a8acb15943a0c1570d8f11543a18087075239b22b2c21f0d8e44c46118c4b0aca) (q (ReplayFast.packedGroup 6 0x176c36e86a302c1165e1368e8f0e2a165c38dc58f0b0d165e48c8c170b561b8c2ed86ad0dba1a8c005859706360ab44d888748e2b09b4383c52d1a351c162d586dd0d4636ac5548870853b3e1c778426d82420a7448b403d80a600f2054c26d019602cc054429d982e0a72376c1790ad91b3e85785391d351b1e0678395005a3ebc66089768cd340ec60886279846302a090c6270a76048428646278242143a24fc70118223c646058595113a16aa152c9c91e321194605412182422eac152438b8b52114c0678c5b093610c2152cd3f054a048424f850701fb093429980fd21f614e4778806f071625e224fc121054a14241f7c1a3019e3dec13585770af216a43a48f3d07de25e2152c49f054a051c03580550aa1188618e8866893f092c28481210346033c2d487491e7a3d540d18f7b04d615dc2bc85a907df06142e383ee854b04841548179039240f41528ec7061f31146ea42a59e7a171c6b3412182420a942fe8d6b0c0209262fe824900ea0e140d7820108ae161c54886bb14ed09260eb81d52275067624f836882430a9412482a5033a1ec4197814b090e04842d381a30e924324497824b0cb223e402a8d8d0a7a13e40ec80d902f2376439c830f06ce277c156419d833a04840d18626833b1b1c22b832f0242141c1ea8c17054a074c0ea819c8217225c0858668833b068c27581af040209d400580af147e08b40ce86210c66333c0a38a1c8d8f0a942fec48b01722512090c2a50a1214c412686c7024217f40e490ce8bfb14c436784871aaa052c12685390bfa05e40ec828b01be0f4c26446cf8aee268a2fecd6b123227f2090c6c7024212566b58919112e33142cb41218d8e115c6b585091232225c08581210f42237424a41218d8e14241268919054a05e40ea85fd04d244040908d748bfb35ac44b85fd02161252363c2a51d1e1422152cd3f054918061e7824b00de4462152c601034643241528d6b064e189e02a824b03b1181e2308ec08c030a94284800b0a7224646b582ad215e3b0463d45fd9ad63752152c2a50a0e0c5c29983828bcf014c7d743838a7a179c22a8bff16aa0e0c60a45e7a19214f47508ec70016162c60b8cb5111e165444588931dc21cba1fdc58f07ce17f44398b830d9d0c9e7639126862f0aa40bc90c91d8e406c5cc4073855205e460b8dd4807b01cc05d832d00790b2e195837714450a962848d0f0a12163c152848311f90a9660b82a9053b05e448c85ab0dba1a8c2b642679152224c44e888482c322144408dab053a1db204ac9190e0216ac372869b0dc6176c36e86770d46162c13a82a50596042c6c2883f10d221c43838705064e0c5c1fd83d9099a36ac27686df0dba195c31282c102c2025413344ed8b5e16c4435842710510b2e6658867108213b416545d985ae39da2b6cdab0e6a37520f4c52b1f4a0ca4295832b06ee32ca094c3770031026e03a852b091a2714132913b1b6204a40f8808d0136386c0f483ae892b215c42043a381ca039c6d840ff8b1e14ac1f3876b06f235748468d6d01fe14042e08b9085470e8c151811a8767093c17b43a382360ecc1d1829f08a6247c22e89608767046c48f811b02920bdc1d182550f261e34232878a87470ecc2c7811b092a0e8a1d9c3b3023605242b645978bce0ab22b6cf7300160bdc12a882b0f263bfc3c645618a122d3a259c48d024e41045d342498492335221fc24f220102de05b8bd28767046c1d987d301f212640368f24876714ac03683cf196e41145eb803906ee0cd21cac0171e250ca61ca903e8597332c2e68866854b222c43e8f4b10d9046e15282cb1fb630b4152818f02360ecc2cb85ab0dba1a8c194843f0a7a147c3138998887f0a941d985970b561b7414884b30e4d0ca615282cb1fb60ecc2cb85ab0dca1a6c14887270dba10fc0c7811b1f2e1f24194905d0b5e0c4478a83e71ff50ece08d843f054a0b2c0c785610ada3f6c7ac818f0bb215942ca85ab0dba1b94343869b07660f9c29c8d6d1d52002c24881708767159478a83b3095a04fc39145d988a217643034561854a046c1658fdb1f2e18041628ea9087e063c6ea81790d8e15947ef86bf0b5641742d786e306221582363c4890b1e0f9422890ef123a16843c490b903ea09bc0b78c128c030a947cb843f031e1b1c46191150a7a2662259cf0f104910fe1528f21031e046c259843f0adb14f428f899902f238da21fc2a51f2e10fa2b0cf150bb61482259c2a51d8e3c8421fcbd507f10b2e152811b059610fc1d485d70ac910fe2428f21087e243c2b242cb854a046c0c789f302360a940c7823305963c542428f21121e15942ca84b30a3e05e483b800a896716bc1528c708597046c152818f04663b6c2b285951d8e0c3478a42a5a20a0a9408d82cb0b1e122463b871d0ac2046c21c858b182e27dc2ec8311105e3e8c78184b305591586348811a85970a9408d8c45090a10e46ee8d6a854b44141528597023615842c7848918ee1c742d586dd0d4616cc1658ea11969158615285970b1616ac30086dc854b44141528c270ada1bb44618cd90236162c65a86d30ac21a9c271831113ee3f7a376c2a50ada163c08d848918ee002c36388190876231466c858b1c5e2082363c11b21f20b2c29e86a711ee418a2b6c56d19b20ab440987f7001515b62b688c319b232d429e89488adb) (ReplayFast.packedGroup 6 0x1b6c33f86e30bb61ab40e0812b062213847cf83d70af6160c0cd40ed80c201cc2d381a301da05e46ea85d91285071e1e289ae838301543a7419b92320184096800b02420cf420f84f101820644145412d9126440c62a87d0825701cc030817901da24642d586dd0dc61a8c2ed876d10be212c090c8a50fb23f2c45b40ed8172169c07681a3065a1d247ea84370a7a1f4c0fd407380e601846b58897119a11844aa407380e601843f582a90217120c22a85631b4e10441f48b8302ca1ce406b83911b4e0fa408585090f51042e6d4853d0a6901ce0308073182e14ec48c810b02f237543828fdc821714ec48c8c1700c20aa405c85ab02161b747d38fdd0d463eb47f1410b8916163c8a285ab0dba263418f827681db068c2d380b91f3e448c2c18c5b016f227c06f89e700fe0762039c06101da305c039810b021a3c64608903b0b2a02da086c1a3021a076424580b919f9043624580b900f62e240968d4d01b6316a085c06100e6122c05c85a703121bec0d1874921920432039cf9700e503b648c8509182e16ac36e86a3025603b40bc80ef1e3202dc81d40ef891602e40778053171227346a640ef99fa078a076c5ab0dba1a8c382809a81a3070435d4061a1860182064c19f0306076a03cc67d1f150186090806100f2032406780d108a640ec0858c0b08960c745a68c3101da2aec01c801706861dea076c0ed01dd042e4418483134a069478440d180f23c6403080c9207611340858c0b13260342085cf192076163c1f28d67092221cc22f891d13910326064853b00c1032603c8c1100c20484064903b0216189c08fc4850b4e11545aa87f31ede06943fc410ba07611142ca89c908f22aa460581790f620aa2064c079182240ec31380791822165478c8443207602dc08580c9138a0b7a064c0791822165478c8443207602dc24485ab0dba1a8c03080c9034a047c00680150166403418888c71cbe135474d411f80c203240d280790b1e30442ca8f19088640ec05b85ab0dba1a8c29e8e9b1cbe0c4442c83e707f63d24658410b80f23c64608806102f22e84068c53d1d35032603c8c110b2a3c64221903b016e01842d387490a7a21642ec83fa816f16ac372869b0dc6176c36e89c914823da417289eb109d01e6030853b00c2169c0d18749024201e44538dd905c501e603085a703461d24090807901a2052c3d880c9016e374c4b38d0d0c52393a064c07901a21ec4197810f035e0484100837700aa0322068c07900c2180418b407980c2169c0d18749024201e4068810b08ae2f8c2c3410b8b4e1cfc7cf875919b636ca068c079182e04842fe8457065e0ddc618407980c2169c0d1874909d604841008275182e01e422b8be301a230140d781df17ea014c0ae80bf03362edc30f86170d6d03460d185a7024206146ec8dd312ce0c1c134832680f301e4299838300c101e618b806180c201e451c806100f208e464e845301a2033c1548bad18d2071c4bb849b20f901e608581611822018403c8919024240ec1a58445067a30ec22a86cf1815042e03080790a62048412683d30ab101e603080790216304481d87b10c4d042e03086010242018403c87b112320cbc0858b29090e34d429f410b9ad6042a03cc91900c2048403c8c11207611142d586dd0cee047c0b0833d04ca302c18e913684cb11545aa8fc082c3212c14a8796823f0aa40bc8704813736ac42f4079813601e201ec1850079026e3008060812b13dc476841080f30aa40c1818500f20aa40bc89191ad60ddc83a407980c211542418c571806238c20483030906163c2d1833104d234d408f4061824202540b08ca100f20a941338161012a328403c82a500ea302c08781210402026c1ca86c7074640ec1a38ea7063a1ad40308b8b052a070c427409b8a66026c1328cbd09fe26b44bb4079812a01e407e809502c206bc650810f0242080402a832f06ee0326035806080f306bc04a8161194204841008079070a01d46228587169a2a4c1d186bb14f502c603a848d07fa02c41f84079812a05846508121188a0f5419780cf082609d4005837718622f14617849500f230cc6db805520c901e609d83b500f2032224ac3c519950dde0058cc50c410b8e4bb85e703bd099e29983d111b1058604a816104ce14cc171903d198213fa171c161012a099c1368c0b20760c7478c84491d8e0fe2133c2a50552114436341618242245c04a826721f63bc47639127024202540b08c4484cf048404a8161188a0aa40bc8dd50c0e44720b0c4511ace09b415482670a62171c2f9816084db12244ae4267915e11441548183030a3c2423e8ef10152002c17e83d5033b01544e741619e7a071c8424095812a0584298819d04ce0a9403a849e84cf06747478160833b02540b085391d3616b478c8c1119163b1c35f4161812a3c64608844312320584299819d091a01d465d849e833b246404a8f191822110c0b085ab0dba1a8c2c58c9b0ada05e40ce90550a3e3d94412419d9dd61c9a054c01918ae02a20b0c9c90b561b8c2ed86dd0d4640ec7d68bc3116d04ae37682a8812b09b404a819d0b2e125429c809584da165c38089190b561b7437186a30d0e176c04a853300ea099c0b08d8506220d043b483bd02f2151c6ea8dab09ca0b8c2b5812b18c62612095ce4f00ea36841bb8dd9016204ac4ba41618dc6))) (q (q (ReplayFast.packedGroup 6 0x13542c282690a363092019c5fd229a00ca038ca4313fe28c41df89a6806700b42c580ef0b46002c7f58033100201c43ff86fb01fd01c665087fd088216bc1ee8493134e195c1e28683101232bc0e08804806702e407788b5091600b403880b70fa60b5c19481e9011600ca05bc0b901de168c0168071016e160c37d810d224608e40cf889f0965043601686fb126e05e41888feb18f902de2c788eb0ddd01c605c88b500e202dc3e982d7065102de05c88b500e23ebc2d1848b021a3e7c891900d033e02dc39c410d81fe24dc0388feb0b460c440868c57033e177c0fd81258a7a0752086c0b9116a01c47d78ca10b1e35342c284cb09c61a8435586850c5a04343ac8501033e15e444f80df024a076402e82371fce0852086ccff01ea22844558ce9112903fe05c88b500e23ebc2d1858f1b060f9c07f88d1021a383c26f8055033e07640ef82590a1108e674a8c6718ad01c605c8053065a01c2086c0cb0e3d03be0168feb047203bc0bc810d07c624dc29c901b18fa3314500410d82f23fac2d180b90916163c086840b0822160c1f58311032e31f40b38fb3126d04362d180b91942163c2b1800b07aa3e7c2c1810d0a120d3483280e700f6279a086c1792036432449b8c7d0a7a0c6c50040ef81de14e47f58ca10b1622ac43b8895114238e415640ef821a142407742398b4602e401686fb1b06109c18887e1021a07542d8883a83ab162c78188b8838f277418d89fe834b162c66b416183463dea096c48511e9025616a825519f101ce16a8f7680c30444674402da18600b2020c0b921aa3172016c041005a08e40308041013602546058f19089201cc4df8dd501ef0c944a1407380c2010404d80951816112414a8fd700e60fe204ac02d008208e403080f7008200b404d809500c23e5c622800b02420c9448589d91081025607b80610082026c7cb802d188a002c0908c1d012904862d490fb08fe2f240d190c90e92041207bc041005a03dc246890e81ef0104030809b188a03dc0058841063a39441fc86dd128631cc864884a81ef0104030809b005a047c62280cf001603dc04a831d1ca20fe436e894318e643247d340958b1625543e7887d10f616bc36991150bb622047e5809481ef12343d980530f3100b60308041013600b40c482a514720aa2016c0610082033c08f80f71f2e0aa40bc818d1baa10e401640f7808228e407b80610082026c647883e81ef010451c80f6823f09ac21a40f780c2010404d87cd058e03dc1548179061d03de03080410136311461b885310ce13b44ec409b813609b448e826b034a25da04dc3e508a232842c780cf0b520aa401686ee812b14ec4424073863a40ea020c073008219a2039c0411ad601cc48c85ab0dba002c7288881038e21e2039c095008235ac03980611376002c86489430942026c36e85ab0b2a03dc8138878812b01046b5807300c2025448c85ab0dba1a8c08f800b0242408c420831d0ed904860308d6b123216ac36e845702423e5c29c8c7a824319dc18a90d914b2341208fcd6b123216ac36e800b023e211c7298840823f35ac48c85ab0dc6176c09081c70259025629d80948137250c13b409580c235ac00590c9128614f47508095190a27644af4095855a025443c888b063a0b9a04ac5950b5642bc371888510fa33843e740418082343c0394041812a30442ca804100e6018481d850f088a026c08f8265067a058204dc5ab0dc6176c7cb8f19025626fc6ea409580c201cc04d84550ff2067c0bb850900b20254384419b88aa1fe40cf826b0b460a2c1e7819a812b01cc22a87f902f22d541a48509002601042c781d5012a100c2d18860812b122404a8bc083ab01847cb8dd50912162c66983d717c2002c55b82d7088a124441388890c221cba0bbc4550ff2067c1358489023e1fcc7bd83cf02ee07540cd815501e5066e22a80d50bfd05de0cf826b02ee14f486481fa813709d40208267182e24642d586e30bb61ab436e86a30a1201847cb858f025a026c0bc82df0b66168c0058269196a0d34090833d166d026e0cd809a85bf14240058121099a1db419e831109e21dc46c1819101ca077a13ac06100823e5c03985a703461d2407682df04ea223a16fcc1700c23e5c2c582750da632d42ed8595025909d6864882e81db163c1f383fb01da3d244398b8281db163c1f383fb11d609a44b5404180e6018405c88b501da1fac60b80410312304481d859504ea26fc6318e9b0a6e05842868349067a2fc213ac7eb182e304414a85950b561b9434d86dd0d0e1fac78c852f017209d41888f9f1b060f5c28c879084eb3f5c82e404180e603b403081c10082099e41e884b1086071e26687aa80831fac60b89190b561b7435181c70fd6305c48c85ab0dca1a6c36e82670fd6305c05c831109c23e7c6c183d704ea1f2c02090d884eb1a1c297827505be16bc51390d909261f4216fc88b0f56229213ac8890f56226a133c5ab0dba1a8c3b68fa720b9070605c88b50b4e068c283873f20961d2426c875881db02e403080ed0fce304481d84450b2a16ac37185db0dba1a8c78c812b137e318c74d8dab0a7a0582095c2950f363f2c3c040ed8382305c03080ed123216ac36e86a30256071e6ea8dab1f4d066e6d581208257070405c819b107a04ac1888d83108e210c42281c7109d066e07689190b56) (ReplayFast.packedGroup 6 0xb40cd82690b460c9416b90c9007a0a2406581cb137a09a416b82b7033e14e45e781f9057201ac08341cb801614fc1338887063a072c45c876d22821a8c4b883090ff9072e18e8a351a9229520cec3d9087a3e620cdc079006600b4005819b1756221c0ce831d03a906762d8893f228224c20cdc00b00f200b4019838b110e20ec44a831d0b620f6421e8f8d1f1221dc4dd88a080f3430c03c4151a23620ea064c7dd058620ea054c3c5095640142a14079805a054403c88ab00663fac054853b01fa22e44288c4510ca21dc1728fad205a3da2054c02d006605440cd80c90a7602a433d40fd8a7603f20c2c24d0346141c4d2818503b501e60ce8078838f0cf42cc874d0cf61ab470c41a1899a39fa086c48d00ea09240c18c3a80f30544016810d0a76002c45588b9099a075403c84e2821b00cc086410b82163bea0cec033005a066e5ea888680a7376402941839a1a336c1d6405383b6077c0298dd31ede141404682fd1a0d05d626d8e6e82a300cc01688bf110e054445540c9910e03243a6889482a33bfc432410d805a221a03cc56900f21aa2085c6c1132903862848c2e819322ac74f888681531a9c3b688b8807b168c2ec4033806602540198391006600f430080330b46115401e858f00e202ec054819f1706315c6d38b7b06060a0c19840a98066120c22a803d00e202dc12580a90a12078205bc0e1214d02a6019803d00e202ec01684550cb21ec428b824b219224dc02a81d902f2060c62b846280e3092c47283eb07d201c46ec81a30a12245a038c4550906239420883e91bb2287c199403d806600f40cd8033007a02ec22a83a900e2002c284834b015202dc0cf818d122902de38481e10ac6021c5be40a9801614241a580a90e1202340e582308153158c0e88bc080e3120c22a81a302aa01540858dad03b100f622a8155170d00ce86180711a1e02dc01e80c900e202a42448533006600b42d1800b0a2e142407f8a47021a05e40a88b5501ca078c52381fd062202342b0415181762e0c7d7819f173503fe10a806f052d02a613690b901fe0fa41654071819202dc01980710a62093429c829d0152033c08f845112ba07fc02a90b100fa03c2054c0b7006601c429880c9005a14e414e800b0b162db40544071805a00cc05b803d019201c41ea858b0016145c2848121055a2d247d186d30636176c2a18a028243267452789e113c504160ba809080e30f5407f8071115e114463a800b0a120672038c58b0016099c28b828100e2048449b816a81ff02cc05d8b831bb23ebc7ce40c9805a00cc01e80b301fe03b405b80bb1ba6032428b81a30156162c4f981c716aa0394082824b02a20762082c9371e661df207fc033005a02dc01e80bb0166374c06485170472068c2c5853d001603fc135812081ff02cc08288d51c5203642e382848193169c2c782690342234a01ec03d1a1e02dc01e81e901fe00cc298829d005a002c2c585390192360c054c121063602a2090c9f113f21dbc49389f50926306a064c311015325040fe403d806600b428b80b7024214cc24488b5007a27cc0e3850905ba250410a81fd01520c44064807f1f8d085601e8faf0b46163c1f387a3122d071e01e85a303461d246ec8019086e079438582ac824300cc01685170016162c10a812101fe0ab47d183110636360c1324121842a00b401985170016168c2c581a321921d2408281c702422404132826b8636070210ac02d0066145c00580b70b1614f407f850904ce08546c18071126e05ac132426784d20b5c6a14215862202dc29e8033005a085449b81fc842b42441408dd9122d07f628b81d483d3093428380550df9048601680330a2e0c440e040b7816e343c00580b700663e5c016858b03d204840fe826d04cd07f609080b30176168c7cb858f0b16068c86482391ba614f449b81fb0da6176c0fe826b0b060852135c1a30176002c2d1858f0dde13dc07280e303b208dc03f808d074e343447885450efd07f605d858f0656100c7d781fc824302cc05d800b0b46163c09086fb136e03b41a680550a121c240f1819f011a2e0c195906483d300b400580b7091200cc7cb858b21de07a4133c8ab112a22845fe88be842b304c0bc901b055907a645a85a30b1e0f9c37d8d8311d626dc468805503d207f42848f1d09bd07f653e816083d3163c82c40ef8912191c57e40b7806600b47cb800b016e08540f48539148e03ba0f4cf97001602dc10a81fd016602ec0f48f9701dd07a62d183e70b1e16b40f4826900ee0ab20f4c539128102de0fe82390a763e5c05b81e88473047c4578343170507a6005858b04ca0c6c0f440b7816602da0fec1fd1f2e002c10a80ef047214e452342399f2e03bc2b38d891b0610e418884e30d521a6c11c421587aa14240778ac1169107f629d81a32192168c3a48105038e002c7cb858b03fa08544808264842b3e5c86481a30b461d2408281c7126e162c36a869b00160c6c63e8179047210e402a821484cb27c450189f913ea26744d342399156214443b88e10e7508565b880f283fb3e5c18881e99f462e620e3cd830a7a07f20e0cfa3055904362c586d30d4e36ac45c40ef83aa03bc0e340ff87ca1144626890081df162c36986a703aa03bc6d5407193ba01c452540b788fa02da077c4e110ee395443240b78b4e163c1f38f870a6a)) (q (ReplayFast.packedGroup 6 0x13e029804f005a223443f885d116621bc18c85dc809f00b4036803d043e22c479380530b1e120c22a805900e202cc3f180b70496013c86488df1266380c889404f8496168c284834b03c2078c5e0804f05062dea036c06d00a600b41ea899f1222115c07685950b56002c36e867710fe3ff443740ed865e289450489b31dba27b203ac9b50786265a036c03d0bfa01b2039c5af0fd901b601680531e4e0f54861885d1162223445189b5088203b4446885d0a1222b419e834b1871014e01e8601005a00f40368533091a01d40c1885d11462234220824900e6115c07f85a7034614143a484d700a503fe016888d114621742208533021a0cf445640738e3600f2036c02d21863c9c42e88a3111a110445883c500da115c03980eda19214f446f863b190a03fa039c4410a1222b419e834b187501b601690c31146217444684411e4e0f142d1806d219214f40d1863b0e9203b403980ff8eee2b344c1406d805a217445183c5007a223428489f300da03fc039c9af113101b65248a2d13ae29440858a52807b00b40e3807302c201b40678b57007901b603981c7005a05840bb8073038e00f40168fc910ba01b443781d1038e00f41548f67179d01b601681c700e622340bb803d088a16545e7853900fa01b40b8885882ef01cc0e3803d005a3f2442e8177030221bc0e8c7eb12a621fa0c0c03d0296071c0168073111a165442e84451f9205c4186889882ef00b40e38073116222342ca885d088a16ac37185db0dbe1f5c7e48589007a05dc4378953078244f443f8c5500b225ca0bbc02d038e01cc399888d0b2a3f242c4803d0b561b740bb887f150241542d7842e82ef071c0168073111a165445885ab0dc6176c3eb803d08aa05dc5aa88ad0a120d2461d833d20022532039c03d030200b40e388b1007a055c69d894700e60b5449986e919f105c61e79052825716bc2498e2c806701ec03e8032807b002c01e812a8137430c0b0403d838e026c01688b1007a14ec19288ad0b2605c201ec02d0136071c458844d0a7628a445685ab0dc61ab40b8803d0a72064427984ef09a628aa0b8c1c7089a16ac36e802d0136430c4588fc90b1214e47508ca882c31e5414a884881ef163c23e8160813700b445181c7089a0f1404d82950b1206bc0b881d503a21f2411e85470d8a1b7c2d5855f0b2a03dc60741d58136071c1e282950b1206bc86187c9108a08f42d789af1b1e03de07b8c1082e3026c0e38295005a07544248e59185212440b88595111907560e3844d078a026c14a81af21861f24422823d135e25bc3318c1083a30f1472c8c290922267c8098efa838f00b4459416183aa257204dc09b025700b4451409b8136430c7eb81610256304419281c70b623d943cf41c7889a16240e38786825711342a085950b561b8c2ed812b0f0d058604d802d0f81026e86181db089a16240168fc903a20c94067809b03d2068c0b08f3d04be0b3429e8ea1038e1f944c08deb121907a60168325089a0f142a08509115a164c65a8929169243ec1ea41d1805a3f24226858903a2432429e8ea10d7e071c4b641d19f9211342c483c50a82142445681d1123231cc65a86e50d360d2c2588b3705d20cf44b641dba1860f140ed41c7878a071c6c741db9fd600b47938983100608fc0e890c90ec624f20e8c5410a12363c5a4808d162506f617e843282fb0f441684125a02e0eaa019d0c501e500b60de8033005a04940a58487121e22540be87b1110e07440ed8487121e22540be87b1110e002c45f819d1ca20ab43618267054224ba0bec00b0f3a1f743f5817d13b6221a0edc2150d7a24ba092c02d006606f439d90c303b6145c428800b0b1607a4443831d0fee0ab4133883b0b6204920f4c48308aa0ea402c8ab7112a228424883dd0c2217447db883a83b72144005879d03121f740be823b04620e4444389db02aa0f4c3e3889483a3219421c843d0992225406788d6837b00cc01681e92186076c10a883b0b6207440de8e8f06d207f444341bd805a430c01981e9042a20ec0e885b110a21e7478c858b0e7614e409f8e9b2036195c0de868d059a14ec45c8cbd112a166434e41fd8c7231140fe42158a76322a0ffc2370d19076e01990c303d200b47f5879d0fba05f40ed41e9806600b411c88bf0f3a430c13281ff110e07a445541ff842a00b445588bf194202e47868895005a22fc45580331d46151c365869b0d8621440ff82e5096212bc21c84931b1222820ffc02d117e162c0ff8ca8842b00cc016883b03a216c475188bf1156162c10a4265805a430c11c8265107600b428b80331d4622fc455858b04ce3a6c5c2886484cb00b445590c30a2e00cc75188bf0b1616c410a41e9988a07a211cc02d0066062445f879d0fba08f40be90c3046309742878bea83d307a443242159e1a363a0ffc2670e31070e18e8e53038507f66c5856b005507a618e8e53078a070e32d81c306c9077e037808e83b7406c61541d587ca21cc78441d1858221420e5c0fb114102f624580bd200642a20e3c2e91e01067e18e81c681970c6c6238fac80f3334c199840c806700b403c80cb0066087c0ab8d3b019100ce03c80cb005a145c243890f005a067c45c8033110e21948a08894833f032c03c802d033e087c7b680c8833f00b406590c903372144160883a819701e404a80790066) (ReplayFast.packedGroup 6 0x26ec038806d093203e432c853d0b3e013423d89d51c963afc04f8d2301a6454425f8138813f03e424c853d029a41e42cf807113aa01347258203031e36d418988f912420dfc7df846f002e00448a885b90102057c1128b011512063410387dc80e301b424c814e80db00b423d8499013e03e429e90790cb2167c29d804d01c61154829806d08ea11c46da85751c9602340408101175a088425e406d81f2196407190530a7a00b42cf820d0aea160c038806c841b03e424c853d0cb2167c0268e4b079e193c11742038112083207cc15520a611ec48780f9040615ec2d1908b1b7204e2101c15520a611ec48780f9009a12642e48087005a0b6475f8b8c8273021c07440f981f204e40aa8247046611ec24c8539013e19ac22a8c89175a0aa4101850902be146c57140f9848e0554829804d0a7219ac07289bd011a03e2123c1550932091c25a853e848f11ec24c809f048e0532117c22f06fd091e0aa84990fde14fa117c4551d5504e624c847b027215ec2388d550a3612642e2853e83ab29ec0becb3506a62ca209cc499009a04e4080802d1c9504e60aa84990b9201340be853f027208c20bec4990a7212d40a640f98a12252c08f404d82ae0754026849908f603e40be853d139505f624c81d520a60f4c07c8087041a05f472c8509129606ac0c482a90e8a1e72106c08d20a5075630e905282fb11ec24c804d02fa1d7c1fa8471041a07540ac8525049e414c0408618841b013423d820d18ed075623d8499009a05f41fa87a508e105f624c847b211611d42ba83f318c234d41bf40fd9db215747d640b18632002a02dc18f1e2e3e3c1b788bc808b14e4022847f0a5e05f436880b100b61f6c2df8577190d016e0be804508fe14bc3688d1d0a5e016c75383a4816311fc29781190161016e2978ea701020eb2022c47f0a5e011429c805b02320dd43ed8f3a80b70f44022853900b614bc23f83ab00fe156407e8fb30f7103f6297804508fe07542e380fc83ab11fc23885df0fe103f62df8577056d016e02d83d10a5e09642ac405b8a5e011423f805b0b7e15dc856405b808a016c07e818f03a903f6297817d01fa11fc134822f05ae168c7a882bf07a21f7c692810307560e941958069003205bc143422f84d211fc2ba84710b8e0ada07ec10101fa282a0eac52f08fe016c2a783ab074a00d4188817d1fd6141c0228907001631d412383351a06005c482849900fa01ec12c8457133e08bc40381d5167a171c1708bec848f11fc297805b0a9e0e941d580350b1e42241f3832b00f634c412c8103003217040b781d8845f262c7d1898282672d5446740b19aa611c2022c04506f2016e23f852f00b63b5c2df85770b8e0ae202dc46d02310116297847f0b7e14bc12f83d10aea28bc2c78d31020600c40be807b056611fc297854108b20e141d2807f00fa01a42ac8ecb0502144429b81f500320be428681af052e091c022803f19e62a645508a9b15462a7c1ab822f00b60ec409986f4808b29d45348a6b14e229bc02d83b1008a02c2123c5e10bd2193431a8373160a091c58b4297952e29845648acb158e00747d485e506e50a062c78a7f03f105f629782531dde05f429782810432097a140c2530a5e36ea0bec47f02fa094c03783d1052d05f61ba847f0a5e094c037822902fa003414042978a5e089411482d103de41ba14ac02d10450a2e0bc8e3a851322c4142c23b050700b47544275a17e09d2140cb1d1d4d09de882811e846b08d42548a168163091c234862e8097012c33880b084eb320c216426d841e1aea135cceb004d099655285be84c70fb4430425f87a22842124c02d05463af211dc02d0545031611e80c4847310f40f04231805a0b6210fca0f146611aa10ac02d1e41008e0168f8e8037006c0118b5c841b08cc24c8533090a15d423983cf00de3ac48298089044907f60168f1a83d30a4c44a41e1805a159444a41db9b86005c2f841d583aa076c5b3835516d1076e1ab835917b907565ec8b6506c22f6a0e8cbbb177d071e2e38dda834700b40d6418583122b840c0c79d214a1f720bbca210e7505c60168f5882c300b4069411f805a3c4203ac5ef0ce617b432982fb00ea13ac2a0850a821b0a8c0c7410b805a2662082cd750b02435a07fc4cf18b23d7434440fd8aee0af207bcabd00fa2a0a076c4cf0b5a1b9a070c0b9029634b2067c0b9216902de27c834a81630ec41c383c681370ac41394075869e0f22038c399073501b6191837e80b3165479a4053892238b201ec07d045100b601e802d0136071a027c169020900f601e8bab009d00f602c81c700a6013c01e802d11462174650818501fa113443f88ad10de31cc1df83190dba1b8c37286770cba1a6c1ff83651ed202ac0238be480b30bc40e3802d007a014c0278185115a1ccc451885d089a31cc372869b00b221bc470884880b3014c01e80fd009d014e0278bab00a6013c06781c7005a0f5402c8ca1065e430c45888a310ba21bc43f80750632254c0708f7d11bd016602981c7005a162402790c31162228c42e87331d8621bc2268953041a21fc07b8d67064a226449984910c621d2a029c04f007a014c027811f123a071c0168a15007a430c45888a310ba0f141f788ad18e61b9434d8d570961014e19283ef21f602c2027c1c7005a013c446853b0a7222b442e82630559)))) (q (q (q (ReplayFast.packedGroup 6 0x5d40f64121821e035c16982cd107605440e590928067043c03c81bd052606940d788770066221c18c80d713360b4c622810903960cbc5e6403387ca163c0d781bd052601e443b810f005a035c2d082d3000e0b340d38109107605440e587dd00be00cc5d29093036e06cc090864083d7055c4c8874283d3143c4598d470302276a03cc079038706bc306850e834b00b4407829310c902a60a781af02e222cc43288871f360a041564079887206bc0b880a904a221940c088b30fba06940868451110e0c744bd855d00f104360d78171115622cc14a82510302053c2d780a507ba124c2ce810d0a7608ba0d2c45508a6069444340a9829e002c0d78171087207b445981c3115605d44438451112a124c05441c3835e05c4459845508a6221c44a819d22820ab429e822e837b06bc0b88294834b276c052419782a2072c321414f829e0a4c4504175878a111c0e1414f805a205a041c2d30106087a09bc4b102670f1400541218c56085a086c7dd116637bc0d286a104f238d2082c1710f39029605281e90f1d035e08f815305e6047a066c00d015f0c7410a409f848e19b469e408380d610fa02fc8770e76017c3ee4079910e2d8c450406d805a1bfc38882910e0600b438882a30e19016e2338118809f00b46284011813e00b4151811b0016013c10a8ca103c20044142844d0b2a16ac37185db1df5013e005844d005a0a8c0868465063a308c10381e121f2063450c8b62802308ec01682c4801b07f44594007801a1c1c003400d8b1e0f942d080070022016c0278305015e0034016806d08a201e414b8082815f05a426e814e810701b413982b102ea3cc203cc451001a163c016800700b601b41f28078809f14f40034011800e14f4016800700b6163c0368011192614b42d083e508a22404027829704e5004626e8ca6801b003c48e8007005a016c007800d04e622ec04185391e4e0c1476383a9002208dc15b893702420b02008c00f0021020e003852d13e63e1c152824f0106004603380108107163c016800700b601b4003852d13e63e1c15282d70031016e00389f3194211442c785a107ca001c108816900b611f4843881b120d016e00385a10faa171c3ab82750209001e003802d031e42ec0f54007994204cc85d80070496047a003c2d1000e0ea402d8083015e16f4298828921de035c04740af8b420f9422882d102660ad4008805b019a006404182fd085a163c003802d045216fc0c5840700aa3482041c45102660ad43fc82d100b6004400383a9005a0f94480840901ae16f4047822907aa062c29d85511295016e1688133056a004422887f90b420f9421986d907ca11442d08431092210cc09982b50ff227bc1688011000e291c85d83a908122f1c2de90b1068608a40f288b90a2e002c793818b05b2015404783bd02d629246038ca2800f02241688133056a0044228808b0b42163c041800b05ae006402d85bd216208a400389ad032e0c1c39b405b88a216841f290ef081203540de401188a20f940088789194e16f476840078106114409982b50ff227bc85d83a90702022c28b82d1005a0f94100858f0576079400582d7053a006415c82d9000e0bf407c805b077e30d461e83591725001e16b8019010611443fc89010a26273c05780d50686370c284850d147e15040d7822d048a18cc1c487af026e016c0038bca85b327ec3858a0085a304cc03f807d0e2e04cc15a82d905ae0b4216cc011006a329a16bc451002a088465342d188a204cc15a87f9010201fc005851713de291c03d802d00320b4417e8343139e22e40d6850d03b205e45b788b285a31144099805d056a01ec3fc83a913de291c28b808105a201f400585a1005a0f9421687371902101c69042d19e4e0ea41f2858f11fa102409083111c8e008a15ac45107ca003c009801704de01e42e9874708fa26e2099c4510b420f942c782b5009e00b422882d1026616841f2858f00f60b5c5e38081221a2b4a16bc45100f616842c7908f006a01f45c18c4885a316841f2858f1bd104ce22882b50b4200b42c78227044a04cc480877305a10ad629982b4826702cc05d84510752168401683e50b1e05a404281330016062c12681d307aa1d944e741eb8b420f942c78de903d50b4601d876483d7114449182b5049e07aa15ac5a1005a0f942c785bd0f121d9420441eb8b420f942c7893b044643940f5429d8b42041c15a8015053a424427a42bb940e3b8c15d41cb839620ea165ccf104510b1e28b811b1d850b066c78282857f093408f42a5802e0a9215bc11b03f90ac60668018854b14b426e81f1054904ce1f2848902650a961be852685430cbc19a80350b9d0a76009800d192a3bda14bc0991cde3ce2144c39f07a908861109090850f055c71589511b7201ec3dd4281957e143a12fc5d7005a0434446415582aa0f3c84b4249837e09b2123c2c31c2508ce01d86ee845f22e401682a30215088600987f91a050296016881480c30184256409b814a026a0bac4d502e908360168564840f00b47ab409d813a2eb20b8c24902e1033e24580ce840723dc48141ed851222fa0c6c02d1e2d015e02b860e829f14b41b6414d970206ec5fd4139805a228c07c82a3115503e60168fda81c70f9c6c18da11342048c846409f805a0a8c7ed407185ae09a42918d251f6901b637c81ec809b) (ReplayFast.packedGroup 6 0x163c56580e90286043c755414f808e003c005858f02fa0cbc1c28b5907421aec549400f801605242b985710b1e080400786d10312021475381d3038a3dbc1a481d4801f0234007406386be2ca2007c063001e01fc092414d89723c8a092c00b029216ec2c785b9151e0494544832f03060eac54582ff06ae0cd40178a5a824b002c1ae8a9303ae296a031c00f00c60486873800b168e2a4c03d8b5914f62b4409040638402155c031400f801e439c100800f00c705c40c2400f829a0804046800f00ba002c0a485bb0b1e16e40318b47166a060c1978b2906ba057c1ad8a7b05522e245a64063801e017400581490b76163c2dc81cd03ae018c1d7812514ea29b41ad838d02be29dc01182a908ae071c3fd41258016052405b896480c701740a485bb0b1e16e4197838503060eac5378adb15d60bfc3018abb0bc62a7c2f5806301122b1a007c05d001616ec2c785b9024a0d4c1ab808d001e2c8a092c05d011a002c2dd858f0b7204940eb8a75069e29b4007c32f07560bfc19a800f1765049600585bb0b1e16e45a38a7b069e2ca41978d03154e00bc092414d8b7605242dc805d0b1e061c1978183032a002c0a68085029e0d5c0cb820b15c2155c56e419795f6155c57b414f94ce082c531414d8b7605242dc805d0b1e061c1978183032a002c0a68439133e23d411c8214829b053410083110016052411b858f04aa08540f08feb067a22e429d814f009a3e240c6418780ba05242dd85b9030e067c0c181970329067e2c78192832f061c02e800b0b7616e41a98197075e06841058afb033e299a0d0cae114c6067e0eb8556832f002c1a883530b76163c0af82a9032e082c56f8b8914c5065e2dd8af91712299a0cacadb04162bd20c9c0bf02bd061e56c820b15e506060c08ade82eb09f480a4169803604120a7c58f001a0a0c10a862301f105260a482370b76163c487814f001a0a0c10a80f90c46002a0a7c01b029a44b43ce414d8b1e02fa0a4c25904b6047a096cb4714f604b4005412f82e20602096cb5918ea04861ae8b28822700e4314410d8016163c1ae8357163e001417f8abb153d00ce019813882170b1c7cb82671d8d037e137913480d701ac1259100817f037c05f40fd84a614c474340df805a03f4243890f0126037c29e800b042a07f40f0822f1ad6067a07ec02d023603ce04981fc81b703cc049859f021603cc04980db018a168c2d0800b1e363d5c07e820c81e722cc06d88770b4222542cf88b9018a03f443240db81b601842b88a4c81b716842d180c501be225406d88b281bf024c0c740c5910e024c10a406180c202fe049801103f902a62be80c480cb3eb400540618152167c45c80bf1da616842b8857b0272225444383d901be07b44598eb510ee068418880610fba081415680650bb631bc0bb873b01ae148445040d78b5e124c7d591071e990196295868b0d323fec45085af0a3205dc36940618b3e22e42d08895116606841888eb510ee168c41185910ae2035c299810d077a0d04032867b00c216d2032c6a7042636ac156817900c9018639d868b0d320184079410d8b3e22e42d088951d6a21dc2b88dff0d3212ac24980f3894e228206fc8870b422254459853901b70ab40ce886481af20ec13085b107b2133475a82a7174643f4366887702f205443618b9e818b170c6a140658496019205fc5a1133d02a600d879c81473a9c15040a185a6244a04cc1590765024e896817080f3094c777406d8b1e05a4119884d0819015e03685f6808701b4661404180da11a2000c06d000100de03685ca803706bc016801b035614f415681bd00820a4c08f81ed04ee20ec45980c522561f7200dc1c3003500ce0058fe91385006e01b80a9035e061c00d80791b9a021c22781b7037a09fc5de8b1101520654149802d01a6037c0058c2111720d542d288a71832028c830401b808201e40de8037015209fc0ca81bb052606bc016825d0112021403f808d14f62d7c5ad801b013233d445c85a5114e098c019401b80f206ec5b581bd051e2d7400d811700862d840978092808701e40dd8b9716d606f413f8b5f0326010c147802d1b72028469080f3141a24b421281350776015a01bc03701532ec40428a3a806f06bc08f81bd00f209fc0dd81b7006e2ef40428b5e806f00dc2ea8dcc806f02a401682ed043608740de8079032a06ec14988b9010a29ec5ad8b6b006e195401940378e76044c08b8b6116ba2acc6dc80a1006e1d1c05f40a9837a01e413d81d1029a036c179407980f2011c6e680a9158606bc1278188815306f4149828f10a101e60d7811f16ea054c6f14041835e10ec08f4033829e06bc0de8033014a0f7402080a9035e01e401980a5037a069414980d7110e10f40a780410e7600b414380ab1c1619d466e812081af00cc03c802d03d6053c0de8041035e00cc05283dd015304e4249814f05261cec0d780d705a60b340cb883a808306f403c80330526052414f80a90082221a054c1a5035e029409c8441029e124c0f488b30bea04340f6403380f206f414980330e76328414f8c450272221c0d2814f116602a418e8f9b169a30c41568b211b3e05d2019c1bd052606bc019812d13ee22cc188800702421f7431f86671c6504b60198079025a053c0de8293110e0f6c0d28139116602a47c5867b0d4e25ec3ee825102eb)) (q (ReplayFast.packedGroup 6 0x10c7658ab5000a2a7a021cb25084a00c201dcaaf16fe002c765835d1555009e00f80090006003c42a85bb0b1e02dc0138a5f14ee1d7422b4027801616ec2c78bf908ae131406e8aaf06ae2ab200fc00f0006007c42a8027016e00242c7803b14f229dc0218a6e8077003c42a80b70016163c01d835716822d14021c457083238940f0403b8b76163c5988a3708ad00c658f8b2306ae29b2013c58f0b7216ec0078003003e215428380c116fe367476583a50326003c001801f10aa03045bf8dc5002e3b2c2098507164629b45808b27076a04ec00081a315d1007e0608003001e215400f8b7f09f2143200fc003014a006c00788550a1a14dc005801f02e21f0200fc58f02e21ef40ce87c2801316ec2b8858f0aea10e42608009018210c44cf4009801216ec21c84c10006163c53a801f004e2a8a00fc5bb0872130400788550ae2163c2ba800b133e43b47658ab4801316ec21c84c1003e29e452f80090062008452e40318b1e009e7248413133d008600780d505ed007e1b0800a8013128c07c40038016002404b800f03b2163c00f802114da340c197800314ea16ec2dc8ea70076005c17e82ff0da229bc1d589c106aa00c453b8a5d005a0014209845701a6053452f841914f10086001801f14ea0d3c53790e914f5007e001801f00422c8c1a98b2f21d22d1a010c003012e007c5768009035e16ec2c785b9065e340c5a3850909d60084753803b002e0bfc36883ab138208645878af71546058c2fc8cf2803f025c1ae8357003e2bc45748ecb15d5007e1ab801f001206bc0018021018e1424275802709f22592013c5bb0b1e16e41978d031d4e00ec6fc801705fe1b441d589c104323aac57a8a9f02c617e46684021828a002200fc003001e2c24534800b06ba0d5c5808b031d962c42004c00f0286006c0048121012e000c00f81230042143c5a34021801e16e40c481e702b608042758021023e0b6c02885e10bd2333431a8199048608ac57240218a1e031a004c003001e05240b3818b007600245848a6916020d7400540098012025c09181b9008500260a48cef0006059c0c5803b03120804090809702ba002453a8a5b14da009c1c68a7b00ea13e453740098b7216ec1d7858f00121eb4591400989d600845948ae9001213e458f402189d600842f085e30ca217ac17d8027152613e4545415d801e2c245348a85160209ac0104149801e007c0a1c50f1621007e00f81238a1e29ea00fc097003e010e2878af0803f048404b812d0286007c275800321d633342f08ea50246143c5a3804300422bfa0a1c4eb012e000c5318ad515ba002456d84f915c104b6096814314c606e456a4143837e06c2096c00f14d22b5c0da8ae68243000c285812c812f003c2dc81210286142c3db809715c2088c0974097801e16e40b280968287003c0a181210a12078a0a1c02d02ca04840d64125850a22fa091c0030a1e2d62090c503000613ec5ac800a809314940b6404395c2003c2dc8229025d000e001800f0016010c02485090a1e048453b812314da0d445a98a6e824729dc2c7832f079e437a090c00300860124287800f0a122d4c0d7800b001e163c0908123161a0494598404994f62b845a680390245010e0058003001e022c0a181490a1e2c4457081bf003e05740be8043009213ac0078b110bc23334875850315e1010e0078b11069636dc1a38d9d084a2d4400b8b3b177206a41dc804315e105760078b11037e163c19783a1070a09b4549414f8a0637046e141498006051600781e31e8607620a1c00314f6143c284800f163504961a98b25065e0e841c2826d1521048e005800f0b1e0d7c1ac8b1f16060cbc1d081bf070a09b4545412194c62b6c1ac8ade80c7003c534835f160100e62dd85b90016018c66d90db082600e47248264812f079c0c4400382f20ef40428097024229b4001833b00b2002c2dd85710b1e003410a84e90d52197c33e83630872311421e81e11c922a74821818d0616125c06a84c28007002c0078b010036163c0be8b1f039214241ac8ae909d62c94116808b00060bdc56286150506003410a82e91dfe03e40a284b7026a2c9a090c58f00160cbc02c8283001a085477f83cf01f1034601d800f0b1e16e40c4839503160cdc1d082ca812f016408f408580b2163c0068bd5042901660078c9e808f163c00682150642008a007c00f008e0734873400f810a003c02381d714ca0954016800f001605242c7800d042a078418e8a6d148a340c02c8823005a003c0a4827f01a6297a023c00f008d021600790e7008f021453d400f801e05242dc8d0d0b76011c0c18ad1011a0e92023c149001e02dc2c7832f0292003c686800b00c62d3422b84a1011a011a025c53b0695011e59d8b4700962ca2007c047001e439c59a400f812e011c007800b0b1e0d5c1a98b471646143c1978253070a062409080d115b9025e02385570036053a023c08d035e053c0e9804715b60734575815d005a007c007800b0292163c2dc8b2f12ca0d841978d03166201241c284570bc2178c35d85fb0c2e2a2c35b8b9d153e443c0698eab02462ab404b8ab8808f06bc0a781cd03a6003c00581490b1e16e41ab835906a6023456e8b2315da2d0400f832f1a0600b422b83850d7612840928b9d221e034c557827f008e43fc0a5800d0236208a023caaf008e) (ReplayFast.packedGroup 6 0x1efa067c011101103360088800818f00443f440c38022293a060c01111fd02fe00889268173004449540b780221f72056c0110e75029600887d31165028e1f3800e8083435c0f98040802300b400840979b06003a049c367011f11c4007403d811200f2045c43d001501e60bc8078810b114468b40558a620152018c0310cc901de026800e800300042534071800201c203ac001192d01be0008d3480c700047334059800201da02bc00111b50156000865480a30004684404f80020cfa025c0010c7901260008c76808f00045f34041800211ba01fc001134500ee00088fc807300040b7403180020c02013c0010b7d00960008584804304e439d883b20ce225200fc7251951007623f800e802302fc079811b017203cc008811b0126063c24384551f6203840a580cf0d9215fc41b80350102049c2938c03098e07d41b540178002161a00ad07b0015003e450818d005a0a8c44c400d80023412004c3c10015001600089688007317c000c001001e000c65f80048007000c000800f01ce0bdc002c055023d000e000805500360004007858f0b7201ec87a817104521ed40c04001800a000c005800100120d7c0068017007210a43098c7f19ce018c283853715d2097c0dc879c801b0054000800b00120d641af8361000600341e68b2e802f0054000800b001210e40028003002e12ec0784017801e215476590ec802b437c00040098002000c2c7801500120f3462240098012297c000800b000a000c2c7832f14da0d444f48a6f18fe10a429b825e8013002400ac0010016000c007885514ea0d541ad8a6f1d9629b2004c0c1000210e407880050b1e12ec62240018016000c0008a77003e29bc0048a6d069e29ec2a78a748013000453b80050b1e340c0048a5f08460582004c58f065e00040078a69002a002400e83a1006a2e7453a83350042005c116822b14ca013c533401794c629c41d881af001e29a400280030a8225e400b8a671f2a171c31a805714d5005e00b80030a7207e2010c58f006a0cd4197806f0da1007600e8001002a00240d78a5b0b1e0cbc1c2800f14d2000c2a085bb0b72153c1d582ff1d4e028c5318025045a08ac532804914cd00760008a7a8013143453d4001801e163c000801d003e2c34592832f15a20bf463a838515223a9c004826d15bd007e0028003001e108400f84b7016e215200ec00100160d7400e80050006067c1e6801f0a9e2d3200fc58f0842115a00ec0050006003c42a8e711681000600580030b1e0004197817d001a0d741a9801e801b002c2c7832f001900060058001003a0d4c001817d06ba007e2a78b2e803b002c006c17d0006153c0184001870a003c2c7800d16622c0c00083a11516007435d8201041e444456d401d801e2c0c0d781bf01a22b6a000c00f1606163c2dc85bb000a000c42a8b2f003a115c2098423155a007c1d58b2b006a0ec419a801700422bac000813100fa2b1a010c4fb0345007e2c7845708260434597401d801e001425c801d003e2caa00ec00509722b1c2508b2f0006003c5818385007e15041d883cb0cde01042e38b14801b163c2dc800b000a000c1ab800d003a0f3425c8021221e2ce400b82f9076e00ec0138adc8077005c00781df2101009e0078b09070a000c2a081bf213617842f4864d0c6a0dc47ca81df0a2207e457b4021801e007e5ce808e803b163c0058357001a0e14002800f08ae108c0108b09155e007459c82ff173a3a9c547824915b900760058357001e000c2dc88550b1e16ec0028367075600d419a8017002a14340d181af15da1de42e38b18802b14ec001400d96822d342a78002801306fc09684fd15c1001600280590b1e08540028009002a02140058027065e003406e80d5164a2a7421e8e48801b003c5808b270b76163c562813505d2003454e80d909863114592400d801a006c016801d0282043c00f4027800a00861e88002802b003c0058015218e163c066401580060014004801516fe00840078027160200b4555813b0186053c5744027800600545bf853b18e900862a78b50802b00240028003002a00845a580271666163c005845706a60f341978b26804f00b4007858f19b60d2c0058457164e14dc1e68cbf031e27a2010c0150012010c5998cdb004e2c9a00ac009002a008401d8aad00870d64005403b99b62aac013c35f0015008600a8009000a000c2c78ab10042002c22b8353079a0cbc555401580120014001800f0276005420b8419005a00845868b310186076c57740218b1e115c007858f079a32fc197804700962c7a00ac00500b20782004c5bb0ae2163c2ba8a790012297c00a8a770862105c4cf84c302ae078200ac005002a000c007858f08ae0f3425f832f14da0bdc0234015801200145bf80150116298200ac00b001e29a42c7813d05d20bdc0748841001a0c740898a6c801329e42dd800914ee00542098e4914ba008406a8a610986129407c4015805a29e400a8cf514b900560048a77005a02ac72487a7082a00541a28a6e801300b400785bb01b2037417b80ad001a00246dc8127003f046c4284009801a003c056845300222142002c009003e009c209803b14be29dc00280d914b900ee007800310aa007c013803b082600240218b4101b2001455140438016003c0018855003e009c01d8413001215c42ba835706ba))) (q (q (ReplayFast.packedGroup 6 0x1e6000804900f20072044d1390079002e1a9800a810f0cf400540838882002a03ec459091d01e622c8108801f11cc007407188ea003a035c477001d019e1bc800e80cb0dec007405d8206003a02dc101001d015e1f9800e80ab1204007404f88fa003a026c3ed001d011e16486ea8027028400940158b4a0a32009c53d009d000600a8001002a000c0238c45001e011c06283db00260ab40088f990015011e4918014808304fc83540158226004c1568011099e001400a81ec802700140f68013001e16bc29e815b0082004479380470516147a023c00f0b5e232408940459e4e07b407082c30b6204e4717800a8073011409c800b091208043b081ed01c20b0c2d88047001e0f1416185b11e4e363c4d38237047a048c08290ef123602142d083e5217243dc01c8f54808f14f4071815b062244cc00840458402053c15680e105861c2c008404183e601040f683e101fa0502020c5410082020c0a040418a82020c073826700d603741478104802714b412b8057002500f601680dc806f02b402f80e7027e01fc044808d175100ae02f8a8c802708440bc8541002214f4054815b1b561a8c361802b21ae0104041837b04e2004c4f585451bb2048412080d0805707cc2c084db057a040c6ec8276804f056c09c83770b9a38f43b64013a20a008a006c0f1027e031a002c0470026001400683e301b6009c02a803d0a72004400785c9055a124406286e10225009e00980051885004e0168027002601140898011001600ac026843b1f2e05ac2d68c2a805714ec0ad40138026171c0158311009a10ec7cb80110a720702015c02d004e14e408c8539006e153c2a4801100b614ec0ad82ad09a60014007843b0056002a02dc2ad001e10ec2b780110046331414d40138a72004c026802d1932009a009c539005a009c083827100262624026c5390a6200b403e824d055a0f840088f27058e16b479b86d2806f00dc023c02d004d00ee5b9800a806f00ec01b8531028e156201dc277007614ec5bc825904ed00ee00285390412168c0388f52806f00b401b854b0a76019c0d54037a20a14e401b803b008e02046fd875303ca05e415686930021011e29d8552806f00143928087055a0234008901b02f2077409740279856009c05b80e101ba0984288814f000a04e429d815b09a6017400880370b420194005849d001e011c49c8112808f038429d815b09a60034056815d18c900de01380e101ba14440a7853b02b600dc02e812300160cf41a581fb04c214ec0ad84d317ee09ec28a4027801600441f0805d004e001c3fb8214804f14ec101801102b614c42d6805d000a009c023805b04c201345d1405b9062049c06587f7017e122405c404d8a620f840f08011033a0f740078f870429011e060812d0196067408d848901b100de026853b18a2016c0e681c900f2088c29c8ea1055a013402d800b039207340e7853b02b600442668f2718a2064409a80dd01c202dc0a7859b04c2011c2d0812306960cf42788be918122ddc357817f02f6426c35186250bc213441ef8036808f06b401c83d7008d01e6026805b039207340e7853b18a2001429485310a5e15540058011022604e40a783bf0636442c37b8c0c80b714ec0ad804d00223c9c03c85290a6214bc156811301ba038405b809104c23e0416680a700b618fa048c0dd01c202dc52b80e680f314ec026806799562e52032c6050b91018624e800e809b0174026807d025d01760a883e101910136008853b02b6133462580e0800b0014089804d001e004429d853902b60ab41b783f70d72016e3338064808f18dc3598e16807b0f84298803d008e14e41568923004602441f08e8f028200440bc8cc501d9011e01e83e10a62011c15f8222808f011c01e81790a720ab41f080fd0022008c0a08ee90429011e00b801100160114007806707c2016c156853702b6133405780470a3e05e427386a90cfa40ac09c404787c20852015c1411da616bc32b802b0cf20c74023887c80b7019c288805a807b00f4126807c80b7011400783e1055a16b449181411e4e195c33c80f9008f00448158214807b00f41598047055607cc298807902c5011e1f08023001607cc008831b00ba0ab415782b300ce00f4298809d00f600ec7c3805b065e01846f384570102011c569409d87c214c411481791c62133c2d681410dcd01760f982ad0022133c00581e507c214c400780231c120c6c04e86b900ba199c0af409d899e0dbc704831b067101f61f0811e80cf094c298803f131e015c001803d03260cbc03e822504460f4c03d806702ca09a4138809d0b8e14e408c86f301d2144c21280d282cb0af44e98eb301d101f600881e503e63a34156403d807a01f40a3c24d04ed01f61f08230807b0f841188531028e01f401e910102f2058e1568011099e0f840a085ad0de105861f284511e15057e6e482288023004445940218022008202fc01100bd057600881ca82b7004445c41518022066a0a7c011200d032600880c8829b00440bb4149802205420a2c0112235050e0088fea8283004428b413b8022288209ac0110e1d04c60088a34825b004447d4127802224c2091c01111290486008897e823700444734113802221da086c0110edd03ce008877481e3004439040e780222142070c01110750376008882281b3004447940d18022) (ReplayFast.packedGroup 6 0x3e402180e1220a009c000803280571b5434d8034800303840138001005602b201ac0ab0069002600480ad006f009c0704033800a07b40208112805712840878005016e07b4073805f006608fc09f803701ed002602380010276043c07080310086001405b81ed01ce044c091805f047e0f740298009005601fc0408b0680572a0c046802a80a700140f6810f00321b4c24885db18d631b4156853d0022056c4d5838718a9011e88280e08087038488285af00ee009c0008005016e07b4073805f027200cc11f807c806b00d436a866d0156028c0278071081e10e418880331c8e0e3c08b836701e6014c04740358786207403980348077001414140018002038201ac0a3009e3ab2018c027002900be02e806a802b441400380c5015a3b4c07380190922126c03081390b5e3a5c3ad4007800e00541f285a108a201b200ac015000a0ea40178032802b00d4650801513ee0e841cb839f13ee0c4424490ef0022247401d8227006207bc15681491f4500ee244891d13ee0c44877801101723e8c15690b90a4e05cc6494035802a0ea400283d4806314cc0f890b9044e0e742934015802a00be24490ef08a227dc110831107ca1e246508011000e168405c8fa3055a247485c805904de14f402389ab02b500560178ca1002a021402785af000e0534008858b022633140188e01024900c65f7803b0a0e04ba00ac015000e02e200ac0350e8600bc00a803b1d96058200ac31100223e8c15680150b5e02fa00ac6f708a23284016804f21de029402b80151a5210ac06a82111ee600c4057809b05dd00d61888ca108a200bc1f2800700761694765842d006a018201dc0050a1100d62d781410022162c089805f1c8d0056228804f014a005403a8508805f0f94017804f08a2021405282ff00c2023a017c03513a2114461c8c410076010c17f8333005e2e5a01acc3f022600d40088cc5185e0bf40038ca108a2310461c8043172e01ec02f8bae806b11440528011006a30bc6628112806b32846208767080e42441998bb5005e00d45cb8baf008630e405e810d01e6030c1b7813d01820ab2061c0eb085208d2060cb490022162c5ef909d17a2116c6518153021502f608a909d17a102e60648027029902861eb8c010145016e02d80e6808b02dc14c804500b60244073405b816e162c0f685b11be101560628c450162362a020c0e7028202b400c84910081012e2468023009600fc02a805b00cb02c4050405b89160852025c48701f100fe0a88027800200fc104853d000a00047fb8143007e012c10480650022162c013805b0b5e1b4c07381390bb60a0c4d48112804f3fdc1418ff7007e012c008806501ce044c11f8026809700fc02540a587ca1e24749403f800200fc05280b9017a050c03b85af00221fac1bb80bfa26614f40ad40bd8a7a025205cc0050a6a00fa052c0010a56029205ac0cd0266033a057c50f07aa04bc0c48bf280cb000405b405780ae019403540a98242313c42140a787b6031202dc48b00b6028c03580df017a019405a40a19d2e3e2204ac16902b60044266858b02ae01a403b899b1f9a025409180e101ba080c1ee808704c234ba04ec08b1e99024622e8168801307b400481128113030c627813080f3013c04740718146013c205404780ce00740fb8eaf00d5006600780b70032011c089800503da01a4004900e80d316bc03b4047809a0064242800f016e053403b85af1bae192480783bd098a130409e82eb059a172422a80da805313141de900e8033013409c80ad00f2003c09f804701c2022400c8029016d006605b85af0b5a0074156800500e2019c29581ed00ba023c11f857f00ae34440fa89e5003201a41d54089815a04e400780b702260e4c30485db000a26a40f6407982720b6c00780b701ea01e42d785ad055a00140f6823f00e2044c02f83c300fb00dc5858081150d01c600e806700e101e600780b7015a00140f68029827200a4361813318a9013600281ec808f003c05b829900430014022400f815a000407080050b6207b400181130042039c0238cdd00f201f409c8713013a013404480f5001e013c62240898042039c056800101c216c40238cdd011101f62d8804719ba024403b4079800a07b40018113015a000407085b10042039c023868502921244020813900ee126c07d861b0245013602680a3133d0086001800101c216c40a480210da6176c089800503da01dc4f5813880df01dc09c800503da1244030899f1d0900860018113000203840a480ad01f600840378483018a0f6c03c82ad0a7a056c60f80dd0b360004070826102a616c412782f5059a424c31f86a5099a004203cc00101c23fc4347864502b2093c17a82cd05aa424c06e406f8002038407d811300de0ab40088079000e048c1ee8cc501fd01e608980c506ee0f6c07f40218002038405680fb0006044c2d881490dd61a14010800700fa03140378cc88007000407085b1029202b429986eb0d0a000c0248d1d003a031406d80fb1fea124472c85c901ba0b3468a4003800203842d88149000616dc32280ad20aa1a5409c807901ce027400e80a10246029c248808320a1029e03c8003000203842d88149000a16dc32281ed01ce02b482a8139027e027400e80a10d2a003c051899f026d02860268061001d0276073800101c202b4048c0fb0111)) (q (ReplayFast.packedGroup 5 0x9c0a080110b16001c00d852b02aa1fe40fa86eb0a4e1a141b380a9011237c4009401b80060054013801100320794156800b02821c2a00cc583129d00560058001004e05040018489002200542058b5508121e24059831103823f3c02c401580160004013814100061224008800d002a22d45d388eb1f9e0c44012805909aa056c89985af00ce00ba00ac52b080a02cc05d805901de09bc094400d8016000c22a8439000a009c008858b055a16b400f86950d8603e40f681330962003462a80e6801744140088f270002000c00281250d220084001800109120124002800b055a16b405c8012801714f400291050016000400184890092032404a82ad0b5a3c9c0f680130002000c04a8038802702d4700400b801614ac000400b80063474000400980ce028c03c4003809a150400180c5016e3b4c0058001002602e40708031004e048c05680090272267c06b801d00a20ab4102801080270114008400380020124769848d0005002e0028283018a002c05680e70b1a002c0078019016e1244011804101c2005409183d90026006c2a6855f00d204e44cf90510d2e1a7c341864b083a0bac13e803c8037002c2c6800f0082038400a812307b202dc00c84910c921a04175802d00360372011c58d00160064248800f0592010407080150246008c09c899f1949008e034809c8037022c0ba4013827e04e408885d100ed002e016803701ce0374167803f1da616c43758d1519ba03d462981e5008200041558e41027a07fa004c01301290006000912b0015000600d8ed3001200042d88299000a03240f6851d0225006e00381230016006c62e807f19a9006e0008145001212842d8800503da044c056801b009e028c793800f0daa00ac05b805f0c16047404f80f506ce01aa00dc0050012044c0f68001028a00a2005c0090076008c00d80070942000414c81510b6200141ea80e70246020c01480a300660d9c686800b0d2a207409f80ad1f3e0c4479386d680170f0c3308ca90d622cfc59683110016025c0728a728067006c00480010532054401d8023000e048c01480a3010616c403c84911e4e38b2014c0831e4e04aa00dc001053205442d8800909423b4c36a869b0076044c01980c500aa012c03280b107ae01bc04986d6801300140f680290012006c07c82ad00220004011807706de0a640a88f708053006c01a80f900ee000414c80c9055a02dc089814f01ce0dbc2ad80fb015a012c03b8001053203242d8814b0fd63b4c0538c6d092200a201ac0910271006e00d8139006a0414000845d00830044002805a806b3c9c09c8063001d002604c8138800303840048077220a) (ReplayFast.packedGroup 3 0x38003002e0002001c0030009001e00180050022162c00740058016010407040038002000c2448049001600040138141000600442c58007000a16442cf815b001a05540098439001216bc0f086eb0272021c1ee867f083500262e080088027002c00080030b3e056c2bd8027028212242048311226617042d78008801b00440028003000215ec005802702821224156800d138e1022002c003002a001422a84010022004c156800b0006009c0a0870b03ca0062009c001004e000c003800b03c214ac0a0858b01de0d9c0508138800b000c00a80a30b5e15fc002800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27958 : (runProg 6 (evenMask 217) (s27958,get4 s27958 0) p27958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h54 h64 h72 h76 h90 h94 h100 h114 h119 h124 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27958 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5296 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R Z5748 u124 124),Z1076,Z1076⟩,⟨Z2164,Z7623,Z2164,Z2164⟩,Z3427⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R (R Z5377 u26 26) u90 90),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨Z1358,Z6042,Z1358,Z1358⟩,(R u126 Z2384 126),Z3718⟩,⟨⟨Z635,Z5500,Z635,Z635⟩,⟨(R u65 Z1694 65),Z6502,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u119 Z2656 119),(R (R Z4261 u26 26) u90 90)⟩,⟨⟨(R Z885 u26 26),(R Z5639 u114 114),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z6854 u52 52),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u121 Z2962 121),(R (R Z5057 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5324 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1123 u94 94),Z5793,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2220,(R Z7728 u52 52),Z2220,Z2220⟩,Z3501⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5395 u26 26) u90 90) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,Z6146,Z1459,Z1459⟩,Z2454,Z3775⟩,⟨⟨Z680,(R Z5528 u100 100),Z680,Z680⟩,⟨Z1729,Z6606,Z1729,Z1729⟩,(R u119 Z2757 119),(R Z4935 u124 124)⟩,⟨⟨Z947,(R Z5664 u100 100),Z947,Z947⟩,⟨Z1963,Z6911,Z1963,Z1963⟩,(R u127 (R u121 Z3056 121) 127),Z5104⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5342 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1200,Z5829,Z1200,Z1200⟩,⟨Z2247,(R Z7844 u52 52),Z2247,Z2247⟩,Z3594⟩,⟨⟨Z493,Z5418,Z493,Z493⟩,⟨(R u62 Z1504 62),Z6307,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2501 u128 128),Z3826⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z5582 u124 124),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1788,Z6674,Z1788,Z1788⟩,Z2878,Z4955⟩,⟨⟨(R u28 Z984 28),(R Z5683 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2042,Z7266,Z2042,Z2042⟩,(R u127 (R u119 Z3254 119) 127),(R (R Z5181 u114 114) u124 124)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R (R Z5359 u26 26) u90 90) u100 100),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u57 Z1248 57),Z5970,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2318 u46 46),Z3661⟩,⟨⟨(R u76 Z583 76),(R (R Z5452 u100 100) u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1614,(R Z6394 u52 52),Z1614,Z1614⟩,Z2570,Z3861⟩,⟨⟨(R u1 Z819 1),Z5610,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1836,(R Z6777 u52 52),Z1836,Z1836⟩,(R u57 Z2939 57),(R Z4995 u100 100)⟩,⟨⟨(R Z1021 u92 92),(R (R Z5703 u100 100) u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u57 Z2100 57),(R Z7484 u52 52),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3351,(R Z5233 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5310 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1081,(R Z5755 u114 114),Z1081,Z1081⟩,⟨Z2183,Z7636,Z2183,Z2183⟩,Z3455⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R (R Z5382 u26 26) u90 90),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨(R Z1390 u92 92),Z6070,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u126 Z2391 126),Z3737⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5510,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1701 65),Z6514,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R Z4273 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u90 90) u114 114),Z5647,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1928,Z6859,Z1928,Z1928⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z5076 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5329 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1128 u94 94),(R Z5802 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2233,(R Z7801 u52 52),Z2233,Z2233⟩,Z3521⟩,⟨⟨Z436,(R (R Z5400 u26 26) u90 90),Z436,Z436⟩,⟨Z1470,Z6190,Z1470,Z1470⟩,Z2472,Z3782⟩,⟨⟨(R Z702 u94 94),Z5543,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1734,(R Z6622 u52 52),Z1734,Z1734⟩,(R u126 Z2800 126),(R (R (R Z4940 u26 26) u90 90) u100 100)⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z5668 u100 100),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1973,Z6941,Z1973,Z1973⟩,(R u121 Z3060 121),(R Z5109 u114 114)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R (R Z5346 u26 26) u90 90) u114 114),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1219,(R (R Z5841 u114 114) u124 124),Z1219,Z1219⟩,Z2254,Z3615⟩,⟨⟨(R Z518 u12 12),Z5434,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1516 62),Z6326,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2506 u128 128),Z3830⟩,⟨⟨(R u76 Z796 76),(R Z5590 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z6683 u52 52),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u119 Z2905 119),Z4971⟩,⟨⟨Z1000,(R Z5688 u100 100),Z1000,Z1000⟩,⟨(R Z2053 u8 8),Z7303,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z5195 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u72 Z286 72),(R (R Z5364 u26 26) u90 90),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u121 Z1274 121),Z5986,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2330,Z3674⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5464,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1623 28),Z6418,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R Z2586 u52 52) u54 54),Z3868⟩,⟨⟨(R u65 Z845 65),Z5617,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1873,Z6789,Z1873,Z1873⟩,(R u57 Z2943 57),(R Z4999 u100 100)⟩,⟨⟨Z1038,(R Z5715 u124 124),Z1038,Z1038⟩,⟨(R u121 Z2117 121),Z7505,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357,(R Z5245 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5316 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,Z5765,Z1093,Z1093⟩,⟨Z2188,Z7701,Z2188,Z2188⟩,Z3470⟩,⟨⟨(R u1 Z389 1),(R (R Z5386 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1401 28),Z6086,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2401,Z3756⟩,⟨⟨Z653,(R Z5519 u124 124),Z653,Z653⟩,⟨Z1712,(R Z6526 u52 52),Z1712,Z1712⟩,Z2719,(R (R (R Z4307 u26 26) u90 90) u124 124)⟩,⟨⟨Z917,(R Z5654 u100 100),Z917,Z917⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6867 u52 52),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3018,(R (R Z5080 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5333 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z5809 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2238,(R Z7813 u52 52),Z2238,Z2238⟩,Z3546⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5405 u26 26) u90 90) u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1485,Z6218,Z1485,Z1485⟩,(R (R Z2480 u46 46) u64 64),Z3787⟩,⟨⟨(R u7 Z710 7),(R Z5557 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u100 100),Z6638,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 Z2813 126),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨Z971,(R Z5673 u100 100),Z971,Z971⟩,⟨(R u7 Z1981 7),Z7064,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z5132 u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R (R Z5350 u26 26) u90 90) u124 124),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1223,(R (R Z5855 u114 114) u124 124),Z1223,Z1223⟩,(R u76 Z2272 76),Z3642⟩,⟨⟨Z535,(R Z5444 u100 100),Z535,Z535⟩,⟨Z1580,(R Z6342 u52 52),Z1580,Z1580⟩,(R u57 Z2515 57),Z3837⟩,⟨⟨Z800,(R Z5594 u100 100),Z800,Z800⟩,⟨Z1820,(R Z6702 u52 52),Z1820,Z1820⟩,(R u119 Z2911 119),Z4980⟩,⟨⟨Z1008,(R (R Z5693 u100 100) u114 114),Z1008,Z1008⟩,⟨(R u72 Z2072 72),(R Z7390 u52 52),(R u72 Z2072 72),(R u72 Z2072 72)⟩,Z3323,(R (R Z5199 u26 26) u90 90)⟩⟩,⟨⟨⟨Z291,(R (R Z5368 u26 26) u90 90),Z291,Z291⟩,⟨(R u121 Z1280 121),Z6006,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2342 u125 125),Z3691⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5470,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6442 u52 52),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R Z2637 u52 52),Z3876⟩,⟨⟨(R u65 Z853 65),(R Z5623 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z6813,Z1894,Z1894⟩,(R u121 Z2949 121),Z5026⟩,⟨⟨Z1056,(R Z5723 u124 124),Z1056,Z1056⟩,⟨(R u121 Z2125 121),(R Z7550 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3382,(R (R Z5252 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5320 u26 26) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1108,(R (R Z5777 u114 114) u124 124),Z1108,Z1108⟩,⟨Z2207,(R Z7716 u52 52),Z2207,Z2207⟩,Z3491⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z6126,Z1447,Z1447⟩,(R u127 Z2430 127),Z3761⟩,⟨⟨(R Z675 u46 46),(R Z5524 u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1723,Z6582,Z1723,Z1723⟩,(R Z2744 u54 54),Z4639⟩,⟨⟨Z940,(R Z5658 u100 100),Z940,Z940⟩,⟨Z1952,(R Z6879 u52 52),Z1952,Z1952⟩,(R u57 Z3032 57),(R (R Z5084 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5337 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1191,Z5819,Z1191,Z1191⟩,⟨Z2242,(R Z7825 u52 52),Z2242,Z2242⟩,Z3581⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5410 u26 26) u90 90) u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6266,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2487,Z3805⟩,⟨⟨(R u7 Z722 7),(R Z5566 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6654,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u127 (R u119 Z2853 119) 127),(R (R Z4949 u26 26) u90 90)⟩,⟨⟨Z976,(R (R Z5678 u100 100) u124 124),Z976,Z976⟩,⟨(R u7 Z1992 7),(R Z7200 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3204 126),(R Z5142 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u72 Z1227 72),Z5939,(R u72 Z1227 72),(R u72 Z1227 72)⟩,Z2295,Z3651⟩,⟨⟨(R u76 Z576 76),(R (R Z5448 u100 100) u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1600 u79 79) u87 87),Z6370,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,(R u121 Z2548 121),Z3854⟩,⟨⟨(R u72 Z804 72),Z5601,(R u72 Z804 72),(R u72 Z804 72)⟩,⟨Z1827,Z6726,Z1827,Z1827⟩,(R Z2930 u128 128),(R Z4991 u100 100)⟩,⟨⟨(R Z1017 u92 92),(R Z5698 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2086 57),Z7469,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3331,(R (R Z5203 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z5373 u26 26) u90 90),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u28 Z1344 28),Z6018,(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R Z2347 u125 125),Z3710⟩,⟨⟨Z605,Z5478,Z605,Z605⟩,⟨Z1659,Z6478,Z1659,Z1659⟩,(R u119 Z2645 119),Z3881⟩,⟨⟨Z864,Z5629,Z864,Z864⟩,⟨Z1905,Z6831,Z1905,Z1905⟩,(R u121 Z2955 121),Z5048⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5736 u124 124),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R Z2157 u46 46),(R Z7586 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3413,(R Z5275 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5301 u114 114) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,(R Z5750 u124 124),Z1077,Z1077⟩,⟨Z2171,(R Z7625 u52 52),Z2171,Z2171⟩,Z3428⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R (R Z5378 u26 26) u90 90),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨Z1381,Z6057,Z1381,Z1381⟩,(R u126 Z2386 126),Z3719⟩,⟨⟨Z644,(R Z5501 u124 124),Z644,Z644⟩,⟨(R u65 Z1695 65),Z6506,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u119 Z2658 119),(R (R Z4263 u26 26) u90 90)⟩,⟨⟨Z891,(R (R Z5641 u114 114) u124 124),Z891,Z891⟩,⟨(R (R Z1923 u69 69) u103 103),Z6856,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u121 Z2963 121),(R (R Z5073 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5325 u26 26) u90 90) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1124 u94 94),(R Z5794 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2222,(R Z7774 u52 52),Z2222,Z2222⟩,Z3503⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,Z6150,Z1461,Z1461⟩,Z2459,Z3776⟩,⟨⟨Z683,(R Z5529 u100 100),Z683,Z683⟩,⟨Z1730,Z6610,Z1730,Z1730⟩,(R u119 Z2758 119),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨Z952,(R Z5665 u100 100),Z952,Z952⟩,⟨Z1969,Z6912,Z1969,Z1969⟩,(R u127 (R u121 Z3057 121) 127),Z5105⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5343 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1203 u8 8),(R Z5830 u124 124),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2248,(R Z7846 u52 52),Z2248,Z2248⟩,Z3595⟩,⟨⟨(R Z514 u12 12),Z5423,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 Z1509 62),Z6314,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2503 u128 128),Z3827⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z5587 u100 100),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1805,Z6675,Z1805,Z1805⟩,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z4958⟩,⟨⟨(R u28 Z987 28),(R Z5684 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2044,Z7267,Z2044,Z2044⟩,(R u127 (R u119 Z3255 119) 127),(R Z5188 u124 124)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R (R Z5360 u26 26) u90 90) u100 100),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u57 Z1251 57),Z5974,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R Z2319 u46 46),Z3665⟩,⟨⟨(R u76 Z585 76),Z5456,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1617 28),(R Z6395 u52 52),(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R (R Z2581 u52 52) u54 54),Z3862⟩,⟨⟨(R u1 Z823 1),(R Z5611 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1839 u52 52),Z6785,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u57 Z2940 57),(R (R Z4996 u100 100) u114 114)⟩,⟨⟨(R Z1022 u92 92),(R (R Z5705 u100 100) u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u57 Z2102 57),(R Z7486 u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3352,(R Z5235 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5313 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R Z5759 u124 124),Z1082,Z1082⟩,⟨Z2185,Z7656,Z2185,Z2185⟩,Z3456⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R (R Z5383 u26 26) u90 90),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨(R Z1391 u92 92),Z6074,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u126 Z2393 126),Z3738⟩,⟨⟨(R Z650 u69 69),Z5513,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1703 65),Z6515,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2714 u114 114) u124 124),(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z5648 u124 124),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1931,(R Z6861 u52 52),Z1931,Z1931⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z5077 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5330 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1132 7),(R Z5803 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2234,(R Z7806 u52 52),Z2234,Z2234⟩,Z3531⟩,⟨⟨Z440,(R (R (R Z5401 u26 26) u90 90) u124 124),Z440,Z440⟩,⟨Z1472,Z6202,Z1472,Z1472⟩,(R (R Z2475 u46 46) u64 64),Z3783⟩,⟨⟨(R Z703 u94 94),(R Z5549 u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1743,Z6630,Z1743,Z1743⟩,(R u126 Z2806 126),(R (R Z4941 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R Z5669 u100 100),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z1974,Z6942,Z1974,Z1974⟩,(R (R Z3092 u52 52) u64 64),Z5111⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z5347 u26 26) u90 90),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u72 Z1220 72),(R Z5845 u124 124),(R u72 Z1220 72),(R u72 Z1220 72)⟩,Z2256,Z3619⟩,⟨⟨(R u76 Z522 76),Z5435,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1520 62),Z6330,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2507,Z3831⟩,⟨⟨(R u76 Z797 76),(R Z5591 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6690,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u119 Z2907 119),(R Z4973 u114 114)⟩,⟨⟨Z1002,(R Z5689 u100 100),Z1002,Z1002⟩,⟨(R Z2054 u8 8),Z7364,(R Z2054 u8 8),(R Z2054 u8 8)⟩,Z3317,(R (R (R Z5196 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z5365 u26 26) u90 90),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u121 Z1276 121),Z5994,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2334,Z3675⟩,⟨⟨(R u76 Z594 76),Z5465,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1630 u64 64),Z6422,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2613,Z3873⟩,⟨⟨(R u65 Z847 65),Z5618,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1874,(R Z6791 u52 52),Z1874,Z1874⟩,(R u57 Z2945 57),(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z1041,Z5717,Z1041,Z1041⟩,⟨(R u121 Z2119 121),(R Z7520 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373,(R Z5247 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5317 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1098 u54 54),(R Z5766 u124 124),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2189,Z7707,Z2189,Z2189⟩,Z3471⟩,⟨⟨(R u1 Z392 1),(R (R Z5387 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1403 28),(R Z6094 u52 52),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2402,Z3757⟩,⟨⟨Z654,(R Z5521 u100 100),Z654,Z654⟩,⟨Z1715,(R Z6527 u52 52),Z1715,Z1715⟩,(R (R Z2740 u54 54) u55 55),(R Z4473 u100 100)⟩,⟨⟨Z922,(R Z5655 u100 100),Z922,Z922⟩,⟨(R (R Z1949 u46 46) u54 54),Z6869,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3020 57),(R (R Z5081 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5334 u26 26) u90 90) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),Z5811,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2239,(R Z7815 u52 52),Z2239,Z2239⟩,Z3547⟩,⟨⟨(R u76 Z470 76),(R (R (R (R Z5406 u26 26) u90 90) u114 114) u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1487,(R Z6226 u52 52),Z1487,Z1487⟩,Z2481,Z3789⟩,⟨⟨(R u7 Z713 7),(R Z5560 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6642,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u126 Z2818 126),(R (R (R Z4946 u26 26) u90 90) u114 114)⟩,⟨⟨(R u28 Z972 28),(R (R Z5674 u100 100) u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1984 7),Z7078,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z3183 62),(R Z5135 u100 100)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R (R Z5352 u26 26) u90 90) u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u72 Z1224 72),(R (R Z5858 u114 114) u124 124),(R u72 Z1224 72),(R u72 Z1224 72)⟩,(R u76 Z2275 76),Z3645⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5445 u100 100),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u127 Z1583 127),(R Z6343 u52 52),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u57 Z2518 57),Z3839⟩,⟨⟨(R u76 (R u72 Z801 72) 76),(R Z5595 u100 100),(R u76 (R u72 Z801 72) 76),(R u76 (R u72 Z801 72) 76)⟩,⟨Z1822,(R Z6703 u52 52),Z1822,Z1822⟩,(R u119 Z2914 119),Z4983⟩,⟨⟨Z1009,(R (R Z5694 u100 100) u114 114),Z1009,Z1009⟩,⟨(R u72 Z2076 72),Z7461,(R u72 Z2076 72),(R u72 Z2076 72)⟩,Z3325,(R (R Z5200 u26 26) u90 90)⟩⟩,⟨⟨⟨Z292,(R (R Z5369 u26 26) u90 90),Z292,Z292⟩,⟨(R Z1282 u90 90),Z6009,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R Z2344 u125 125),Z3696⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5471 u124 124),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6462,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R (R Z2638 u52 52) u55 55),Z3877⟩,⟨⟨(R u65 Z854 65),(R Z5626 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1896,Z6814,Z1896,Z1896⟩,(R u121 Z2951 121),Z5033⟩,⟨⟨Z1058,Z5729,Z1058,Z1058⟩,⟨(R u121 Z2126 121),(R Z7559 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384,(R Z5253 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5321 u26 26) u90 90) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z5784 u124 124),Z1114,Z1114⟩,⟨Z2210,Z7720,Z2210,Z2210⟩,Z3495⟩,⟨⟨(R u65 Z418 65),(R (R Z5392 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1450,Z6134,Z1450,Z1450⟩,(R u127 Z2433 127),Z3762⟩,⟨⟨(R Z676 u46 46),(R Z5525 u100 100),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1724,(R Z6594 u52 52),Z1724,Z1724⟩,(R u119 Z2748 119),(R (R Z4905 u26 26) u90 90)⟩,⟨⟨Z941,(R Z5660 u100 100),Z941,Z941⟩,⟨Z1953,(R Z6881 u52 52),Z1953,Z1953⟩,(R u57 Z3033 57),(R (R Z5085 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,Z5820,Z1193,Z1193⟩,⟨Z2243,(R Z7828 u52 52),Z2243,Z2243⟩,Z3589⟩,⟨⟨(R u76 Z481 76),(R (R Z5412 u26 26) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6286 u52 52),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2489,Z3806⟩,⟨⟨(R u7 Z723 7),(R Z5573 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R Z6666 u52 52),Z1765,Z1765⟩,(R u127 (R u119 Z2856 119) 127),(R (R (R Z4950 u26 26) u90 90) u124 124)⟩,⟨⟨(R u28 Z978 28),(R Z5680 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1995 7),(R Z7225 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3205 126),(R Z5151 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u72 Z1228 72),Z5954,(R u72 Z1228 72),(R u72 Z1228 72)⟩,Z2310,Z3653⟩,⟨⟨(R u76 Z577 76),(R Z5449 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1606,Z6374,Z1606,Z1606⟩,(R u121 Z2550 121),Z3858⟩,⟨⟨Z811,Z5603,Z811,Z811⟩,⟨Z1829,(R Z6729 u52 52),Z1829,Z1829⟩,(R u57 Z2935 57),(R Z4992 u100 100)⟩,⟨⟨(R Z1018 u92 92),(R Z5699 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u57 Z2089 57),Z7470,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3335,(R (R Z5204 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u72 (R u71 Z361 71) 72),(R (R Z5374 u26 26) u90 90),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨(R u28 Z1346 28),(R Z6022 u52 52),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 Z2377 126),Z3712⟩,⟨⟨Z609,(R Z5479 u124 124),Z609,Z609⟩,⟨(R u1 Z1663 1),(R Z6486 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u119 Z2646 119),(R Z4205 u100 100)⟩,⟨⟨Z871,(R Z5630 u124 124),Z871,Z871⟩,⟨Z1914,Z6834,Z1914,Z1914⟩,(R u121 Z2956 121),Z5051⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R Z5741 u114 114) u124 124),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R Z2159 u46 46),(R Z7603 u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3422,Z5282⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5305 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1078,Z5753,Z1078,Z1078⟩,⟨Z2177,(R Z7628 u52 52),Z2177,Z2177⟩,Z3430⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R (R Z5379 u26 26) u90 90),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨(R Z1388 u92 92),Z6058,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u126 Z2388 126),Z3733⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5503,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1698 65),Z6510,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2663,(R (R Z4269 u26 26) u90 90)⟩,⟨⟨Z902,Z5643,Z902,Z902⟩,⟨Z1924,Z6857,Z1924,Z1924⟩,(R (R u121 Z2964 121) u125 125),(R (R Z5074 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5327 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1126 u94 94),(R Z5796 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2224,Z7798,Z2224,Z2224⟩,Z3505⟩,⟨⟨(R u65 Z430 65),(R (R Z5398 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,(R Z6162 u52 52),Z1464,Z1464⟩,Z2461,Z3778⟩,⟨⟨(R Z699 u94 94),(R (R Z5530 u100 100) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1731,Z6614,Z1731,Z1731⟩,(R u119 Z2761 119),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨Z958,(R (R Z5666 u100 100) u114 114),Z958,Z958⟩,⟨Z1971,Z6919,Z1971,Z1971⟩,(R u121 Z3058 121),Z5107⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5344 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1205 u8 8),Z5832,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2250,(R Z7849 u52 52),Z2250,Z2250⟩,Z3596⟩,⟨⟨(R Z515 u12 12),Z5427,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1510 62),Z6318,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2504 u128 128),Z3828⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z5588 u100 100),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6678,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z4963⟩,⟨⟨Z997,(R (R Z5685 u100 100) u124 124),Z997,Z997⟩,⟨Z2047,(R Z7270 u52 52),Z2047,Z2047⟩,(R u127 Z3256 127),(R (R Z5193 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R (R (R Z5361 u26 26) u90 90) u100 100) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u57 Z1253 57),Z5978,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2320 u46 46),Z3671⟩,⟨⟨(R u76 Z587 76),Z5461,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1618 28),Z6402,(R u28 Z1618 28),(R u28 Z1618 28)⟩,(R (R Z2582 u52 52) u54 54),Z3863⟩,⟨⟨(R u65 Z840 65),Z5614,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1844 u52 52),Z6786,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u57 Z2941 57),(R Z4997 u100 100)⟩,⟨⟨Z1023,Z5709,Z1023,Z1023⟩,⟨(R u121 Z2112 121),(R Z7499 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3353,(R Z5241 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5314 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,Z5763,Z1087,Z1087⟩,⟨Z2186,Z7662,Z2186,Z2186⟩,Z3458⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R (R (R Z5384 u26 26) u90 90) u114 114),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨(R Z1392 u92 92),Z6081,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u126 Z2394 126),Z3739⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5515 u114 114),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1704 65),Z6518,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z4291 u26 26) u90 90) u114 114)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5650 u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1937,Z6864,Z1937,Z1937⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z5078 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5331 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),(R (R Z5805 u114 114) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2236,Z7808,Z2236,Z2236⟩,Z3534⟩,⟨⟨Z458,(R (R (R Z5403 u26 26) u90 90) u114 114),Z458,Z458⟩,⟨Z1473,Z6206,Z1473,Z1473⟩,(R (R Z2477 u46 46) u64 64),Z3784⟩,⟨⟨(R Z704 u94 94),Z5551,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1756,Z6633,Z1756,Z1756⟩,(R u126 Z2807 126),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5670 u100 100) u124 124),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1975,(R Z7014 u52 52),Z1975,Z1975⟩,(R u62 (R u57 Z3129 57) 62),(R Z5127 u100 100)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5348 u26 26) u90 90),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1221,(R Z5848 u124 124),Z1221,Z1221⟩,Z2259,Z3620⟩,⟨⟨(R u76 Z523 76),Z5440,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1553,Z6334,Z1553,Z1553⟩,(R u57 Z2509 57),Z3833⟩,⟨⟨(R u72 Z798 72),(R (R Z5592 u100 100) u114 114),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6694 u52 52),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u119 Z2908 119),Z4976⟩,⟨⟨Z1003,(R Z5690 u100 100),Z1003,Z1003⟩,⟨Z2070,Z7373,Z2070,Z2070⟩,Z3318,(R (R Z5197 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u72 Z288 72),(R (R Z5366 u26 26) u90 90),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u121 Z1277 121),Z5998,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2336,Z3677⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5466,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1640,Z6430,Z1640,Z1640⟩,(R (R Z2634 u52 52) u55 55),Z3874⟩,⟨⟨(R u65 Z849 65),(R Z5619 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1877,(R Z6804 u52 52),Z1877,Z1877⟩,(R u57 Z2947 57),Z5009⟩,⟨⟨Z1046,(R Z5719 u114 114),Z1046,Z1046⟩,⟨(R u121 Z2121 121),Z7535,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3375,(R Z5250 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5318 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1100 u54 54),(R Z5768 u114 114),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2194,Z7708,Z2194,Z2194⟩,Z3472⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5388 u26 26) u90 90) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u28 Z1412 28),(R Z6095 u52 52),(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R Z2426 u63 63),Z3759⟩,⟨⟨Z657,(R Z5522 u100 100),Z657,Z657⟩,⟨Z1718,Z6574,Z1718,Z1718⟩,(R (R Z2741 u54 54) u55 55),(R Z4475 u100 100)⟩,⟨⟨Z926,(R Z5656 u100 100),Z926,Z926⟩,⟨(R (R Z1950 u46 46) u54 54),Z6874,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z3021 57),(R (R (R Z5082 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5335 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5814 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2240,Z7818,Z2240,Z2240⟩,Z3550⟩,⟨⟨Z473,(R (R Z5408 u26 26) u90 90),Z473,Z473⟩,⟨Z1490,(R Z6227 u52 52),Z1490,Z1490⟩,Z2484,Z3801⟩,⟨⟨(R u7 Z714 7),Z5562,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6646 u52 52),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R Z2821 u114 114),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨Z973,(R Z5675 u100 100),Z973,Z973⟩,⟨(R u7 Z1986 7),(R Z7165 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 Z3190 62),(R (R Z5136 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u72 Z1225 72),(R Z5866 u124 124),(R u72 Z1225 72),(R u72 Z1225 72)⟩,(R u76 Z2281 76),Z3647⟩,⟨⟨(R u76 Z573 76),(R Z5446 u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u127 Z1586 127),Z6350,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u121 Z2544 121),Z3840⟩,⟨⟨(R u76 (R u72 Z802 72) 76),(R (R Z5596 u100 100) u124 124),(R u76 (R u72 Z802 72) 76),(R u76 (R u72 Z802 72) 76)⟩,⟨Z1823,Z6723,Z1823,Z1823⟩,Z2916,(R Z4985 u114 114)⟩,⟨⟨Z1012,(R (R Z5695 u100 100) u114 114),Z1012,Z1012⟩,⟨(R (R Z2077 u100 100) u103 103),Z7463,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3326,(R (R Z5201 u26 26) u90 90)⟩⟩,⟨⟨⟨Z293,(R (R Z5370 u26 26) u90 90),Z293,Z293⟩,⟨Z1341,Z6010,Z1341,Z1341⟩,(R Z2345 u125 125),Z3707⟩,⟨⟨Z599,Z5473,Z599,Z599⟩,⟨(R (R Z1656 u94 94) u128 128),Z6466,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u119 Z2640 119),Z3878⟩,⟨⟨(R u65 Z856 65),Z5627,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,(R Z6816 u52 52),Z1902,Z1902⟩,(R u121 Z2952 121),(R Z5040 u124 124)⟩,⟨⟨Z1067,(R Z5730 u124 124),Z1067,Z1067⟩,⟨(R u121 Z2128 121),(R Z7562 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385,(R Z5254 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5322 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1115,(R Z5786 u124 124),Z1115,Z1115⟩,⟨Z2212,Z7723,Z2212,Z2212⟩,Z3498⟩,⟨⟨(R u65 Z421 65),(R (R Z5393 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1453,Z6138,Z1453,Z1453⟩,(R u127 Z2439 127),Z3763⟩,⟨⟨(R Z677 u46 46),(R (R Z5526 u100 100) u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1726,(R Z6595 u52 52),Z1726,Z1726⟩,(R u119 Z2749 119),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z942,(R (R Z5661 u100 100) u124 124),Z942,Z942⟩,⟨Z1957,Z6897,Z1957,Z1957⟩,(R u57 Z3034 57),(R (R (R Z5086 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5340 u26 26) u90 90) u100 100),Z87,Z87⟩,⟨Z1195,(R Z5823 u114 114),Z1195,Z1195⟩,⟨Z2244,Z7833,Z2244,Z2244⟩,Z3591⟩,⟨⟨Z484,(R (R (R Z5413 u26 26) u90 90) u124 124),Z484,Z484⟩,⟨(R (R Z1498 u94 94) u125 125),Z6305,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2491,Z3808⟩,⟨⟨Z758,(R (R Z5575 u114 114) u124 124),Z758,Z758⟩,⟨Z1773,(R Z6667 u52 52),Z1773,Z1773⟩,(R u127 (R u119 Z2862 119) 127),Z4953⟩,⟨⟨(R u28 Z981 28),(R (R Z5681 u100 100) u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2030,(R Z7246 u52 52),Z2030,Z2030⟩,(R u126 Z3207 126),(R Z5155 u124 124)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114),Z247,Z247⟩,⟨(R Z1230 u87 87),Z5958,(R Z1230 u87 87),(R Z1230 u87 87)⟩,Z2313,Z3656⟩,⟨⟨(R u76 Z579 76),(R Z5450 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1611 28),Z6382,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u121 Z2551 121),Z3859⟩,⟨⟨(R u1 Z814 1),Z5605,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R Z6746 u52 52),Z1831,Z1831⟩,(R u57 Z2936 57),(R Z4993 u100 100)⟩,⟨⟨Z1019,(R (R Z5700 u100 100) u124 124),Z1019,Z1019⟩,⟨(R u57 Z2095 57),Z7479,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3337,(R (R (R Z5206 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u72 (R u71 Z362 71) 72),(R (R Z5375 u26 26) u90 90),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨(R u28 Z1347 28),Z6034,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 Z2380 126),Z3713⟩,⟨⟨Z631,Z5485,Z631,Z631⟩,⟨(R u65 Z1689 65),(R Z6487 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2649,(R (R Z4253 u26 26) u90 90)⟩,⟨⟨Z877,(R Z5632 u114 114),Z877,Z877⟩,⟨(R (R Z1919 u69 69) u103 103),Z6835,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u121 Z2957 121),(R Z5052 u124 124)⟩,⟨⟨(R Z1074 u69 69),Z5743,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2161 u46 46),Z7607,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3424,(R Z5283 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5308 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,Z5754,Z1079,Z1079⟩,⟨Z2180,(R Z7630 u52 52),Z2180,Z2180⟩,Z3452⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R (R (R Z5380 u26 26) u90 90) u124 124),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨(R Z1389 u92 92),Z6059,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u126 Z2390 126),Z3735⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5509 u100 100),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1700 65),Z6513,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2699,(R (R Z4271 u26 26) u90 90)⟩,⟨⟨(R Z911 u90 90),Z5644,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1925,Z6858,Z1925,Z1925⟩,Z2965,(R (R Z5075 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5328 u26 26) u90 90) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1127 u94 94),(R Z5800 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2230,Z7799,Z2230,Z2230⟩,Z3519⟩,⟨⟨(R u65 Z431 65),(R (R Z5399 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1469,Z6178,Z1469,Z1469⟩,Z2463,Z3780⟩,⟨⟨(R Z701 u94 94),(R Z5540 u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1732,Z6618,Z1732,Z1732⟩,(R Z2770 u125 125),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z5667 u100 100),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1972,Z6928,Z1972,Z1972⟩,(R u121 Z3059 121),Z5108⟩⟩,⟨⟨⟨Z141,(R (R Z5345 u26 26) u90 90),Z141,Z141⟩,⟨(R Z1207 u8 8),(R Z5833 u124 124),(R Z1207 u8 8),(R Z1207 u8 8)⟩,Z2253,Z3613⟩,⟨⟨(R Z517 u12 12),(R Z5431 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 Z1515 62),Z6322,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2505 u128 128),Z3829⟩,⟨⟨(R u76 (R u72 Z795 72) 76),(R Z5589 u100 100),(R u76 (R u72 Z795 72) 76),(R u76 (R u72 Z795 72) 76)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z6682 u52 52),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4967 u100 100)⟩,⟨⟨Z999,(R (R Z5687 u100 100) u114 114),Z999,Z999⟩,⟨(R Z2052 u8 8),Z7278,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u127 (R u119 Z3257 119) 127),(R (R Z5194 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u72 Z285 72),(R (R Z5363 u26 26) u90 90),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1256 u26 26),Z5982,(R Z1256 u26 26),(R Z1256 u26 26)⟩,Z2323,Z3672⟩,⟨⟨(R u76 Z590 76),(R Z5462 u124 124),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1620,Z6406,Z1620,Z1620⟩,(R Z2585 u54 54),Z3866⟩,⟨⟨(R u65 Z843 65),(R Z5615 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z6788,Z1871,Z1871⟩,(R u57 Z2942 57),(R Z4998 u100 100)⟩,⟨⟨Z1032,Z5714,Z1032,Z1032⟩,⟨(R u121 Z2115 121),Z7504,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3355,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5315 u26 26) u90 90) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,Z5764,Z1088,Z1088⟩,⟨Z2187,(R Z7665 u52 52),Z2187,Z2187⟩,Z3469⟩,⟨⟨(R u72 Z386 72),(R (R Z5385 u26 26) u90 90),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u28 Z1399 28),Z6082,(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2396,Z3741⟩,⟨⟨Z652,Z5518,Z652,Z652⟩,⟨Z1706,Z6522,Z1706,Z1706⟩,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z4305 u26 26) u90 90) u124 124)⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z5653 u100 100),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6865,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5079 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5332 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),Z5808,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2237,(R Z7810 u52 52),Z2237,Z2237⟩,Z3545⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z5404 u26 26) u90 90) u114 114),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1484,Z6214,Z1484,Z1484⟩,(R (R Z2478 u46 46) u64 64),Z3786⟩,⟨⟨(R u7 Z707 7),Z5556,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6634,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u126 Z2812 126),(R (R Z4943 u26 26) u90 90)⟩,⟨⟨Z970,(R Z5672 u100 100),Z970,Z970⟩,⟨Z1976,(R Z7029 u52 52),Z1976,Z1976⟩,(R u62 (R u57 Z3130 57) 62),(R Z5128 u100 100)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5349 u26 26) u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u72 Z1222 72),(R Z5850 u124 124),(R u72 Z1222 72),(R u72 Z1222 72)⟩,Z2269,Z3632⟩,⟨⟨(R u76 Z529 76),(R Z5443 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1554,Z6335,Z1554,Z1554⟩,(R u57 Z2512 57),Z3835⟩,⟨⟨(R u72 Z799 72),(R Z5593 u100 100),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1819,(R Z6695 u52 52),Z1819,Z1819⟩,(R u119 Z2910 119),(R Z4979 u100 100)⟩,⟨⟨Z1006,(R (R Z5691 u100 100) u124 124),Z1006,Z1006⟩,⟨(R u72 Z2071 72),(R Z7375 u52 52),(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z3321,(R (R Z5198 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u72 Z289 72),(R (R (R Z5367 u26 26) u90 90) u114 114),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u121 Z1279 121),Z6002,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2339,Z3689⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5469,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6434,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R (R Z2635 u52 52) u55 55),Z3875⟩,⟨⟨(R u65 Z851 65),Z5622,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z6810,Z1879,Z1879⟩,(R u57 Z2948 57),(R Z5010 u124 124)⟩,⟨⟨Z1054,Z5722,Z1054,Z1054⟩,⟨(R u121 Z2123 121),Z7541,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3380,(R Z5251 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5319 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1102 u54 54),(R Z5772 u124 124),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2196,Z7714,Z2196,Z2196⟩,Z3489⟩,⟨⟨(R u1 Z398 1),(R (R Z5390 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R (R Z1415 u12 12) u26 26) 28),Z6110,(R u28 (R (R Z1415 u12 12) u26 26) 28),(R u28 (R (R Z1415 u12 12) u26 26) 28)⟩,Z2428,Z3760⟩,⟨⟨Z663,(R Z5523 u100 100),Z663,Z663⟩,⟨Z1720,Z6578,Z1720,Z1720⟩,(R (R Z2743 u54 54) u55 55),Z4637⟩,⟨⟨Z938,(R (R Z5657 u100 100) u114 114),Z938,Z938⟩,⟨Z1951,(R Z6876 u52 52),Z1951,Z1951⟩,(R u57 Z3022 57),(R (R Z5083 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5336 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,Z5818,Z1182,Z1182⟩,⟨Z2241,Z7823,Z2241,Z2241⟩,Z3559⟩,⟨⟨(R u76 Z477 76),(R (R Z5409 u26 26) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6234,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2485,Z3803⟩,⟨⟨(R u7 Z716 7),(R Z5564 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1763 u114 114),(R Z6647 u52 52),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u119 Z2852 119),(R (R Z4948 u26 26) u90 90)⟩,⟨⟨(R u28 Z975 28),(R Z5676 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1990 7),(R Z7168 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z5138⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5354 u26 26) u90 90) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1226,Z5895,Z1226,Z1226⟩,(R (R Z2289 u100 100) u124 124),Z3649⟩,⟨⟨(R u76 Z574 76),(R Z5447 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u127 Z1592 127),Z6358,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u121 Z2547 121),Z3841⟩,⟨⟨(R u76 Z803 76),Z5600,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1825,Z6725,Z1825,Z1825⟩,Z2923,Z4988⟩,⟨⟨Z1015,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1015,Z1015⟩,⟨Z2083,Z7464,Z2083,Z2083⟩,Z3327,(R (R (R Z5202 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R Z5371 u26 26) u90 90) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z1343 28),Z6014,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R Z2346 u125 125),Z3708⟩,⟨⟨Z602,Z5476,Z602,Z602⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6474,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u119 Z2644 119),Z3879⟩,⟨⟨Z859,Z5628,Z859,Z859⟩,⟨Z1903,Z6822,Z1903,Z1903⟩,(R u121 Z2953 121),(R (R Z5045 u114 114) u124 124)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5732 u114 114),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2131,Z7571,Z2131,Z2131⟩,Z3388,(R Z5266 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5323 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,Z5791,Z1118,Z1118⟩,⟨Z2213,(R Z7725 u52 52),Z2213,Z2213⟩,Z3500⟩,⟨⟨(R u65 Z422 65),(R (R Z5394 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1455,Z6142,Z1455,Z1455⟩,(R (R Z2449 u79 79) u103 103),Z3764⟩,⟨⟨Z679,(R Z5527 u100 100),Z679,Z679⟩,⟨Z1728,Z6602,Z1728,Z1728⟩,Z2755,(R Z4925 u100 100)⟩,⟨⟨Z945,(R Z5663 u100 100),Z945,Z945⟩,⟨Z1962,Z6909,Z1962,Z1962⟩,(R u127 (R u121 Z3055 121) 127),Z5102⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5341 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1197,Z5828,Z1197,Z1197⟩,⟨Z2245,(R Z7835 u52 52),Z2245,Z2245⟩,Z3593⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5415 u26 26) u90 90) u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1499 u125 125),Z6306,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2498,Z3823⟩,⟨⟨Z774,(R Z5579 u124 124),Z774,Z774⟩,⟨Z1787,Z6673,Z1787,Z1787⟩,(R u119 (R (R Z2874 u87 87) u103 103) 119),(R Z4954 u100 100)⟩,⟨⟨Z982,(R Z5682 u100 100),Z982,Z982⟩,⟨Z2041,(R Z7263 u52 52),Z2041,Z2041⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5176 u124 124)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5358 u26 26) u90 90) u100 100),Z267,Z267⟩,⟨Z1235,Z5962,Z1235,Z1235⟩,(R Z2316 u46 46),Z3658⟩,⟨⟨(R u76 Z581 76),(R Z5451 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1612 28),Z6386,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R Z2556 u114 114),Z3860⟩,⟨⟨(R u1 Z817 1),Z5608,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z6762 u52 52),Z1833,Z1833⟩,(R u57 Z2938 57),(R Z4994 u100 100)⟩,⟨⟨(R Z1020 u92 92),(R Z5702 u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u57 Z2099 57),(R Z7481 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3341,(R Z5223 u100 100)⟩⟩,⟨⟨⟨(R u72 (R u71 Z363 71) 72),(R (R (R Z5376 u26 26) u90 90) u114 114),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨(R u28 Z1349 28),Z6038,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 Z2382 126),Z3716⟩,⟨⟨Z632,(R Z5492 u124 124),Z632,Z632⟩,⟨(R u65 Z1692 65),Z6498,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u119 Z2651 119),(R (R Z4255 u26 26) u90 90)⟩,⟨⟨Z883,(R Z5636 u124 124),Z883,Z883⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6837 u52 52),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u121 Z2961 121),(R Z5054 u124 124)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5745 u124 124),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R Z2162 u46 46),Z7608,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3425,(R Z5290 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27958 ok27958)
