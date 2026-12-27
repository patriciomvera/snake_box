import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38823 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83571943997464) (lf 1071975469979385898) (lf 90117)) (node (lf 55528894341157) (lf 954848890963263516) (lf 55528894341157) (lf 55528894341157)) (node (lf 56629748359235) (lf 112162400469046) (lf 56629748359235) (lf 56629748359235)) (node (lf 129207851638955) (lf 972885280778911752) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385041) (lf 125353386082376) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 8412634124301227360296) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 112156629106760) (lf 1695823) (lf 1695823)) (node (lf 210014103650366) (lf 1044949472155140108) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 99516071190675) (lf 8412490000317058220056) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686313) (lf 1026915279751938092) (lf 11879686313) (lf 11879686313)) (node (lf 119311307415701) (lf 981901273442500692) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162411) (lf 127556100014102) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 8412471988117571960860) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 98962489540660) (lf 102816351084699) (lf 102816351084699)) (node (lf 105784551419033653416149022) (lf 5903588682303826657288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424599) (lf 1071984265401319456) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 1026906486007955484) (lf 1044957171152568368) (lf 1409359877)) (node (lf 56628540153895) (lf 128653330300956) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 8412697182392592056374) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960495) (lf 5903624713299868942348) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695903) (lf 14630469639) (lf 1695903) (lf 1695903)) (node (lf 33538124849165) (lf 119858042454056) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972619) (lf 1026940568519524424) (lf 14966972619) (lf 14966972619)) (node (lf 3326217) (lf 1044925283435839508) (lf 3326217) (lf 3326217))) (node (node (lf 47832447000599) (lf 8633895965198249279512) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 116559775957036) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 14228062292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3506485) (lf 15571025942) (lf 3506485) (lf 3506485))) (node (node (lf 87971467575436) (lf 94568469331996) (lf 87971467575436) (lf 87971467575436)) (node (lf 4228309023) (lf 116560312827956) (lf 4228309023) (lf 4228309023)) (node (lf 1859683) (lf 8781316786604770230280) (lf 1859683) (lf 1859683)) (node (lf 3424613) (lf 1044949473765752868) (lf 3424613) (lf 3424613)))) (node (node (node (lf 40134926082057) (lf 11543830572) (lf 7674755370644922777670) (lf 40134926082057)) (node (lf 22542605918217) (lf 810740296735686696) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221763) (lf 918836583665827898) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 792710503452557324) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 15704580202) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 7896017206044386557996) (lf 1433647) (lf 1433647)) (node (lf 114912791199888) (lf 8412670172889455689804) (lf 114912791199888) (lf 114912791199888)) (node (lf 3162391) (lf 972891878654083092) (lf 3162391) (lf 3162391))) (node (node (lf 2214797321) (lf 918817894920978456) (lf 2214797321) (lf 2214797321)) (node (lf 4228309015) (lf 11543511084) (lf 4228309015) (lf 4228309015)) (node (lf 52232909840411) (lf 14630518874) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 7453340374375221149722) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 7822239228152575868956) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 12080382004) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426180) (lf 7305631303900850290696) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3359091) (lf 7453367402570055188518) (lf 3359091) (lf 3359091)))) (node (node (node (lf 42334217805837) (lf 100064618414134) (lf 1071984268219891786) (lf 42334217805837)) (node (lf 128104447385737) (lf 837761894499958824) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 963872582892437562) (lf 42336231399437) (lf 42336231399437)) (node (lf 974935) (lf 7231871351402665394188) (lf 974935) (lf 974935))) (node (node (lf 12013707411) (lf 6641584554839210524696) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 8633895976193365557292) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 112158239883340) (lf 14698602707) (lf 14698602707)) (node (lf 3522847) (lf 999887084514967574) (lf 3522847) (lf 3522847))) (node (node (lf 85232590957989897477251082) (lf 10201333784) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120623129) (lf 819754094670823476) (lf 8120623129) (lf 8120623129)) (node (lf 6510321749) (lf 128650914381920) (lf 6510321749) (lf 6510321749)) (node (lf 3391821) (lf 1044926383752790048) (lf 3391821) (lf 3391821))) (node (node (lf 10805829789) (lf 1026906483658915868) (lf 10805829789) (lf 10805829789)) (node (lf 55530505183301) (lf 8412553067204515938358) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908964) (lf 7231871349203642138632) (lf 1908964) (lf 1908964)) (node (lf 3416479) (lf 1071984265803972646) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 10201653272) (lf 7674728336952530599984) (lf 155659)) (node (lf 88255274414891845003001860) (lf 981870487519576092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 954863183003811894) (lf 56630687948871) (lf 56630687948871)) (node (lf 129207784521898) (lf 1044943974328483848) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 385055) (lf 589835) (lf 385055) (lf 385055)) (node (lf 128654538801323) (lf 954855486422417448) (lf 128654538801323) (lf 128654538801323)) (node (lf 7449747535) (lf 112158239719496) (lf 7449747535) (lf 7449747535)) (node (lf 3227907) (lf 1071984264059142156) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283283) (lf 6862999526919656341528) (lf 117110136283283) (lf 117110136283283)) (node (lf 797232803100295312) (lf 7822338316140471222316) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 117112082825364) (lf 1026937269984690260) (lf 117112082825364) (lf 117112082825364)) (node (lf 3309867) (lf 127556502716438) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 6641602571436743295004) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816283967642) (lf 7822338320538517733428) (lf 102816283967642) (lf 102816283967642)) (node (lf 1004422578034032798) (lf 7453115184498247565320) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3440987) (lf 1044926384021225508) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 810740300963545128) (lf 972891881472655422) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 6715389554328785485864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477220814650114056) (lf 1026920777310273590) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 131407344681134) (lf 6493920523659648335884) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1140957193) (lf 1106016) (lf 1140957193) (lf 1140957193)) (node (lf 90673421238059478307651596) (lf 11275075624) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845519) (lf 786504) (lf 16040845519) (lf 16040845519)) (node (lf 3260685) (lf 7453250299084138692628) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546408279848181766) (lf 918817891968155672) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094074901) (lf 8412679162496524402732) (lf 4094074901) (lf 4094074901)) (node (lf 1108007568621101254) (lf 14362083414) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3227961) (lf 6125039693076896153626) (lf 3227961) (lf 3227961))) (node (node (lf 2214846491) (lf 810733699665920028) (lf 2214846491) (lf 2214846491)) (node (lf 12819325087) (lf 8412679166894570913844) (lf 12819325087) (lf 12819325087)) (node (lf 7181492323) (lf 891787497707847688) (lf 7181492323) (lf 7181492323)) (node (lf 3359079) (lf 1044957170347261988) (lf 3359079) (lf 3359079)))) (node (node (node (lf 79791760605869319544422404) (lf 837768490630152199) (lf 972891882009526342) (lf 79791760605869319544422404)) (node (lf 3288670245) (lf 810740298346299432) (lf 3288670245) (lf 3288670245)) (node (lf 129206509461699) (lf 1026922976333332538) (lf 129206509461699) (lf 129206509461699)) (node (lf 1728691) (lf 127552744243212) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 983051) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 810742497772208172) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 954875279242330188) (lf 1728595) (lf 1728595)) (node (lf 3293463) (lf 1071975468502990868) (lf 3293463) (lf 3293463))) (node (node (lf 119307817394313) (lf 8412670144302153367576) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015642841255) (lf 1026915281094344748) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287955624935450) (lf 1026940569861783642) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162439) (lf 7674755346455666966554) (lf 3162439) (lf 3162439))) (node (node (lf 14966841503) (lf 100066027552796) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 125356405981236) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382180388) (lf 8191075019440519381000) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3539315) (lf 8191246172719034187814) (lf 3539315) (lf 3539315)))) (node (node (node (lf 81000834017453136398098442) (lf 12214255623) (lf 1071984268622544976) (lf 81000834017453136398098442)) (node (lf 8560081976655523119240) (lf 102265856147496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114947084) (lf 1026922976333529146) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577650871) (lf 7453250294686092181516) (lf 16577650871) (lf 16577650871))) (node (node (lf 945853788618653843) (lf 7895963151853741735960) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 16040583343) (lf 7527109346167288709164) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 1026932873280389196) (lf 14698569875) (lf 14698569875)) (node (lf 3277089) (lf 909817289648668694) (lf 3277089) (lf 3277089))) (node (node (lf 120407194837147) (lf 1026904285978066968) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120508441) (lf 837768491569725492) (lf 8120508441) (lf 8120508441)) (node (lf 6241820701) (lf 1053967665184194660) (lf 6241820701) (lf 6241820701)) (node (lf 3539277) (lf 7674728328156437577760) (lf 3539277) (lf 3539277))) (node (node (lf 10805813393) (lf 918820092333621276) (lf 10805813393) (lf 10805813393)) (node (lf 55531042086981) (lf 963870381587365942) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908904) (lf 972868788104249352) (lf 1908904) (lf 1908904)) (node (lf 3539325) (lf 1044942877098541098) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548883) (lf 774704906874748956) (lf 7674755358550294872112) (lf 548883)) (node (lf 125906229502117) (lf 1026906483659112476) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 116560447045686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742765) (lf 1044949471886704648) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187975) (lf 116557293076564) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 954855488033030184) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1026937269984591944) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 1071938082556788756) (lf 3318163) (lf 3318163))) (node (node (lf 117110136348821) (lf 8412526029114077249560) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959873587) (lf 8633995055385167888428) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 116556286394452) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178801) (lf 127556636950550) (lf 3178801) (lf 3178801))) (node (node (lf 85837127663781805736280084) (lf 7527046286976412385308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074925) (lf 112162266251316) (lf 4094074925) (lf 4094074925)) (node (lf 1004422578034032798) (lf 666607513118081032) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3342687) (lf 7453277329477995986980) (lf 3342687) (lf 3342687)))) (node (node (node (lf 188423) (lf 954855489039663144) (lf 1071984267414585406) (lf 188423)) (node (lf 819750800968704134) (lf 7895981175048344272936) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 58829979639883) (lf 1026920777444524086) (lf 58829979639883) (lf 58829979639883)) (node (lf 974947) (lf 7453151215494289850380) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 15301640199) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 128654135607336) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 128649974825032) (lf 53331750412361) (lf 53331750412361)) (node (lf 3244303) (lf 8781505944386189901844) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 83569326751768) (lf 13745439023113) (lf 13745439023113)) (node (lf 99517816152213) (lf 8412697176895033917484) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311374647448) (lf 1026938370838528086) (lf 119311374647448) (lf 119311374647448)) (node (lf 3391803) (lf 972867689800564762) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 810733701276532764) (lf 2080595991) (lf 2080595991)) (node (lf 12819243169) (lf 963869284357554228) (lf 12819243169) (lf 12819243169)) (node (lf 15772459235) (lf 999873890375352328) (lf 15772459235) (lf 15772459235)) (node (lf 3359083) (lf 1044928583178731558) (lf 3359083) (lf 3359083)))) (node (node (node (lf 83572548509830) (lf 954862086109429812) (lf 127557845958726) (lf 83572548509830)) (node (lf 97318121824421) (lf 6863008542915004121128) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053955576194228418) (lf 918836585008037946) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 958549) (lf 7305631306099873546252) (lf 958549) (lf 958549))) (node (node (lf 7674638256168252833928) (lf 702645109585575960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 6863008545114027376684) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 981896875798642764) (lf 5704933395) (lf 5704933395)) (node (lf 3244315) (lf 765696601867108374) (lf 3244315) (lf 3244315))) (node (node (lf 118757994471560) (lf 8043744270026546003992) (lf 118757994471560) (lf 118757994471560)) (node (lf 135252682399922) (lf 128654404042796) (lf 135252682399922) (lf 135252682399922)) (node (lf 122060489244826) (lf 128657491050586) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293511) (lf 1044949473094664218) (lf 3293511) (lf 3293511))) (node (node (lf 53328528777233) (lf 8412553052910864777244) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235342531) (lf 128654940913716) (lf 15235342531) (lf 15235342531)) (node (lf 127558718603428) (lf 7305649318299359805448) (lf 127558718603428) (lf 127558718603428)) (node (lf 3424633) (lf 8191264187117543702566) (lf 3424633) (lf 3424633)))) (node (node (node (lf 112711552966797) (lf 954865384644313146) (lf 1071984269562069086) (lf 112711552966797)) (node (lf 1400875) (lf 92365419773992) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1026922977675739194) (lf 114912724082829) (lf 114912724082829)) (node (lf 893021) (lf 972874285930905612) (lf 893021) (lf 893021))) (node (node (lf 46731190542357) (lf 6641602569237720039448) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369121227842879528) (lf 8412553061706957799468) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 51132995510293) (lf 128656551526476) (lf 51132995510293) (lf 51132995510293)) (node (lf 3260709) (lf 999890383049900054) (lf 3260709) (lf 3260709))) (node (node (lf 102815008776339) (lf 10201530392) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 837768493180338228) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 15704457322) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375445) (lf 1044943975939096608) (lf 3375445) (lf 3375445))) (node (node (lf 2885984291) (lf 918820093944234012) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 12214403126) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930565173323) (lf 1044928581165465608) (lf 59930565173323) (lf 59930565173323)) (node (lf 3441023) (lf 972888581595545642) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597575) (lf 837755301658050588) (lf 1044949474571059248) (lf 1597575)) (node (lf 125356406571173) (lf 85769960816668) (lf 125356406571173) (lf 125356406571173)) (node (lf 117661100425350) (lf 963870382661222454) (lf 117661100425350) (lf 117661100425350)) (node (lf 13429720636300764741676) (lf 1044957168468213768) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1302663) (lf 1026938371845161046) (lf 1302663) (lf 1302663)) (node (lf 33538124898317) (lf 963862687287787560) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448519) (lf 117654187327560) (lf 14027448519) (lf 14027448519)) (node (lf 3178761) (lf 6125039689778361270292) (lf 3178761) (lf 3178761))) (node (node (lf 954862087519248530) (lf 819738699897421848) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550856883) (lf 8043735273822407524396) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 14227914836) (lf 122610110881991) (lf 122610110881991)) (node (lf 3375413) (lf 118761215098902) (lf 3375413) (lf 3375413))) (node (node (lf 88521223397517) (lf 774704904257503260) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148511) (lf 954862083492184116) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457348688) (lf 7305577260705321746440) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490145) (lf 972886382169604132) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 11274616843) (lf 972891881875308612) (lf 1368199)) (node (lf 100067236438150) (lf 94569274638376) (lf 100067236438150) (lf 100067236438150)) (node (lf 99740291233317385788735498) (lf 12214648886) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 1044916486805815308) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 125353386246244) (lf 5436088337) (lf 5436088337)) (node (lf 96768634470564) (lf 6862999537914772619308) (lf 96768634470564) (lf 96768634470564)) (node (lf 101553310987325458780586000) (lf 128650914381896) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178773) (lf 1044942875622146068) (lf 3178773) (lf 3178773))) (node (node (lf 1677910025) (lf 83570937364504) (lf 1677910025) (lf 1677910025)) (node (lf 12148048020) (lf 981879284820557868) (lf 12148048020) (lf 12148048020)) (node (lf 14564360344) (lf 1053959968602800214) (lf 14564360344) (lf 14564360344)) (node (lf 3211583) (lf 7453250302382673575962) (lf 3211583) (lf 3211583))) (node (node (lf 6375596055) (lf 810733702887145500) (lf 6375596055) (lf 6375596055)) (node (lf 12752126112) (lf 119858847760436) (lf 12752126112) (lf 12752126112)) (node (lf 1876069) (lf 7453178234893030866952) (lf 1876069) (lf 1876069)) (node (lf 3506539) (lf 7453340380972290916390) (lf 3506539) (lf 3506539)))) (node (node (node (lf 221195) (lf 12080701492) (lf 8191291228506517274698) (lf 221195)) (node (lf 128104984289447) (lf 819747497601056808) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 8043735281518988918842) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 6125057699778824273932) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 8412417942723020161048) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 7896026213243641315372) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 1026932871938179148) (lf 14430150867) (lf 14430150867)) (node (lf 3375389) (lf 882793492458504214) (lf 3375389) (lf 3375389))) (node (node (lf 32437539397651) (lf 981868288093667352) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691421721) (lf 7527091336166825705524) (lf 3691421721) (lf 3691421721)) (node (lf 6510321755) (lf 125352379449440) (lf 6510321755) (lf 6510321755)) (node (lf 3162443) (lf 1071984264998666266) (lf 3162443) (lf 3162443))) (node (node (lf 10625756950164884652056) (lf 837755300651417628) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1613893) (lf 7527109351664846848054) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 8191093033839028895752) (lf 61029808136231) (lf 61029808136231)) (node (lf 3187075) (lf 999917875672891430) (lf 3187075) (lf 3187075)))) (node (node (node (lf 918828892453732493) (lf 112159246352456) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90068884478223274941366282) (lf 92367030386728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936861435992506508) (lf 12483231802) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449862207) (lf 1044943974596919308) (lf 7449862207) (lf 7449862207))) (node (node (lf 83418980732527781374738436) (lf 7527046284777389129752) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369121227708629008) (lf 837764096744439852) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 102762974726246480931749908) (lf 963886874932985940) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227943) (lf 909823886718533654) (lf 3227943) (lf 3227943))) (node (node (lf 981871590655615122) (lf 7527028272577902870556) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11584825526706189451290) (lf 918833285130944564) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510338127) (lf 1071971068376105040) (lf 6510338127) (lf 6510338127)) (node (lf 3490133) (lf 1044949473497317408) (lf 3490133) (lf 3490133))) (node (node (lf 1351717) (lf 8412670146501176623132) (lf 1351717) (lf 1351717)) (node (lf 125358017388738) (lf 8043699250522946633782) (lf 125358017388738) (lf 125358017388738)) (node (lf 13355938164705535475754) (lf 7453340364479616499720) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 756688309341978648) (lf 972891880130478122) (lf 756688309341978648) (lf 756688309341978648)))))) (node (node (node (node (node (lf 155653) (lf 963853892201398296) (lf 1044957170749915178) (lf 155653)) (node (lf 55528357404677) (lf 117658213859356) (lf 55528357404677) (lf 55528357404677)) (node (lf 47834058006599) (lf 918834387595395126) (lf 47834058006599) (lf 47834058006599)) (node (lf 130857656139978) (lf 8191237149027105013768) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 647185) (lf 128651921014856) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 8633995053186144632872) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 112157031759944) (lf 5436465227) (lf 5436465227)) (node (lf 3162371) (lf 999917873928060940) (lf 3162371) (lf 3162371))) (node (node (lf 117108257235091) (lf 94568200896536) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318390276241) (lf 1053936877918814252) (lf 97318390276241) (lf 97318390276241)) (node (lf 118761551708356) (lf 8634058127770183745620) (lf 118761551708356) (lf 118761551708356)) (node (lf 3195179) (lf 891820483057057814) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 8633832917002489233436) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454634) (lf 1026919677798449204) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245099727) (lf 6124949611188743929864) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490135) (lf 6272640672762163413028) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483101701) (lf 85770967498780) (lf 1071984266475061296) (lf 2483101701)) (node (lf 56628540203047) (lf 1053928082765594652) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 8634058111277509328950) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927727) (lf 6051198665889813790732) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695919) (lf 14630838362) (lf 1695919) (lf 1695919)) (node (lf 59926403915789) (lf 1026913080728879144) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714443) (lf 14630469704) (lf 16040714443) (lf 16040714443)) (node (lf 3178765) (lf 8781388850795878055956) (lf 3178765) (lf 3178765))) (node (node (lf 47832447049751) (lf 100065759117336) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074931) (lf 954857687056285740) (lf 4094074931) (lf 4094074931)) (node (lf 999917878962176198) (lf 8412697199984778100822) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3522869) (lf 130856380121110) (lf 3522869) (lf 3522869))) (node (node (lf 86321998758028) (lf 774704905868115996) (lf 86321998758028) (lf 86321998758028)) (node (lf 11732412989545260630046) (lf 954862085102796852) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 693629111150755848) (lf 6913040483) (lf 6913040483)) (node (lf 3457381) (lf 999917875538673700) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79790579942186610048679940) (lf 11543085067) (lf 8191264204709729747014) (lf 79790579942186610048679940)) (node (lf 3288670247) (lf 7527082322370501181480) (lf 3288670247) (lf 3288670247)) (node (lf 129206375243971) (lf 954865381221662778) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023603) (lf 882782497342144524) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 128651921129578) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 8043591158634331406380) (lf 3288719403) (lf 3288719403)) (node (lf 114912791199888) (lf 954875278034370636) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211543) (lf 1044949472692011028) (lf 3211543) (lf 3211543))) (node (node (lf 88520954912905) (lf 7896161310237346398232) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691307031) (lf 94566053838892) (lf 3691307031) (lf 3691307031)) (node (lf 50033349713947) (lf 119854821277786) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 8191210137324945391642) (lf 3547567) (lf 3547567))) (node (node (lf 14966595743) (lf 7896026204447548293148) (lf 14966595743) (lf 14966595743)) (node (lf 97322144410151951708749891) (lf 98964100350004) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13134604257418382426148) (lf 7453205256490795139080) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391859) (lf 7674728331454972461094) (lf 3391859) (lf 3391859)))) (node (node (node (lf 80999653353768227677749252) (lf 954863185621057590) (lf 999917878491463760) (lf 80999653353768227677749252)) (node (lf 128104984289417) (lf 7527109343968265453608) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928820162629) (lf 981886979791339578) (lf 59928820162629) (lf 59928820162629)) (node (lf 974903) (lf 7453232280287582666764) (lf 974903) (lf 974903))) (node (node (lf 14161191059) (lf 6715371531134182948888) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 100067101294636) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 1026932872072429644) (lf 14430134467) (lf 14430134467)) (node (lf 3178785) (lf 127554086502422) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897410068490) (lf 83570937561112) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3557105689) (lf 8412535051706494795828) (lf 3557105689) (lf 3557105689)) (node (lf 6510321741) (lf 983136) (lf 6510321741) (lf 6510321741)) (node (lf 3440973) (lf 7453250305681208459296) (lf 3440973) (lf 3440973))) (node (node (lf 10805829785) (lf 10469572636) (lf 10805829785) (lf 10805829785)) (node (lf 55531042054213) (lf 102266795671606) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638233256) (lf 7305658325498614562824) (lf 15638233256) (lf 15638233256)) (node (lf 3441021) (lf 7453277332776530870314) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286731) (lf 83571944390680) (lf 7453376415266868084784) (lf 286731)) (node (lf 99517413531813) (lf 8634058096983858167836) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 8412670160794827784246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071985919098699946) (lf 7674755336560062316552) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647199) (lf 9060679752) (lf 647199) (lf 647199)) (node (lf 1053944579064430763) (lf 8412670153098246389800) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5302214727) (lf 963886874261880904) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 720657306387398676) (lf 3252619) (lf 3252619))) (node (node (lf 99516339658901) (lf 7822230218754297856024) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 8043699245025388494892) (lf 1466419) (lf 1466419)) (node (lf 118761551593620) (lf 116555078434900) (lf 118761551593620) (lf 118761551593620)) (node (lf 3391789) (lf 909835981346619414) (lf 3391789) (lf 3391789))) (node (node (lf 51129237069845) (lf 6715389547731715719196) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124085) (lf 8043699249423435006004) (lf 4094124085) (lf 4094124085)) (node (lf 122610177982622) (lf 7674476113383164837896) (lf 122610177982622) (lf 122610177982622)) (node (lf 3490139) (lf 8781397866791225835556) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 819747500218302504) (lf 1044949475510583358) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 6862963506918730334248) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477224663142137864) (lf 1053942375477149750) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407344681134) (lf 7010429357724455305228) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 2214731789) (lf 8053850119) (lf 2214731789) (lf 2214731789)) (node (lf 90673421238057828838834188) (lf 92367030583336) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 8053850184) (lf 1712209) (lf 1712209)) (node (lf 3293453) (lf 8781442893991406600212) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279781031942) (lf 954846689523990552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557072917) (lf 117659287601196) (lf 3557072917) (lf 3557072917)) (node (lf 1108007568553951430) (lf 117655798022230) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3277113) (lf 7453205266386399789082) (lf 3277113) (lf 3277113))) (node (node (lf 2214846487) (lf 7527082315773431414812) (lf 2214846487) (lf 2214846487)) (node (lf 12819292335) (lf 963869283149594676) (lf 12819292335) (lf 12819292335)) (node (lf 6913024067) (lf 909801896485765128) (lf 6913024067) (lf 6913024067)) (node (lf 3408231) (lf 1071984265669754916) (lf 3408231) (lf 3408231)))) (node (node (node (lf 79791760605869320014209030) (lf 837768495797583924) (lf 8191291226307494019142) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 8412526037910170271784) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314800843) (lf 12482838586) (lf 129207314800843) (lf 129207314800843)) (node (lf 135255098540210) (lf 6125012663782550487052) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879587985) (lf 6346382606463792283672) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 8633886968994110799916) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 117661435084876) (lf 5839167571) (lf 5839167571)) (node (lf 3326231) (lf 1044957169273520148) (lf 3326231) (lf 3326231))) (node (node (lf 87971199090824) (lf 954846690732048408) (lf 87971199090824) (lf 87971199090824)) (node (lf 135802505322663) (lf 1053936877919060012) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765561280206010400794) (lf 1053962166686498906) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211591) (lf 972888580521803802) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 819740902141902876) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1026919679140855860) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425541) (lf 1044923083607244808) (lf 128108474425541) (lf 128108474425541)) (node (lf 3252619) (lf 1044943976341749798) (lf 3252619) (lf 3252619)))) (node (node (node (lf 95118293082253) (lf 12214919222) (lf 127558248759390) (lf 95118293082253)) (node (lf 1044928033423917192) (lf 918826688061177896) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939107644646129676) (lf 12483035194) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577642678) (lf 972870987395973132) (lf 16577642678) (lf 16577642678))) (node (node (lf 1220629) (lf 756688306724732952) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 7822257251347178405932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8043744303020015894674) (lf 1053954470105104460) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293473) (lf 909818389160312854) (lf 3293473) (lf 3293473))) (node (node (lf 102814874558611) (lf 10201382936) (lf 102814874558611) (lf 102814874558611)) (node (lf 1405152774043533336) (lf 7527109350565335220276) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6241755165) (lf 15301804132) (lf 6241755165) (lf 6241755165)) (node (lf 3178833) (lf 972885282389524512) (lf 3178833) (lf 3178833))) (node (node (lf 10805780625) (lf 8412634117704157593628) (lf 10805780625) (lf 10805780625)) (node (lf 55531042021381) (lf 100062001168438) (lf 55531042021381) (lf 55531042021381)) (node (lf 15638233256) (lf 1044926382142177288) (lf 15638233256) (lf 15638233256)) (node (lf 3359103) (lf 7453376411968333201450) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548899) (lf 774704900767711243) (lf 1044946176036126768) (lf 548899)) (node (lf 98967590600869) (lf 85768752857116) (lf 98967590600869) (lf 98967590600869)) (node (lf 118211393151171) (lf 8043744286519220420662) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315693645) (lf 999917873659625480) (lf 7315693645) (lf 7315693645))) (node (node (lf 1302673) (lf 14228185172) (lf 1302673) (lf 1302673)) (node (lf 26941055131685) (lf 8412679160297501147176) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 14227767368) (lf 7449731143) (lf 7449731143)) (node (lf 3326211) (lf 6125012668180596998164) (lf 3326211) (lf 3326211))) (node (node (lf 810733705035423890) (lf 98966247473176) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12282405043) (lf 112161729380396) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672326) (lf 8634103163766457532500) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211569) (lf 936859778536783894) (lf 3211569) (lf 3211569))) (node (node (lf 85837127663780156267462668) (lf 7822194192156302082076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 918833288083767348) (lf 4094074909) (lf 4094074909)) (node (lf 53332690051105) (lf 5682263782215928414216) (lf 53332690051105) (lf 53332690051105)) (node (lf 3375457) (lf 972874287541518372) (lf 3375457) (lf 3375457)))) (node (node (node (lf 319495) (lf 963862688294420520) (lf 972886384317087812) (lf 319495)) (node (lf 95668787273862) (lf 8043555127638289121320) (lf 95668787273862) (lf 95668787273862)) (node (lf 99739700883462732043010058) (lf 8634103147273783115830) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 7674512144379207122956) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 15301927012) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 1053934679835361320) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 835656) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260687) (lf 7305793440084505690132) (lf 3260687) (lf 3260687))) (node (node (lf 1677910037) (lf 1026904284635660312) (lf 1677910037) (lf 1677910037)) (node (lf 12148162724) (lf 981879283612598316) (lf 12148162724) (lf 12148162724)) (node (lf 119311374647448) (lf 14362132566) (lf 119311374647448) (lf 119311374647448)) (node (lf 3473723) (lf 7453232287984164061210) (lf 3473723) (lf 3473723))) (node (node (lf 4228112411) (lf 8412526031313100505116) (lf 4228112411) (lf 4228112411)) (node (lf 1564849) (lf 981883681256456244) (lf 1564849) (lf 1564849)) (node (lf 15369789635) (lf 127552475807752) (lf 15369789635) (lf 15369789635)) (node (lf 3391851) (lf 7453277330577507614758) (lf 3391851) (lf 3391851)))) (node (node (node (lf 92368641532038) (lf 963869285364187188) (lf 1071975471858434118) (lf 92368641532038)) (node (lf 92919941079177) (lf 819747495990444072) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053962173398221003) (lf 8412634134196832010298) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 958517) (lf 7453205258689818394636) (lf 958517) (lf 958517))) (node (node (lf 1204243) (lf 7822122132363240767512) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 819749695013699628) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 8634058123372137234508) (lf 6107619411) (lf 6107619411)) (node (lf 3277083) (lf 855768595756695574) (lf 3277083) (lf 3277083))) (node (node (lf 972865490711117960) (lf 963853889584152600) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 135252212596902) (lf 1053936878858616876) (lf 135252212596902) (lf 135252212596902)) (node (lf 122060489179290) (lf 1053962167626055770) (lf 122060489179290) (lf 122060489179290)) (node (lf 3342663) (lf 999917874867585050) (lf 3342663) (lf 3342663))) (node (node (lf 53328528744465) (lf 837755299443458076) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161633475) (lf 1053941276905127988) (lf 14161633475) (lf 14161633475)) (node (lf 1044961022799544484) (lf 7453223270889304653832) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3449251) (lf 1044946175365038118) (lf 3449251) (lf 3449251)))) (node (node (node (lf 94568470151309) (lf 963872583899070522) (lf 94568470151309) (lf 94568470151309)) (node (lf 32438747504683) (lf 1026913080728682536) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713566560397) (lf 12483084346) (lf 112713566560397) (lf 112713566560397)) (node (lf 892989) (lf 7453340366678639755276) (lf 892989) (lf 892989))) (node (node (lf 46732801155093) (lf 6715389545532692463640) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215841098488869093392) (lf 837764095536480300) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308438262509879364) (lf 1053954471044661324) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3309861) (lf 127554489204758) (lf 3309861) (lf 3309861))) (node (node (lf 120409073901723) (lf 6346436651858344083484) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 8412553066105004310580) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338139) (lf 909801899371872264) (lf 6510338139) (lf 6510338139)) (node (lf 3391829) (lf 7674755349754201849888) (lf 3391829) (lf 3391829))) (node (node (lf 2886000675) (lf 7896161312436369653788) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 100063611781174) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076801099) (lf 7453277314084833198088) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473791) (lf 8191264189316566958122) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597587) (lf 954848891969896476) (lf 999917876343980080) (lf 1597587)) (node (lf 1026919682631073957) (lf 125354795368476) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 117661570228358) (lf 117659958689846) (lf 117661570228358) (lf 117661570228358)) (node (lf 1957999) (lf 1071984263790706696) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 117656804704342) (lf 1433735) (lf 1433735)) (node (lf 59926403964941) (lf 981877084186689576) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966989007) (lf 14362001480) (lf 14966989007) (lf 14966989007)) (node (lf 3227913) (lf 7453205263087864905748) (lf 3227913) (lf 3227913))) (node (node (lf 954862087519273109) (lf 7527091320773662916632) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12282388627) (lf 954857685445673004) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 116556286443604) (lf 135804653084887) (lf 135804653084887)) (node (lf 3391797) (lf 127557308121110) (lf 3391797) (lf 3391797))) (node (node (lf 86322065875085) (lf 8412490002516081475612) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341815) (lf 8412670159695316156468) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457348640) (lf 7674512142180183867400) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3514795) (lf 972888581192892452) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 837764097751072812) (lf 1044949475913236548) (lf 1630343)) (node (lf 1384489) (lf 774711502937882664) (lf 1384489) (lf 1384489)) (node (lf 113813212455107) (lf 128655075131446) (lf 113813212455107) (lf 113813212455107)) (node (lf 679987) (lf 8781316788803793485836) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 125352379449355) (lf 5436219409) (lf 5436219409)) (node (lf 96768634470540) (lf 810742495758942252) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396576851988690042896) (lf 983112) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195157) (lf 7674737328758622568468) (lf 3195157) (lf 3195157))) (node (node (lf 18143619751945) (lf 8043699234030272217112) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 1026915279752134700) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 14362280022) (lf 1794139) (lf 1794139)) (node (lf 3244351) (lf 1044928582373425178) (lf 3244351) (lf 3244351))) (node (node (lf 6375858207) (lf 6863008536317934354460) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 981883682867068980) (lf 1597507) (lf 1597507)) (node (lf 59930162520133) (lf 7674539163777948139528) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195245) (lf 972881984257245222) (lf 3195245) (lf 3195245)))) (node (node (node (lf 352267) (lf 12080021515) (lf 1044949476315889738) (lf 352267)) (node (lf 128104447402121) (lf 8412535045109425029160) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388921925) (lf 954865382027067450) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 6272631652368769122316) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422740499) (lf 85772107743256) (lf 3422740499) (lf 3422740499)) (node (lf 12819243183) (lf 8043600165833586163756) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 112157031923788) (lf 14698586323) (lf 14698586323)) (node (lf 3391773) (lf 909815090625380374) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 8412697165899917639704) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120623157) (lf 7822239241346715402292) (lf 8120623157) (lf 8120623157)) (node (lf 6241869909) (lf 835680) (lf 6241869909) (lf 6241869909)) (node (lf 3195211) (lf 7453223284083444187168) (lf 3195211) (lf 3195211))) (node (node (lf 10625756950164884619280) (lf 954848888547246108) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55530236715075) (lf 7822257256844736544822) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400242012121219142) (lf 1044925282630533128) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3219847) (lf 127557845696550) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112161730035853) (lf 116557292929096) (lf 112161730035853) (lf 112161730035853)) (node (lf 90068884532267570048622602) (lf 7822338313941447966760) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114362968260748) (lf 954875276826345544) (lf 114362968260748) (lf 114362968260748)) (node (lf 210014640652382) (lf 972888579582279692) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 83418980840614172431630340) (lf 7822194189957278826520) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524526761) (lf 918828887084433452) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308438262509764628) (lf 8634040113371674230868) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3260711) (lf 909831583300042774) (lf 3260711) (lf 3260711))) (node (node (lf 981886983952629915) (lf 7822176177757792567324) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911276715) (lf 954862082686779444) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338079) (lf 5460866824533992112136) (lf 6510338079) (lf 6510338079)) (node (lf 3539285) (lf 999917875270238240) (lf 3539285) (lf 3539285))) (node (node (lf 55528357404707) (lf 954848889755303964) (lf 55528357404707) (lf 55528357404707)) (node (lf 125358554259650) (lf 918834385984782390) (lf 125358554259650) (lf 125358554259650)) (node (lf 13355929156955920744490) (lf 1044939576281907208) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 774702707851493400) (lf 1044949474168406058) (lf 774702707851493400) (lf 774702707851493400)))))) (node (node (node (node (node (lf 286725) (lf 981868290710913048) (lf 1071984266072408106) (lf 286725)) (node (lf 88253503491431971867082756) (lf 963856090218020892) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687899719) (lf 7896161326730020814902) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857656139946) (lf 1044942874816839688) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 385035) (lf 589831) (lf 385035) (lf 385035)) (node (lf 129205167055019) (lf 112161460944936) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465223) (lf 1053954470104891464) (lf 5436465223) (lf 5436465223)) (node (lf 3187075) (lf 127557845483532) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626131) (lf 774702706844860440) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686289) (lf 11543314476) (lf 11879686289) (lf 11879686289)) (node (lf 118761551708308) (lf 119860995244116) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244331) (lf 909834881834975254) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236557) (lf 92369446043676) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454618) (lf 12080185396) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245099679) (lf 7231754255613330292744) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359067) (lf 7453232293481722200100) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 10470088732) (lf 7453376422963449479230) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 10469965852) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 119858981978166) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040935630) (lf 6124985642184786214924) (lf 16040935630) (lf 16040935630))) (node (node (lf 927837191354318982) (lf 14630469643) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90673421238059478307651620) (lf 92365822623784) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966972615) (lf 119854821228616) (lf 14966972615) (lf 14966972615)) (node (lf 3195149) (lf 7453232284685629177876) (lf 3195149) (lf 3195149))) (node (node (lf 84022336846697872777953286) (lf 819738703118647320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187605) (lf 8043744281021662281772) (lf 3557187605) (lf 3557187605)) (node (lf 1108007568621101266) (lf 119861129461846) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3178809) (lf 127558247759894) (lf 3178809) (lf 3178809))) (node (node (lf 87971467526284) (lf 6715425576528734748700) (lf 87971467526284) (lf 87971467526284)) (node (lf 12819325111) (lf 8043744285419708792884) (lf 12819325111) (lf 12819325111)) (node (lf 7181475939) (lf 720650709317632008) (lf 7181475939) (lf 7181475939)) (node (lf 3506533) (lf 127557845680164) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79791760533807327459983364) (lf 94567060668460) (lf 1044946177512521798) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 7822230227550390878248) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314784459) (lf 981886979388538938) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859795) (lf 909804095509020684) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 983047) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 810742497369554988) (lf 3288719399) (lf 3288719399)) (node (lf 14027440272) (lf 8634031101774372962380) (lf 14027440272) (lf 14027440272)) (node (lf 3227927) (lf 999917874464931860) (lf 3227927) (lf 3227927))) (node (node (lf 119307817394325) (lf 8043735262827291246616) (lf 119307817394325) (lf 119307817394325)) (node (lf 7986405415) (lf 8634103141776224976940) (lf 7986405415) (lf 7986405415)) (node (lf 12765570287955625001034) (lf 8634103167064992415834) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3457347) (lf 7453367395972985421850) (lf 3457347) (lf 3457347))) (node (node (lf 12819095707) (lf 8043600157037493141532) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 1026919677932896308) (lf 13356277955) (lf 13356277955)) (node (lf 13134604253569890156580) (lf 7674566185375712411656) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424627) (lf 7453376409769309945894) (lf 3424627) (lf 3424627)))) (node (node (node (lf 81000833945388945089052676) (lf 963870384875814966) (lf 127557846040656) (lf 81000833945388945089052676)) (node (lf 792726454291169416) (lf 8412553059507934543912) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388872717) (lf 119859250413626) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798679) (lf 7674593209172499939340) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 756688305114120216) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 819749698234925100) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 8634103159368411021388) (lf 14430134419) (lf 14430134419)) (node (lf 3211553) (lf 765702099425329174) (lf 3211553) (lf 3211553))) (node (node (lf 87421711769747) (lf 8634103130781108699160) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120606761) (lf 100067638165556) (lf 8120606761) (lf 8120606761)) (node (lf 6510321693) (lf 15301656676) (lf 6510321693) (lf 6510321693)) (node (lf 3457357) (lf 7453277327278972731424) (lf 3457357) (lf 3457357))) (node (node (lf 88521223381137) (lf 7822338307344378200092) (lf 88521223381137) (lf 88521223381137)) (node (lf 46734143692805) (lf 918834384642572342) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638233256) (lf 7453232278088559411208) (lf 15638233256) (lf 15638233256)) (node (lf 3473789) (lf 972874287944171562) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548875) (lf 756690508365234204) (lf 972886382974910512) (lf 548875)) (node (lf 125905692598437) (lf 119857237147676) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 954863183406465078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742821) (lf 1044946173351772168) (lf 7315742821) (lf 7315742821))) (node (node (lf 647215) (lf 13690830855) (lf 647215) (lf 647215)) (node (lf 128655344107691) (lf 8634031081983163662376) (lf 128655344107691) (lf 128655344107691)) (node (lf 6375989323) (lf 981901273039798344) (lf 6375989323) (lf 6375989323)) (node (lf 3260675) (lf 909808493555531796) (lf 3260675) (lf 3260675))) (node (node (lf 117108525703317) (lf 8043591147639215128600) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 918828888426643500) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1053958868151566420) (lf 1761367) (lf 1761367)) (node (lf 3457325) (lf 936857579513495574) (lf 3457325) (lf 3457325))) (node (node (lf 18143888187405) (lf 6862963500321660567580) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124077) (lf 918833286473154612) (lf 4094124077) (lf 4094124077)) (node (lf 122610177917086) (lf 972854494452875272) (lf 122610177917086) (lf 122610177917086)) (node (lf 3539291) (lf 7453250307880231714852) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483200005) (lf 837761898727817256) (lf 127557845893182) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 774711499716657192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 12214599734) (lf 1663051) (lf 1663051)) (node (lf 16040706222) (lf 7231790286609372577804) (lf 16040706222) (lf 16040706222))) (node (node (lf 3288473613) (lf 9060679776) (lf 3288473613) (lf 3288473613)) (node (lf 90673421238059478307602444) (lf 125355600674856) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523156041) (lf 15301640264) (lf 44535523156041) (lf 44535523156041)) (node (lf 3162383) (lf 7453340371076686266388) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 963853888912949272) (lf 1253401) (lf 1253401)) (node (lf 33538661720085) (lf 963864886311043116) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441764505) (lf 8634103164865969160278) (lf 119311441764505) (lf 119311441764505)) (node (lf 3309881) (lf 8191075029336124031002) (lf 3309881) (lf 3309881))) (node (node (lf 4228128799) (lf 7822230220953321111580) (lf 4228128799) (lf 4228128799)) (node (lf 12819292319) (lf 8634040095779488186420) (lf 12819292319) (lf 12819292319)) (node (lf 7181459523) (lf 936823494652641288) (lf 7181459523) (lf 7181459523)) (node (lf 3424615) (lf 7453250308979743342630) (lf 3424615) (lf 3424615)))) (node (node (node (lf 92919001391241) (lf 837768490630152203) (lf 1044949476047454278) (lf 92919001391241)) (node (lf 2751766537) (lf 98967321215016) (lf 2751766537) (lf 2751766537)) (node (lf 129207314768067) (lf 102262635036730) (lf 129207314768067) (lf 129207314768067)) (node (lf 991349) (lf 7453178237092054122508) (lf 991349) (lf 991349))) (node (node (lf 14027071633) (lf 6641530511643681980440) (lf 14027071633) (lf 14027071633)) (node (lf 4228243499) (lf 98967589650476) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 963882478497087564) (lf 6107603027) (lf 6107603027)) (node (lf 3162395) (lf 1071984264596013076) (lf 3162395) (lf 3162395))) (node (node (lf 118757994471572) (lf 116558433779736) (lf 118757994471572) (lf 118757994471572)) (node (lf 104465887019174) (lf 11543560236) (lf 104465887019174) (lf 104465887019174)) (node (lf 122610245001371) (lf 14630568026) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227975) (lf 8191264180520473935898) (lf 3227975) (lf 3227975))) (node (node (lf 53328528793629) (lf 7822257242551085383708) (lf 53328528793629) (lf 53328528793629)) (node (lf 13624729795) (lf 12080431156) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 6272631650169745866760) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375481) (lf 7674755353052736733222) (lf 3375481) (lf 3375481)))) (node (node (node (lf 112710479126669) (lf 12214255627) (lf 1071978771601277022) (lf 112710479126669)) (node (lf 1044931881915957384) (lf 954855485617012776) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100344827939109294114897932) (lf 102262635233338) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 206716307161204) (lf 7453277316283856453644) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46732801122323) (lf 92369177608216) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 7896044227642150830124) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 13691043916) (lf 1744981) (lf 1744981)) (node (lf 3195173) (lf 936839987327189014) (lf 3195173) (lf 3195173))) (node (node (lf 120407060603027) (lf 128653061865496) (lf 120407060603027) (lf 120407060603027)) (node (lf 1405189058061467672) (lf 7822257255745224917044) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 1826911) (lf 15704342630) (lf 1826911) (lf 1826911)) (node (lf 3211601) (lf 1044942876427452448) (lf 3211601) (lf 3211601))) (node (node (lf 725166411895472272) (lf 8633995046589074866204) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 97926681079912863791333380) (lf 1026920777310076982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 8781397851398063046664) (lf 1925227) (lf 1925227)) (node (lf 3383707) (lf 1044943976610185258) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810733703893778460) (lf 8781560002974881234992) (lf 77978150488493595035746308)) (node (lf 125355869667493) (lf 1053928081825988636) (lf 125355869667493) (lf 125355869667493)) (node (lf 963883583311200390) (lf 963870382258569270) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315693613) (lf 127557845450760) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433745) (lf 116557293224020) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 8634040089182418419752) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 116556286296136) (lf 7449862223) (lf 7449862223)) (node (lf 3350935) (lf 7453178241490100633620) (lf 3350935) (lf 3350935))) (node (node (lf 954848893111279762) (lf 810731503863889944) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12550840499) (lf 918828890037256236) (lf 12550840499) (lf 12550840499)) (node (lf 12618104422856248672278) (lf 125358553464916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244337) (lf 118760812396566) (lf 3244337) (lf 3244337))) (node (node (lf 85837127663781805736230924) (lf 7895981168451274506268) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 7896161325630509187124) (lf 4094009373) (lf 4094009373)) (node (lf 53332689952801) (lf 5903624711100845686792) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408225) (lf 1044931881579446308) (lf 3408225) (lf 3408225)))) (node (node (node (lf 581639) (lf 92368037265448) (lf 1044943978355015748) (lf 581639)) (node (lf 100066833784966) (lf 774711501327269928) (lf 100066833784966) (lf 100066833784966)) (node (lf 99740291179273090748661770) (lf 125356540198966) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 972858892767887372) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 15301640203) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 11275272232) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395921) (lf 8053899336) (lf 53331750395921) (lf 53331750395921)) (node (lf 3293455) (lf 7453367392674450538516) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768329) (lf 1053925882802536472) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148162708) (lf 8634058105779951190060) (lf 12148162708) (lf 12148162708)) (node (lf 119311374647448) (lf 117655798071382) (lf 119311374647448) (lf 119311374647448)) (node (lf 3522875) (lf 7674593216869081333786) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 810733701679185948) (lf 6375596059) (lf 6375596059)) (node (lf 1564833) (lf 8412697181293080428596) (lf 1564833) (lf 1564833)) (node (lf 15772442819) (lf 5903651732698609958920) (lf 15772442819) (lf 15772442819)) (node (lf 3441003) (lf 972874287675736102) (lf 3441003) (lf 3441003)))) (node (node (node (lf 92369178402950) (lf 981883683873701940) (lf 1044957172628963398) (lf 92369178402950)) (node (lf 128104447402149) (lf 7527091329569755938856) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053962173263995074) (lf 112162668904506) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2023543) (lf 7674566187574735667212) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 8043483061248158040088) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 7527091331768779194412) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 119860458373196) (lf 5839151123) (lf 5839151123)) (node (lf 3293467) (lf 909811792090447894) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 117657945423896) (lf 1269787) (lf 1269787)) (node (lf 135252682399910) (lf 11543707692) (lf 135252682399910) (lf 135252682399910)) (node (lf 120410617757850) (lf 14630715482) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424585) (lf 127557845598234) (lf 3424585) (lf 3424585))) (node (node (lf 10625473221738958618640) (lf 8633913981795782049820) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15235375299) (lf 12080578612) (lf 15235375299) (lf 15235375299)) (node (lf 125909249589412) (lf 7674584199774221926408) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473785) (lf 8781559997477323096102) (lf 3473785) (lf 3473785)))) (node (node (node (lf 112160656195725) (lf 1026922978682372154) (lf 112160656195725) (lf 112160656195725)) (node (lf 32438613270563) (lf 1053934678895558696) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912724033677) (lf 128655343566906) (lf 114912724033677) (lf 114912724033677)) (node (lf 761917) (lf 7674737324360576057356) (lf 761917) (lf 761917))) (node (node (lf 46732801187861) (lf 6862963498122637312024) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369121227842879504) (lf 8633913990591875072044) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12544308438262509879316) (lf 13691191372) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3162407) (lf 792726996127137814) (lf 3162407) (lf 3162407))) (node (node (lf 120409073868947) (lf 6715371533333206204444) (lf 120409073868947) (lf 120409073868947)) (node (lf 11584834534455804051498) (lf 102266661453876) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510338135) (lf 909811794976522266) (lf 6510338135) (lf 6510338135)) (node (lf 3424597) (lf 972891879459389472) (lf 3424597) (lf 3424597))) (node (node (lf 3422871587) (lf 8043735265026314502172) (lf 3422871587) (lf 3422871587)) (node (lf 125908377247941) (lf 7822338321638029361206) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 972874285662470152) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506559) (lf 1044946175633473578) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 13020315782) (lf 963856091224653852) (lf 127557845778480) (lf 13020315782)) (node (lf 1368103) (lf 1026906485001322524) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 963870383869182006) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449960551) (lf 666609712141336588) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695879) (lf 14362402902) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 8412697174696010661928) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 117655797940296) (lf 16040730831) (lf 16040730831)) (node (lf 3260681) (lf 972865490374623252) (lf 3260681) (lf 3260681))) (node (node (lf 30238650343447) (lf 819738701508034584) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824083) (lf 8412670155297269645356) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 128657088397396) (lf 135804250415303) (lf 135804250415303)) (node (lf 3424565) (lf 1071971067906097174) (lf 3424565) (lf 3424565))) (node (node (lf 88521223348365) (lf 774704904660156444) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341807) (lf 954862083894837300) (lf 4228341807) (lf 4228341807)) (node (lf 12986944728738600452128) (lf 972858892499451912) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375461) (lf 972891879727824932) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122313) (lf 954857688062918700) (lf 127557845942340) (lf 1122313)) (node (lf 26940786663461) (lf 6715425583125804515368) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 1053942376416755766) (lf 120410416455883) (lf 120410416455883)) (node (lf 13651122103079349665842) (lf 738667307118805004) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 9731940489) (lf 1106022) (lf 9731940489) (lf 9731940489)) (node (lf 95119165653132) (lf 7527082324569524437036) (lf 95119165653132) (lf 95119165653132)) (node (lf 12396644407632502259728) (lf 8043735291414593568844) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3227925) (lf 1044943975133790228) (lf 3227925) (lf 3227925))) (node (node (lf 2214797333) (lf 918817893310365720) (lf 2214797333) (lf 2214797333)) (node (lf 3691405335) (lf 94564845879340) (lf 3691405335) (lf 3691405335)) (node (lf 51133398212635) (lf 119853613318234) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277119) (lf 7453277323980437848090) (lf 3277119) (lf 3277119))) (node (node (lf 86441664369572614550798358) (lf 819740898920677404) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4765294659) (lf 1026919677798645812) (lf 4765294659) (lf 4765294659)) (node (lf 55531981545509) (lf 1044919785072312328) (lf 55531981545509) (lf 55531981545509)) (node (lf 3285391) (lf 1044939578295173158) (lf 3285391) (lf 3285391)))) (node (node (node (lf 614411) (lf 98965107179572) (lf 127557845991498) (lf 614411)) (node (lf 97318121808009) (lf 8633895973994342301736) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921869) (lf 116560715481146) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 7231862344203410636812) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 702645112806801432) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 819749696624312364) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 1053954470105055308) (lf 14295916739) (lf 14295916739)) (node (lf 3440925) (lf 936836688792256534) (lf 3440925) (lf 3440925))) (node (node (lf 85231410240267290920763402) (lf 119856968712216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691323417) (lf 7896026217641687826484) (lf 3691323417) (lf 3691323417)) (node (lf 6241869901) (lf 8053899360) (lf 6241869901) (lf 6241869901)) (node (lf 3244363) (lf 972867690203217952) (lf 3244363) (lf 3244363))) (node (node (lf 10625756950164750401552) (lf 981870486714122268) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 46734412128323) (lf 7896044233139708969014) (lf 46734412128323) (lf 46734412128323)) (node (lf 13208400242012121219110) (lf 8781388844198808289288) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375485) (lf 1071975469710950438) (lf 3375485) (lf 3375485)))) (node (node (node (lf 139275) (lf 117656804573256) (lf 139275) (lf 139275)) (node (lf 90068884532267569981440010) (lf 8043699242826365239336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713499443340) (lf 963882476215304264) (lf 112713499443340) (lf 112713499443340)) (node (lf 210014640652350) (lf 972891878117212172) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 83418980840616371656237060) (lf 8043555118842196099096) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879702701) (lf 981879282807144492) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530437) (lf 117661971955796) (lf 119311307530437) (lf 119311307530437)) (node (lf 3309863) (lf 118760006991894) (lf 3309863) (lf 3309863))) (node (node (lf 981886983818403986) (lf 7895963154052764991516) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015911276699) (lf 963869282075738164) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087639) (lf 630578716099051528) (lf 6376087639) (lf 6376087639)) (node (lf 3359063) (lf 127557845647392) (lf 3359063) (lf 3359063))) (node (node (lf 55528357437477) (lf 8634031075386093895708) (lf 55528357437477) (lf 55528357437477)) (node (lf 125358554316997) (lf 918834386387435574) (lf 125358554316997) (lf 125358554316997)) (node (lf 131407411962027) (lf 7453367386077380771848) (lf 131407411962027) (lf 131407411962027)) (node (lf 810731504870522904) (lf 999917875941326890) (lf 810731504870522904) (lf 810731504870522904)))))) (node (node (node (node (node (lf 548869) (lf 1026904286984699928) (lf 7453340386469849055280) (lf 548869)) (node (lf 88255274378863047984037892) (lf 981870487116922908) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630151012419) (lf 8043735279319965663286) (lf 56630151012419) (lf 56630151012419)) (node (lf 130857655943338) (lf 972886380290555912) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 385031) (lf 1105992) (lf 385031) (lf 385031)) (node (lf 102266259734699) (lf 8043735271623384268840) (lf 102266259734699) (lf 102266259734699)) (node (lf 6376005711) (lf 13690830920) (lf 6376005711) (lf 6376005711)) (node (lf 3195139) (lf 1044957168736649228) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 6715425574329711493144) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879653521) (lf 94566053642284) (lf 11879653521) (lf 11879653521)) (node (lf 972894631594852500) (lf 981901275053113428) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3260715) (lf 936856480001851414) (lf 3260715) (lf 3260715))) (node (node (lf 33537319477275) (lf 756690507358601244) (lf 33537319477275) (lf 33537319477275)) (node (lf 104466155389082) (lf 98964100153396) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610177982670) (lf 7305541231908302716936) (lf 122610177982670) (lf 122610177982670)) (node (lf 3391835) (lf 972868789983297572) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 85770967646236) (lf 1044943977952362558) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 6641602578033813061672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477224663142154308) (lf 981884782378696758) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040935598) (lf 6272559594774731063308) (lf 16040935598) (lf 16040935598))) (node (node (lf 1187857) (lf 119855828107354) (lf 1187857) (lf 1187857)) (node (lf 90673421184014633310388236) (lf 1053934678895755304) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040714439) (lf 125351037239368) (lf 16040714439) (lf 16040714439)) (node (lf 3244301) (lf 8781397857995132813332) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 102264782405656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094074917) (lf 963864884700430380) (lf 4094074917) (lf 4094074917)) (node (lf 1108004270019068102) (lf 981902374564741206) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211577) (lf 130857453862934) (lf 3211577) (lf 3211577))) (node (node (lf 1302559) (lf 6862999529118679597084) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 963869282746941492) (lf 12819325103) (lf 12819325103)) (node (lf 6778806339) (lf 882780298318888968) (lf 6778806339) (lf 6778806339)) (node (lf 3539301) (lf 1071975469576732708) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79791760605864921497911300) (lf 819754097288069172) (lf 8781560015069509140550) (lf 79791760605864921497911300)) (node (lf 2751782921) (lf 7896017203845363302440) (lf 2751782921) (lf 2751782921)) (node (lf 120410416439491) (lf 102261024423994) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859763) (lf 936825693675896844) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 1106040) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 8412526040109193527340) (lf 4228259887) (lf 4228259887)) (node (lf 14027423888) (lf 116561923440716) (lf 14027423888) (lf 14027423888)) (node (lf 3277079) (lf 127557845549076) (lf 3277079) (lf 3277079))) (node (node (lf 119307280490633) (lf 954846690329395224) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638307581975) (lf 125355869110316) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955625000986) (lf 125358956118106) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227973) (lf 7453376403172240179226) (lf 3227973) (lf 3227973))) (node (node (lf 14966579355) (lf 819740900531290140) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 8634103146174271488052) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 972865489569316872) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506547) (lf 7674737338654227218470) (lf 3506547) (lf 3506547)))) (node (node (node (lf 81000834017446539126980612) (lf 981884783385329718) (lf 1044957173300052048) (lf 81000834017446539126980612)) (node (lf 1044931881915957412) (lf 8633913988392851816488) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827939109294114947140) (lf 981886981401952314) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986667575) (lf 1044926382410612748) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 7822176175558769311768) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 837764093523214380) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 125358016593996) (lf 14698569923) (lf 14698569923)) (node (lf 3244321) (lf 792723697592205334) (lf 3244321) (lf 3244321))) (node (node (lf 102815008792731) (lf 125354526933016) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120606745) (lf 819754096281436212) (lf 8120606745) (lf 8120606745)) (node (lf 6241820749) (lf 128658162139236) (lf 6241820749) (lf 6241820749)) (node (lf 3490125) (lf 7453340377673756033056) (lf 3490125) (lf 3490125))) (node (node (lf 10805813401) (lf 8043699236229295472668) (lf 10805813401) (lf 10805813401)) (node (lf 55530236715013) (lf 954863182198407222) (lf 55530236715013) (lf 55530236715013)) (node (lf 15638233256) (lf 7674593206973476683784) (lf 15638233256) (lf 15638233256)) (node (lf 3506557) (lf 7453340383171314171946) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 286739) (lf 774704900767711239) (lf 1044943977012838448) (lf 286739)) (node (lf 125906229469349) (lf 981870488727535644) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768226848774) (lf 8634031089679745056822) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742797) (lf 972891877848776712) (lf 7315742797) (lf 7315742797))) (node (node (lf 81605370723245044590002182) (lf 1026937272333533268) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 128655344124075) (lf 116559507521576) (lf 128655344124075) (lf 128655344124075)) (node (lf 7449731147) (lf 116554675683400) (lf 7449731147) (lf 7449731147)) (node (lf 3293443) (lf 118757188091924) (lf 3293443) (lf 3293443))) (node (node (lf 117110136316053) (lf 810731502253277208) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959857203) (lf 8412634126500250615852) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 14227865684) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522861) (lf 999907975236206614) (lf 3522861) (lf 3522861))) (node (node (lf 33537319477269) (lf 774704902646890524) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124061) (lf 8633995059783214399540) (lf 4094124061) (lf 4094124061)) (node (lf 122609909481630) (lf 1044912088490803208) (lf 122609909481630) (lf 122609909481630)) (node (lf 3318163) (lf 972870989006585892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 92368037019688) (lf 1044957172092092478) (lf 73735)) (node (lf 100617059377319) (lf 7822194198753371848744) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979623499) (lf 100063611977782) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407344681134) (lf 7305577262904345001996) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 5435957261) (lf 8053850123) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 11275124776) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412365) (lf 125352379449416) (lf 53331750412365) (lf 53331750412365)) (node (lf 3211535) (lf 1044939577087213588) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768341) (lf 981868287690866712) (lf 18143619768341) (lf 18143619768341)) (node (lf 93091568025196665124454420) (lf 981879283209945132) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564376788) (lf 125358687682646) (lf 14564376788) (lf 14564376788)) (node (lf 3359035) (lf 7453223280784909303834) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 8043591149838238384156) (lf 6375612447) (lf 6375612447)) (node (lf 860289795624386718) (lf 117659824472116) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181459491) (lf 118756382785544) (lf 7181459491) (lf 7181459491)) (node (lf 3457383) (lf 972870989140803622) (lf 3457383) (lf 3457383)))) (node (node (node (lf 756688309946753158) (lf 98965106786356) (lf 999917877820375110) (lf 756688309946753158)) (node (lf 3288670217) (lf 810740299956912168) (lf 3288670217) (lf 3288670217)) (node (lf 981897982156300482) (lf 8043699252721969889338) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 958565) (lf 6125039685380314759180) (lf 958565) (lf 958565))) (node (node (lf 14027202705) (lf 6715317487938654404632) (lf 14027202705) (lf 14027202705)) (node (lf 7449468971) (lf 810742498980167724) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 981896875395989580) (lf 5704933443) (lf 5704933443)) (node (lf 3195163) (lf 720660604922314774) (lf 3195163) (lf 3195163))) (node (node (lf 118757524668552) (lf 954846691940007960) (lf 118757524668552) (lf 118757524668552)) (node (lf 1107989974220161190) (lf 94566053888044) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122060489244874) (lf 119854821326938) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260743) (lf 1044946174559731738) (lf 3260743) (lf 3260743))) (node (node (lf 53328528777241) (lf 837755299040804892) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 98964100399156) (lf 14161600707) (lf 14161600707)) (node (lf 127558718603460) (lf 7231862342004387381256) (lf 127558718603460) (lf 127558718603460)) (node (lf 3408249) (lf 972888581327110182) (lf 3408249) (lf 3408249)))) (node (node (node (lf 112711552868493) (lf 100064618807350) (lf 130857454731374) (lf 112711552868493)) (node (lf 1044931881915941000) (lf 963862685005971496) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912724082885) (lf 125356808634426) (lf 114912724082885) (lf 114912724082885)) (node (lf 958573) (lf 7674638245168773726220) (lf 958573) (lf 958573))) (node (node (lf 29139004497941) (lf 756688308335345688) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 837764095133827116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 112158239932492) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227941) (lf 118758396182550) (lf 3227941) (lf 3227941))) (node (node (lf 120409073885339) (lf 1053925883742339096) (lf 120409073885339) (lf 120409073885339)) (node (lf 1405189057927249944) (lf 8043618184630142189620) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 53332690034775) (lf 983142) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244369) (lf 7453376406470775062560) (lf 3244369) (lf 3244369))) (node (node (lf 2617548835) (lf 112160655638556) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1053942375476953142) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030211084331) (lf 7453250292487068925960) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408255) (lf 7674755355251759988778) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204359) (lf 819740903148535836) (lf 972891880533131312) (lf 1204359)) (node (lf 125356406538405) (lf 10469769244) (lf 125356406538405) (lf 125356406538405)) (node (lf 113263053914246) (lf 8412679167994082541622) (lf 113263053914246) (lf 113263053914246)) (node (lf 7315497005) (lf 1071975467697684488) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695889) (lf 981902375571374166) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 117659019165736) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 981902372551442504) (lf 14027448523) (lf 14027448523)) (node (lf 3514795) (lf 972862191839690772) (lf 3514795) (lf 3514795))) (node (node (lf 954862087250813074) (lf 6863008534118911098904) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12148170899) (lf 7896161321232462676012) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1026937271326900308) (lf 119311441748167) (lf 119311441748167)) (node (lf 3309873) (lf 127556905418774) (lf 3309873) (lf 3309873))) (node (node (lf 88521223397525) (lf 8043555121041219354652) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 8043735278220454035508) (lf 1564735) (lf 1564735)) (node (lf 53332555735073) (lf 7231790284410349322248) (lf 53332555735073) (lf 53332555735073)) (node (lf 3440993) (lf 7453340379872779288612) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122439) (lf 11275395112) (lf 1044946177378304068) (lf 1122439)) (node (lf 819750800968704134) (lf 8633850937998068514856) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99740291233317385855918090) (lf 1026920778652483638) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 8191020978444014092300) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 125352379449351) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 6715425585324827770924) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750363153) (lf 15704342600) (lf 53331750363153) (lf 53331750363153)) (node (lf 3326223) (lf 7674728321559367811092) (lf 3326223) (lf 3326223))) (node (node (lf 2214797335) (lf 10201137176) (lf 2214797335) (lf 2214797335)) (node (lf 99517749035156) (lf 119858310889516) (lf 99517749035156) (lf 99517749035156)) (node (lf 14564376728) (lf 128657222615126) (lf 14564376728) (lf 14564376728)) (node (lf 3162431) (lf 1044926383350136858) (lf 3162431) (lf 3162431))) (node (node (lf 4228112407) (lf 98966515908636) (lf 4228112407) (lf 4228112407)) (node (lf 1450145) (lf 8634058110177997701172) (lf 1450145) (lf 1450145)) (node (lf 128658163130562) (lf 7305604282303086018568) (lf 128658163130562) (lf 128658163130562)) (node (lf 3457387) (lf 1044931881713664038) (lf 3457387) (lf 3457387)))) (node (node (node (lf 106507) (lf 12080021511) (lf 1071984267951456326) (lf 106507)) (node (lf 97318121824393) (lf 7822239234749645635624) (lf 97318121824393) (lf 97318121824393)) (node (lf 1053962173398212802) (lf 918836586618650682) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 991351) (lf 1044923083875680268) (lf 991351) (lf 991351))) (node (node (lf 1812111379) (lf 702645111196188696) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 7822239236948668891180) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 981896877006602316) (lf 6107586627) (lf 6107586627)) (node (lf 3326235) (lf 999883785980035094) (lf 3326235) (lf 3326235))) (node (node (lf 32437673631771) (lf 963853891194765336) (lf 32437673631771) (lf 32437673631771)) (node (lf 3691421737) (lf 6863008549512073887796) (lf 3691421737) (lf 3691421737)) (node (lf 999919527894007962) (lf 15301640288) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457353) (lf 1044957169676173338) (lf 3457353) (lf 3457353))) (node (node (lf 87046200935750735069642768) (lf 102265050841116) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8338874188302428700867) (lf 837769591081353270) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127558718357668) (lf 972867688592605192) (lf 127558718357668) (lf 127558718357668)) (node (lf 3506553) (lf 1044949473899970598) (lf 3506553) (lf 3506553)))) (node (node (node (lf 112161729937549) (lf 102263642062906) (lf 112161729937549) (lf 112161729937549)) (node (lf 58827831877675) (lf 11274879016) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362968260804) (lf 1053944575440011322) (lf 114362968260804) (lf 114362968260804)) (node (lf 1711431637323710524) (lf 972886380558991372) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 83417800140907063963435012) (lf 774702703623634968) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1369121227842846736) (lf 102266124582956) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12544308434414017740820) (lf 8043744303011894837332) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211559) (lf 909820588183601174) (lf 3211559) (lf 3211559))) (node (node (lf 837756402579759250) (lf 756690504137375772) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11584834534455804051482) (lf 837768494790950964) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332690001951) (lf 909820591069544490) (lf 53332690001951) (lf 53332690001951)) (node (lf 3473749) (lf 8191291205416773091360) (lf 3473749) (lf 3473749))) (node (node (lf 6644097059) (lf 954848889352650780) (lf 6644097059) (lf 6644097059)) (node (lf 116561924366530) (lf 7896125297933001785398) (lf 116561924366530) (lf 116561924366530)) (node (lf 13355938164705535475786) (lf 1044931879700398088) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 9060286475) (lf 8781559999676346351658) (lf 9060286475) (lf 9060286475))))) (node (node (node (node (lf 872488965) (lf 981870489734168604) (lf 1071975470382039088) (lf 872488965)) (node (lf 56628003282983) (lf 10469818396) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 981884780768084022) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960527) (lf 5682263784414951669772) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433759) (lf 117656804851798) (lf 1433759) (lf 1433759)) (node (lf 33538393350157) (lf 8634058103580927934504) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893198023) (lf 119853210615880) (lf 13893198023) (lf 13893198023)) (node (lf 3293449) (lf 6272631656766815633428) (lf 3293449) (lf 3293449))) (node (node (lf 47830836387863) (lf 8412535036313332006936) (lf 47830836387863) (lf 47830836387863)) (node (lf 837769598330101906) (lf 8634031084182186917932) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 135804653068487) (lf 1053958869091172436) (lf 135804653068487) (lf 135804653068487)) (node (lf 3473717) (lf 122060286967830) (lf 3473717) (lf 3473717))) (node (node (lf 87971467575444) (lf 8633850931400998748188) (lf 87971467575444) (lf 87971467575444)) (node (lf 4228309039) (lf 8634031088580233429044) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323032608) (lf 1044916486537379848) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3391845) (lf 8191291207615796346916) (lf 3391845) (lf 3391845)))) (node (node (node (lf 40133852209157) (lf 11543085063) (lf 1071984267817238596) (lf 40133852209157)) (node (lf 2751782949) (lf 6862999535715749363752) (lf 2751782949) (lf 2751782949)) (node (lf 129206509478091) (lf 12214796342) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023651) (lf 765688905285681164) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 9060679782) (lf 10805715085) (lf 10805715085)) (node (lf 96768634421388) (lf 7822230229749414133804) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027440332) (lf 954875277631717452) (lf 14027440332) (lf 14027440332)) (node (lf 3293461) (lf 7674755343157132083220) (lf 3293461) (lf 3293461))) (node (node (lf 1677893641) (lf 112160387203096) (lf 1677893641) (lf 1677893641)) (node (lf 4228309031) (lf 1053936877919010860) (lf 4228309031) (lf 4228309031)) (node (lf 52232909905947) (lf 1053962166686449754) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309887) (lf 7674638252865355120666) (lf 3309887) (lf 3309887))) (node (node (lf 10805829787) (lf 7527091322972686172188) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 98962892390452) (lf 5033730115) (lf 5033730115)) (node (lf 59930162274341) (lf 7231844327605877866504) (lf 59930162274341) (lf 59930162274341)) (node (lf 3482023) (lf 7305793449980110340134) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 837769595309211702) (lf 1044957172897398858) (lf 1155085)) (node (lf 128104984289445) (lf 100066832859176) (lf 128104984289445) (lf 128104984289445)) (node (lf 51132458688581) (lf 954865383637680186) (lf 51132458688581) (lf 51132458688581)) (node (lf 974951) (lf 972867688861040652) (lf 974951) (lf 974951))) (node (node (lf 10403094675) (lf 6346436649659320827928) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 8412535047308448284716) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 13690994764) (lf 14295916691) (lf 14295916691)) (node (lf 3490077) (lf 118757993480214) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 981868289704280088) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120623145) (lf 8043600170231632674868) (lf 8120623145) (lf 8120623145)) (node (lf 6241869853) (lf 15704342624) (lf 6241869853) (lf 6241869853)) (node (lf 3342667) (lf 7453232291282698944544) (lf 3342667) (lf 3342667))) (node (node (lf 88521357631641) (lf 85768350007324) (lf 88521357631641) (lf 88521357631641)) (node (lf 46734412161093) (lf 837769592691966006) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400238163494748198) (lf 6272640657369000624136) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391869) (lf 1044957170481479718) (lf 3391869) (lf 3391869)))) (node (node (node (lf 253969) (lf 119855827861576) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 918826689403387944) (lf 102816082665643) (lf 102816082665643)) (node (lf 114362968211596) (lf 981896874993221704) (lf 114362968211596) (lf 114362968211596)) (node (lf 210014640521278) (lf 8191291194421656813580) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 86321931657363) (lf 774702705234247704) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702697) (lf 94564443029548) (lf 11879702697) (lf 11879702697)) (node (lf 119311307530389) (lf 963886876543598676) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326247) (lf 999903577189629974) (lf 3326247) (lf 3326247))) (node (node (lf 981886983952621714) (lf 756690505747988508) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911211163) (lf 981883680853655604) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087631) (lf 5682227753418909384712) (lf 6376087631) (lf 6376087631)) (node (lf 3408215) (lf 1044957170078826528) (lf 3408215) (lf 3408215))) (node (node (lf 55528894308389) (lf 116558702215196) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 8633995060882726027318) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 7674728314962298044424) (lf 131407411765419) (lf 131407411765419)) (node (lf 819738704125280280) (lf 127557845729322) (lf 819738704125280280) (lf 819738704125280280)))))))
set_option maxRecDepth 524288 in
private def p38823 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45b40475211859644ea907c0cf24191d2e3a5875b8fb61d6a906c2d70149482e123802f011e1ab43ec8699008e00148f65173811e45cc093474d811e1ab435887d90f961a643a68045000e102a904caaf0c3a2ac2903c03905b20292901c1b300b2480a902c347229d480e06c9201868e46728ffc27d001e05728fec5f3210d47de8fb845680cf007c03351fba3421c128fcc483005e0f04211840ca3eb47d4047476b8ed612ea8fbc019014945168a2808ea3eb1ac48d080468d6f1adc04751f3805e04d409351f18bea10e225ec59509791dbe8d0876ea3a304d48e851ef8d5a023a8f6d13d044d47ae09c914e8f871f843e1863ca3d300bc12080230085479e1b983a2a3cb468438a51e3826a02c412282c5229f00bc8c0878f0dfa08940078005229d4606017869f0d9246028b6d16d04551cf63de873ca3c30ad41845153811e454c0ed51df81b206c402d8373068e05748ea91dda2ea1b428aec015011e457434351db836601648ed47478f961d1a3a9c7410ea5476e1d1815d0e7e1e3c36a50a78d5e023a25ec08f097a429c35651d9a34607528ebd1a10d4d475606c8124a3a71564269856f0a8d470601c91c08e631f8439851d1805e02c40d581d5024a473e8ba86e6a39b1ef438351cb806e031c02951c98e121e3c35551c781820ad403951c583ce067a347c78f0d1d470e33b87cf0fc21f7a34bc6970ef1470616c8230a37f131c2cd51bd856a06928ddc7ef0f0f1f843c347d18fa61f4235ac6b5011d46e63c1879b0fe91dce3f08772a36f19842ba867ea36b07141d751b3806e01428d8c31107360dda8d7c0bf22d51fae3f687eb222d46b624e80a4a35712a42c651a9817a01ca380c7d90e01469e0f985d9045946963e586f8a3471b9c8d0c7cb0d35465e0198245232d467e09a81d4a33b00c404791730255466e38882f68e5f1fb4397519981420eba8bdc70322f60bca8cbc02100851a963ed86a4a10f18f433b90870f8146568c8867ea327193488b91918cee421c3f551498c7a45243ce518980b600cc0f9918904f21bdc8b8c7db0e0545b68b886f88deb00cc8c4469587c242f2348c753011e1a5435b46858dea1bf434286910d321d448b6518f8d62023a8b6d16d008d46363e5874ca3171bf43c78750a31307cc1134051825a01428c3c3c10a2210428c2c031003e02a409c9134a30703648b7468b806202cc1278139011e1ab435886850d161a6436291818086000c092517f80c60bbc8bec6a522f71f6c3895179892e02928bbd173011d45be8b7808ea2eb1f2c36251738d8a45c63e586b0a2df1acc86181248e2f1a4438b516d800e10328b5c19d00e51b063ec86c0a26b010c04791350d3145a63de86d2a297452c37a5167836204928b2c03700a1458e3ec86f4a2c300dc027515f8fb61b3a3a4c7d90e9145763ed86aea2b7016c16180b722ad45168a286b4a2b300cc121822503aa1bd43ec86e2a2af07548aac08f22a744d437151518d8e1ef437d514f824a010c8a6c6c122971f6434c46bb8fb61aea8a4c7ed0f81451e05b9138a28b08948a1c6910df945061728352a27f1fbc3d9c7e10f6544f637e808f0d221ad289dc1f3044944e61779137811e1c4489ac7d90d5944ce0499131812a0eba897c03905ca08c202ac03700a944b601c82e5046544ae32b867d225341ec33651278ae61662892c4ab08ed448e10783328d2f1a5c3eb5121809a054288fc565039e166a88ec06d08fd446e32c866ca233056c0c851178cae19fa38dc7e10e3544560859110a22719942028512a2230c4c19a51078146163a2cec6770b3a441c3ef510f8cc619fa886c10b22170c5419a51098b321dcc883c7e10f294416086819ea207136429690b9821a141238ec67721721c72880c31521ff043c19a5053880a414a3e2c7c50c791b7636e87758fa61dd287ec7710f0b1fb43c250fb8f0a1fb43e650f98c7a1e243e987c4a1ef144c3b8877d8fda1df287ac289070d43ce3e9871ca1e3006c2db50ef83d201b40d050ed8cce048428a50eb85c20a1a874c2df0511439e1fa8476a1cb111423b50e38cda43862cc84c78fa21f4c3cb44bf897e025c26350df8ca2132c27950dd80360fda86dc385071243661708288a1af00dc063825d009d435601b826100a9434e19880e10225434624f83cd08ad433e17990cd8dea1f6438850cb8126025c2c647378fb21cda864c097014207b220bc03b082d431e01b80c502860142862c74f21871ef436350c1862a0cca85fc09d003942f632785c9217719dc3d090b98fa61f8a20ac03b093e105285bc4a108ad42c601b80cd216142d60e18588a167031401b90b182920142857c1450a7142b624d84c4a15700dc063825d00a542a601b826100a5429e3ec876aa14b040400e452985ba18b2291c5290c82148a851c49b098a024c2c650a1838607b284fd09d0a45424e1e39092a13b12642c5c03b078a105a2c3c58b0142161a84dc4990989426601b80c900a5425e0e1849b0b19425601b80c900a1424e2378497089d424624c8414a11f138c272801ca11b1574217860f21171514844c6770f0a421e3f687dca10b1f3c3cfc7e10f3d420e33b870d0f7e1f92840c55d085e152a83fc5590a8d41f607180e7033d41ee3e690798fda1faa83bc4dd09be007283ac2df047141ce2ac856f09a61512336c64d0cd9) (ReplayFast.packedGroup 6 0x172632785c88b83193c2e045c38c9e170a3d8c7d30f891eb63e987ac8f031f4c3c047558fa61d523d0c7d30f411e6e3f087c68ec31f843b0470b8fc21c2a36dc7e10db51a263e586888e531f2c39446ef8f961bba35ec7cb0d791d663ec91ee8d071f6434147438fb21d620dec74303791cd63a187348e471d0c391470f8e861c3a3ccc79b0f311e2e3cd878a8f071e6c3c147798f361de23b3c79b0ecd1b7e3cd86de87871efc1e147af8f7e1eda3d4c7bf0f5d1d963df87648eaf1efc3ab47a38f7e1e8a349c7ed0d251e463f687b08f1f1fb43d447418e821e42396c78f0e591bce3c786f28e571ef439546e98f7a1ba230cc7db0c311a1e3ed86868ddb1f6c37646778fd219da3e4c7e70ced1f1e3ef86768f831f7433b47bb8fca19da3a2c7e30ced18f63e4863c8dc31f1c31e46938f8218f230cc7bb0c310f0e3a283c2837b1b840de40158d260052346c68d00291a2634480148d0f1a1c00a46838d06005289dc0b1005e44ea8f3c37303660b341d151d9806648428b3c0d90062459a812c1a92049475605e9160a12300ec84851cf8192426a8cbc0cd215908e601c8238846b00e411a4233807208ca11bc039046d106601d8418883700ec20d4415879a10528bdc0c9215141d601c9074a2d706740a186c6a2b302f48b2470d83521c328a7c5b307ad44ee8ec8042a04b016406b818302b9401e2da801c9fe311d4261470d816604ec0c191d9232d1c263df870c8e07465c34dc69b0f961c5417b46f980a20752367c5b10c111b1e05f81ec8d8b0b4402c81f306e609f438187db0e7206cc19f91e68d57016c1b9827d0e121e3c355808f0006018a357c0b705dd15fe8bd827888130cfc915408f80b606cc1b9923502b9014602d86e90dca1ef43ed87070d9e47fa027c57f009e3ee48038f411fce3bec16281b103e601447b380b7011e39cc0c28343026e4562047cf4100a23d9c05b81f301b206c402c82c5017a0d0c121813722b21b4c0f982c5006600dc13c91890e0a1c0c3e587db0d8a1abc093808f0a1a1024240841b204901460f980d903620164162803300a239cc14a82790e0a1f2c37c8343229d01460f982c500660d0c121913b0df61ef437c86c70f960494382813304f23ab414891ae809f013c79e8fb31fc63be402c81b306e60b440f983472475013e0278ff122d63ce477b8e69015a01447b18185026e1bf60d990b1239e0752028c037018a014406283470df9433e056803303de08f414e90cf044945ae163805b03e645ac8ea8ed4a2d707cc02d8033058e0d1c918834703e6016c01982c706e645ac13e52319c9a0a5413c916ba47a1c127f8c2c71f5a3ccc7758e6300b606cc1b980d9052a09ec384878f0daa05740c281891ebe39b68638ea4809f39b40278f391dee45ac7f881371ec53fc68598ff0a2d70d1c05e86fda1621b1c3de86fb00660b1c121822503de3e348548ff4809f0b1c9188ed5036e0d1c02786fd247e02dc795404f83e6016c01980bd006e04b4027823b22761be43e5870504f20a4409b813322d63caa91fc347036e07cc01982c70dfa3cac91c923d8f961be48a7523980b602f4373870503aa09e4369c1810da51bf60f9805b006602f4121913b0dfa1be43c787cb0d921c14092827901aa0a448b5d16b1d2948c60f9805b058e47561b9827d0e0a1f2c37c8033058e489c8a7c243227542c60d98033068e4752736cf331cda02ec05b8fcd1ebe42c47e74e6d9dd603647d68373058e39b4096914f0302489c8ed514f806e02f4027823b058e01cc39d829122f539b6775803103663eb41b980bd058e453c0c0873b1cda1c128a7ceeb01b200c40d9837300b605743688e6d8f961b1491391d48aff15fc9188f408aff39b48a78fb31f5a37947998eeb244e15fa39dc05b04f61b4e14880728aff03640d980b306e6016c16386d302c605740c0857f1fa21cec09a8f5f017e48e239dc1b3005e0b1c8ea86c50f961cec8f35239825a42822bfc57d0afe4672369c02f00b61b4436987cb0f7a1b1438391d504f604d409882911ebe46bc752514f9cda489c1688033247236e479e8f391daa02cc122805b03e606dc8f1913b229e3cac37c81310f963a5438291af052209e291cc2d100b206cc91c837303e648ee13e87030fb61ce48f35239a4723f8a20ec03b083948e616881b31dee37bc8f5c24523d548de8ba873aa46b473413e52338b1a163c912c4e10aa947368e686d29cdb489491881b3244e39b47d98fad1bca3bac163824f016604e48f391810e7f1e3c39f4e6d83660b4491492331be63be473681390152453a919c2d1036648ac77b8def23d702cc8f5522b85a200cc0d991e7245644ea914c243245148c67dc90071bf23bec16280b3048a04e4917c1b1245b0d0c8a7522b8df21f2c39d5229848e37ca913c33f06823baa912cf331e8236e479e8ed505a209141a380b30272488e0db914e964b15d4592475f8e821d7a910c45d13d91b363ec86cc8d1f005434786fc825f03540978124a43f071c3584053806e014a2a1c4a9240d14f62a1853d210d487606291648d671acc04751df8066477a90dc0cf2433126405246b1819e1ab624d80a4846300bc047802f0d5a1ac43ec87cb0d321b14021812504760cec118521780b6467290ac7490d311a46017805d0d2247e2909d1cf03b547c61e091f0a2db)) (q (ReplayFast.packedGroup 6 0x3ecc7c892290d8d3e460278fb31fc60b2c79e916b1eca3fc411d823f20263e448bd901100a6025404b9189090a40548055189817206a402c8033231e45d49308ef8a02b122480a862f082e0f44304516b818a3fc4867c23b00a53fc60278fe31f663cf4363d23b1df115fe016832b01ed013e2bf804f0d8e37bc09c8ef69fd7469c1fd46c7a4963d8c09b8ef6809f3fc42bf8f39009e3d8c3638feb1bdd3fd600f818522753fae1628243016e3c52363cf630d8e3ce27a2c5670ced1b1e16282430d8e3c5e9308ef68d8f06a405b86c90d821c5c37182ef03aa0a440c08185235239a2027cff10afe090c79c82c5009e02ec0598fef1bde1b1c77b91670d92450c11281ef0edf1dbc7c6404f9fe215fc1218f39058a013c6f78f15a45e3bda381c4a924ad1a9e03180f70d7a1a9a027c57f009e39a47f88f39058a48740a18ef71d5203641a191670312009c38190cf0d863e3435286bb00c603dc1488f0b8642084a386c34322ce45441154703858a0d0c8678f8d04c23fd2027c04f1fe215fc1218f39058a1b1c38181b11ded1c0e0e0916b1d52035c062805900661c3411281ef1f1a3c2c8c791750e053c2e7f58fef0edf45ec7fa470d8df6430c381c1251ded1b1e1a18ef68aff3fc40f986c7052a02b402d82430afd1b1e7f8804f0e1a39341218703025a1b1c922814122b236e2363c12d038202fc3638e95027e45946dc47039fe21c347268f0b0e0606ac76a44b98ede12e2381c0b7048647b479781f300b615fc1488f151b721c0c74a91ff01863d249328f4f0086012c7a5802508463d149188f468e0702dc3814f15848607cc05b805b0afe0a4416292029e171c348c48f2a8fcb126c2c7470d9fe2494438687e5026e39123f2c24324811c369288ff10fca490c0a08245035202dc0f9805b24921c34933857f052247fc0618f1324ca010c025802508463ba47828f0b1e2e48c478a51ff848a02dc16291ff00e5499e122923aa4cb02dc162869a8e1b091491d870d1d19490e9219263826e36aa921c243247636aa8f1d24323b11f9605e91b324a23fc48f18243035202dc16287e4a3c749447f8818123520a4412191e2a4c30d0c8b351c9852e472292fc30f06e93fc67998ff11f593fce24c84c09fd73fcc242803b1fd549761e285190839496e1e283f6a4b31d6435b86990ea64962922d2451e554966023800708153fde288812a9fe7121c7fb81c91fe51dae3ac876a9fef120424480a505d23fda31ec7350c79495e174862ca3c702dc8f152558a1a1622929c6090b620862928cff104864912923c3c5083949169239189248a493e09c8edaa39b05748e6827ca49b129c2c5524981660b0c14991faa48f3fc40f9805b248a491c9248e53052a02b42bf5249825a492405380ad22ca3622924c1f300b6492c9248d88a49704b490e5249852a15fa923d245025a46248ac8dc28fd31fa438252459fe2462491e52438df61cac1b55241a476391291fc4a7014948f676d923b868648468ec915122cd478e0f9805b0afd3fc68c48f5f1fe248448f152358b9a0fea908c23b04923f4c7c29211025a4352908c0b703520b0c8ad8e63030a075437286a522e20a548f9c063000a09e28adc0bd00a51aa635486e903a915c63c285710a893fc68c48f5f016e47cc6f29211016e06a4161814123da3e147e78ea5246a0a4491d80251f823fc40c0807301863f347e2869b00953fc60a0802f016e456c0ea84810dce3fc48d0804a9fe33f147f8523b816e0b0c34d8042a46b0b0c02d82ef0afe1c5400291a100853f3e0d48183004244ea7e2c4231f9e3f4c7e292318a02173490dc3c507f53fc67e680c31fe147ee0f8802304f247ec02151f3a3123d7c05b91f32423398c0c282950586016c3f080050afd472601481f100c6472413c51f3a2b204b48f981471f9d480e8d491ff83021f928f9cf5f016e06a41618ea503060754375871705de0a440cf91a8a3e30a440c091a8a3db016c14991eca3df04fc02151ed83e215fa8f1c24f1bc9469e1e583c90c95466e021914d22cd46261da804e8ddf07c41958279040a1bbc3825187818a050c8b0435583120d528c2c7c90f3216628bfc0ad00520a743f0516da2c6466a3f6c4670ece1f223f4d1a523b11f9e09a91668e070b1438146c7833a1b1a3f1c7e304f91f960ea86eb0e2e0bda1aac0d7011d0d361a6864306a91f8e383873d074508c601c82308aff0b0c2bf46ab859a1aaa3f0c05722fd1f7e01991ec8fbb00cc8b6469189161a42342c0350d091f6e02b9184811f0b3404747d980ba47c23e9c2d124051f2e01a91a68f8f12348c3412f835604ba3e2c03b24351efe0d591f28f7b06ac8f1406780ae019a3dbc2cb2311011e0178046808700bc0214049805e0122022c02f0089012e017804a8b8b193c2e245c78c9e171a0aec05902b90896019822484f3016c13c415f80b2057a0b1c05902c5103601a840c80c7015c031443580ba10d2205c0350815104601a8410881f00d4207416180b20582114c033045108b6019822c844f00cc113422b806608aa095c0310255049e0188126825300c4094412580620492219c05d086510de02e843680cb015c032406980ae01a2197c653065d13de32884f689f7194427d44f98ca213e227ac65109e909f602d827c8873017421c44f38ca213ca13dc05b04f5) (q (ReplayFast.packedGroup 6 0x3bda14dcf3905fe0bf48ea91a903ce06047b182998dfa3bda028c04f076601420ebc71d065d058612f830880a301440b0804f04e6075c7a082471c9a007c021869922c637ca0ebcf4103ae091c0d68f2b05321a648f480431e5e00848e3819d1d290a6616581f322c61c048ec839904f9075e7a081d71e56091c06082cb03e60cfc8ec86f70df645c437482790da607520ebcf41059607cc123833f23b21bdc8a191710d3e09e40218291004246bc74a4065803e1094232804523ae01920b0c05104e6091c0288273009e0b2c0f981d71df60dcc80a827d03021c148d091e900863ba400f816083af0b2c9174161a38e3912028c04f07660142047c5b10b9d014613982cb03e6016c019804f011e031c06080cb019e36e46fc8dc31b121b1c7058373030a01448e6827d2016075c00191710d46429c2578064811f09cc027808f1e8236e40b08ed484f71cac378416184f639340b08f2b035a35d416581f300b600cc1a386871d2a009c0c6812f01aa1b0c36490c30d1a1a9435d917122861acc8f9806501f208b414c829b0ace0f7426785ab080e0f0c3dd4687868e09ec72686871e5e435c0a38f4a8d0f0b2c0f9829704f21c148d28355a19e476213dc1611e5606b416581f3247246941aa833f0e71058613d81610ae33b5419f819d1d2a06040db80d5024a1b0c35d857f06ab3cbc8548f4e84f703740b0ce4d1daa0b2c0f98347036e058474a9187047609748ec8f2f0dee0a5c8b8827882c30b2c0f9805b0066009c06a81250d861b24861868722861acc1dd822d0902101c20b8f4681bb0b2c0f991c723523cbc148823f04f20cfc3f4408f84e60b2c0f9805b0066013c13d83550d8e1b143f18d731bf2370c1b9808f0d56402c028827d0006037414c829b0d46075c383917100ca158c8b490a70f8215c40b047e38596472473690ab1f2d1b1616581f3030a3d9c1b9827d0e0a45d48588eda86ab0b2c0f986c50fc60d5475246e585ba0c221aac2cb03e60dcc1aa91df04fa1c148d286e48d8b0b2c0f981890fc61b147569187047648ec77d46e59d1a461c11d922723b109ee13986e504f63be46fc91df1b553be61398ea51cdb477c7f18eda84f709cc16581f304f61f8e6fc86ef86e63be413e427b8dca09cc13d8e7323be391213dc6e504e609ec377819d0fc639b477d80370596016c01981b12476463c11d848123aa078c052427b8dca09cc13d819d0fc63a9677d90cf247539b68ba86f88fc707cc04791df01ae3a32372c273059607cc3f182cb03e61b940c082cb03e646a414882790e0a45d437c818123520a440298e6383e60b2c13c8705234a08ec6f9c33f23b11f8e6fc837304fa1c148ba90b11b551bbe13982cb03e6013c37282cb03e6016c01991a9052209e48b886ee8e7308fc8ec46f9a4c23bea377c037060247540f180a50902429c0d981b11df51b96739837304fa1c148ba90b11c891b1e0d981a91ecd09ee02782cb03e60bf413d8e73095b0dcc0d9833f0fc509ee8e391a91ba637e411f840884e73eb40278f330dde37943638e6304f61ce47af81a90df20b6c054801f005e016489d81d504761b9c37286e9049a4684352915f1f0a01140318065052212b43598273204a3a941848df3019e3f32256c459090212b47e680cf09851ce602783b104f51be60c283b11ebd09ee3778de50d8e398c0548fad1e663ee4166837304f61ce437c8f5e8e731bbc6f28fad1f720b343638e63015209ec8e48f85003e3ccc8058699008a405411d86a300ca018c14887391d4a37cc7e68459036600bc02c804f1e16120473686b29e17032c2604df3884a3f147e04739a0161ae406b8f0b01ed09ee7998fad0dde37943638e630152007c02781851ebe3ecc0218f651e66398c11d804f030a3d7c0658fad1f720dcc1668df30e7245c413d829106113d967dc802f1be63ee40d98373059a016439c873d22be45c4359827d1eca003c29d81629f673ee434c87371be53d9616e8fd5091212547e690971fa11b1e02783b31e663eb43638f5f1f7240443778de501623f8a363d0111eca08ec02786ef1bca3eb4799916b033a3a940108fb301ae402c04786b903e203dc3638f84a0233d9402786ef1bca0604808516b8dde37947b2804f2023471c1268f849ecb013c3778de51e663eb47f88f5f016240447b29015a0161a640218003000a023a805c373059a1b34380900b001e09f2808c0b1018206048e38f8500e60a448fd82cd1ec9402e1b981b302b93fc61db804e9fc70b341b986f89f670ec47dc46ef8dde08ec8e5804e9f230ea4052473b8c12191c2d88335042d1aa635480628ddf013c7998fad0dde3d7c39d8f6587663ee279ec2db03921ac2775c11502360384199473b859a0dcc39d8e63030a02ac37c473b86e60b34063873b1dd6489c06c91da8e770dcc16681810e763be63838e6d8e7a37ce91391e68df306a437c46ef809e0ec43774a51818e4592377cfad1e66013c7dc83730dde398c6f98f8504ba0d34913838714a137ce0f883551cd91bbe7998fb903663eb41b9804f1be6050c77592271d4a036409286ef0d863e148af91c7030205726f9cfad1e663ee402790d723aa3e143778ea5060246ba377c1f1059a035c016808f23e21bba363c2b51e15013e02786c71e7a37cc09c8ef89e7b492c7b281371df11b1e0278f3d1fc6) (ReplayFast.packedGroup 6 0x18dc289525189b2140c2928527094a162a927c6110c3a1e6c3f79230a497184413b87c10e5e0dd2924d0730ade1e1c3ca859aa48b0954119474b89160f04208874b0871490e24783c10bb21042920c0d922e548f602e848d0eb148e60e2837f02ed48c632f867ca453032c0e080a4a44f032c90ac1c30149480e253841aa3f70b5c15782869bef47ec6fb82471f6d47fe0629160a3f7090c1278deaa3e71fac3e6451f89c6147c1e8864aa3e3138475251e18b4a171a8efc45d08b638b2355c6ab081546ee8dd8546802b1d7c00a51dd8076148a378c0cd017e38ca207c48508461bc42074063a3ae018a8edc7990f91473617080a4a393035406c8e1ea38703940bf5173806245ca8dac1b102ba47740935189812e02543155177860a01bc15d4279858607c41498278a2e314648b5c4a508353eb624f8faca28b06ac8bb8128a19f0dfc87550b18bf20e5c1388382a0f718c433d5043818201da820c3a506320e0a812d07b0cfd405603881a4a0230b6c1d7500b895214a2777c3411ddd3fd62d185c29fe3132c27a478f8f1e1e727eac4cb1fa93fbe33a8575236e3f9e2cd8fe38f321fd27ead1b709ea1dd43f84fd182160cd27e6c4e10aa13f1606f81769f830e5c8db4fb98db61e527d9c4db0a053eb61e684169f2f1e843da4f8d80e20afa7b9cf5f09f53dbe23884be9ecf11cc7b2c3c707ed3d8e32385d49ebf1de43e44f5b8ae63d3e2ac859a9e9b136c2824d758c1a35d27a5c7730f3e170431b84f29e93136c2844f178cae16c4222854f1e2e180a7a3c61b0cf53d0e1fa85089e831d843ca4f398cd214aa799c3131db53cbe26c85069e57083c19c4f178c3615b433d4f158f761ebc2fd4f0b8c8a173c1e483f69dff13642824efb82de3be622285549def15b488b4ee987ea175276dc66906a13b5e10890c09dab0a0c1c44ed38b62180a756c4450a9d3aa63ca85989d4b05bc2a845498ae6152274dc7e3099a3a563c48e8d8eea13d2739c20b078539be2d9801c9cdb1e443e04e6389561662729c4f509e603ac1ec81a508fe072c255859e9c9b136c2a747e38ab61f8a6fcc111066d37ce14186049bdf16c42e84dc3a38619b26dcc283070536ae18a83829aef0c3c1bc4d7580ba016c3f44d7382220ce24bac7d10f691fa62d285fa8fc713342a5476f85c20dfc8da473980661d448c69143231e002c113471d80ba123c3ac4707817e0292382c70703621c12383c7071da606e47a14707836e06cc0dd8ed68e0b06d40d98efe8dfb02d405480b31cdd1be620686f1a42a011a377c1c3019a1ab2369c0310a221f1c862812a8d47009c01880ab0da604bc36086a28da7063403146cd858e0e8a35fc2c70d731ad439f83a28d57485402246a58b061a0e270854e8c7b025c92b45ab8682049226bc0e5062a05da267c0c70d5512b60db8347024901f62e683f880a3037c0df819702ed013e0bb817b01ce153a024c04f009201f40288def076e05047b143dd80b200cc16881b3228901f67f8807d00920504927427384e6121c248904084e74164242904280fb0124139807d24c6370a1a2c34723cd09ce1398049009e0d146dc83b1059607cc2564345819646ca139c04900fa37947f881411ebd09761e883cf0c9501f6027804900a304b45284049809e0144024807d1bde02c41db8f6281bb0d1c8589151044901f60248f3900a201f403f808104e6013c7f88f63015602e47348fef068a03741ee8f8d04ba435c8e382b50766042c9298fe7069a489c52e43dd81723fbc04083dd07663f9a1eec1ef01ba0cfc11286fb21863c5a1a2cf631e7235dc0198ea92156035c0c18f8d03de00b41ee832b0d721afc36691630d061bcc812815f09ae08fc0f78225044e16ac1028311071a0cfc1a2863d06e9037611f876e8093014402780dd016201241db8f2a8093014406e80a901620204139804f0092133c7294687848e4762267c4cf076239ca267c2470d0d012606e8273009e091c1d9804900a20374058827303e6020435284cf1ecd1a960f991af052209e43829175234a476491386f88093014406e8273009e012412380b1076248f213ed1a707ed012602880dd016a02c413981f300fa01fc0408033009e3fc47b38e9b1ee60dcc06b802104fa473438281812342469434491c707763d6c12080490dea10047b785718932105a06ec05104e6013c35280dd1b710d5624e862c81bb03741d98f4081bb1b4c06e8e4d01563cac0a1918721ae3cbc14b8e6281bb0cfc03f80a70ae23cac05c8f4906aa15c479580dd03020cfc37d90c30dd2076476a81290aea42b47a646d39d2a42ac797833f065608fc8f145718ae20372352c04f07661a92363c4d90a051b163d887890a891aae13180528d4b09cc0f98051010212b40538ea503e6020437744ad895a37e2343c1f3099f0dcc19f87e904f9014602783b300a10a660d48ff480a30a640288f3904e63f9c16882471e2912be0f791e92296089214cc04f07660a62203c4a7082d0f0e18983328537051c8b24299809e01446f78273053208fc203429980a2013c6f782730536013c02882731e723f9c1e18f8d21ae0974734833f095e3d8c0c28298895f079c8c3834d1d5206244ba429b853637ba203d0ab1f190f7606b857e85373f9c0638f3905360f0c7c6825d23c10f0e19f82d103de089437d90c32162)))) (q (q (ReplayFast.packedGroup 6 0x1f8605687e0a5e302d4978522d848e48b29d6c0bb05ed103e05a840ea4a314b492846d383721b4a06ec2d101b947ae16291ea8d2302d434853798c1a4de281ac4ab206944661c79118a3df00848f740f981ae03e29d5d32920a14b6e0da92daa57b183495e5229819e3fca8dac2db24513f3e0e1858e8b5703648da4161819e05822a4c1b70b5502be2ac854880cb02bc032413b82763f3a3ecc48b0fb11f2e16787ca8f8f00d43e3535b838e4d6a9a2c1c72689478630691e0a7530b9c11c53a78ac23fc2097c031025d4e9616f8286a747114c22884db27430f1c284539f8bb24baa9cec16f0aa54e6e0b793998aa219241c4539780ee01ec04b938f08a54e56254939385c6029292ec4a524b94e4610082aaa71f05bc9b1538d86320d3a9c5c1fd0c2a3fd23a6c74d000200343555389869a21ba8a5c3430272091c06a802127120494044807f0456452c02153898042091c36490c322861a74115808123dd4e1e8a68044a70b19241a95383862a0e129c0c25123814dfe251937d85c617fc31452eb8df24baa9bdc1ef047e0892966c1f325994de61f491e0a6ef4ddc6b3861319e14dde307860d19cd4dd61c98395159d36767458daf026636729b9d3730cd245aa9b9c4a504ba105a81ac42320694dc61c482af21b54dbe70a9327a64e41429b6c66906a54dae1f483e314d532c667583e11961018e00f8062a6d307bc1688224a6cf02f403a536584be0abc2e68214a6c7136c2a85361838e3f1288cc55f223144a632b91290cf54d7e2b08dc280c702a40318042a6bb05040588042a6b712842a6858ca6b316d422186028c4f008405980428c4b18940518626a6af0a0c15c535584b24d4e16c8232a6a31bb437b4e8f9b3a04e4747534f8c261702972c5d925c936b66d6842108463c1a9a6c19900e94d2e2ad9349899a13ca976c1ef25d9476e8ed859ea68f14ec2c453458a9a05e29a1c1ab016e45ca354c0ab0d5113ae275864aa68300ec291809d01323d342c6533f837214440935035a06a109482640f9804e062407c46bd8d7a1b4299ec5cf2677191428453398a7214dc99bc4d90a114cd601d80371c12381420f8e109b5b00dc6d3841f1b594cce1a387bca66300ec322863f0a554cbe34b866ca65b1924321852aa65702cc12282c50eb245cc34c800300854ca6210903ca64f108c832532583e61f7a37ac2cb0de912be12084aea4a319a492847138dda1c4a976c23d25d9382e70584611b154c8e2ad927683ef1f3c3b984fa83eb07dc0fa8692a643169430685c2a63f191431f8526a63b1d6c37b531b8b461702902c2d124094c660d58e1ca62f007c89a5235803248d27a1c4d91e854c5632b867aa62711143015241868e0b448a24db580e211fa6cac3c10865364e0d892409b0336046ca8d7b030a364a6c0d3131b0206246da5313831a060c6bf5311840218542e4530f8656171237cc013000a1be2759c3971fa9391e30a8e469b2f00ec6cb8423084a3aca6cbc03b006e366420f8d96a5ff00dc97f530d8ab24652985c6990e92102a984c4231c314c1e8f282f2a603027404c803b0b1e4c042c65305807613642935303806e384a980c4e10a4d4bfe74592ff027a364609b8d90a5ff3a2c01b8da59b4a04cc6ca4e8b828204fc09c8e8a9f9308b48a8812a9e1f00ec01c8f0f06863f2297bd2f721d94bf62178468a5f708447b1cf6306653b7601c831306a5371601b8edd1b5a04dc6e24edd828204e476e52f98996444c2cc92f78efa1e4a97ac09d01221312979c25722c14bc634e874f0846102c00380448d9b06b436652ef84860bda976c2c50fbd48b609c922ca5d71a1411352e9851e0c641c252e783de4b961698226a5c7140c08b4507803241dc28347478e8e1d72970d0bf082d4b7e23992dd878e113a8abc1ad22ad057e06b818902bd4b6e2a08162a5b306c406c812aa5af02fc0cc8072a5ab138c969c3d50c954b4604892cf878e0072966c2cb04594b2e0db812aa59310f435252c7885a154a962c7bb0f5e17da46cd2c5258e236407989f8a58f03bc07a8948a58b24444d980f117354b0e4798061119d4b0626c92bf8cd2192a95ac61325694af61f192bb8b4a170295cc669256f13842a78fad0a554ad61f085c0a56717dc89f867aa563170c31b84f4a55f0f8c7a552ad8c6e13bc2e34fd58ac23f52951c39525454aae03b81a0a553111423e52a78ece1e927b2cf650b9d4a962d882810c094a8e30b806125431eec3b2846ca53f19a4290529d887e11ea94dc31702120cda94cc5590ae6151294bc07105750ade10582b6a51b15bc94b4ecf8ac219449464e4783fa1722721cecf1c8e116c7214ecf88ba11847834da39d9e05046d1529782423b840a08db0a52b476c2cd52938dc24a463bc84f2a51f13d43bc86e0a51b0c441cd924aa517186c33e52898f364a1e3e792858cae19b2941c64706654a061fd847ca4ff1e8c38f527d81d6068a93dc5a50b8549e613b85f8a4ef133427a477b8e461dea93ac01f00851cce3d78732a4e71eec3d185c0a4e31ebc2fc526f84ee39b673685f8a4db464433e524b871a492a935c72d0d3d475e2b9854680cf007c02291d700cd49a634b84f4a4cf1ec43f84e8d9d1a1d127afcf5f09e5370e3268dc2a4cb0b7c1195263a29a0492545c2d904a208ca53dca8b14f60f8453652538c62) (q (ReplayFast.packedGroup 6 0x1c2419782ab00be49f29cbc0eb13db072c0cf48c1899a394a234d397085a357c460865329ca27b4a7f8b51144233c403087c90ece11a4a80c4b3196d230687d8441288a23029cbd39b21f735c49cb90fb1abd340e2b085591a0543ee68e90fb1aa153f610090bca72f4e5c6b854f38aea447aa75c65325114e5ea75938f288a194ca7e8d5f272e0f646788b51144232dc25992a2a72f53ac9c7944509b653f46af8503272e0d9c25f8cf116a22884a798cb700c215d42598e7ea9ff33c430b8b5093db15942b189eca9fb1104460c8c1003953aea758d70a9f7073c94a54f987222d4aa7bc7810f1153ae6af94eb29e235442ac8b51072253d632b8dc2a9e734dc296896ca9e3359c30a8b50a9d753ac22980a305124104a76c35b187553ae1fa835b29da53ac2ea85cf0426095461d94ef874a0d32a76d40f20ed53ae1fa8509281e191c1ea90db08ae037c050849729a205e2a74d041074a43a41a64cd38ac615646694a0b8aca156450554e7a0f23f02a72c39329c70e444cf54e187220804a5d4d238ae6348aa6fc05302a15376a6e855d0ab23382a6ecd430ac6335aa6dc391134553660868536a94f529c6a754d7818201caa6ac57d0ae634aa507ca0f1a86157c50c4a0f8ab2159450754d3971a15745d954d1803a0f1c23f819b0a112ef65da85591779533e2968520a99b53344d8855f176553362ac8565135d247e1b3891ea9970d6c6148559184153262598598a98f170ca62d0850cd9530e31d85c6a9830c6496054bf872e0e1aa5ec647070552ee3a285c7a1e61e8419794b10b8d52e61ec8508a96b136ca5a54b78aca209a8d7d1af08fd52d628194b3878e0fe2a58c3d901d61422a57cbc30aca26e2a56d4ad13e2158c50c54ad8ad615946705455a8aa3572a55d4ab0ac615944f554ab99b215ac50849ab93562e342b589b09357158c2b289aaa95315cc3c487f1015e500ea019116a94f1874a2a913f246152966038559181127de58c8559163527d64fa85590abe27da4facd010aca27d2a51c60f29414386870928492eb18344ba9454a943515489f9488a93f18543cd549d84022b82a4dc3e3257a4a4694887a4a9331334a4bc4cb1a4d281e2b48a06a92b0cf428a543ba87619b2488c3611221524e0f381a4a1f710b487d54918ab6158469f548f8c260fa47af4a078ab61584503548d8fea5222a45c7c9210e1de419284f4a913187432f867aa90f13347af548586b62b6aa41c3e91e9551ce1c89472a81b156c32893ef281a4222a40c0b922ad4de61c89378a8ff156c2b08bb2a8fb156c667c5670ac2333aa3dc0a3051151e63a290f30f4251de19786390b8551d60aa8386a8e70804a1f52f3818e4bcaa38c5750cf54de62b39378a8df15844e3546d8faa1ea42ed4ac78c1a184456353d98b5218749ec546b86b63022289c7990f061de433084cb0aea144a9cdc16f2736154432490d907093d7e3288f5ea8d341041d2946083af075c61e5409a8120cbaa33c6690a4951961ad8c32a8c70d6c56f5461a1d24e32a2fc35b181551761ad8bf4a8b70d6c56b537987d2183c32887c90e8a2dcc3b387a108d60a5c9bc545986b62b82969c3d325a5515e1ad8ad4961f183458754558b5218742fb54538c22183c55e41d7861a075aa28c723065d513e186832e99cb0c641d283849623339430a8613162133965a2861719c92c3e308860f161d2796a27945113ca158c4fb54518aca15ac65f544f8ace15842b489e8a89b083415c544ba10a4a12a24c3d50b6d511e1379367057d511627481750aa1510e1e6849f08a151063248384a87f1694306943da176170a962c5a50c1a4b12a1dc7cf0f0e41caa1cc497098927860ad89e0a86f041c00e54359e2a44aaa19c35b06ca297aa18c6610afa4652a17c457092e11fa4b2c36712c950b600e81132741131e2cd84c70cd9348e2ba8d2285630ac41dc542b86b630d2a14c64d0c9e2f2aa13c64d0ca62172a12c01b051e028c22b54238f0e3aa2a10c01b022d507e4af8359184d503e00c940ea83b0c0415f541b89c60072a0cc4fb09e60cac95647e98c1a1fa2a0bc0eb202950562e785d5041a17a2a09c6310cd950460b381a0a81f027422b4e538f9e1f5c3b987991ca5503626693ef280a1e22a05c35b182107460e8876aa81318ec27a5407819a1312a02c775065213d2a01c397280305541c253ff86024ff610682bea7f709b4157826aa7f315d428a53f78c3a32ca9fac2d124594fce30e8d5aa7e3187468c4cf78ae615d467b53ef899a4a6287dc4cd253243ec942451389e6144c20f8598a7db139432553eb86be2d829f4d29921fa13ca9f3cc951a36414c67f53e59a8634ac6ae857d0c3a41b29f1c61d22514f862728f38a7bf35842b98d529aef0e2c6bb53dd86d2243a9edc305057d4f6620285daa7af1ed42fd53d58aea166a9e9c7790fae4a129e8d1b717594f3e51280f51a414f36326865117454f2e0df80a4a28b00c48a253c9936e0e3c5ba497592ea446a9e3c35f120d4f163e7866ca7870d6c1b3836511c54f060e583b8a77f193c5b953bd80a6052a9ddc2df051d4ee63bc93a6a76f037c08c53b592d625b44aa9053126d4ece07a93b1912a0d6c43150538c3a414a5b9c60d16e53c5630e8bcc96e7169478a49b396e60e3c4d953af979218345e852a38ad64a8a917c247245d) (ReplayFast.packedGroup 6 0x19b43e787d70f0e1e644a185610b324f962ba85731a49250e4a191d3128911a62c39437086214bca17801b0b66045c2e785d50426095412f82610c4a552ca77866b0c96556c0cf83b521ea028c20d83d708d212d42c393e4aab700640b3837d07020ee417581e90332029421d847caa9714bc32483d321b611f40cc954aaab30274a0784c508ed552e6ce8960aa4b0a2404d953ca86f10c429781e7285e16cc2e785d5042609840a8542fa85e01b4a1b8477098a0274a9e5437a81e54f2310c037007209b2218d551286e10c426d938f02de15542508620886310c4a1b83f307ea11545ea952522065184aa55525897e161c5e08ba52a49555e2b98bb6aaab19343cd5423a3a615bca11555396be0d844864b5d8cba196c5ae528d975e2ee4489928d16c9536628194d90a1150de218943709b605bc284810d0222436c18c954b17a9554618a952b82220cd2a92cb9117722f445c2842f2a492e962ba8573174950de218952b09b2440c284811117aa50dcaa5d54b122550dea1b94c0aa9f0e5c1dc554788761312aa1d43517a150de26c8509020e16cca1b90bf01324cc62c69330aa5754ac08695472a85552e1b08b64aa8710c4a9581112a8605541c283972a95551e3249546aa9b10bc2fd554b97aa2f0494287cd20f255268db8baeaa8754ac218811117822f5494287cf0f0e550aa95c50b2a5614daaa2c1c1033d54aea959532aa872ebc8e98bb8aa67079c0d2953300ed54aeaa1952b2a8a551e29b8502aa8b192426e90db033650baaa1c10d03ce14240d2864500da3ba42e790a902952e3e30b8b8eaa83158c2ac8b8aaa7f54c41c2553daa620074a9dc16b21b554e632e8bf8aa6f025c2c455359672474c5965533817a052aa98c31d003954be868852aaa5b158c2ac893a97f3158c2ac8bf8aa574ce4285542fa85e11f2a94c47d2a47030c262551385ae0a2260ac65b0cba3052a3dc3d7003910c621884db02de15549c784a12a1a163c86d8319220651ec4b88359187d53fe4378359101551ee86d831906b651561b38922a3070d6c1b38920923b110400e809b250a43d43e683970fd518861fa861f878e114225ac35b123910c6a2a84b50c4215b4329951328f6416421894dd19ea187ca7c91831671187e329842f28ea17ea218c4310c3d51ee329837119a64164a918cf316a654048c1c391230910c6a3d84308c43428c87344b5896a0fd43109059a9fe183c3088b12911b00c48c14621896a544ca2a8621111a41646aa552792be440c69354f98966328a82cc3f50ca641641c89526a0b317ec21783f519e9223631084b507ea544c6698d530ca615cca7c87c90f322234a808598911b0fd46794621896a0fd4a89945506e212fca9186210c3f335430f85630ca61f243cc888d2992328a446c57506ce25748818d248c4315cc2188391162610bc82c84b3160910c62b985590cae194c0c085fb0f821f248ca805d085e10c483c8799262a16642cd83670c4202e44469156aa4706046698d510cae194c2b98b5107221f043e49195252a41e43cc835b06ce06b498a859905aa02e41d181d50e6e1b8a858c5a90c3a42c49184f4188ce3d042cc48a3896e455a25ac4b52a3a228aa8fcd510c222cdaa8ecd710c222d52a8cd5190c1e184458a551996a6185c67948a3914612d46aa541fa206507aa88c35912bd228e25a951328aa228ca3ac39116a9228e2b985590ca61f243cc88a31ae217ec2178cf4914b09c4a3a48a39cc6439a25ad51328aa12d445288a329fe183c66a48a3914611f2452c35b06ce2294a88847d29fe1844a9348a5aa3a22863088ae2896b544ca8c951f096a187e1c88b36896b3544329818119aa228445285630f821f2483c87992a4634942ba91b7262a166c2cc82d50c3e0d9c25a9156aa47440c1b3895caa3f547ca91947b87222c4c217947aaa4f15cc589842f160a12fca92c4b320b1547ea8f95238ae6156432987c120f2548c2fd9489085e33b2a91c36706b6547661d896d2a22524e0869492aa335154a8990e708fa12aca8e88a391465464a90c35b18495476a8e952107220d6ca888ae2aa4315cc2ac805f0ca61eec3e0859d232617ec1ad870920f2072c1cb9511262a0ee42fa82ed05522b8aa8ed51d2a3f0e445a8551d8ae615643299184a71b0e949c654378c8a16cca1b8508aa27544c6b1551b893a1312a8ccce50336545e83b8508aa2b18445a0551386b60d9ca89551199ca41041d281992a21544e616896120820e940f3951185120b5c1dc550f894e1072a2ad45509424d6c2c6950d813e072487a545586425152a84d45527362c8423494551a1e18441c88653085a17ec68254a386b6301aa3dc5731626528c5a65455a8aa4e3c5aa947b2a0f0d6c57145fb8ab217eaa2ac46928aa541c9c786110722194c216950d2a1217ee3e087850f761ebc2b980af2532055431b86330bf64654a5fc271297d54362ac9508aa1715d48945509984a0d6c6aa5507a71e51eaa2ad38f28f65154a68cadd06b62d0aa2ad38f08d251ec1c8861129a2194c3dd87af185a10b41ad9454aa0b307c2ae8bfaa9a34e3ca82491d86ce2472a3dd04129a251ec22955059a82157466f8d6329a2540e1ad8c2ca9a3503c672904102d60a2404a80a308ae0f4c26294d0a9cb05542a55461874a41043349460a4fb194c3a287bb21e6))) (q (ReplayFast.packedGroup 6 0x159c66f4469915e11a45ea4acb8ac615845c44469959610c40768469115e4f349cd856d15c219d45c88b030fea1e642cc84b317092c0e5e8948917992b8682c8ba10ac24a22565cbc1115f11a421880ed273615b44578d6328ea194c82c8d210ac21e6c3f78d71291235ba48ec79b0fde19ea457c0ed02de4e6c2b68ce508d222bc48e83912a0d24760b78ce50ca64164218940b0ac21d1494a87750396067c07584f50c66370a457c0ed02de3394a8148ab894211423bbc0eb033d1d961ef90de8d1b15b49ce45f3895615b42cc45af81e64c8a29ed47d197903b60768469178216bc5dc954115962e445c284cd07be12cc29e934b085e1dccaab8ea88b5f4204076d4e908d203b229ec3df096613cc23387650eed03b62188b0928fa03b429e83910b5e2ce45a98b15160e133421783df27d116be1c894850b5e13341c88673281a15cca02842f0f2e532458145af8722515a29ec6530b5e54643e487790a7a329466b83df096613ec8ed92a101d6072c02f81a48a7b194c3e090790f921e2c606853d0be60f7ca4345f3971e32e229ec65319e6300c2fd86630ae60c3429e85f30cf516bea75835b0b5b16b430b860f15c116b65ff861115a903b62188b0903022474076839129a103b6a3e865306e21f243b387790f162c7c6178ce1195622bc45593e71a86358474d830d07be198c8469087085e11ac94681b50b5e16b401380ed02ba45a43464b1fa8fa194c3e4877906b62fec5f58c1f07be4d2a584d0d11612301c1ad8d0696132c2458f839128b62c8a58fc653163e347caa68cc8963f194ca2e835b2a9a303a584cb090c2e183c58f4b09998a184458450d1a8d634425c7c42f27dd2b2ea298b8f159542062188ba0a0a7133483f4e9b99c24f9c6a190811ac132fe0cf81a3017e01da65eccbf0ac6156465e4cbf997e15746804c7b98f6158c6474c0d899a475a48ec91d0c1e1844586491d99ba185c59f48c18b6654f245fc3f10ba9188668e8611164111c632e8659181911a623890ef08d218848f884e1259216142b68555085a1104a9283a7014a2304a8e88bf2942230a460c0171239188674d847119ca11a421890530c420f641f89525072e0ed40cf80eb21a223045ea50d18cae19b43e787732ac64d2c6a046218c4243bcab384310baa4ed486d825f0c92190ca98911d21ea0ee404f80a303ce508c2c6853921a2148288ec3a70752029421d9218a0a7414c6904621aace173c1f890db2a4a54c41d98620a0a7414c5d04e9b88e2559c10987eb8bd21742238c469086205bc0b3816b266211c42e783f1217e54f422b858d0122477426285390fd611ea4a1c2130ba111c60b7815508d210c4998847112860f64a308e9b17422f5494287cf0ee643ee9a58bb89d3743eca8e8d211aaa133474d50fba0a6195c33687cf0ee64d2c6a085612a3e194c3cd83912909414ea358d1d27e244a42b994a29d3755942798f5f0ee20e443c28b4323ae2ce2538c36514e1250e0b785d50426097c9da83b92a7a0664a17894288e310c41cb847107b250d41d2839702de3a6c82988c1aaca43ec26688c0a1f7194c6a98b391a9e0e4492750538cae19b43e7877306b630b4612856126913a6e329816f28162c8c1c8905291835474a3a8f5e88e30df41d3839708d24cc40b3816f276a54f4271864b0caa4474851921908e250d41da81a501d610b41d2839702de055487d95091d360d6c3368c2d184a15844604e9baa3a559474d94a6a433447423e83d700da486288ed11d08ee10ec052533182d6059c0b785b3217e4cc4a9e4a5986b62962a1acbd1286a2f52ab3c64721b555962b0855b1a8555862ac8a88aa4b54941c350539a22341c68f8b2320a6346a9f3cd43099a3442946cd431a22156c27c50538ab2493a3f5c19b0332052c01b953c89ef126c23b446988d205bc218939b2a1a15b42c780a3087a1294254954721ea15541ec83970992339494680eb09ee1facaa144f78a5e4f9c82984f70ee241e4aaed1b7221e30723f5c35b182213dc3f58770a0a732ac6b08d2b20a635729f3c52f27ce347aaa3c49b087a11da946c43108d205bc0cf81a3251a3d9c2aa8649281f0ed41c251f3a3e64a12946c46902de068c036819f076a508c1c384412a49241e250858e88d310c4234852f120e0fc4ab2928d002e5582946c3f12a79241e21884690a5e0fc4a0795671782161caa3928d076a5574483528d834a45649465567874a5574a77556583ce0ed40cb8117002e54faab1c56109f5558601b8151022d557e01b8150a81f53a423483f1281d55668328f7d0b2a41aaa07c4310a5e551ca9e952501220274a0784c52ab211ec97f8199076a0e1aaaec03921d2556ea988382aab354f4a7f835b0ffd552e2ac8d069a4b132c692554783ce0532682c5591a0950de01b814ea85f033488e4469886214bc234942f003616cc2e785d5286e084c08b825529de241e2c38bc1174a3b147ec8f1f02660d0c483522385a20d1c09880b324454ed604895589287508caa3847e88d3161ca1b942f003616cc2ea85cf0426098412f8431022e11a4297894303d20ed4a1190d12a124ed40798e8ea84711f423b8199098a028c87a53b58c4a4ed26cec35b11e5250e00c81a5033e0ee46ce806d02aa059c1d380a5087611dc25594230cae250aa11c95f12ae253c2ad94229287) (q (ReplayFast.packedGroup 6 0x1564327820107221e6c33b85fb23261fbc38783970cf60ee42fa82a4966b2cd4a748bb786ce367259ac60d0b4a195c59a47918f222edc5e84c13899a2f4e3e787cd0f0e41e4a018546976f0cf445287910ae62cce78a912895c315cc32b855916ca2ebc2698ae1166646da5afc36112252cce1a090d0867b0cf4a308b3321ea54844524b33867a51843c8833d21ea2ccc881890d114a0d845af4b338f22229419e8b3321ea2edc1ad946118452ede19e9461114a195c3c88b3321ea2e7ca424b358402531a599d0f5172e43d45db92850f9e1e7c95e8b7e867b22943c880ed067a4e5c9468bb916662cd46a582010b46446c84285c29667195ca1a820116650cf645287910c9e0cf45dc8bd31a0641ec59a861525112f4e32b8b9f16672c949f18b32973f18345cac20128692b863f787f10f861e04a4a433d914a1e44a9d816f070a0e2419e8ae102de3394a834ae184e22b842b0816f19ca502a19ec16f19ca03b48b4928d04e2132419e89ed8ac22e8219ec3970cae193c4f68b9f0b4a2f4c0f3819f2a9203ac3f787f10ee61f0c3c084f516b62e5419e93f897a70ed46a64ae18722080430a816f0c9e49c43a286390f42170a4f6c64f0f361eec8c987ef0f5e15b49e892c70fd122963c88453114a27b426c855928ba193c2b98bd521b605545aa820107221d143e4878b182641fa4f6c8a50ab214ec229945d0f22193c4f6904119ca43a40aa938d0c8215cc5708bd30f1654d483f8201072218dc31d94ba97a71fd43e4839116a652245a74ae18ae62f4c5d88bcf15c2474a4f6c8a50ab2114ca2e87910c9e27b40aa8bd51fde34e460e8b2d0b4a0c34331820107221d149a4908693db15cc2ac945d0c9e0e141cb955d0fde1fc43cd8bd507222d4c5728b2d0b4a134c4f64fef8ab214eca2e84d3287d304e31b94c2914b114c3c888a521ea2eec6099461184d304e28683592a4d229622993971aa91e46a958453114a1e425f5c60d28692dce32d865d182522b68818d38914b43d475494e91fa230941b0895c8f23114ca748fd117d518d68fe88a488a703b46b58d2128ba114c31a8d6116862f0c3c88391063230bc331830b0b4a193c456956527ce421a456c649115a05bc2aa842d26f24e6c67047918c6a2d0c2298bc307223584a2e8d210c9e43d4ab2879b0f821fbc3c890b11ab918d631a8b5493db0c3433187b08d1b03ac4f68fee8c6b3484229863506320c2c2b0945d0c9e2f541c882010cee1f043918785065e03ac0798b730d1a354c4b78c0d03ce4cc25b9c2010722193c33b8723065e03ac0b79271033e09c40f38387124a0e5c93e46359a421584229945d0c9e18d45b98bd31aa60e442b9879b0f821fbc3c28c0d02aa33941c28c3d072e443a5b9cbd50d1b193c2b09472854b0bb415246358ac25174327816f19ca0e141cb863517a630f4100927c8c6b05bc1c48271070a0e5c2b0945d0c9e2f541c8879b24e22dcc3f78635085a1a3433f44539ac6348418a856128d6436c0aa8c0d0f121dd4229546b971e3552a2ec6150c1a2d4aa2dc7f1236d49f60b78663061a0e4493e919504e215b49cc513fa27e17e2a2bc35b1751514e32e8846a87f193ca1f85a516a6354c1c89088a87f514c1c89535287e2b92a29c7450f924cd43c591d3184d50fe99a87888eef05543bb54358cda421493d542387d20f8c64350d1a1a2151a8f0c5a50c9e132c349879d0e324784278832ea7d32ecc1c88b2ea76b29fc2ae8a9aa7371104a98539789b645a29a4c4c90b8d4cd618686670f614cc60aa819e9fcf3f9c33f507b976e0e4459a4bad964a0e445d24b9f975a2e7c7f793971fa922962b986510f3622943f7907aa5ef0f6423e48a58ae615643cd87c10fde1e143c88681181a17e41cb88a4a51b53c4308860d168d422684491d2a4e3080493e524f8ac2529291fc56113ed2c962b98b2492a315cc2ba8950a433024c05084c508ae11da8ebc5a50bf145a60b78ea50aaa54344835125a1764aea682c5611a0944762b08559172d44263dd85a524e143d60b790daa1a353dc28a508d89421622588c03b247d2c3e5878b10a103097420e4e9b8c9e50fa6a8c5250a4e12942c64d4d822e067a234c0970b1d03b623480ed171f05bc5c74cc5814213025f5cc1106c2253258fd2f70b312306216912488a72c7c99144318942114a076c8c11aa2331446080ed062a10c46a68d0d0ab613345f54d4d9d523472662c8c10862347c65c8d531d363582460c8c1198a03b4a8f8315250a1f3c3e687b320f242c46a64cc59182355265ec4e30c9523060768315224610c48408cbd1182331454483691fa2251a662c55b099a0c545f5d2850f9e1dcc5f548c1862a15642b98ea9112623046629285085a1f343eb90790f32445c2cc839709564e0c23b847b0b9a066c19b4cbd81da10c465e8d0f1952337c1ef93d3269532f618a84311d52331c2178cbca103358c2188cbb1a423a6e0768315224617a474d48c1862a436c0b588c10b9e0fc400e4ea98ae613342b083151d521e243f88c0d222e05541cb93829d531dd45f54e9b8ae6158418a90db02aa30343c487870eea1e549a5859907b2109425585cf266a2302662cd21197b4a143e894a897d72c7c27a4b8f862a436a5c4c7850a8d2c7e075833496130f7c259910926952c0e3c4877526952b863c5948c915f) (ReplayFast.packedGroup 6 0x2b868b2826c95bf0d6c55e496587c62e124adc4cd1a490c8e1f4832292930e4410091e0923f2d54456c20117a91ed65c487c08c6b19843318c1c88a719842be84d3237619ea191c3e319110a961f483e318fd075e26684d319fd03b60eb82a501da355a152c1d701da0a9422985590ac235141918d1288a703b40eb82a51ad218d45e3845306325192229c0ed03ae0a9431a8bc708a635a43da8d2d220625923dac0ed03ae0a945a28635178e0e4422983231a8a35a4326856f129118d6aa88452864703b40eb82a51ad2136c0b7938f0aaa12841918111178e22b487a445381da075c152863508a65184619445381da075c1528d691a261ed407681d7054a35a45c784528c6b03b40eb82a51ad2344c3268b451a5a15d431a8319123e35147548bc7072225269468fee923f18d4461c16f19c918d607681d7054a35a46898c330c6a1ed66a28ea908a518d68b4864921e9114e1ad8bc6854b230c2298319062a0a940eb80ed15c218d42b0845306320c5415281d701da1ed2461c63508a60c6418a8649054a075c076916929962ef231ac8c30c6a440c076845306320c5415281d7122118d60768453251a0c6418a830b054a075c48f86570c9a25243da84cd0c69247e07681d7054a114c18c928d118647c42b6864902de155421694a1186a0c541ad8bc4918703b4229928d06320c5432482a503ae45a4461864d1292256c488810d03ce247c0cf8adf02aa4222461c1d701da114c3249169054a0c6418a865712920c2c32687b512b6132c31ac91f16c62b7c31a940c88a7075c87a80ed08a615646a3468d8b5217e2229d4e90d1a03b422982a503ae230c570d1031221230e34680ed251a43d415281d711852b7e56f839116c5256ea2b8c168d1b54ac229c1d701da114c2b08d1488a71a34a3082a503ae03b42298c35123f0d6c5e449119222247c5b1491186b624423dad45f1735114e87a84528d1b53a407681d7054a1ed4346861128c62b1a346c1d701da1a3415287b51187348c326894911862f224a4cc2106b62ed2461c35b15be305c1c88fee8f6b1a34229c0ed03ae0a947e887b508a60d8475489488d1b03b40eb82a502de45a41c28ce509920e5c9468b8f0d1a230c1c88b1d16525014a2d48c3a3260d6c2ba8c168d1b195c3268b9b175215d47ea868d23291ed66058ea91841114e610836112b50a960eb80ed1ad5075e22982a503ae358a152c1d7054a0c64a81445383ae0a9418a8bc083af0a943da845315c2075c4568319164d22b618c864902de3a942aa84a1064604348c141d795c2114c3da82a506320c2c324864f28ba30f45a983910cc6075c6a985590ae6465459e874506820d6431b878112de145445641d78f6a2d4c1c882011186517422982a506320c74324864f02de45a475285550b060c8c07581d7003a158c2208cf2964f51641ad8d4b1845114e15287b508a62b8418c94ec95c30a9418a8bd10f6b0a9418c830b0c922c9c3da8b5d16662dcc5709103176d2dce5998b5d164e0a9418c95070c9e0d6c927947296671ed45cf8b5d164e0a9418c83151666440c5b94b9f96ba2c9c152831506161694327865717722e8426687c3250d10c6218952e96e715ccaa94b5d8f6a2c9c152864923e205bc2aa842d0ada4a143e787cd0f6641e43f494bf222d2b862d2860d167a1564a9047b58f6a0a943249169164e0c64a83864f15c21564a394ae196e62e7a3dac2a5062a19248b48b5d06322c9c2d2864f17722b845b287b516bd2d76152864922d22c9c18c8315061616943278bb916ba2b845d08b65175e2d7c0aa84cd03ce067c37080eb27712cf632794e0964f309c59e8b2708a60a9418c830b0c922d542d2860d0c9e08041c885c70e8a1564a0f4c27854a0c545ea4b3d964e114c1528319062a0c741858649271e05bc2aa8bd5085a15b4881860d184e211400e8441160e2cf458a4c27885a15b42d2860d0c9e08041c885c70e8a158ca7f801d088252846774b3d8ac60f842598f40964f114c2d282a506320c2c324864f22d22c9c5728b2d1672199c2b784d30f861ec43bf878921da54d43da8904964f193c152830b062a0c642d284530c9245a4593860d063a08041c885c70e8a1564a6e88a7184e00741f78509021a5442593cb671762199c5dd856f09a61f0c3d8877f0f1243b48e989150f6b055408691c4864714240d1847327450a9615283231abd1e462ae8cdc86471ed4a3083230f6a440c83d82a5096a1e423dad07b0b4a0a9487a80ed251a1e44a81904104e243a49c686550f6a2c9c5978b3d0afa187489f867a8f6b03b4946907b0f220a94a81904104e208042d293f30bf21ed43d0927aa0f70a946b14fef89a61f24a18878b172b0e5ca00854686470a946af8fef08a61e4415286570b4a18343278b95064635042ad84cd29150c8e190867506460ca49f484cd251d2e563068657172a2c6a7f7c453054a05bc67295030f231e441528bc09b3b05bc1c247918f220a94a748fd1185a0d844b04d4d8afa2f4a5a8c3ef0a111e461528791178522968dc85148f2354ac229433d8c76151a152c791067a22941528b511a9715642fdc64f0c2a0e4494442a58f220cf445285fb054a0d6ca308ae2854b15cc30685590c9e0e441528b3583964a522fdc5730ab22cd40f382a51656134c5e9911b16990a962b986570c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x2054086952e9097215404c8017030205e47a9815b19ca212a7dcc09d0132163c01d8039002e136c2a895692a6a19849818fb910ba413c7ec8f1f0a1e2294423953d2aba044aa9ecf1f2172065cab587fc9f734c0c26d855111523ee4a9e88272172065c78f880b2ad704d47bd553d802e060408980391fb23c7c1a1955d10dd3ee698184db0aa205540758037002e54f40c085650726044c0a881cb03223ee42cd553d80723f6401d904f2a56136c2a8953d2172208aa9ecf1f002e044c0cb819b1ef63a0c09a81ab003e0d9489d553589b6214c44f953d103a42e4a9a553d89b6214c2a88017030254f4089556989b6027404c858f0aa222a400b857510a655a40c081132a7a227aab4c4db0aea207485c951906ce544226ac0d509aa1452ab3c60504e235daa9ac367100553fe21686029e0753fca9a88c706b621ac7819552aa7b54f4aaec099006e005caa983a502ee555e0f3810d0295554e01c834caa9b056c8e9481f8ab2159440f5549861e0e2c1bb54ffa9fe55062ba88a8a9ff53fc44e553d86b62192a9dc8472a6f3c0c1a65535915253fc4298575013a02642c788c7007247cc1cb8ef1069a211aa97c1390ff954ae2ec9128914b3bc488b83431149468e05881d523460112a93c4212075549645485750ae6225aa8cc575100554462ba889eaa1b1cc41ba4ef180720d0419f8ef0a37f46fc88d550983ce0542a7fc8c729fe2162a81c573182553fe33494fd86b621aa76ec6691db953de2b691f2a9e315a427d54eb8c3644aaa70c03929a7191c31f8352a9a30c3c34954cb8f9e0f64a4654c78ad249a626592690cd9530e50381f9297709c415c54a98ee6437aa53d33b0ba952966f9828329794da688882168d1f07bc3479368a493156492453ad85924eb28f5c34323d54a0e2b69282a3af01c423e45f78c1a17da503c60d23ad27d650389f4a577183495d54298ca650a2920c033248145be018916e8d7f06b435f473b855e1cea978c33f26d1462e2ec9243231608aa3dfc425004a0112355c13525e2108c86187bf0022000c3554d9380b2364aa4fc64f293d3f8e2cc8fe30cfd528e327879aa9430c1417e80a4a92f15743a25495a1ba0452a46c79f0b91522e10583328ecb159c3b25487819a46b2a42c20b21811b762af84cd01e213d436e9118a44f0b74913547d9ae2183c67a5473857e0af417e828ea8d715cc88753db80d64f6a9d5d3ab1c2951967d6857108ed518e29391e10a4951867549024a8bf14bc0a6545d87ea173aa2dd531003a03fc0b5945989ca03a2a2bc0bd00ed50feaa094d2a86b16cca18c3f30b9d507e85981a4a81b175c2e885b307ed502e2ad9486a80b191c31f8350967b195c59e5403828e09b2640c54f0aaa1a940e380a498f731ec2b085671901500626d84df02fd4fe60df817ea7db06949f4c1a101be045a6a1c31b02fd33dea6a8cf71a854f9e228801ca7c7346c30e8d1ea7a3147412e53cd803a05aca9f53b989c60f5a9d1c17f0132007265ec66919794e6e5cc934b17654e662ba918496072c0c9f753978b5249e29c7cf4103493f962b6867e9f1f0fcc26e8508989f313c631855d18a1313e2ac8563189d39c67388d110ac63322738c5610ace33823f6c4b30ac21fb2735c1c90709397e72f8fe51ce20a5c7c94e5f9cbe0a4c14e8e6a9cbf397c14a8f8e9f473e8c741829d20354de675492bea69316cc1f885ce981705b4605428b85ae0a2a95fc4e1257d4cae16b82dd0c094b1e16b8286998b024c662528f86ba0d8c5b34e8f9d1e04fc0998daea51307140bf445588aa16cc1e385d495df0e441c58aee824f03540935283891a09ca93ec41307ad497e1c5925ea4f70b841475271822214243248334a49f464c812941aa463024ca9b453f8e621f0c29f8376a45f194c9e64b3d8cc22cf28f8d36d225a3b6a483c9070aa947862528416a38b3df470a901d1e421ef47ed51bb871a46c28dcc44108ed464e18992bea30704e4917445189d205b4228916991561552228c54f0aa211440b690bea27f075ca4b8d06a1eb0294876c58502d21542844c01d1e0e4222874c3c525c143461e28f06a113041419a507ba0aa4c2483350258cd24fb27f7d2830ba13e462e886470b660cdc7a0c1050039250e2d889429e0f0c5c00e4f038cae4a141cb90249d530c6c00e4d5d9b6614447044d4b85ce08ca6a2cfff205a0dcc7aa4d3580664caa693c5630966167a67bc5751a4d254e67b895283bf05a40ef819e9a5b19a4272831b0c953496269857d2225348e83b801d020e1412689c1a50346077c0bf4d018d0248c46a785731ab933e6038847a99bb042c19c4c338c920d3a613cf390a5d254e67c857d1a0125464a889590afa254a3a6c0350e99308e0b4855481c30384071864a8c6b195c31a4bc789662f1a610c06b0341302e2748550978f0f7c81c4bc58b620a0c3028bc7178a0a0c2d886090c0a128c2949296978f05bc9cc8703070d2f1614185b10c1218142518bb5089e00645de838702ce029417e82bb03320ee25dec3a71f212ede294925707712ed6035830505752ea61c894fc973f0f8c65d4b9b899a156c3da4b8f851236aa5c4cf071b4e108c7814b7386ae0d644774b638b4a4ad25aec16f0aa92d1614e8062967b197c69a4b33969e08045e74b27840207fc51d4b1d878a10622fbc5a50bed) (q (ReplayFast.packedGroup 6 0x38042119038ab83107c2108e0e9a030454888467d8cfa195c6804edf84963e9228bc51d0a2e192a6e3cdc702723b7a8cfc5a30bbd3b9e058919e9c833b9c14b82931c813b9e71e82951dcd56fe7548eda9db33b64adf899301e62622adfc0ef01e22afa76cc8fb119603d44784ebf828204e476c476da3be3ada230c76d1d7e1184719476d88ca116c71840678152019a25dc45b097617d43b6875b086956f6123804a8977116c25d55bb83de0372adcd26515160af27c4c3c707f53a567c4824d1bd530a65b08add040230a2745c4cd1d2a15124bdc5610aca25ea6d2c0e502ed36467458d911b493816211841f1c094b161fd83c708f545767b283fc832b03d40ca41598c9e4b120abc15702b24572727c1891c9d377e6ef85f51bd956de28083fa9b8304dc6e055b59f5a15c423d55b380360c7aad8c20b19b94cee1fa933b1dd1273ead889cf0ac22732ad8c5650ad2316aad7c01b09ce54662aa95190a9d56b6a6292ba943328042b08a1893f315942b089f8ab57079c08690149a7f00740ba953e99a70fbc220847c8f23334c3c88d3eab530a0c9ab82bd2b4f030403a4a0b941628542af8d3eab4b0e54ad1c5650f3556861a19212ab3f16540d781daab3b0ba4302559b86c224daaccc43f0c05565e09f824d06562382acacb5b06be29129f5c36527d5564e2a690b4ab2307fc4c352a78c2611b495385c894af0d9452b558fa2b642ac15d558d850641028a4d1490b8149ce2d19272a24b1834892558b940203cc4dc415383ce054aac4c0f312e144de05d9136ab0f0c3c13b8378ab0b0a0c10a558386060afaac0c519082955fe070801caafb136c282957b8aaa4d842a755799e964f12abbc0c503d951861fa8502a73b518400e52278952489a735c44527391c4e0e38e6a836b06c40d481b51dc1081605982c303e2008c149824b05de1c4c1025575858e45faa97d52f04964c1aab9c6690a4d438e2b993148e8f196c2b790e287db0efc21a874707d94af6a6292bca1ef437c26590f6aae30e6c1888374aadf037c0718550aadb0b8ca434e4b831a060c7254c338c8230ca79dc05b00b23cea9cfc493273d55ae171828e9f6f126420d4f959f2a08fc1248fb69f2b3e541218f889d3319442b4879a9d27389474981851d3154be011952eaad304dc0a08daeaabb03840895557838a0dfc0274ebd9d86108c75e51a3835604d48d155418e2e0bbaa9ec29505860bbaa9ac5cd043154be1258042a7830e5c9e0552b8cba196c5f4461f892e187aa92c31106ed54660e381769b2304f40e58e8b1b2144de1649137275954467148e2323da389aa61c01b07f1484e0d59212a88306ac09b9213a4260492a13c49708f94f4e16f8236a71b024c8b247df84ae014a006c00d00261f7a9c4c49509121662981d15904c9499e2a8855509420f1c5de953ea493043c19c51f5a60e011a7a7c56f1e9d12ee24184baa2973c1c00e8101066944662659109a7a613d2813c31323e1406e0889110a01f196430e867a915719142a8855507aa22aa7fed2670cfd3fde32486430a493f66813900f1cf243ac14a8fec9f73078c787c3ad07711fce3d487f29de30c049ab4e03841e0f0a45ec44d0a9d229e0f383b8914b0e3c3cd48978b4a1e8c3d794c30b852256327910890e72ac43078a84865b1e7c3b9879b0b920cb427c45218dde12642904853850a09fc076484b805e47d2343c3430d0d03ee36186bb01f51ab6064803703921ab2413c48b0782102a40ec1b91fed20162d886048f2700dcaab43dd8166011a06cc0d907ba2164454835b10d61c3601c834d072e46dc3f887d1223622f206cc3dd01b23c0c429809d0132163c01c852f0a6e0d6c432834d06a655741cb86490aa254948f943dd913e03641ee812d0a6d143e1ac886e87bb036404e80990b1e3c0c454803910160f74075954110ba143c437834d06a60e5c3248319236e3f5443b87ef112a5574398810d0aa25524413815b114d143e33080eb006e3c3c2878895021a1404413888b0aca3bc47f18423083e380a287cef11fa90f76405809d0132163c4548039006e052c0e5951103ce209c2b2859b0f2641e48db83971de24e2206cc09d0132163c454803701b2053c1ee8e8f10150f7601b814f007600e474795192606413c7ec8f1f1d8a54ac8a541f582de51020aec0a9003e466a06cc01701b2045c08c80372a1103667818fb92a4a0364429889f112e03ac01c803706b60d9c4328803069a4e340868151072e21cc40e81cb222e446436d87ee81b33ee4a92809d0132163c7818039002e4c0c06c88a702ba202c086882702f23c7c7ec8f530686056c437938d10ed057609c8f1e81b3212c9818661013200ec01c8017209e3f6478f952b0a1e229406c8181022605e40968f5322ce1b248a183650e1a08a404080052335036633080391fb23c7c01d904f0a1e2294a95884b2606509c04d8099002e07d40898179025a3d4c0d880d922ce1b0c364915f2286057496683711ffa0d948f58287101a0c0480d41f58cc200e47ec8f1f0076413c28788a5260604340fa813503560d948e88003227507d633088a900723f6478f803b209e143c45293031ef6065c0ce8f531d0602a40fa8367100907d633085592492166c245879320f207d433f836507b9212e98186610072217442a84d31fb23c7c45288471096) (ReplayFast.packedGroup 6 0x572471080dd1c5e590471985971c4a0284049841708363eb41e283cf0a1a38c423c916500ba477c0968e1d248238ac0e281c91c3e155c71b854118fd087e06e8e2f0b2e38940d380a1043e105c7d683c51c6238b402e8025048e212a10fc5971c4a0b44111821f1c5658c48a6934481bb037470e4229848e4baa06ed6411c6612142cb8e25034e591471080b901ba144471b81c9038e38ac70f91c905a20d1c02c916f025a04d49c68d7a81bb590471996451c4202e424280dd1c56071470f8229026e364a114c5971c4a0b1471480dd1c56590471996451c42121405c86ab1af6165c71290ab1c4608fc1a1822881bb590471996451c42121405c86ab1af6024c71c90a901ba388ab22d6411c6612142cb8e252b9206fc0e181c11af6387c71b8e2b016a14443e95643816248b20b0c2af02c145368a6804aac630704afa45978b2e590c71095c92c61590e2cb81371c3959060508093098958fe05b80b32bcf579c71045978b2e027c11c42f785920bda2cbd62d0b2e58f612a8e388b2f58b471185971c5254be12c8e388b2f58fc6bd80230676165c0d380b300861a6439b86c1268a54bc71553458382071471093451c3954be05982c72a5e0e8c14882932c7958feb1695c904ae3c3ab1ece2706e24e92b1dc41b1c5d58e60118e39248a388ab1bc1391af558d609b8e20ac6745846bd56318df635ea2cbc23b0126014c2cb562f8476024c0294597813e35ec71c92450b2d58b604f8232abeb0504710559f9c5e38dcac08e30a68b1f9c70f5315855e0c22908c33b04711f7e9238e2c8df704e470e4597849a388a1dfc0b50df502ee11d84ab04b6096412a8d7b1c521bf47118023077e38bc21195ed0d3a1ba42cb80bb0952388471b86fb8282567a2cbc2e70c590efe01184ab094e162c2cb8e2d0bda1094af686990e021d0c13c8e2726fe38c42308483077e10d22cbc2e7094e18a2114d5c91c4204dc01b82290bb238ec71c82f51c621bec0638e29058a165c9bd46fb89460ba405281c51c3e48449bf8e26845307bc1148597a68a1bea2a1c5432b92388409b81ab2bea38942cb86fb218604a4092850d0a2258b48e4459783de4b949bd8e3b05820d520eac0c70fbd037606e8e3303aa150e11d8249239638a20eac0352b9238840d58137090a02e4b148e2506824d142a186c922ea1cfc39686e72bfa0db41b581db03aa0c9c2ca8597262a016435982c705aa38a471d82571a954c560c986d920f21cbc6bb83a305aa4c522a1d5c91c4206ac01a8129024a144400491c91c6e1acc0e382c705aa38a471d80c70a854d16ae48e21017204dc0d590c30dd204a409281d50a22034c8e481811c6e4d1471882f51c7158a61a081ef047e0b4411286fb234a430c8c78009024903761a095c91c4204dc0d596291c4a07bc11f82d1044a037437d8e1f218604a428685112c5b38dc0e387e4ac5303241cb9628ac57095c1dc5629ab921f7c1dc562786823872b12c50d0b1d588e33c8e3aac430ec41a6561f899e38a2b0ec417078a38b2b0dc2e30c5958661a18e1c9f9306dc01883470016463c8ce91a5001e08b2005c00900163f22b0bc2e52c2b4334712561385820b6416d8e251c5607cc1a392d9845a454496c5611a15a38dab07c1f105960904113560d85860a4ca97560b80360b9411c84070e064f82b04c6c120ea0cecb03ce1d027204a2b02c1c90bfe15542c85603a45a3892b00c5ed051d57fe01b80c70149579619d95e51c391cf61b8818102ed0b360d6805b059a1acc8ab873d0302479c1d18e1f06e205daafec05b059a463a907c2c5059638a49078e26ab9b469c00e44bd8072010c012801d234e38b217ac0350906017405c84bd083e38b42678e292b8e4c643ac871105ee0bd412182490522389471185cd2b9912f626784bd1c514bbe254862a897b120c05c803500ba571c9778e37035e12f2977d3192b8e120c05c803500ba1d6438895fd1c4642a404a95f725de3892afec03500ba120c17681cb049244dc71d87030771435602e8e39099e38a4ae395e91c4202e42428035035e165435a875922861b8c86a95fb012e4592ae3c2c1058a389412d8232a1ab57a47108595035e38e42678e2901721b8cafd805521aa08ec12d95c71c46389471d92f124ae38aaafdc12d03b502eeaf480351c5202ec1258023008e1a64afd8e25058a577c71d84a9094638dc71895d5247957eeaf48e290176092c01180470d3e1c5c34c874905e638ec25484a31c6e38c441395f98a223872179ce29049602ec16495cb24ca0bcc1498e26abef094c11955db8922576c71b55f5a13257ce12d8e38abe3031402955efa6b6068aaf6c0b5008d57ae1d88e2aabd3108caf3cd7b2b9342cc71a55c7ab8e57246bd55e5826e459a992c05b2649578e02d805d1c4e38c424b91ccabc345ec71c423d847a091471c8e231af643348bd8e32a19b090c16985d91c3a0d0c9d690cd0455577e05d82d3048a5776211939e8c3f11bc30f55db890a1ab471955d9837606cc71b854d1c3d575e71b95d583723872ae9d1eb1c3957463818e2b03664d6c70f55cf9c560ed471055cd84a60852ae5ce291c72572616480bb0476108c9cf8e2504aa388c011869b008d571e164823b0176096c1308e251c4617648b692e6ab8b19e471555c38bb20ef42498410ab8301ac0d24e01ab82))) (q (ReplayFast.packedGroup 6 0x38820b1d63f008238ec96d8e251c3a06c43158e2f01a6037417482e31c56389c1a38373068a16440b184910a7646ac71b4041a5b6389470e81b100b218ac71780810bb2124c36b86f71c5258fc86a80411af60d1c9078e2a8def1b5c051862b1c5e4b6c71285d91c3a06c406980dd05ae0b6c7138e2b03e6584c1b98347248214343e58e370dee457c9a381628daf18ac71792db1c4a176470e86d706861b4a36bce1d25b638941a180418c5638bc2498e1d0362020402c80310d6e1d4c35a914325b638942ec80d322de1f74116823d002607bc714840d1c46010436b46d38c5638bc70e80d3002e037405380b5014a38cc24d84971c6e1b4c71852dba5b60b3eb1f82cea5b705549928e1d25b60b7c1728e271c560d042c852dba5b638ec02c8e1d036202040188155264a1acc861862b1c5e034c06e823904660cec18d8581233a20740748e330a1a38dc274849b0b114b6e02c8e1d036202040188155264a1acc861862b1c5e034c173823906764b6a992c62b1c5e005c06e84810926124471d8e3705ce08e4052831b01d213a42729230a5db387402c81b1010200c435c45919c3a01640d880810062164296dc81d1c6e12a404352d98c8a03a2907c2db05c238a4713963f048a4c928f3d2071c49477e1238e249e7b387400b80dd1e7918ae00d862b082d3cf679e80cf1c56481c1a38e248c5718ac19d8e1d014608e48a8c3431c4918ae31584a51c6e387424081b9093238cc05a80d30102127c718805d22de04b404b91652c6d0f7612283dd000a089236ad15125990d1636a873f068946d684b8e36a1ab58fc2ec92ed1c464334af08e32a18b57a49cf8d7a8a83091c6bd40858902034c25384a9094638bc71b8e310a824b6c1e080848e83005c06e80a7016a029424e8e328daf42ac6bd46d181ba163a2fec385051d164635a873f23cd1606af98d7b0a8754bcae5408588720dc4b004081858202140408238810f037440e812b2c4a38da040c31b0676160471d85911c5e021c2f68085011a0204160801b002e08cc11d952f1c520b0c1638e271c5617f42ff834b0c9638c470e907701ce0f0470f86d11af6572412d82531c42388c6f795e50d861d6c2a183fb086a477c71946d1827258e48cd462f9c5254bc119462b8036105a2c8c01b0b02101c71d4581810a0b24167d1c91c51021e04282c1010e38ec1648e29059e54bc11b42cf810a021c71d82cf1c4e4eec16a83a51c55021e04282c101a6021c24e84a70952128c7198e2f1c6e38c411c833b099e3874288881d218a209a267c42321aa35ea043c2c10c5d02161608e2505a638ec042862b1c4a0b2c71382d11c56021c1bf801b002e54c404282d31c7603742678e3728b258142748590899f38941658e2705a638ec2ff8e310bda0b44715808706fe387c1b882c51c52021400b91b51c42483c719808d0112034c00d85950a824b6c36b875f0e8210e42c083c10a1a543c71740879c4a0b1471480dd058202141688e2b002e02941658e27060a43aa042c0171c4a483c71982c51c520b4471582d31c76020416080d301ba12a471b8085075e0ec419d8e210b2a510470e408585a638ec2518e31094e38bc1e084a91c6e005c1658e27058a38a41688e2b011a021c04280d300360dc4a98837f1c3e150496d86d10dae1d7c21c85ed26e2388c0f78689004635ec2678e38a41f0b4c71d80dd093a483a920c2d30a22176496c520b8f8a38ba8e4d3551c7146ce24482d5231d46b601980b5048e0cfc8ec91a52bfa45c60db8e1c82c30b5c0b043dd848a0f728aac5d91c4a0964932514d85ba46b26c9ce2b0d9702d41d88e21035e45541df45578aae4d54712459784b208ca2abc5571af602d42ec8e3b0e0638ac1688e1d036e48b22abc0dd2b92388417a8e310942481caff8e2505ba176471d44b98972092471144b9a152025492282431c4912b606490ac843f45c471a41c1a2864b3206ec1a70b2e3894b208e33016a070410f8d7b2b92388406e8e370392071c70e8e2b1c3e4724168834700b212b48b784b1242512b610f8d7b012646ca06ec21f1af6024c8d98e1d2c8238cc243821f1af6572471080b501ba38bc2cb8e25014212b40e28e2b05a20d1c20d8fad0a1a38c402e9144895b165c712821f1af6387cb208e332b9238842ca848701ba38bc0d380a124c21b2c3a0841b1f5a143471885410b01087e0e096411c66037471780a1084a58720e0d6411c6607042418e31090e38dc06e8e2f2b0238d20e0d6411c6602d40e08e21043e38ac70e8137039238dc2ca81c52392165cad08e24843f590471980b5043e12b46bd8e1d0b2e3894b208e33016a12e40d382d1068e58bc3ee44b9ac8238cc05a80dd1c5e165c71280a100ba01640428e311c3e0f340e28e1d1c563f24286841c895b070471096411c6602d42cb8e250972016400080091c3e071470e8e2b026a4e1c25644b983823884b208e33016a037471785971c4a02842ab8e3b0b1638b46c982d1059638ac71381c92c624dfc71b87bf08c2165425c4d93ac8238cc05a821f0b2e38940d3920a8aaf590471980b501ba38bc2cb8e250066069c05086fb05a6463c8d087bf008a38b400183c5083a14348b98e1c8383590471980b50b2e38940d395c9038235ec70e93f51c5502d605a80b92bcd087e10f85571af531fe15782888aaf) (q (ReplayFast.packedGroup 6 0x20406981ab0d56021c8b9400d801638dc09580e70026010470f862b1c5e387404080d3002e03740b18e29243e38cc006823b038238840d586ab1af657fc06384a122c238c4096805d22e50706095800b1c6e058c71480131c3a01f471280e7010218ac71785d91f9257aa006c12b001638dc00b80411c3e058c714921f1c6618ac717807d1c4a176407380131c3a020400681ab1c42572486241638c5638bc03e8e250bb2002c71b812b01ce004c70e8081002e08f400681ab1c4257243778d7b2bbe38ca095c01300fa38943158e2f1c3a02040b1812b045a38ec2ec8fc91c560b6c1708e291c4e08f4b0b86f51c661bfc3a992432b8638c48498e2c8257028c009807d1c4a002c71b862b1c5e3874069807f016a58fc7198e291e7a0b7416b812b1c76389c36485d9038108b6009807d1c4a387404080d305d20b8c7158e27036e0d1c90b4163802601f4712800b1c6e010470f8e1d0102034c2a68e3100ba058c1168e3b05d238ac0db9200845b058c0208e1f001638dc2a68e310a76004c03e8e250c5638bc70e80810bb23f243a58e2b0bea0b8471341638146004c0058e371c3a034c03f80b52c7e38cc7148f3d05ba0b5c0958e3b1c4e1b0c3ad8162802701f4712800b1c6e18ac71780dd0a1a004c05a963f01ce38cc71480a31e7a0b7416b85891c76389c2ec92cd263a058a009c62b1c5e3874286807d1c4a002c71b8081002e004c0d58e212b9218bc6bd8e3b045a1bbc71995e9048e4e7a116c0a31f9d004e70e807d1c4a0d0c70e850d001638dc04080d30462004c71d83450c5e58d48b74013846201f4712800b1c6e010470f862b1c5e3874018808101a6005c2ec8439231e45bc3ee918d234a04b411e822d1c52004c0f7921f081a388c719842321ae35ea21cc00b1c6e010470f801701ba017471884a10a9a48c40524231801638dc0208e1f01ba028c21c805d046238c221cc4391c52025403e8e251c3a00c404080d3231e45bc8d2812d0a8638ec1718e2723b208ec12296328a8718ac71780810bb208f4115443980fa38943158e2f1c3a00c404082dd05ae38ec71385d900b644f49664087825a01546bd407d801638dc03e82df1c4e0b9c71d805b01020b64714963f1c3a00c41728e2b036e1adc3af81630146034c06e80871c42495436b41638082387c3158e2f0a7615343ec8e30810f01f416f8e2700b6020416c8e292c7e387401882e51c5606dc35b875f05ce38ec051800b1c6e010470f862b1c5e021c2868439216a38c429d87d8810f57246bd807d05b238a4b1f8e1d05ca38ac0db82df1c4e016c1738e3b012a002c71b80411c3e18ac717808101a646748b9833b025a08d485095cb02da425c719407d801638dc70e808101a60374073808700fa38ec1a284a904720cec8ce81b71c56582c2c7407d82c601f2167c1390095058e1678d7b0c5638bc2a18232810f01f43158e2f010e38ec2c08232810f38740b1811f0242002c71b80e70c5638bc018808101a60d1425486b32186021a167d5f30465058e70e850d001638dc073808101a60b3c0b181ab036e573a317c4a91f9d10e62509592859f002c71b80411c3e037402e8e31094208c62a6858882c748448b7407d801638dc07380411c3e18ac7178e1d00620204069801b002e037471986ef0936388405281ab019235ec09a81630a1a162429d854d1c6201741e090a704621d6c0128023086638b4711845900fa38e20b1c00b1c6e010470f862b1c5e387404080d322e61d3402e84211c6238b42a6909281cf005c06e80a7016a029424d8e328017002c712816305ca48440058e2502c60b9470e81b90c5638bc28880411c3e039c072808101a60b3c8ce805b00ba389c718837f277608e4300834b0c950b3eb1f862e82c7002c71282cf1c5618ac71780d31c3a589c40e9175001638940dc8511006202048ce95fd1c4e0b7c1a29622801758640b18e290c5638bc21c8e3b0bb21b5470e81b90a22020406986d30016467236ac62b1c5e387406982d705b6389c71583470daa207221cc1631c5238740dc862b1c5e144404080d305ba1d041a2919d08720d1c2c8d5eb1c410d160208e1f0036016c02e8e27068a38c221cc1631c520b743a08e1d037218ac71785110102034c36b41639c3a06e43158e2f0a220204069963f02c635ecae48e210b2238ec21c86d7826e45ca21cc05b00ba389c71884390bfe55aa2c8d63f1c3a06e43158e2f0a2202042ec823d001910e60208e1f0c5638bc70e80d306e20dfc7158347103a48dc3664163ac7e058a1a2c4a30bfe0a3c0ba845682c738740408085837248b2006c739001a1042020c085008238ec96d8e251c3a06c404080dd05ba1d040b195ff245a35ea0b1c0411c7638740d880590c5638bc01880810902128c254849d0d6e38c471b8e330ea60f0428884cf0815021670e92db1c4a0d0c714816325b638943158e2f1c3a005c06e80851c560d1424084852bb602943788d7b0f7a38821a2ce292c7e010471d8e1d036201643158e2f0102034c06e919d0a1a144471b84a90b1d02160b1963f008238ec96d8e251c3a06c402c862b1c5e00c4040801701ba0d1485387d30b224bb48af875b0a1a144471383711c6e021414780a50bda17fc71883c1087214ec91843458c5638bc70e801701ba120424280a51c6603243788d7b2666) (ReplayFast.packedGroup 6 0x2d604280311af6087c71b8487016a38ec1648239067657547d68e3100ba1a2c70e40b581ba2c42042ce29040e00c46bd8247045238cc7148161007600c46bd80dd010a388c05a8e27047a029416e82db1c7638ac24491ac847b0b2c02d82291c6638a40b080311af600bc24084a5235a364c71b40b5847a0efc7144085845238cc7148161007602140188d7b01ba02d211ec2291c6638a40b0803b010a38e40188d7b01ba08ec12f82591c46389405ac0b50d32458cb0792e71c4e38ec253920c816b00c46bd80b50df647a2114ce29213605860b084c502c238bc04280dd1c6608a4718823d1c4e48349038e251c3a00c46bd91f90ea61a8421180b505ea1a441688e2b07624bfcade42f5835606dc2c8423d845238c47178e3302c203748f38085006235ec8fc87512286091c37a42299c66058406e92071c4a38bc04282f51c7608f424280311af6108c05a82cb04510efe16b931485eb00c46bd82d3048e00c46bd80b52bb9076e018854082c3021471781db0146058418480311af60edc71083b3049a091c7158e231c4a0abc9c081c11c4d05860428e2f006235ec0b08e33016a108c17a84a31c6247e43a986a100960edcafa42f5890238bc04280311af605847198423016a1be43428e3b25ca081e8e48e2482c302140ed84810146027471c80311af6037404686b1092e38ec1848e371c62058401280231c5a388c2e685ea82c30a4417a8e25040e388c0b08e270bea1eda103d2e726a2081a17ac3c1006235ecafc84110e9e430c8e0833b2baa581a103c29103de12b410341db8146027471c80311af6037411d825f04b2388c712802305ea38ec97386ff22c61d4c34c83451c661ac424b81da868b108caf642f5806235ec011808d095238cc71b95f9081d021604283451c5d02160428e33245242747d6847c810b00c46bd82f51c4a02d41df84a5094e38dc71d82d3010a38721dfc0311af638e424a825f1c46008c17a8e25047603742c58e2d084a57b434c916325e238ac16d8438868b0bd4712849505fe0d1471980311af638e412f8e23004608ec21185572bda38dc34c869d22c61ba497883bf0b210fb62fa84ab091e0094212846107da12b62dc85e4892b0bd471284950dca0c2471d80a305ae17647138e2f0b1638b420b8fad077638c42568e3308fa48a2256c48f006235ec05a84250975125617a8e2505fa0d1471982911c7200c46bd85e50b72125471785d9084638ec2568e23055e14a431284a30d9d12b612081ef004657b410386f30d3d125617a8e25068a38cc06e8fad0872129424a84a71c75125671b8e31090601740188d7b005e0b4c36595c4887300ec052434581ba023471d85d924150bd671c825905b22a2c93282bd06110b36afb809500a5076e7188e370f8e3872018c0311c7106ee0dd81768063387421c8e33016a00c411d826304b609847148e251c46571c1a1916d26f500c621c8e33016a57247108e1d035600c48e58e292b8e076c7178fad043e38c402a8e37247a165437195fa83b757247108e1d026e3874ae48e21087238cc16685111c6e14340ed8e3b05ea38c425186d0859b57247108e1d087238cc05a91cb1c52571c24282cd228a0cec0298095046e4542166c4391c66572471081db1c760bd471884a300b608f69be8e2683b7472c71481db1c5e10e471983451c4a08f416641db887238cc24491cb1c52571c05a95c91c4238740d58031026e087c71b859503b61bac37187170eb24eb402d80090486389c9098e2506764f4a21cd61f011a38ec70e95c91c42032409b84ad1c6e12548bd8e23035600c401b80dd2c7e571c84c825b1c4a0d0c9bd9629234a38acaf1918e83b758fc0ed440d8ede0ee21a2c3ff03aa38a425c82cd9c5e5854ae48e210592121401a80b52be64eb438b8e1d035620e435a422d9c5e38941628035016a12048668e3b094612a47188e3700ba0f0426795d5231e4634afc840a83830504058833b005e002c06e81c11c520b3411682799c6608c62428483090e567c71a422d819e0374240920683830bb49e041bb86e21b320b1c5b10ba904ae2c584070bc20f442ea408d893a0234a8d40e78b9a0992046c0950c59021eae98d7a81071274040c0cf098901f623784c080830f042478749081a176471288270a1a00d43a1805d0082389c3ec85f50a7601f49aa8e2880fb1c0406e963f04f21d6471181bb248a38dc051858880830f042478749081a00d402e91551c5258fc8b887588027033c8a6400d9af6020c045808d0026037400682dd0d61004e01c9602801b38a47108d7b001a1204316400d85ce0ba471293331c55002e3158e2f0082387c0058491091638dc9ad8e308017010470f8e1d0102034c00b80dd001638dc009812b001a38ec1a284a9014a01f471986f1243e03247108e291af604d49a1407d8256002c71b800d1c760d1407380131c3a0204069807d1c4206ac36b407d810e04ac0068e3b068a002c71b80e7002601f4712862b1c5e38740188081002e572491395e91af638a492c81630ea21d4c8a186a107ba047402541638c5638bcaf4800d1c76002c71b80872b9235ec70e80810062004c09580e7068a496441395d11c61021e0068e3b00fa38940058e37002e08ec0438e212b92489c6bd82451c51021e095800d1c760d140058e3701ce004c3158e2f1c3a)))) (q (q (ReplayFast.packedGroup 6 0x33c13c400d9c3a001c01884850926124471986f1001338ec0068e36800b001c04a823b046500060188d7b00023894002823b049e4d4c71440059c3a00c46bd81391c3a00fc0b0803f008a1a643a48e1d037238dc00480011c4a0014007804706920d2c0258e2f000e1bc404a8091006235ec00595cd1c5a10941de840b04661434ae5862f1c75012e70e81b9043e38da023c007007e38740d88e1f001200047128005001e38a405380311af6002c0238e272c1a388cb1e912e808f07a491c403f8012000471280051c3a001c05380311af600bc89a800322de0cec06e4005800e002c02d80591c4e387c91c90cf076a5702000c0311af6387409c81db000e029c01f8e290d36076c00380a7006235ec021804500020012022c0071c3a06ac71086f1037238dc05380311af61efc0258e2d2bd238bc92e8e34800b00fc71481db1c3a001c0538097006235ec0178759231e44d469a8699234a0014286804b044e1014b1d403f9c3a001c05380311af6032c71081ab2459003e70e8007019638840d580cf1c66029c04b80311af600bc3ac91350d32000c012804b22e638b4211811e8013387400380a7012e00c46bd802f1c5606dc0048e29019e032c7198e21026a04747128347095e38e40238e22801301140438007014e00c46bd802f1c3a38ac0db8009231e46948ba87590dc61a6404b807d1c5a04747128347240a0f7405d808d007e003c1a292cb023f38bc2869246823b011406ec007012a08e203ec0311af6009403e4009808a38ac70e8007012200c46bd800b00ba00040048e31259e38b4043807d0d321b0409c854881770d1c1124087800e02540188d7b0476091411b8e2480fb001c05380311af601f402186f12be9011671580411c4a021c0228e2d0016017471892d1000d0116043800900020cec70e81b7000e029c0188d7b017638a406780cb1c663884212813524c6011205dc08700b2387c004833b1c3a06dc00380311af6002c06e80bb0de2388409a812523a21b240c0873f037502ee19d8e1d006235ec05d86c10272049205dc0311af61a64127807c811b38740db8007014e00c46bd802f0016037471986f1019e388471487e70d7e387c39e8ee6810f38740db80311af60cec8e4868b1c51011e023875922de1a6400187bf008a38b4211858b1c5d011e00380cf1c66387405380311af6016c0048e27024a4d948618e2d0d3a1efa020c21d0699001e0038e2f010e010425295d68083001c71780311af6010471280871c3a06dc71580dd0076473471380470d3202168b18686808f02340238e33000e38bc0188d7b010a0104712824500fa1f7a046c087000e38bc70e81b91c6e146471a407d804a1094af64047811a001c7178499007600c46bd808500823894122963f01ba047c08e91cd1c4e4274716802500fa1d748d091a50086011c8ec407d800e38bc24c8417077602ec7188e3b01ba00ec08f811d239a389c2fa807d086a11647f941618356388208fc08500823894162963f017638c40188d7b005e38ec38e8711048a0bda08ed1711c5502ee003808b9f5a38ba003c00700fb022c04340079c3a001c0209150808f047470e4007810e011c71980311af60214b1f80411c4a0b1412280bb011a38ec97584211c5a001c08f918b1c62125c03e411f823e3872003c0411c4a011c71980bb006235ec0428245058a08ac8b186990dfe1d4c043963f0086001c98c84111c42143470e81b91c6e126c7e740bb8bb202d60468e3a810f02140208e250062021a023c3ff010a010471282c5006235ec122963f01ba577c1168423090a38ec0238e2705c6029470e80b50fee00bc3ac918f1096496434c91a5000a012c0908224816b06dc05d8e2a808f010471280311af60214aef8e3b008e38ac05a8e1d017706e43818e36816b010471281f300b612140188d7b0846021416282452c7e00bc3ac918f24b21a648d2804b044a048470e4047808238940f9805b090a00c46bd8085058a0914b1f802f22e2463c8d28225068e3872020c0311af60214b1f80b505820b9c71d82df1c4e010471981c11c5e108c05d8e231c720bb4ae580471c5a0094127803102c235ea0e0c0411c6602d416f8e2705ce38ec16080a3010a00c46bd8e390b1638b47d68025084a38c40e083ec82c30d1434f8717275902ee011824b052647d2020ce39016a0b7c713805b05ca38ac1738e3b058202140188d7b008238bc7d68e31091e17d405d8255046a0cec70e81b70d1502ee713963f006235ec711824b23d9010605a82df05ce010405d8e310c3e0f1c237880507f102ee05a82df1c4e0b9c71d80852c7e0bb42fa80bb04760954a8840bb816a0b7c71382e71c7617d402080852c7e0bb405d9511008f17349b48234808302d41738e3b05ca38ac16f8e2705820214b1f80311af638b401284210382058471880410d32093c02341c1ac7e00c46bd823b04aa011c711869f052655020b0c235006235ec7168421004a02d41738e3b09260b7c713805b05ca38ac160808503823884127963f006235ec42595d52bb246d205dc031049e35ea05ac039010a00c46bd80dd016a38cc8bc8e31049e02d47199611016a38cc042808d1c765754164963f006235ec017871d0e220bda05ace39046602d4717808505da491471180311af6092c01183450d3e1c5c17980bb1c75) (q (ReplayFast.packedGroup 6 0x1dde15982148ebf06742464759806e00723a9c6510fd91d4632892928e9f1384640474d86360d4a3a4c2d323151d0e32993348e8318549c8473f8ac22c2239ec35b16e51ce62ad8c0c879f0f141e785088d7b325c2ba8c9e82bf180c30484a7272503e60af86bd01f11cce05f934c8e3b078c1dc4473878e11cc1fc471786fe0254944828701be57022a6c54d216d1c463209384843f380410f9032887318fc32384388e03158c1f495788dff18ac3ca87970f3e1f44a0992b48a8b166446085448df715d47f146f98aea0e6c8ca46f78c2a370a115c5731fc5061e8e981871e9d070e0e1822a8a27158428946f58ca23a32379c55f02b61ed22a3c4cd24ee1ddc2a346f18ace520a375c2cf07f11ba60e2817a8dcb193c2d1861321764ad210fc21f20911a66180944c87071ad483a8382892303d4a78441184023fd2111c5c324fe1b0a094cd6f0c3a35c2021c44107e211f2017c057005e02a498b40118152007c02186990d821d2402b802f0372124499f8511226a0044094822308211b8e2d4861d0bb91b5e0d781ad23e51b56640844b21e91b4e1ca80610ad6420c15646d18c9e194464846cd8c2e5692365c6092c36180a292c5010a49146628c8e411c7d1b26ad9825c8d870c3c1c5832e8d7f1594a7d46b786a244b41a946b585ca08e20c7c18f0b351ace189924e8d6315944c946ab874a0c6476d46a186221f0a34fc4e11d591a6e30a82010f3e1c6ca3b46918b4218c494586048d1b021c3228ef88d17187434646878bde5432342d42319260f84663462f8ace4652315c5632991165e280947a8b2b12143554135826a06ac89d4591a1e2044a2c5c4db088a55ec2844579896215e4870404b8b62021c0b192a90566012a2c4c66524a6177a19ed1170fde1cc43c3833d06ed16061ca838f15f1155e01d90d08a9319447b9454382ee05f40e3854e8a8337fc22e8dfc899f390c78244c18982133c5404525a8420fea28cc05f1c823b9414e8ef48057007c014802b1b9d133e53d84c107be29ca260d36b14f50d161a28485261512f6071941a897758ac1a644b983d64482257c22f07560d32256c40528da446a1bac5f90e660dd224bce6f0422175224ac0df02f1123605f80748873097420c4435a9f23352207c609057a128c96f440b9d2a091c11f8dda87db53142e443dd850e0a341719358877f39bc2e943bd8c1a225217bc3a506a10bd6783833685e7174c323833685b70fa49a742d186264db2167c01b022509e613c80f101e626da13cc9ff01de2e82122c4a12429089654c8363176106fe0df8225048a3a3c1a6827905a109161228536849733543098d46848b06fc76d8245049608f20dfc22901be4d6c0df8edb1e720c641e693a2837f06fc0cb8225059e089e29b81da837f0b3c06f822502f205f40df8319044e076a11bd3e51a81089611280df069a08dc0bc81bf07722a2c1e18112846f08940cb935b069a0ee40cd80df007208a411b8251003a4b3c1e183cd25c63ce429b4237869a0b64a0295b90612024c11b42cf869a0b440cb82ce85a30d3414982cfa5e60ee2149c1bf2aed09e613c81e922c909e61dc825723aa0692112c225049608f4113424ba80a02840df824b04f205f418c822684f308a40d292df0a1214e2125c31b204a14da112c245044a2544122906b038e4232122c2290cd23b6c29283190636071c0bf423d8632350a11bd265208205fc00d82331a96028c3028456846308c477081391b9108c60a081371b6108b61b28912844b0d341128319063605fc04f81bf0b2e0ee2115d0c90b1d08a6320864906a1089e76d8536844b089476d8351069a19041148259077206fc0bc80df0a6e14141134229a4ca4104b16817a844f089476d85870a6a0d3401c825904aa096c11783b9078606fc864811b0e0e3a3c4a885e11d8a3e8c9fe8ed8844b060476d834d0bd208ec12c825504b60ee40cb81990a6e161c74789511c263a0c7d18062843f38042128e06840f16c42f041f3819e42b20edd5691b8d070626d86570a120f64ad641bb861e18341c982012b0e09dc9c88189065d06de26c946082c314b477f41258c36201208fc4d31a99047613b831107360e341ba40dd81fe4052068c5370a09032e1c68b708177132c1f4856709e502d60e4858e811b0a0c304408ba5520fbc00e4087888a182203ed4b71151012e0398095018643941444047943215a42b28d10808b007483b8b50807f5594aa58d10806311dc23e800f818601ca006c6511735002e67b867a8013191c31f834e800f189431684a30c1100162398076800300c40048001000e001471480d1059202d2002c2070012000400582d1059638ac71380051c3e069491c40059c3a0d0c00082cb1c4e001c1628e29000a00c46bd80091c4204d4053919b004a008c7168e2326ca38e2002c0311af600148ef40098002001c0658e29058a38940028001000e032c71482c31c4e0b2471d82c51c4a022470e80311af60024717800d0d32582428685110c5e38da006c0070de200c46bd80cb1c52002471784231c3a029c167400980020b1c71582c31c4e0b1471280891c3a001c0538097006235ec005907506920d2c84081390a1a12f4b0486988003001c000800904621bc2004c0010062003c00380d1001238c4006808a80133874018848f091a0022007c001000e) (ReplayFast.packedGroup 6 0x109c15682ab0042189c20182c3016609d48d08dfd02ae15dc1cc81cd024606f234ad0ff0c922d4419c8e3315d23144a56852d03f244445308695140a2cb464e8ccd153a34aa530d4ad15ca30bc60189cb153a2fca34ac64f105a38cc19c90ff0c922d4457489c3295a07e453086950df2338254ec3e100c212cc9534a61905a1be465547a59b9218c453085c30f4a1d9c54e8bf30cce327254ed4ad1546199c5028b2d199a2a746954aa3a95a2b946178c0313962a7603084b307c211b2530cc370cce34c24e1c38d071e268a4c8ce3321fe19245a88ae918a214b4888864d1322196c32e8c15182e2fa45fb8ad9138612cc1f092a2932343fc32493a1067238cc87f864916a22ba400c882d03f2191c8808a931546370c54e838d071e29844c883e113352a8ea55866d2996545a54ecdc3071a0e3c1f6899a952726f4587487590ea43fc18b810f067200747c78214907720ec7089527209921d687f8317021e00741e7887492fb42ac1d8814a90eb21d41db897c94173ec41238df092fb043c19c88752156052a43ad0ff0c92191c628810f0672084471985eb12fa444411a8317003a2d44296882d03f2440454981cb03ce57c46fb951707b24b3c301951914164ddc25f858710ea2ad2549c10f1c6643fc18b864722020ee4a8b814b259e456c301927b057525f6629897d13bb025c316497d98a6043c88883391c6643fc10885eb062e0074880805318d2052c0f183ae90eb21d45518a7315022a7454984b30e8d21d62e490bd10ea1e941c7907b0f3225fc4ee856f12f9282ea6e8a0b29564ed4a9c8bea98d308d43248b5103f2191c3168625014212a4251873b1c9a0f5c3048df70772470c1ec87770346072c55a928518d21f3c338948d295531a694286570fae1e6455484c70b3e15cc21a4c53a1fe19240878317003a2d4404a82fd05d20b8c1dc82bb03ce01d2628c10f21fe2f76324850494c30e341c7898e937b180c304887785c60a1a43ad0bd071e25dc1af89bc905b43fc324810f105a142242fc3e107d920ee81a8e051c1120b68808c792202043c888883b1c6620b4530835f17ad20b66289101021e0ce488890ff0c92190c18b883b1c6620b45a882110aae0f640fc885f17b22f8430983ed0dfe196c2b694cf17b9217e32e835f14ca3dcc531482d803a217c41688769077043c6289101222243fc18b883b18a6007443a885f10ee3cac416c35f1059314e08783d921fe19248808b5107e6314c5748af1189231c425989d10c9a4a8a41dcc51220231e4880810f0672444487f8649062e20ec6254ae9821e54ca41dc3d903f220ec967801d16a22ba42b184b30dfe31a4953856d1c9a017c689483b90763d3c42f4ae997b22ba47a7c65d0c2a0fb2634c64f0ac6184c2e483ed0f4619743dd8ad1072a26ea628d101021e444487f833903f20c5c32488a917be31b47a7865d07b200745a883f318a231a47b9c61307d93d3e454810f2a2d3cf61fa933c9d330e4c74c42418b4609022fbd2bb1f2e17da789cf0117093c169dd82b89e030d6c5f84ef597060d6c5f64ba7974a2e9c5d946a39ef23a043518ec29dcf122489b4aeb957e0e2c5754ee19e4a3dfc74386a31d950b360a183b884a7094c1664ed9a07a414420f90649d33124407a877a911b01644464e698cd2149c98f86491c85391632786511a2d016e02d805700ba39a2721ccbd2739133e27484e7003906e672184cf1c8a119478941b5835606d40dc8f2c890b12142448483208d038e07181189d2b16c436542418f461d5c3d485c5085209042ef4e8d811a128c6f94e8b8b625052720cbc30d8631b271fc38f071626e271dd07504c938e66ab85751a5d38de1b38bc89abb357470c4e3585060aea719c20b067138c69f98d5e9c5f28644f7856519bd338e27480e886fb07141be8da49987320c66183e319c52e9e2be8ba69c5b16d43e945f3a1ca17cc7564e2ba07e3fa42fa90369c5306bc0dc8ee29c4f0d0c7804e25806e55fa711c5851f9938861c5898c9c3f1a146734e1d8b6a11343054e0784f2236c07a89128d4f0e5457540d79ff63a0414a9018804f009c056829501ad062604f80930611035e06b81890d4d38066d280e501321ef47834dff8c960cd407195cc9bfb016c161918e9bb701cc23d4dc99b9233a430b8b489b9318543098b14962718543098b129b8f168c95a4db1863603a26cac5e91bdd364e32f85730cfd1b760e786dc9af7193c8924d4d8e621e1c1bb863b20fd03c607887ce93bb277469389e6867b15cc19e4d438c1e2e4269ac01b0231327e32392d8990331543098c6e867b056c2af833c981b08a4172871096133aa45844b9b83e207bc7d74b73a1ba0462588c0ad05dd2c2633491412b7d02a6054927481e31dcc99140ef9612562c07880ef17452c264a788dd01ea245253dcc6d0aca276250cc5630ad6285a460ce990f2a19441ef84b30a92167c0c692a0912b15844d8484b888a11ea34bc697092120e661a860d1875209e7819304903b41d411c82e710091fde32185268ef71dec19747ed979250ac6b547e7a7920e2c1c989d681cb03940be47df8a5a10623eec39b236d1f661cd910e8fa7040c00e46f18c261bc2371c65f0dc51f2e18d82f68f8f1984a3847bf8ab63a2a3dec4412b5d1ede056953c8f6b19648cf474187221d02245c48b1b29))) (q (ReplayFast.packedGroup 6 0x53a00cc7a70032073412f87f70ff6224c400c10f01b11fde0e6801904be1e9c46388a9250a1f3c3b987f701d61fee19c80d88fef4e9c44e47a78f4e224c463801911521fdc41686570cda1f3c3b98561039a1fe4180825f104a210419c839501d613eca4f83d91ec622ca3fcc1d9106d1fde3d381cd006e005c3fb8119076e052a3fbcf031152231c01d8039006e079c0a580eb0ff21324295856d23e60e5c1a687f68ff3231c2b091088eab132c37a4019918e00640e680370a8f0edc0a8409b84223fba00cc7f9039a076404e803b006e00643aa87fb0a5a22a4443809b01d6204479583fb010220ea04dc7fb115214b43fc8755039a076404e801901360ce4408820f07f602042a3409b8ff61fe43aa81cd03b22004415869501360ccca7b883c813707343fc88010136024440182110611200e04e8091007600dc00c95b7098a20ea400c09d007600e401b801904d6020410795b710751fee3fc81d90a5e043c07c4755905a076488883c31dba03ac0878755110d1fe60e687f70766554a3fbd4fd10b1073697a81cc8fbf084415f470d875e0ee2168c03b006e36b45c488271e1907360e681d9007600e401b82d1118e1c343d384d90fbe3c0c295856d0ff209b413287fb25fe1da43fb47fb8132024400c81ed0a1254d42e683f900e257bc67c47f990520d9c3fc47dfa2221f7c41583610ff11f7e19c820f0fbe07e4888850907b21fec3fec36110d51fee3ff87fb1e9e201a386c2d1039a076407c853701b22f7419a40f981b220dc19c820f01f10b4616888c6844f0264048803701b2044408781ed044e202a168c1cd007600e416887a709b21c34781852b0ada1da43fb83672a751fde01c95370ffd1da61b0835b0ff91c3676e886b0f4e0d8440446f786c22182168c1cd0132024401b80d90222043c0f6853703b620220e6c1d9007600e401b88c70e1a03ac16888a90a5e1bdc10f936f07b248d413288312ac61dcc06c83c30f9e073237bc87b10fa196c43142d1918e1c3407581d9007200dc454876905a220bc43d826d04ca083c76e81f9246a2204430865d0cda1c045f587cf10f2220c3b990e5264621fa168c8c70e1a1da401d803705a2087c9b79235066619243fb42d1918e195c44988c70e1a1da404d8099007214e416890af07720ebc860882d115207642b08837104a1f7c107884111660e5437b4769915203ac0ec80170232045c78181e7077220dc01c803704ca07e432b83970cda1f3c3e6871b0ee641e43b4885127621b0c1d288708ed300ec2b084f509923bdc295470d918e00dc454870d029e052c29781cb0ed221ec2b0880310c21974263856d107a0cd41ad884e8ed31c3401b814b03ce072c0a7852f1152231c0ec8039100225ec408834d0ed20e5c2b686571fcd204601b814b03ce25ec0e5882b06b620a419a883d0ada46fc41a48018e1a00dc0a581e70396053c29788a9118e00e41368265246a151c40087df2222442c19a820f107a205440b881b10322044410865d071a18549af48158ada159432b84c6900300e445488c71e0620042b69537102a15949d99453098d205640b835b10292006463803b0ed214ac270881f10020d6c9d9881690032154423865d0ae6131a386c1d9007600e401b85391d1e1fe4400826d04ca48d410f4547807600dc6cb8ebb1d6e10846cd41d9918e0da42a381d9108a1434297865b11520d7ca1b80eb0e1a218e99793a68e1b1c34431484583b2151c01c803710de14bc1af8151108a219412782472aa60ec47da486f86be200c435480d8bd2173a401c03b0072554c3888f390f270e5ca7b41d98a8e21bc401853903b2477433493008a8f1e4c406880303b20d94a7085470ff920363d380d906be043c88888648f4f14b440693408f2721bc454865b0a1a026401b801701b20d7c3c99101021e05dc0a591110396205c2b284c70ada15bc3d3486f9152196c01c81d90cda0d34a7387cc90cf04445ee8df8839b07343364845806e00e46f48daf2abe090c1a18df510ca0ec4aa9483d80764cb22a3c0390e22464a0ecc35f03b107762b085730a8d076643783690ffd01fe0ee807f03b120b601b879d83ce1e723efc039006e0c043ef4827884a36a2411c1110a11113e29d844e8a17044428547018c261c02406c10f104d1f7e10582648f4f4d8c43347a58ab6151a3cec10b02951da601d80390e223ce23b1c20f04c91d563aa889b1122208c2b491188eab446c3e7879f0ee61d543acc833101a1d64418475583f239cc10787551132223c41087598ad23fc23aac5a31fea171430a83e310791c3e01b8ebf1b4e04dc6df46f9ab0a36aa34ac0390aef0d0419f8ef2885700e4201ce271f790e6698986451d5909d60f48c20837b1e743d3872f0e1e1c8c0dd412393420e4c56640f980fa50dc29680d880fb04b427690ff067220b46288e33062e07e42968123003a1d643ef809101321e4c454814b00e6135c0e581bd1116270c45c889f108a01f430a864f23b64a5485e841f084a15dc2b78db71b3203e46c341cd8cb6197443241bd9166227441288410cb60e3c2b286f682af199c37c41239c660ce487f864916a22ba403d83bb18a214b40fc9111105a04b411d8991295a37244e187a50d2a30dc45b88bb1ab233a46988b49195e2874030800129720184259846d0ec61da43aa870f0856) (q (ReplayFast.packedGroup 6 0xd7c5c2948514ed24ce4168858925f20542824897871e0e6ca35857302b635343f7433d871e0cf22a2c80b0a89200e39c8f5b03064c8a3fdc60d112d1c3e1c6949e8da3113430146bd8d7a15cc2be8c988d4301c40d040d981b232ea29fc39b20f21cbc887856d0a7e5492346c573261914fe0aa936281b3036478942a582b6157c49940d997e2036403e959a824b0c04981941c81b332ec15280d90e1e2f9a06cc0d90ff60a944018bf1024a1b441cd8657250a1fe48f987cf0ada1cc48d8957102aa09c42a884c90d4216941ad8b790d1a2f42092c2a50ff603645f8880307360c4432b86d10a7e0492401c2a51de91fee15280d907162e1206cc0d9054b0a9465d45458aca323a152cc4b054a15143688cad19262fc432b92850ff20e6c3e78c8723e61cc42b691b12ae2055413888030aa115162a287fb19751ff6ad8820b060209bc9ed91648ff70a946258cad19264a1432b838d0cea19cc3fc8bf1073647cc2b68b05190e1ff465442a599761fec152892e92671f0439791b0925f1b445f8865d18960c44942839b0f9e1cc4a9289e1192614fc65147fb854a1516625838f13c50a9665d82a50da22fc41af83610a8a4a143e787310ff6310c49591b103ce042c99847fba50a1f3c398865d18960c441cd91b102aa14fc49781e70ff514fe8f992850f9e1dcc2ad934b0a7e16eca7a45459922328453989330ab656c452994f4854b0a945f98c4d194a0e6c1c68b07154629c43f742a597e219741af866d0f9e1f343eb90790f3229842a2838d15a62a741524ad3945a29b445e86f103ce042c80a8a6a954751ac6554a71992a133465786750ce61dcc3c38f4b26460f645388322953b2fc41cd85458f0e19d43398c43188a3d2c37884cd07b2310462385730a890a961c686750ce62a746468afd1e960c041058f8d05492a7654e946b191d2a763b9932301d638cca358afe94e303ac3d34a6198922fb4650839b28d6329a4f0c9e11941294e4088cac9137226c3b48b6894a30434a9949df86c22b4a175c22f05d5264629b8f4c918f09c4043410f860e0bfc052407d821e01f443a48bd917a0d841af88e4917b24641b48a5291770d745f948b9aade044a45bc0e902ed22ce09c81331b3d059e0b3885491530734305489f837204e401cc0391c16116c2328d88813b02740d1489d9c2a04e4790489b87160e445734899887602023a3c5590e8d224e2b18dc2912352d4726488f84d62944133488b838a5512443c393072a2aea00bc0172a2d220e00b93949103005c9e5487f802e39a2267c017099d21f600b8e4290f7005c7164875802e21d243cc0171bfd1f4e00b87d290e3005c584415f802e057a36ac0170da9165e00b8596877f005c1df42f5802e0bd224bc017092d091600b8244897b005c25e486f802e45e2435c0172b99004e00b8012808b005c0224865802e56fa431c0171a7d218600b8e6e90bb005cab64859802e556a42ac0172941214600b9486909f005c9334521802e1482423c0172295211600b93e69083005c9e6483d802e516a3a7c0170e9d20de00b8f90906b005c9674833802e4de2418c017271d20be00b90888d67005c359482d802e2ef2415c0171a4520a600b8f06904f005c7544825802e54c2410c0172a7d207e00b942c9037005c8e64707802e1c1a377c0170ddd206600b90a4902f005c84740a5802e029240ac01720ed204630a8b04901715a42b089de901308041114807809e154a401c68d099232dc2d286a0900329c45c047ff8b424c4a3fec0710f9e394c3cf8f4b099218dc1ec854f0b8636d421e81f901020afa3fdc10b033d0b6e31b82da8e03159c1f487010c6218cc948934e8ff31bc49e247f7872e552206cc0d917ad1e9e03891d7034610b4a724769871a0e2c55d47598f821f24a0587850f320f642a2470f86b62dea168c3ef05a11bde14194bd0119022e00b808a83eb07d45ae45418a820dfc77c4695895248ca2a0c4450a1f1c0c303442b9d5a39ac3228421888a021caab8552864732541918cae803b005c26788bd00390b4600b83f91df205d400e41d98c96073600b900682ef005c00e412586b62dfa07cc271024903661ad8b68813b4fe40d2409987de140a048c37f02f500ee00b8f40807315046c2403788423f0a00ccdb302823b8a00bc0191012073404e80810122231c01c801706c200dc1d8834d10d500de01b81db25fe140401d4017839a005c04888c701320ec497f811106ce213a04cc8c700720d3437b4091839a006401b853903b20edc0ed403b8e1e00ec01b8dc505a2107c2128dc0802f231c00c8809002e024476e87fc802f005c00c81130132076400b801902260d9c00c81cd00721da497f9621108d024604880d88133217400c880b039a00e497f83b1069a143a048c1cd0ff2024419c825f2222006407c83b101321a5443540f980324bfc4044099806e10ac6fd8eaf027e1ffa048c099002e03e401c87f9069a0e940bb81cd0786097c1d88091039a1fe41808073003200dc40488250eb2368c77181851c911d6601b8227827204dc6e540f981f2076600c880881f31ff400c8017044e045200cc1d9006e231c3d388a9003220cc32d866d0f9e1dcc07c81e7029603ac08693a7106103e646387a703b20064419865b0cda1f3c3b980f901d620043ac40f98f4e076401b80f90a5e) (ReplayFast.packedGroup 6 0x46e2090c1211461175e2f485d69f6312cc5c84fafa4e20fcc4174ce3a676338c7744fa3a25e4f4c6d54f979b6a20d467c4e07842a35ca56dc20d153d2b5e56b932315b509e670382791299183e3078c0085b30b6411c4f918c225692729c20d1c8b1754a538ce38b662a8a54fc2b9057e41d498149e9a0b2279e7748ce3267521d64f489e68a43028c290469b8ca653422cac3910d3502c60588594838b0e3454f407d90ea01f2048c1c50121114600d845096a31934722459789ba2d42196c653065913fe27f85968ea70a447ec468f8ac2394a207c40f0c09129e019868e8257129c09546d587be1d4a2d3c4e10da90d16211834487b70f6c2d385c09f1f079ca2f49d58a72149a4e6c20f1dd63caa353c9cd071e1a9a4e6c9cd071a264a4cfc99f072a0e344ea499f95ea0e3c4cf42b7a90a0ada7b9d2bd0c66526a166ce33290a082c18082b9277649ec16682649ea701bcac142b78602082c15c93bb041609948ac9165056e3d3e04a828e9e830bec1334f3da2b20afa794c657191a370a78fcc2d0aca2722789cc2d0ac23042603c95d0ab225824fecd0d0aca27f24e0c9c10ad2156c4e249c1980e157c4e04d03a922340a62dc111125d2b764c5856515b931667ff91e31fb5009e013901c95ff27dc62c949104ee2bfa62ccd0304ee31642ac8c5a9a07340c6864e9386be3a4a783ca4d071629a2782c38d07222dd2781c30104dd23d61c5836711e9344e0768d128f4f0f643d34ef78cea540a578cef713a20e545784ef7871a0e3c4cd4d139a263bd65ba838d1599275e77a89d7071a268277ac38f072a2bda771c1e702952f5e0498bd69dbb2efc2b08b9c9d2750cc5b2495b92b613ca134d28d290a082c18082689c9f3a4c1b08e4e9d7f0ad48214e9394be0da44914e4f86be23b2508c4d30afa1bca4d3ca1113120e344d34d0b9a1615842b48a129a17342c2b289fa93d315644f44e4b81ea3fc2152c38f054936a61c989c899b31594667c9c906b626da646cda913fe15946874c3192b6333a60cc30d17c51c4e0b98c190aa619243894c1982e61552410d3bb04d909a6782826882e3006c42c882104fe05c40524bfd847209b2541c983146e01845414bdd9d26392c7278f2888e318cc32e865908e22ff4a478c3095e7196460c4a9d8c8a323443049d3953a2f7466c49bf937e0d6c4d5499d93a626741c78af293a70e541c689d298130df40e28bfb9f8a0cd2568cad1071a0e2c55b4ad195a20e445ab4acb95962e642b38b8c97eb2fd45fd8567181130ae6158561181d2fd62b1856117e936764128d9c9d7719242934eb790520cca4dfc9bf0aca15ac5fd4aa7954e30242b289c09d5f15942b189789bff4b0c48d4d0983c60542544c3a91b5528461ca838f157126fe4df8563138d27e64fc8a111a1125ee6ff897b1511306632d865d18313aa60b58841076a067a741c55d0ac634f2737cf8d281902fe05f82ba9cd3186c8714e4382223e3c6d385049c6f2c141ca89e29c5b05540c94e2787e62b9a5afce2706b62d7a713d45516c9384e5e88acd023a2dd2471c52d09b202643e9816091c3238c1ad836111c128f64148ae70669238e51e836711c5382e26c854f0aaa2de42c28da490eb083c43a4da98ad2158450b49a9996e1844582498f86b62e42443c887131e0e444d44123824636a4702c395136d37fe2b4856112fd1dee1c9877a9bfb027c1d48b8e954f15a4a374a9f872a0e444d34a67954e299c4c18897153d37e68ac826e9b930f7c6734b8386ca2e0a6e2c3f3105537061178ae093ef48fc4fb855b165d0c0e181804d04dd329e9328ca69b7f038408a4d439a862f4244ac895135a15945cc4db782ee218465e4daf89ca31326d6c4bb029536a619083910245369e26f81769b47158c8c887c69b3703fc5694d999206365e30b893e9b13133c2a74d4d80e24ffa6a5c96d0c22240a69fc3950a9122be4578d0f0ac6331a457c561115d348e5c88bd1085e2ee2689c3910716048c0768af6999f4d2c66784f299c716cc5734caf8c8e1ada653c23305b20ae2652c365179932865548561151d32666b68611169929c61f88a709923239444f8a6a991f4624a8d4c8d820e1422634c5b11a5905760ed89511d06384c78f815d1ea5318e7418f53030a3dea629c2331a964a92628c3ad069931363349462989301d415d4c478c8e311631f86b68d6705dc2d986b29887175c620c3f102ed30be0a795f1029930868968350982f50d43e98f3c836f14b40db45718ae211e260ad0f11a592fde1cb8ef697db193494a4be989b214aa5f3d36309422e225eec5671a112f5e0f0816925552ef627090ec94570a1c3034a27944e0e441c58a2a9713136cabd4b7b89c2161479c4a3f92a20d9c5d34a27947e0e345134469812611a25bcc4db0c952da6a5487ee96bb2054282850307de1f4a587c58f038e1552584cfeb08ed2bfe2ad856118c52b1e5638bd095fb043402248958ad22252574c0df02f91b4e30b86d295cf04240bb4ad99c6e259a569c16d19c52a8e0838176953b158c2b08cc085ef0c6417b477b899603d43bd84f494e3209c43e45f387b217ca508c9f90ad22842530c5690de9278678989e114a6195c06c8bf1160a0d8449b807d221a324c4f18569072a370a4edc31521b6442c405c0df02291516405854513b5278606c8bf106b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f47ff8ddd08ea3b1c7aa8a8b004e3a1247bc535126e187e81e8e15275610947db9064868f0fdc25f82d7878a4dba104c0891cf6022449482090f6e084447b8af30cae14d416b8fff0c3e151439642d7a7a60a2486c8fdb1e420b5c13d902d068e471230fc61f26de105482e85f5078a543c837461f8c3e323c82e85f520dd2bce3db80890a6a27341468625163a3ffc83793f70bea4dbc30f905c91ef082449488f7011214d43db88bd207a38549d5842520ca12fc9a49090939b44444058ce4925308240448e4f1a02006c1fd88f78112340400d87b70a6a189420c906f27564fda3dbc0890bc227342f446a78d4e1d12366c8d111ee24c436689288e5b26a46a2427b812a09ea1a0cfe92c8244c4262427b813e07b2044c08904f60a541e190c10672050c38680530682377a2f7c6b504cd0d0614a8339078643040a1870d00a608ec0a3812d0642095c180828b1bb90a5609683212156094c2978fdb203a090c14a820b06820ee481690c7067e442c1468c5886833f6c86c872d18b10a561298fdb2156407412195f100a6024c04b80c90b1e5564554427b811208242f0827b0786430419c80eb02861c34029884715e6135c4f2807527fe3d8c942905907b21f3c1a08dc284f7022413085e8811302241e1827b1baa0c8404483c321820ce413d80519b9e04b40a280511eaa3c8470a8fa50362093414a901d040a47ac7ff93d31fb50a561d891c1205a56ec7ed427b81120ce407590c10786082432685e11b9e09ec4238af3250a1f3c3b984d713ca17bc3af87df1ec641641ec82951b8517be180905913ae1e6a26bc3f11ec509ee1048dcf0bc2022419c80eb218207bc4f2875f04f61f7c7b1905907b207de32b8dc30cda07dc35343418ee60a5627d86a6811304b41908341041e08442978de302a2078c0f580731c2a022414a902d076e40741278dcd09ae1a747ed872b067e0daa14ace8507624364897901d1ffe37dc3db91e51b990226104821103d601cc742820f025a02241a6862524ca41bc8208fff0bde275c79440898762436480e8fff052a02226f3cfe7097d378e1a08de1841e17a26a2ce371b850d0609683210bc2373c0f5852f14d208ec10580731b9a1a74395836b06763c841a183411fb61ad48164a698a5e38541db8215203a02cc12781e3025a0c84148808909ae3f6c16282ef0e2a1ca41b5872d86863c8226bd12f27a63e8c26b8d4514d10226059824f06420cec1b587290e5a3c8438a918101120bba033d36f00cd377e13386b5077137767908fdb068631626eac26f1ba709ac17f82389ba332ec6b18cf5096641926e6ce1501523a12104c209173714bc094862520dd1bb624c80808413373419c8eeb0bd237341e18339064217842dc82090a5e1bb40a18265047241d41738129203e3e9c80082051c2d1bb629783330c9243041e183b918123f242a881290c4a33dc836420984760bfc131825906020a24190812d06de1c9c376852f025218947d38e171736008c1044dcf8a5e05426e6c5e91b17083c2f04d85878635fe8608339218e35f6029870d812a024c063870c85eb430417a87df0572282e7a7807484f714bc2a341ef8bae0fc44234037806e3952042c2471f96108c7eb4037848e282c7f085f51fa500ae1238fe0805300dc01583c71bbe02140f7823f06de1c9c39286ed0d8208240148d7c810b374c6ee85f51b9900ae6c28d8b005602140f7823f041209ec1b740859ba2375420f8dce806f00dc1e38de11b060dbc00f80230e4a38f472d80851cb100de01b8d83003e008c6bf4d8b9b16379a6f0c24d048e3e2c7c185f51f092fc66548bf113c5362e6f0841f1bc51bf61b7926b0df900de1238037084a108c7df4037806e3f1a6c3ce65084a3982010c021003e00026c2cd851b16107c6c34de58686478a6efcddf1bc9360e1b7872b0d3a4d740548e509aff009472e4d7d9afa360c9308d7e9cab38346f885f51c35394672a84231ca11bf637e80a923de0002801d071200617d482f507fa0ae411621190689fdb415c82285f51fd941de2808fd987de3f62823c4bf206f20542818505206b0fbc5734237a7ca08da819c9571a56073c5024c4b896633d211bcd290afa08da5f8cc4b17e2225c6514fe9814646627e4c1c9016a028c1d742dd85ba18a2530c07d14c2347a03ec07d24913ba686494069d07084473dceeb067134f632887bb0f460f8c2e086371ebd336e4308827258133461fa8a9c983f3a0c668855919b529fe53f89af0ab626b253fc5690abe2e5a4bfc4db1f920f1c2aa456b94fe15ac4bf4a139426157c69e4bfb86321ef441344ad8cb612b25fcd2971b6a33e41e388351082302ca12445b88b6119473d4be18cb6370a5efc61d1871271e4e3855f183d2f6e99d8ee9020621825eccbf92a0911c62388dc296c32f6c5ef8be10e022f6250acb5b16c21c045ac49fd93fa15842b48a14917f19dc39a91ba865b03ac7f442db85b60cb23d3c3f5002d1a3e265868e892f4c8c9a580eb0f4d0bd610882f50202125c19bc3f11d6d0bd6108833705ea191c45f42f584220bd226bc4d717f5409695e89e0a00f084480341e583ca5702363c52d0d8d401e1998647062e31042ea4ff3957e15845624fe987b23d22256c5a909593f9e9a481769fb320a419a4fc989b645a49b14fc38aca15a44a34fbd87e2) (ReplayFast.packedGroup 6 0x193c152487784f60ee230fc89d1bb91796108802700fa0adc2f2807308b62c742a2936f08ca12fa2a2c6250a6b41bc261d3f7196d11961f78a3c88b73ecc30f86bc887301cc281429f896624fa039c02700a301f429b4027804e01cc14f83c30666430419c86430c8e431c6df8e250e1a051c02889bd082a0f1c221844902c6130c06c82f58bc23b62028c051053e0ce403983330c8e009c3218dbf078643048638301283a0ee49b38879059b3fa4365429f80e60144013825304c2083c10591a9053e459443b8095012e032429a847f059a10543168fdb1d0a419481e905105ea41ba166c07300a20a7c8b280c9041646a4013820f10ee11fc1308535012e025412984390c5a3f6c832903d20a241bc22d82cc853f01cc028820b2352083c13090ab004e14bc232854511a20ff414f8847089a1af635e858720d50a7e25f8a53203a3a14832903d08b62bec6448657053e370a468c04d0a6222a623d88798886211a232c52f04c2083c7428879097e0ff4832903d08ca387a43cc261041e14bc0268531258a419481e8479083e10548284531898a12749ac8846844f20b4113407380e639ec0398051041e082c01388770a6224dc43c85e111391d261a1874890ef0ff41fd83c726b2006c2da860905c621da298c027087214c443c821e8873105490184390c0521e603985348a6301441078fb700e614c42f093aa90ef0a1c08a910a9017278449c47b79e363c242328e4880e7014403983c3004e1edc1378265103a17823dbc05100e60f0c17f87b704d708e413547b7804e01440398333062e430418092c70bc21b4e0b188350d9d093e41a860880e70144013824f0da609b42978073108e006c5fe907505ce2342369c24f00a2083c01382510a5e373c1d8807304d2211c13986d313c22fca369d36f163a187a243c4c3093a21bc4544273897e020c9ac424f9b160142113d0eb0c110146028805500a217a4113812d22b657c4855825300a60324234852f00ad06be11b906a80af41acaac8e85203a41947ed8f7d035e121c02b82c500661eda113c3c30672430411341859c32091c7ef405180a2061473d4051830a0f0c1908339218217a40284185830a09cc127910b022a037c1da9382849f09cc2f48185062a009c8858101028a07344ed808f10f2093c142823329de19aa139cdcf030a14d44e68fa3221603ac08a81db01be4e0c1cb82728d5325dc5368a2d14d61944369446f800e1812139c3b3052a23a44738fd511d5093e04785b10d9e201420a915d0946111423781aba16a4dbc35e906a830b17a40c2852f1c2a2274476824f048e40745458fda830b17a42978027029e04040c2809b011e20d40c6c6cf10ee3b4a0c2c1850bd229a20c2c5e9004e14bc6e781db030a026c2d8808f031a0ee460490eb0d9e201420a8f6722ba128c043846f016a09ca0c6c5e9004e16c48fd932b0d9e0c2420a80cf26de24da0c2c52f1b9e076c2f48e151efa06141dc901d072e30241278f5511d623a4473813b1fa9061679081ab238e3a1400f821505221aa40c2818d1eaa202c76348df91a214a400385b5217d23460e68604824328a409088de8a23375c7ce84231f31120e51d8a31223228ba1b7c8e512720d7c48c427392a24dbc63188d0816302c494182730906419a058c0ab048e3f5c7e58fdf1ec23bcc28880b0815737ac6f88dcb1b1e36cc6ae82cb01560d0c8a24003810a360c1b78003003e1c94360907b1c924cfc73c47b78156454a19fca6714b90bd623282cd8bb2330a110c22119050a5614a8243048e37d214acde9049e3ed2134c26906860cfc77e42699dde3eea0f7d20307ad009e0f7802704d214d43db426983de0154013c269052a3fbc14a90c1004e09a40f782f5059a267c19c80eb13fa4a3453048f78602511a14ac1ef04d20a5217ac2951b0909a601389fd03de17a4130826321820ce42f080eb108e0bd426b8a74844f050c6be4019844e00620f7c1ef004e25b429888f683df25b40f7826907863752134c0270a5e07bc4b6820f041609a40398983041604b411d8321062a436c0a892d71e42373434e872b06d60d0c1c18fda93072d444fe899f01b253d43e48d391a3e144c6b04073841604b411d832106760dac395869d1b9a12e4039496d92da260c73d4a95aa5649a24c1c1ef12da211c19c80eb2182009c4fe85e109ae260c53ac99f14e9260e18082f492db362c0f7c02703de14bc2f488f7913a25b22a3c341077107be013854713fa260c1e1833901d623dc01390c1133e0ce407585eb03de29d682c8a61a9ea288c69c8d1f099629824c1c52f004e17a44c1814f0202276c6f38a7526de2a3621c8b1d0b9d29d653a8a1197de0d7c65c49838bd2009c297911101d604045088de7151a2c749b78cb68a8f14bc190898307860ce486085470bd601422a3c54705e92a3630f8cb6942318942f589fd20de04a432b866d0f9e1dcc65b861f07b213ec68e49838a5e08444c149db8a5e260e2f58a6902a124a6490889f17fd23de11a840b1566260c5468a5d152a1974a6342099446347ca8e8b530ad234fa044c38f1421009e0448535004e08243dbce7b04760c841298261041648747be8f2113b60a3409b8ddc8413022402a8027811214d419087b7041208ec44e88f7163a39ec107820b07fa0fec4ed89370f7a006c146936f022a)) (q (ReplayFast.packedGroup 6 0xbca347c5e9021213642938501077e09322f3c4bf00460ccc2f382110bd62b9c11a8df7004e0484832850127a209322f3c33302120d162f4821505b350d40bb42d38a7221fa165c1b9265a0cd20dcd0af0a45035629c8ff680730b640dc803900420352017d0031c520b2c0178e572c863922165c2d30596401200fc01f068911962328e7c8ba7017477342d785ae0fea241c4830a721092285c5eb024d120e26c882288c31404a4a42219bd600e411044238146025c184436f933a53d21a3cf7908463dc219bd36f24b61092179c45b1b6508861108be4824f12fc01dc3fd007503ee96e86ca81ab035407d812685b311843b68eb4858337cc37c8e8d24ad09362f384bf049320ec03942058c1a2ab209ac1211c2240ac80c8ec31e36488c7eb4121955212cc542403b884a01ca013c9e114f1008e0118027007604d40858105212a04848ac847f02a720d423d41358046009c09a81a5029a456209ac1e72439048601d8023004e042c08290c700aa42548ac9165012a024c04b830707720684234805104c2083c1798121074a05fc20d801d1db21512090c0270046459404a809300a20984234803b075e05bc0d74051878643041d74023804600ee028852e8047009c01d813500460fc441740238046009c0a99111113a385419d832102423c8411d89190e4a1cac360869d22ce37340cd8f5482a7054c1248e8e82a700ec0138135033a0fec1e383c50792054c011880b040a4dba124c03b004e04d40ce83fb078e0f2401181db032e15542c381ae824300ec0908027026a06741fd83c70792054c011821519f22274102d6410fca41ac2a78950833b04447ec4121804e04d40118339020a310c01d802710ce008c19c8105106a0ccc32483c302a6430409a83fb01b20f149b784752c821f942a7817f03420edc1378f8d024104d6011803b004e054c1798e4321ba20d47858347026a1a3c8888027032e155435e4135804e00ec1798e43004604d40a98347041e24a209ac03b004e0bcc721815300460f0c1a38cbb117a223c16c826e804700ec01185e10b9a0cda011c02702a600ec25f82f31c8617341fb83c306720f140758249047606740118c7b127224ac54a892c80470604288829f1c1e3c6401181351eea1d7c1db8e7d168a08120cec23b0076009c72183f7078a0f0c19c84bf03020c840ed875f076e4ffc132823920ea0b0472f819d13be32ea0cec511040a06748bf84651b19092601d802705e6390c1fb83c502a617341e184bf04920dbc288829f1c1e09344764249804e00ec17985cd067203ac72183f7078a0f2486e883502a60f0c86085cb097e076c3af8197076e1f7c2aa89bd0a7a0a3472f848311761444124820485e7316c1fe42059bea405c211900c833b383c1028ff880770674285803b1c06311c2e7403b833a142c0138153105e00ec00d820f1bce1094494403b8ba60bcc2d9803a8d1f076c49b450b833a37847b1419d804e17840ce842500e6444408283130d7a20bc27385450b6a113400e937307ad06760139509004e142c2f08977275612fc255899f2222060470a903d1e4200948d1889d1efa24e44958931125a06743479284933f27844058c9d19562fcc64a84cb0ac215d458f4977897e105424c847d11cf01b426241538216054a212d03d20ca109470a4487933e2fac578429d862a436c6fe849482433a1480e8fa51c2a3c8414e8edf0241116e78d84251e1110e652d83e114a901ce4f08cba804f009c03e807322ca024c02a8307018a205429b85050212140c04b83b9016a025451e92d11c9a10e41d790c104c206ba21cc02700fa01cc02a9165060e031440a85370a060fcc04b83b9016a03248ac83c30bc2094c02b82519efa04dc790407388b601cc01388e712ee10e4128929b07860ccc86083391bde09bc2ab882901b24b1c28082ff060e0fbc243936e84a3116c47380270872237c128826d00e601f451e89cd1305276e1438608939b16d400d831310d60d2c1dc90c90d95237e1e38a3c84a310e40138251147a006c46f83150cd621aa46fc02700e628f42da91fb0c11121e662848684a3116c17f825100e6237c013498384da2ff435a887691bf444408494ef23f6237a4bbc20b1e05239e013843911ce0ce471385e092c3254483148e79b16116a232c4231ced0a7e14f89608873009c40a843888b7009c23283330c8e430494d807308b620d447389bc8bcb10549018ed288cb009c22d85e5004e17a422d807312ee01442328f4d066a12fc35e855726dd116e2f4802700a2116a4bbc0270a0204241089035106a12fc1fc8e15039a0f14993808d17121af24b6c4470149227e23c8c03113e2492468cd69144631dc4688d52920b24d409c834311ba250448280611b0d24d60dc89f118ae2c5466b827702b63b42494c8bd14f222ee45e88bb1271246609c836a91d325bc44f8cf2917722f445d435d806e24a41af835d12dd01ce013807306720f0c8608a3d11d214041e28e2707de23ae06c84bf0bc24dba474c0730666192421c8026856f0adc01b8c90856f321444f893480e7009c03982b7041e411c2f0845b1c2a151458e9326856f01cc01382b70bd2116c2f2c21507e628f215bc02700fa0adc2f288e78786430451e80510bd2026c22d80d9163a0fbc25f936e91cb23b444f8a8112f2298c53e8a5511a3) (q (ReplayFast.packedGroup 6 0x1f400f8029007208d449485e9004613640248ee901ca41dc84f81db03e602c2072cee90bd2006405891c7284e0202058cdf711d9026e856806f08f901269b79077107500ee435864b02ee0f5423b40398bd2008c860833313ce4a6c06c86431d7605dc83b87bd1076428c5f44029803e01f4011903720ee4ce40848029041e082c0bb85e113060bfc18391c700725904856886f17d218fc9dc403988f220ec2218441053a0362014d03720ee008c26c807d21820ccc4f38647105203642f083d71306226441d401f8052007c18980230cd2097488892e123c2042427280e528cd007e014801f0057409c011401f8052008c3348313097e380c73985e1003e01f479989e504fa0e9441d8a5319760dbc32c8d44803f00a470185e100460b4c25f8029222204ec739807b0626008c96081090056432413d862d0476008c2868177039a0eec2618e8920ae41a400f8e1a805700a488884bf0276006449b4029897e008c04d802b05fe0c1c01480390092083c12f80b10076039629c851707a2211a058c023062a0cc441480d908260cdc052853903c6052a024c33304d6155c7b185e0807300a47d6809b00560c0418382ff004628f420983d1014a00e46fe85290c0500e604d802b05fe0c1c0148023016228f420980a5034e0f441e2820f04be01f42768fad060201e425f850d06420364212851706622a4c17988b3009200e44a040b180fa00a47d6809b00560c04183807905fe12fc8608339066609ac5c485570bc2096409580e5050e058c4f48bf10092227c4748129126a24141a18dec8093195c71789d71b8500a604d802b05fe12fc024802904d6083c1fe82488053012404d802b06020c1c03c82ff0046097c2f0825921820ce419985b9102e03ac18b82870da641647b183d9005227940fb8cba8053008c199864313aa0ce429592ef21824d8482c8847077e279425f8321025a03ac0fb80290411012604d802b05fe12fc03e804904d6083c058833500e604ee41d846126dd02c6015809b05fe01241358a3d0036083c9c0802309b201f4180823b097e0c54198828701b220ec41a854307660edc0428ebd068e04fc09d829f1ea102166f88deb1b7a10246fd40498046136418382ff04be178419c83331c4e190c323816310524ee42188447014a16145f4402b813601242f4802b0672442c19a8647062e02142ab85cf066a0ce401182d9042a20a4209814b03c62152042d1fb238e07e48e085e905da09341088423101a20d436782dd010a1aa401b8a10810b17a425f805b010a00dc7088e0d1c12363c70d8deb08ba1764675405b8bd212fc0908e811ff6416c1ae90688057026c8e085e900920bb425f8023056e07e419891c700b63eb405881010982108c10a886102ee145c29483c5066e3b4c3548221098600aa260c02325c2097420988550a3a3422058c11505b23a0c00d8423082d016e8e3833103f247042f482ed0982040412682110846218440b864b0a5219542fa88351da6544c02d850b0d51016e02d812d0bd212fc9b781450a3602c42f484bf024200422fac24d0bd212fc047883b0df2142e261802b1c3509361fe824c898312fc29c9495043e24a215bc5e906660adc32385d10981116e6c0824717b910e667a84b31ac50d762fa8a8285b314e428542b7a382102a024c09b097e008c03e91c10bd20adc19c910b066a471c8fd86430c8e0c5c16c80491f5a08542ab8e0b05fa18244149377082618a41ae88e480930adc88583390bd20cd418b82d901b2191c04d91fb238e01f48e0802309b212fc1268215106a0bf439d8543076e001c1a28037010a01247088d812442363a1a2c12111da38440a08f78856f042415b88610bd250c40bb42b78bd2026c8e084bf00460adc321831506620364573840b0d1e0f140908fd71c2240ec22d834308710ade04d95a7021217a403e91c1097e008c19983451f5a085415792e104ba0f1420983d10a3a14a43658425056d0d162f4809b00fa12fc126821508c20abc1d9936f1b56036204dc4bf06420d144f2809b04761af419c910b066a3cac71981f901b2191c1fe85e100f620ec13689831f5a4ea40968a930c0611c437e81291c3511c62388657090d1af625f85e70662083c1fe85e117fa09b417283830772036485784248bcf008c199826f04ca192432185e10d6a1af41dc88471ec60f141df409b868a12fc04d833922160cd432383170bd208d46fb84c1042205dc03d8a7702421cb41e2808f0bcd1cb610885e9221612fc090883b106a26f42f3c28d01ae28e204dc3450bce1db419881010bd208d46fb84c110c2008c40b809b00f612fc53b83370a2e192c2f48df7025a12fc01183370242146c008cfd71c223a0478d904d0022419a37cc5e90982279425f883b011e1cb453c44c1897e0ff426086f9004d1db62f490c1046a37dc7f784bf07fa036426086f9824240ea2f3c5e9097e14e4a4a8425046a37dc53b43bfa15e149a1a2c07d068a179c79583be8bcf0d1403e85e70662099435ec6b510ee08e22f3c07d22460efe2f08982868b12fc1df833922160d1414882110bd6036411a8df7024240647eb8e111d860b14059930723dd0d1619a8317068a0ce21dfc5e706620c543218109097e008c57385e9046a102c3478fad078a2e241df8ae901b2048480c8fd71c223d4416280b32306) (ReplayFast.packedGroup 6 0x3ebc01d81e103ce14e41db8081041e448c795826509ae190c7fb8ebb032e207425294432465020629c89290bd2379c7f383368077000c008882f003600ec1dc854701020694445819f075e4a2404a8fbd00ed02067d7810b0a72076c35a82950ec623b201dc003002220bc00d803b1fce02040858cdd1d7e0692040c01b1bce000c7d78539066e24a417f820f04d500ee008803b1e5617a201dc003002220bc2d980231f5e042c29c85e904be448c3218ebb006f155c2ea40118076000c0088fd1066a044401b85390102065ca074081800617847e883b9074e076c11c8bfd016100de0018011066a04447e8803b0046178429c80d9006e151ca039197093206e201bc2d708490046001879d062a190c3248003004600442f0853913aa03640938557006e120a008c3150c8e00ec001811124e235cc70388df01b20f640ce8557197e07e454984bf02aa178413680810c4a00440948657250a0fb43e78731013902069d289db05ce182a01dc03b0102021410a80031fa20c8411d882f05fe097c03980e5a70214e4093861f18fe110c139935908ee49349b740858076020404240ab871a22fa04ecb47186a46ec637409b9b923452042c331062a000c0118ee3005502060018023022249c4aa88e07066a06741fc83c705fe0c1c18b8ebf0e9e027201dc0030666008c6b98cdd218200aa017caff055227da015c6430c92036429c89d50dda155c2f08424803f15cc3df40038006007c739802a803f008c00190270006008c189801f1c0600bc01d86691fd621f4a2480308077008c33483131c063fac0188fad10f20b4a017c0031c06008c1899111003e4b0408481cd289216dc1f780308053270c2c089d8804f28746a48c71054a30da001c0030052007c0138fad006e00bc19c910b066a07e4323855708f220a43de80810bd208d42e78df70eee182401d40819c6600c201bcfad09324274a94402f805e3eb423b83c52436105c10880971bb500be7d680230666155c7758847082654a423b40278006007c376802706720cd48e383170aae11e41e68176804f007c01480030dda3eb4013802f238e11e41e2921b082e0844211402f9f5a008c19985571dd6211c209808108ed009e7d682ff0602535c013820f243611e4b2087c4804f3eb4199813b0aae15c2001c0ab0052000c2f4801f004e442c19a83171c0220a47f387bd005e00dc011834121460b2c1dc40378052000c2f480ab046a009c00f910b066a380418b8fe710521ef40178df701b2191c41d88350f7a07e401d86090d961ddc94e402f93ea442c19a8215004620a411a81f90bd2471c17e8305055e00bcb2081f3010609cc43782cb007600dc22d8a20807727d455a833f0cae08145f58dc313020e3c532402fa216036401183350c92190c18b89d50c8e20ec1278007002204a4295814b0cae15b40e584c71c61009e0148003015608d42f4801f004e3f9c10881010a7224a49b78ee9005e076c058402781560cc401480030bd2007c072803b004e2062017c4230101009e011863f046a07e42f48215005e37dc013808505822ad494287cf0f3e2ac49908aac810b1ef41a090a303720ee2013c5e9046a00bc6fb80270c7e0cc40728101107620d423d8777049e1894042402f842a008c31f8641066217a407280eb046a471c17e8305055e11bc003809b2c8202040f9886f09024b240dc83d713ea12541ec9371005e061401b93df250a1f3c3b984fb06be303a017c12d067e39540178e671e6e0a647b0409b842a0abc18282fd238e18fc080815300464ee441d91b9087647dc54480d8807700a40558331000617a40728101003e008c0bb8feb09c64b5410a852b013600ea055c029000617a400f802321820ce419986490c860c5c11a83bf1fce14ac41487bd01560ee40e48fe90b1902ae06c85e9081607cc8059359010b4824008d057208a386a001c029003e008c04291230bc2039442381f7000609b45fe83830d6a028c3de812a8007008c0428333066a448c2f080e5108e12f4a4582ff060e471c001801104e622a2008cb8f053a4b244164003a38e4e0418382ff004618fc2f081f9047647ec3de89f515d23cec0019641010207cc041853110de12040dc83d707b24a3409680eb027e04a41048fe1005e386a001d1fb01b2471c9c0863f020204b42f081f9064220ec9b78835049e42bc28d928d0c4a004409f8485000602aa0fbc01f0052021489185e101ca211c011948b1fd64b5401840e5866a045429c801b20a2385444e83fb2652202a042c0230c92190c18a89d5108e1ef409d820f0bc202141368bfd0d6a027c05180e4810b0c5401183170c8619244ea88470276082c1ee820f0bc20cc40fc87bd13ea3804323823b05fe0c1c9c080852c82020c29883af251a04fc0948fe1200a3d642049030810b083c06c85e1041627d411d883b049e4a342f080d9270207e4312897d010a04fc094907e827f195c2438dc282770ce42f384d705fe1784135412b8e3a03961dc858d0595012632e935e8073234461e4029803e008c01480390bd23eb402480e5066a155c99b40e580463eb40848fe725c20fbc10a841308ee11f403784c4809301f401190c10666155c414841308ee3ba40408546807300a400f802300fa40dc83b851d2672042401c81770662097201cc07d13ce17846e989828053)))) (q (q (ReplayFast.packedGroup 6 0x38540318e8487a30f44556445b99da184c6b2443998d63154637870118b910c6543935f1535109621686ce88472b8c30b8c00881719343a28dc30eea18cc32d865d09ea3012204ceaf0ad5101e322860287bb184c60043d5849622921e8c61315090f3e596806119990efe19c8b548777337c66a907319950e0e51185651ac10df66b8860d1ad50dbe51285651ac50d764d1856516850d1e26784410aaa153c611819b0fca11ea198cb231a7a2d22191c3310ba9082e202820a827704ec19143458192028c07d4341845e032219fccf51a4232ec36a8d6280e701cc67a43398c2e33d219ad34b198d0cce6ab861319bd0a7e14f89368663469c27543178cda1f3c3cf85c917d63fd46584315880a1ed2189c6e9069905762c3815c85e70b248a341d5839a07540bb42e7839a1b440bb42dd8bc2223a16cc5a113790b5e2d185dc85a712a436542cb888200c2160c61516990ade30a8ae2855331bc30a8af6854b23fc2b288ca853b52d4abe42999d7a367a14ac64f24e50a267d68e4d23c2147c8b5427391ba15944b1426ba592097e22286ca84bb15b430d839884ab3eb49268602849f00ac5aa424d88ca3632124c61713d5091e9b192dc848718545a04235a87211f2113d09508fd088612e90bf210108560b784e7089a1552107d457283d082e2d185db0f1e170a104c2090ac238c2104d3f11a39081609f8d6a83ef1eec2a48f5f0f464ab20f9c5b503ab0f7404241b9812a27720ced457029206920c2c21f04c23b6209fc61319e904ee09d813f1a2d054e9b38e3a827f0f7c1f18ce882770f841f18cc8826b1584469412b8bc22ff2093c93f0c26259a08ac3e31ed5042e327943c8213105c2038fad014628aa058c01b01610416a4c86f4820335842ba8d3881cb2d541ca8a2481af1ef40bb400b967a002a064c28708dd02c62269518813b09541a6408588861822040c9070aa101f622586a480e70fa4690405b977a25b43a74051876e068201dcb13168e185c673403987524e0a008c011120500de237928c805718546b5402999ee41c2013c43b07ad008e5aa8d7118f2358c61f8ecf1a41004630a89668007000c011801107860c4c334825306a500460018011004e01548ad81e702160692013c00300460c8411d882f0036009c0f3910d009a042c66e95b1215242ac12983b9034a0e5c8759457033e3fa494492571c3a1104341856d025a47cc09490051fc237947934027905e006c0019159243a459404a8093060e0ee402883af0342082c076816f0e2e0734237401180060044013805522b601f401490ab04a657c402982110772025404b870d108e442c00d85b3028e17a492b8fe71eca3b4c14485e9006e00ac53b40378bd2016c015cfdb04864072014cd7f0005009e00180232246083c79588170c86191c7128027028e00dc29340279b7e0fcc2ea40118006008c008802700aa456c2f5812d005242ac12995f100a60aec1dc80c90e1a1dbc42383152216051c03980850036025c04985eb0a4648cc9688ed88053456c8e582be804f000c10583011c66431c1dc85e10bdd004600882150006004485581f92352008c130802b22160cd432486430c8e0c5c414803b00fa0134040837d013a473c2ab84131f5a11e41138a932352473c7d6847913ca2d44a8c8471005200e474d8026813b02748598526813b43ac1cb80d92352151c7f492570c0a4a3429581c90b1a48cc3de83c713ca11c45aa81290ea6035c20f903e81030ee438e90b30a4e35447d695188077000c855921d22ca44cc1dc402b8046000c00882610476094c85591a9218e0cc425e83b9005601cc01d812d00fa01340a38101108e02048e780858a3e015a040c0230a4642b476c83fd106a376a01dc397218e46a484a9165012e495c01d851d082e006c1e28503022900ee039803b010211ec81a8f88810301cc286949508c2237c291856d013a47cc21c403b88fe00ec14f8081026e3dc420f8f6c81033c2420f8f1080773c6c7eb8f791d020d0c09b8dfe8057000c0088023097a0cc40158147108e0974293402b8006004401184bd0662192c85590c70772098411d8253235242548b28095012e18f40158a3d082e2752015c50d04ba469c96a85b508ee0a24039802b1c563fb420f809c805733c43db802b0966357a015c08520d1004600190c10672431c6be80030672431c2f08ddf0bc2430411d800306720c8406381d5258e459409681471bb9000e00180112222041401186b300220c4c01186690006406c7f59115105e32f412e85b50c4a14e42f093ab0a6900460018023002200ac7d7821125f6205c66e83331d6e0f1432189d4805700441488003030200ac8869551290a178429c82d91f4638547ed8071048e3a1444e80628057000c3ce80d900060044417803b005617ac040800303c207a406c80110046006c05892971f2e2174262935901460a3a058c5eb0a1a12fc16c84830222237c1e783350c8608d45f48df7026a0484381809da0d23c6c042cfd720b61d24826408180060ee42a3882f003644bc7cb8df7068900ae008803b00060edc040802b05b201c4418402b804600ec2f591c105fa03640018321010214e40158e151fb60ccc12380e4810304448de8d728077000c2f087fc80230044001882f00363ebc01d910d062a448c040403b80060044417801b0046) (q (ReplayFast.packedGroup 6 0x5e407d8097000601d4a0e831f0cae19b43e69079068a072c1dc83bb872e08dc33f431f885a3b4c30d831e868b38bc09186570cda1f3c3c38dc3046e0eec263861716810c7e11b912882f300cc2d8814f02c60fcc4138def08aa36540bc84db07e6209c0bb810702da03a20bccb79063e0c0412c8178863f096ca0e9367091a09941a583b884b70d040bcc34d075603220a7c1631b2a00cc2d88def029e05e412d830104b253bc1a2425b9b2a16c4019814f02c605e407d80a1012e095425f800304b650747b383f71da60f2430d91ab184e4a7c8958397114e50848b28e8f063d096e0b18d950066053c2d8817901f6025c0c084bf04760f64001834500ee0e944538539250a18cc1b3829f202e40a473e95751f3905e60b190dd0b6205e4a0e8f6705ce0b4c00e4179918617d20a7cd950066053c2d8816302f2174ca0e417982c643742d880fb068a02840bc414f82c6365486e814f0a3e50720a7c1631b2a43740198def029e096c36982e705c6182ea778286829f00cc0b185b10c1614bc0018b7313ca053c32b8e8f08c236646e1460b84aa43742708f390b0620d436545d380ea025c07d45ada74a30ca236d265069905e60bc8ce488ab0e94431431f853e2582166c117034909360f08f0e845b08b44764033800609342d6860b049a16b4166831f17ea11b430f83650a6a1a64180907515b609940f383b9097e0b843b786570c4a0a3c0cf8dc30c7a051c19384551eba3e1c7cd8fa71f263e7479881a90066174a30fc003063e2d92166c5ad049a000c0b185b1178a135c180941d153e3d9c0f382cd07710c7e2d6824d00060c7c305c4d70b031a64180860b15b50c7e001835b15960c7c2d68d4306be19743368dc30f9e1dcc3c3864b0ae216045d0431f86b60d7c2d6824d00060c7c526869906022a7c305c1e7081a441218fc00302c60f6412685ad178a0d6c32e866d0c66179c86e866b063e133c0ec45ad849a000c305868f0d4e03b456885ad0c3d1a9e126860b01da000c3478ad117ea16b4a7a468f849a182c001865d0cda1f3c398835b01da384a307ca49148a289c9af460b8d1e000c126860b0c1e2b44211861f96ca0d9ca7a8bd909b6187c25a85631235182e001868f08462fd432b860b15a253d2305c003049a1a3c2118bf516ca19b43e787cd0ee641e4a7a860b06520e4456b468f849a1a3c001860f06b60d8432e866d0f9a41e45ba8acd1782244c1c6839b220614fc5d2910e8d1f17d4001824d06b619740b183d90cda1f3431990790c15187e08690b9033a3b8a307c163178a187a236c60f187511ae6398c6518d6187487144359c8a0fcc3414335866a11ac236868f085e10d46a0468faa02357a341c82b02ee1404754464b849a114431e88610baa000ca398835099e15540cc8f070d320c0493d83b88c7b4f6c0b788ab0baa25fc1fb83c9109d17be2f785630ab22c2a319c7cf0c531dcc2db461f87e620ac0bb850102d632fa2fac5b102c6437406480a30be9182e10a8d9d099e0e5c7f28ea48beb20d474a45ef965e2c345779496866b0cd466a45e7977a4f6c03e85a710aa0a0415c45b7a1f62e822c0cd2327de2ee2024cef5009115c65cc8b8d17020f7c9cd40cb81962b122b5cacd0c2e2e422abca5716b5151e7c88bbe8a6b000c26bce9309ad0e565618395135d14c61c9838b1375145e1c9839113150936001824d0a2e14c41b28b648a63093452f851780060d6c1af8a4c8a234fac52c8a488a170d7c5ac44d794be0d6c526424d849a507434c830102a512665d09323177101265d08bc100922d9213ec27d1361125624a83930722264a24acabf072a26b2230c46107260e44465446191e20e54466445d84fa26641c889b084fb0e5413e42a197a20e4c150424d849a41640018e2f0647048ca7a42a1a9c62f4213ec393158909360018163049a27941ec864d250a1f3c3b981230f36118421184d70c2e263a126c24d02c60fcc00192850f9a38bc09194f5024641e4285817710c62fdca22424d849a058c1f985b101f6028c237800304fa38bc29692850f9e1cc483a82710cae13640918dc308460a8441287d302ee03a41bf82688543108c091957108b909f6001827d143221d42af853084fb195c00181230932370c6cb849506ce2e42126c5b102c637bc001866b064614d45b990dd0a5e4a143e787d10ee6151c126814f04c609f426786d306f60e0438e8080849b058c33583230a6a4a143e789e50a5e43740018b730b62095403d8499049a145c8b2424d897e193474786cd1b2e144412682a129e9151e4f290dd07b2193418f864b099213cc23086a68a6b16c41f984db16f214d42a3809f0191151e6d28080864719ac2d8816307b203ec051846f20ea151c86e83230a5e0d14942837b0f9e1dcc1348c311821151e33585b107e60d1429ac825097914c65c58367127514a62229313011a1b2c25480a1100d103e141840e8a3f01d428bc1b905cd142e22e853f084513ae22293130d9606e424e8dda89af2b3424889a08983346467e8405192512f640a864a8933541c56644958846185c1ad8acc890f282ca3944858c26185456a445d88ba2bda241ca0518c2225c60e4479968215845904471946a158451744658a5a3cba0d6c1ad23650f065188ff1145d00561e080150915118666386171641117630b8c5480c7) (ReplayFast.packedGroup 6 0x1e4633a867316fe4abc5cb478fa1c6172c94c442b888a023437b864508550e561ca8393072a0e444cb4531850636e4746917710590e3e298838e8ef736a45b24753938e15943a947778eee15642af8a168eef35042b28a0c8edb1db42ac855f13311db65978565132d1d8e5a0856513411ace4db8bb91782225c871946b0d662dd23a9c55913891bfe4fa89b717722e845e093230ae61ce40c1859a88c72ee42318ba08a7f2dd429f94cc881316e4204446387c64d2a204c46308120d6c60041bd837a4c82231c40908c514d61878c18881327840ca81f90cae184c42f43c381ea03c60789284832b00cc0ca86ff0a6a0f0c204874b14960e4c4c0474b86ca2f2237fc195081214d41e186ff0e960d945c8474b94860e4c4bc46ff8a6a0f0c3a583650ea61d8c1d283191db62ebc2ba86ff17091d8e29a840907861f9a3a9c36507862f023a5c535081206543a5839313091d2e1e18a4c88130654019853507860f4420494f48d7b2aa41b28bc08b3f2aa41b293dc87a31d3c1b283d08a17142c1b2835b14a914d60ca8534894708cc1a643d5954a0d945df438f96ae0e3c4d243338402042a093c367024d092632c8bcc832b0f540018033032a0ccc5e4419580660f546738033094600cc1ea94ab032a53d4942861704921f5c59d87991602349c31581cf0ada15cc2ba890116622ca429688908947178447b43d587aa128c1c98a1713de0e4c94287d70f321f543ab87cf0ec21e7c21389e28947000c5c892850f9e0f54001874b0d79118e0018b9087ab38bc1ea432d8b2a0cb498843d5a50a1f3c3988463032a00cc32694f50c2600ec9bb89ef06024d5c15c8c8104e20d9c6bb84a3024e05540ad8fb907aa136c9288080890f0d9c49e4463800626ac00186d129e90b6e0018bc8832b0b6c0198487032a0cce1c98a1a832b121c16d89e5006653d401d937706665074180935700be0ae421c8271250a1f3c3eb86db0e621dcc3cc925f072e0ee40e5859f08c633040ca89ea88c7118c50d84911a29121e16d800300662f2216dc753000600cc3b18301090e0e4c94289ef0f9e0b6c4ff44878066000c3b1848700664ddc309833326ae4a1466389ef18aa1f3c07a871b0ee6558c2df86c28ec7279401d83228ea7000c233474b80061d2a3a7c6d1179110464b5841112050926124899a8e97048c77887e68a17142c521474980062d7a366c6cd13651cee026830704dd1cb69e188e106d24f1a242c6150c262b7c24246a78cea1a9a375c5050dd6140a065caef019502c626d80b08e3b006c6d74717a2065362108c211106d02162da80848133137404c470d8ab6304a381c597116d1bf632791488df7159c46044ff820e13fa37cc00304311bce1c786f28deb344c09145418ad21dea215c541085506c60d8888c8ddb028c74a46e98cc21bea36ac71701211b4e45c8f4c88cf119c5c846d18c262e42367c3d9002d0b6e2b386130f3e0b6a366c39307162742251c67307ba55c4640416785061bdc1c394a50946059a35ec79f17a22d8c5c246b3872e186ca52446797821c045d044278c26371c2b1862b09660f845b185730aea119c3a584268d532f5c0b7808087d3133c04042db87d20b6a353c495255e221a347d5b325a5192e8658f388c7b20d46c445f5863205ac07f907d01d117be6658cf1190e4f6467645cb8c3653fa0a7c16318d2053a246cfb31e921f4c29b4451957e437c56043bba6a60d3219acbd10726288215ed059038a1e6a0a7c3f319b500ce1dd8033029e0c04246414f857a0cd41dd814f0066000c326905901da172c18382ff08a2344c94287cf0fa21ecc3cd8791183e313ca1f861d0b5249e42f7445188a2136c03b94930bea14dc6e294d88beb016c66d45d789b606842aa824526c5172e2e58a51208606240768051047a05fc00d86b7105619a429b45cb908a0fcc2eb4335857a0eec0a780030b960c0418285d700a60f642fa94731ece0fdc1e483351dc614e425f8e8f053e383c7ce95971d810cd602f88af0336155431e92850f9e1d843b983348c7b350c1b288728beb00cc1dd85cb074a0c0465385e9001217422e5c5f5057b0eec0a780330c7a0c0418282fd0bd201d42e882bd0c7e0a3c3e58860890f2794a7a41c5934e07141c98e208777053c01983bb090e172c15c8435057e4eec32585e904ca456493d88a68c974eec2e8927b0011172e24380330776192c2e585d50c8a16cc28494d9020e336a2e5ca5107e6172ca2b916503d22a8c0d245cb87e6209c13785cb10564b0429b464b806612362f48258890f053c019863d0572121c24682be8c7b00cc0a794e9000641647178344881326ac1b284088c67136429686691aa1187e58e936e8c17136477f82cf18990eee0a780330776182c15c8e6f057e17a428f88a7077245640cc826519ca4eea305c3bb0beb053c00190590c9a4a143e78d13115e1e6a0cec1470339174e1b38a408777053c01983bb05720afc9b385d304ca4eec246c3a5091a0ee22e9c5e92819147e1d2927a877727940a7803300064164a7483458fce53d218fd0e92ae5096662385d082f34eec93d834e829f05e401985b102c637bc6ca80fb029e028c18082590c1611ba0a7c03302f216c40a7816307e6209c96086570cda1f3483c831f1b8a14dc1dd88a6863f00cc2d8814f02c60fcc41392c11b2a))) (q (ReplayFast.packedGroup 6 0xc1c2d3853d250a53d43e7826308cd0116003804502ca030c0f38397056e08541728176856f001c242853d250a53d43e787cd20f2098c50a87730ae251ac3c84049800e01140b280c30cae19b415b8f8f01d6210410a8048856f001c02280c3072e0ea415b816f07d10ade32b866d0f9a41e43e784850a7a19fca7a8ba704c70ca440341658186001c0768045a50e119c1ad83dc802714442ab87010a15001e5af8013018604340f38597033e098c02282e510820734389837f074e001a022c2630026030c32b810d03ce067c33687cf0e621e7ca4982b702ca011215bc19f0b721ff41ec8473100626f2131c013018604340f386570b2e098c07682b707b21ff47a49218856f19b43e7879f2b5a17245e8835b29390a2e051828a8027030c00981e716bd020e88e84c680272d7c0618083056e0b9400981cd0d290b960b580ff033d004e131801307b2195c94283ed0f9e01241958628856f020c00985b903e60fea041c0c30b724a3400983d90cae56b46898dc317a20d6c615402f834a068407f928880272d7c061802f0026020c0cf816b0e26097c5db40838026030c01780ff0e26186c15b88410772110c0418476856f0e5c895425f887e05a624e84768027030c131802f0b7205a40cf825f07720adc0b681cd00250ade2dc80c3005e098c0b4819f04be0ee40aa8817250a1f3c4f087730f0e0adcb208477085a1f8c1ad8462856f0bfc087828b850e10fc23b849d0c0d097e445876f20220ebc17282e90c0a0864378881682d3030c01785b901d603fc0e6825f077205a4009c53f0025097e01780c301fe07347f4825f01d605a2131c7b706b60ada0b4d28500931f3c3b98807093100be5af80c30092069402f80ed0b724a3440b945f005e0ee41cb86f5225616e4946820929e900be94287cf0e1603b41768d1329ea095c017404996be03ac06180ed02d201241dc83971fd244cc262847f03364a148f987cf0ada3f3440395428093030c07685b9251a205c0248257977a4b2408741698b72278406180ed0a5e05a41dc8fe92266131423b841505e905a629785b9025a03ac06180ed251a205c11d828b1a260124205859302d2054413182571e423ffc7ed923b1ea9164e0a89011021e42ac131825704d2551c7be906b1f4a164c61448178a22155c32b881726bd012632b866d0f9e16e494680c301da201c0244817944e0d7c56848078ee60d6c2ca8ad6900705542dc85a10b8219cc15491b1056d1ff60cf94010a111fc60f481e106024a5c14080a5087e475c67c885126b20fea0b3c1671c691dee18083b88ea71dbc94b4713a6b205da378c20704cd1ace21f882c8d4f16348d595988d2b11149898e6b02de1c4c34a453fa0164c4a009c44526263ab429f86410c92004c584443988722dc229fc44502d2154a21ccb6d03ba2dba204cbb510590f761ee8408871f193c2dc88af071e10e2204c64f0b722fd45b0838f87161e6a1a2ccdf0de2343a19ecb71084e2daa168c4452af9061e5c489908187000c19e838f06b62f4406194cd068a0b4432b928529ea56b43e787d707b21e1c3cc8b5f178226dc5dc86c7030e2eba1c7c0c30ea61a9c1a2c33d0b7218345e8835b10710cf600180c3067a0d141ad94cd250a53d43e690790d66048a1a2c33d06b6030c30a8acd0d661fc43e89284867b1024061864f067a1d4c1a2433d88120cf429f82b6867b4a143eb8799018630b415b84d7184a27245f18f5b06024f0419e4345a9ea0d1429f838e8a2f2a3c5508aa910062612168c7fd018627d4168840900064a143e787cd0f0e41e429f851706b61edca7a839508ba1254266878f0c8e3bda29fc283010a45dc4998859087e0e5ca7586068a2f193c28b42d18186000c94282d10f9a41e440b835b0d650cb60ad873885a34a143e780c30cae0714168835b14fe1edc6e142d1838a0adc4e094a28187000c26b853f000616e4204832d0116030c1ad8bd103824ebc32b864f250a56b43e787cd07b22d7c4db8bc11f2241e47d986c70ec605145d783012a9e46da061c409065a14fc2dc808b0ef619d440c408b89b63ab477c82d102ea42b4061808a8aaf155c1ad95948a7f14fc3fec7fd06b6000c5e886570b7240945d047fd954e1dee2dc883900061a9e32b877b1b8514fe204832d000614fc1ad88950ffa10ae2158657250a370c35387ce8a7f1024196842b0c9e2a9c28bc2b7068b000c32b92851b861f3c28b845d134a569455b432d8006135c2dc8003065a0d6c40393af10460d1433a853e9047000c44a8344900f1024196835b0006201c5ba432d80060e3c19688198b7220e432b8f1f1b850cb6204832d0602111440b957d1c9a15b412e9129072e186c1dc93130c0e42cc103907527f5205e001838f102e2d944e48535182203d494287cf0e361dcc19785bf09210cb600181c5065a0d6c3db853f06b61edc024432d8006206415b81c50cae4a146e187cf065a2b7240cc2b70006071440bcaa729e914fe32b92851b8614fc3e6432d8f3e0cb45b2480ba62213c42ca454792ea2b24327928512ea1f3c2a389b4900f0e6c12ed12b04ba47ca3f1cc250fc630423fec61508562b32228cabb157e0f8c22842d189b60b4487247df83f23bc216cc4450b160f6416c85c08f8b14dc08985048f6f185456643d7a5a60f5a3ced3c1098d1d8e3b181230f35) (q (ReplayFast.packedGroup 6 0x144411681f90b72205402792850f9e1e7c02c83b9074a019c037917724f6142c0bb8d2d0b42180497b85c480cf0ee41d583a51e1e182c0528ae125920d240bd870325820b3c292859128ca10fc27b8f3880b30ed4334835110ca434c2cb404f824e1444013822d04760a4440a87c50036019c78783b9074a013c04b80a722ee06e4234841d24f60e6451f817b1efe41c482a90211eae124c164803500b206a489c404f87720eac1d28f0f004e20543e2801b0a220294027853722ca106428285031c2a227406f8be708ea4c9c2c395591261013e1dc83a51e1e08ec19d82bb24f610fc94e90950fca14dc756804f02b9019e40a87c500361164148827b2192070c316841d076a02cc03780cd018a14dc7428e15113a019a059c33b110215441a68a3f04a641c482a8e1920423d5c7928493059202cc09c81b0824f009c1a28027024e06bc334944b049707e42e185930b4255720d7c815004e144409381f90cae06bc78792850f9e1f443cf85930226037c0408beb066906be0d7865703f2563418b423fa896164a0d7c1c30b7214dc14e81ae844307949de40418a5e30ba013c0270b72010411f822104960bbc1d983ba85df19a47dc88a71f1a0e941d583fd195e4f6c15c80a524ca4db4413828f0892104c9dc424b844208fc02080270a7e06542db83a507560eb417888552592092c17787e70cb2446c6e187cf0fae16fc28b42f18b6e0afc15c806f24ca206c9b6871129a64b24413828f0d4e104c79c42ef8496168c88d87cf0f3e17141778365170a0f8c5d042ef94ee0f8c547423f8082009c2978221047e079c178830529bd08fe02085110a5e08847d280270a7e195c33687cf0faa1dcc3d4824b05de0d9411f8b85062a2eba178c027008216e44538f8d074a0f441c7846685df26145268a971c962a3a020d251004e0104120c1e7292604348ad814a8083088401381950cae19b43ea87cd0f5241e43be824b0b4601041b28b85175e10149ec8d2504822f445dc83d92b1a162a020ca9714ee2aa420291b70bbe0e5c020424b994a2aba110c0270b72085a013c51106023ee4110824b095e009c181826704de02941778f8d06964b2415c814702920ee41d2834901220a3c43e8c9f03990bbe2dc83fd08ce1a14177903d0656051c75c402784420c040fc82ef004e356c68c8cb305e215847b981e7114e01c46b68397074a0974017402783f212bc1808fb90b46446c3e787d50f3e1ea42e283d907ba09b41e5821d10ca0ee411494050f6a07ac1ff802701490f760268253014a1c44a698629087649f21e5c39704da08741a487b507fe21f432294f71e710d2e25784b905ae4b2405242f1943e2f3468c8cb3250a0f8c34b42ef8cae1a14336908507950b5e334871d1aa2138c0bb424b8a220884180823b025a0a44327833b0cae14bc336901d0f9e1f543e687d70fa21ea483c879904960bbc1338fa51f1a0874646834b08160b5c16482f10e2a1ca41b583e909090bbe288824b04420c040fc82ef03ce229c03883d7a02a0e9401780ff068d0bbe32b866d0fae1e643e690790f9e1e7c646834b0816168c7fa85c507d225920c7c7730c9e342c3a283dd031d092e110852f0b720ff4342903c84430c04928824b2b562d7411082ef04ce09bc15c8815028e052425d8597072e0e941a48177051e03a412e80908443195c1808b5d0cda1f3c3cf87d70f321f3483c81f904422fac338834b0b4617141ec8017028a1f4c1dc850b072e34dc8db8d5e8697356c1f68d3284430c045ae81f90b86172440a85a107b214240a2940302061f4c1dc834b069208841eb424b86023ee42dc824b03ce229c086819f072e0e9400b94c3106a05fca7b8e4c8497494432b85b9032a07e433687cf0f9a1e7c3be83cb07b2116c7fa861326ee321c665958d1a4a092c058848c88b716e4676845b10be32ca17dc22f05f609b234ac5a700b62112314c82726d916de653834c85df08bc7a0406985de45f4034459383f21b3c1e545718b0e08dc7d4455790ca209c896936c845b08b41b483671499145e3b987870f32145c2db453f92f60d9444a451786ca145a1a9c82706a50d1e1a3817683cb04340f245118b7217820f7c3ef26b2110c0f7450b810a0fbc22184ef856611f21a2c003250a1f3c2338367068a24fc380894c871f195c336838f0f9d12161938744826b22541b38fc3026a235a1eec32707b90fa63b986710ce60fa42d184630b7e0cac27d44638ee61c6c3cf864f0b8a502419284ef0f85102e67e8d0f07db15d48db93c10b350fa66998a1f1c9634620c7cbbf17562e744da8575031e4e9a1eec7730f3e3fd42e194a30c6e0e4c19484f513f5049e2dc81270da10cd63cf864f1fea307c3a283352b1a1f9a1e5c5b90b8a17242d1845a875f21041f7844308ed0dfe03893e920290bfe10a81f285eb0b4c30142e9888605da15bd47f1731098e77d86450d290596a3f911d1731030e0018006803b302c00e404980e21fc49f64007800e2d7a022c0991055001e00380c30b72079c0228049021a4414ae08657029619b402987cf06021e7c1dc876f057207e400b83d907f252cc1e585c90c124dda024c04508ce01141ad865718221fe46004045800e030c0f384d7002701c40d083010ea61dea003cb5f0186001c52881650186001c00981e7090a012402283b905fe) (ReplayFast.packedGroup 6 0x1e7c30a860d0ce219cc01b815d02721eda01bc09f18a20eb49d29405006d057626d80811f8a3d241ec85c50b460b0209cc12d01ee136c0fc832b032a1ef409c83ad03c61f4c6d64139a50a1f3c39886db01023f140aa8191039636b41cb825d2a922bd207bc999131a204c4ca880f0271033e032804d004e4a1406789f529ea071424a845d072a0c643558bad0e19033e94287cf0f3e195c01380cf0d560714a7a889501ee08040ae8a170ad22c6a0aec5610d6103de4f28beb0b8627f42d084451379033e94287d70f321f3483c87cf0f661e7c3e88027019e0c640c78ff5216207e40ca8c8d29ea10ac15040cfa50a1f3c398871b0e161e7c0e294f5112a27944e780cf142e15a458d82010b2a06ec2e1818b13fa16844638d76819f279494287cd20f21f3c3cf86570ac215944f989930f8e080430d8beb0b861ffc4fe4065804e49440268065019e533419140cfa50a1f3c3c380cf074a33940aa822901d21db4a7a839308ba0e548e98994819f4a143e7879f038a528c3b682011fea284c2b285591411019694287cf0f6616e4013804d00ca033c8208271043206540458bd11e2a281a067d2850f9e1e7c0e294f513560b645e881c1171210b42a3406589b64a143e780270c9e03a43b1404d809a009c03280838c2a1edc1b28a3880d3193ca3c4065809a079c01380690cae4a143e7879f0ee61e1c07b815d29ea06740328ac3157e07745624065804e4a143e7879f0ee6195c0ae94f5033a1e1c38585b90436079c0c0812d071a10e41d290410d5603b41dc8271050a2e9c2c3808305da0c2406381fd1c8e0a9c0678dd900ca3e7a0cec365072206c4517415d93ee059433a879f06ca4c442ca843109e2558207bd2850f9e01a40268027118603dca7a8a2706ca045455f814da55e226a09cd2850fae1e643e690790cae46dc2ba87c7073a131c2cc9389290103de46192850f9e1e7c32b8069009a009c07b860f1fe64e2c76e40f7a50a1f3c3cf802706ca11c4988859509e22a3a034c241009b04e40138657009a19cc33886150f6e2c8494287cf016616fc2dd8462809b195c09c8027250a1f3c03486ab009a53d444d92af15d617ec3878b6c809b12bc35585b900b6059429e89f70f3e079c2ca9311040203ac1ec8beb1dc636b4681804d075a0a2c052405b895e03dc07f81770432057402d40f783ce3b8c0a6819d043206a2034d2850f9e1e1c3b9879f03ce04e411d812d004e01a4a7a80f7010606bc0d88ba70f4a2b0a0d8c32706524ac20d7cb1712a62bac58c84d3034f0c645e940838b0e4a143e787870ee6195c0f3812d067617ec387836b174e1c9489491f30e6e0b541d181a70dae06cc0418f2d08722ecc5cc823d0e1903dea7a92850f9a1df43e786570302009c19d88c3019604545758f4b07d606bc1b58ac10e4e44642ba86bb09aa03da0d7c38b0652446457641159e0a53d2034c1e70272009c03489f70a5e341415b92850f9e1654075814c80d304e401384790272195c0f3823b030204b4013833b0a5e22bc0d7836b00d21ca43738ba10ac22e0403f8114835f19d494287cd20f21f3c385879f0cae079c100859526222fac2e180eb09e216840d2805f05560ab413882ed010e229c67d8fc11a1906a62578bbd259202940aec5e10e7504e60c0812d004e440c32b92850f9a41e409c86710c2a090c4088b2b108620fc2bc91b70aea1f1c26390e105aa228a09cc02703ce195c0869103250a1f3c3e6879f20f204e40ae8a5115fa17d400b8dad07b20e5c87595ad0b8247cc3488b25167d05760f38139250a1f3c086910314a22bf426f8dad01d20e5c5d391f282734a143e7879f0cae0434a4991030b72230c7a481c103be0f64239931b1c9a163c05184a9145602445a541278c2a2ea2074c79f0b2a52c498840d589b23be417f816d02ed03463cf8595262203ac1ec93391dfd02ce3cf877309e613ec31b930e815b098c07640918cda1f3c3cf95ad26222f42034c5b907b256b45e882ff07f5013e78a8bd0804f000c013804f060208b2027c027045a013c15f80270a2237e2027c027045a0c040278181004e144414885b90476024422c8071016601249f6862500d230540bb853909c63e5c3348521280d01a6299901d20de3a1416480ad00d102ce94b80450a6e029c1dc9015074a0eac08381770a160a3a053c3b5243a0bec43285970a16065c9744091809e14440138345014e006c04880b307720e9406a8275176a06e406840d587720eac1cb8669049a029420994f717d102ce12681e9076a370434a80a5014e104c3348815280a35445f484a1250a13fc3e7879f0b2502462888027009e0d1440a80910a6e02ca068c6d505ce49ea059c251097e0a7c8324091849a08ec0f483b5069a08bc05284810121029e0bb8107047d02461a6825301a207a43af81970bae28fc2c39021205e3a1c70c8f250e0a0b1c3ed404f804e08b41808511004e08b42dc8127009e046c05380911e1e0ee41d283ab016618b4052806f22ee49ec9ac81771a5a180494040b3a59205ec0598177104e5162059c5390826138cab9409184f643243168091016601bc066847f08f60f1c43240b38cd2428406a83508123432413d83a5075a07b43839177019a031493d826d26b20d240bb84e501d2212c04840a7804e046c288853304f23b1a027c127004e))))) (q (q (q (ReplayFast.packedGroup 6 0x16e401684590b2e058406d83012b1a3ee40bb88151b6205ec2f0853b1d5a11143f2858f090212a421b906120264eb482d40db802216e40168161016e000c2f080d50b0e33dc76580f704323ea206ac4db1d5a111423490ad1bb500b605b802d06020a44008812d04760cec1b6872b0d3a1ca438a85b9097e063c2f08ec311ee40643138e1104a64d9c7eb8e81058a2c42016c0b7097e00442dc818f005a036c2f08cf70b0e419a016c011031e12fc2dc803b025a08ec19d836d0e4e1aec27680030432178406a8ec31f424dd4194802d01f906a63a2859d21e639020d3d25110f61f4c0cec4dd03dd064631284bf0bc204a4834818f9ac6312c65d40298b0e00a20b2c3131b61053626d887b022904d62d282010ce2136cabd8a7b085a0c3c13b85c727ad04567569313010e3be423481c71105020e2dc8a0f049e032c0fc808316a903de0fc832b01062b3a074c87b09d5032e32787bb0f463fd40348bce804f00dc065802681b7136429684650e3a0c7a065c64f0f761e8c01b8ff501962c541f08b0681ab52b47a480cf87b200de327803724e62d3a065c2010b7a2e4c95a8b86816f04b411d80110b720cec08680cb052207940f383012b560db40cf8f0f114e1ca41d283ab0e2a5004052850929864a2431e84a902960b9c93d82b9215204a48118f81016e0be2065c0030b7208640868a51002204b411d833b06da1c9c35d9103030216e4065858719ee2bf406985e11f5215fc76540cb821a079c0cf816d15f9020e2c385b919ee17844568fa8809b3ab422282f4806f193c0939273179d009e65a83e119dd00460018027009a1edc0138037009a16e41b38010809b013401b8027010604d4191408381062f0402680830196009c01b8165019e4a143e787730fae1e64a7a80d5071a036c67281550f0e2e8439c8bb881ab2afc06a8ac281b72db45b780d5a646034609e8f5a819f242c48680cf250a13342b981a68197020c46180cb250a1f3c026802701a22afc9578aba81a34a143e794f5071a05345b640cf91e224241c694f48197020c5e08083009a27b2041c04d006e009c1b38083019617ec47d88fd29ea0ca407840cb93ee080432b928517d61f3c3e68d030f3e1e1c2ca90792622170c27885a10c6e25143c789468107013401b80271186020c2fd88f529e9020e1b38027010623ec2b088fe81070d9c1008083128e4a143e7879f1015020e2b092850f9e1e7c7fa894a809b020c0268037004e032ca6680cf01aa034456189890cae15cc0e784c681ab09f4a7a40d1809a020c01380370196533470294f4819f1184a7a40cb86ce118406780cb0eda53d2067ca1712b2157ca7a40cb8bf615642b288d481230e9423690408107013401b802701060244566836711fa23fc2ac857329ea47cc87088f5072e12ac1d780ec8123020c0268037004e4a143eb87990122032c1d280ed075e12ac5dc8bc10ab2449a065c037009a024494287d70f321f3483c87cf004e0cec06794f50e1e032c4848b6f109221348718f5b271215cc0e986d723e60b5435c40cf806e01340488bc10ab22ee2048d2850f9e03440748a3f23e60e5c1144083804e020c94287cf0f3e2b3401b802706ce1042041c04d004e020c18c83a519ca03b40b580910cd213640ec4091806e28fc8949405037e186c3014083809a00dc041943f0229020e1b3839129ea54b4243855d12b1013601b822d006e009c2dc804d010602440e2928529ea1f3c3cf82d9019e0a941b380f6819f4a143e787b309b603a45e881c12af610b43f4827716e9024604594e88107013401b80270b72230c04180d504ae0864146809112060d9c5664091a50a1f3c22c84db01d22f443d98d7509b603a47828b7510ae2e1413b85a50a761e7c39887b30b864aec1ed85f90fd2080c0fd83d9085a123c7a49225086605540cd875d0a320de406d86888107013401b80658a6e0112026c0270b72013410c8194809b00dc01388c3250a1f3c3ea87d70f3e1d843ab8799009a53d4065806511ea2af455c84270ed1019694287d70f321f543ab87cf0ec21e7c1c8838d067a226a026d2850f9e1ecc398879f0cae009c46184db006e19d404180e9009a0194067818b01222f4413b87e908be2e420c5c107118605dc0e68139889a26f2067c5b904322f5c77f81c11e922f441ec8cbf00fa17040aa810f0c720ddc1cb83b903d22204859822f04c9020e0418367158a158c55e408391fe158c47c404d804e230c5eb80370cae0132032cb710ac62daa026c4db0b7214dca6c83f911220f642c78091014612a41438e1c806f000c026803700ca033c30a8027250a1f3c3c380830d5604e40c58ac3157e2624562832d1571062e1b28a2f14660f0c4b94139804e020c35592850fae1e643e786150c1a14fc2dc821b032a138409c8ac704ba3ab477c83970b0a369476d413986ca28bc51b8a350be602ca041d2850f9e1dcc30a853f08a20d941e08a2f01ea25ca032c027006e020c032411f840201a207bc9890aca2b1201bc037019e4a143e780270c2a19c43db8b2110220f8c0594037804e494406786150ce201340968037250a03dc18c8b2b023e2cda07bd2850f9e1e1c30a8671027203da0aec79d23e504e630a85b904860aa4595954d166d00de06780270b7200dc01d808b251900de01380cf0b72494402692850f9e) (q (ReplayFast.packedGroup 6 0x1fd43cc8d6312e234eca798a248197000c32785b9049e02c43cd87ef019a4cdc2f080eb019607e41379159044d033667b8140818b01f42dc80d706020ee413d90c903da1c1c06280cd0b1a11fc23d88351f5a17849f08cf720f632ea058c5b9049e033a03ec5b90116136c7568ef9038e11140588b8913222194438883300fa0ed405294d324ae28ac7a982530315029e00880250032006c05381350cd206a20d9c42d137906a609f80030c9e1d1401387a10365050659e867e814f006c0128141014e05cc67240a7814202c4053841716f50506012801b003200443278141074a029c334813f0e8a1e840d481b3800616e42f0824b11ed06a609f8003004d062e6c88970828316e4012801b000600440a0807d021e0ee40f680c503160c646dc85e1043209ba0c5c0b110c905062dc81bc82670bd472640a78b72029a06bc1330699029e29b829c8037006401280110b72029c1d580d7076a019433484d903fa006c1a49015020e076206bc011004a006405380d70c9e004409f879b0fde0e5c0128003047616e419d84bf031e178433e802705220c041da90191ef20b2435787150e520db409e8141019638440fc8f3c826b161c67b84bf031e14dc83140a7826a16e40c585e103fa08bc00d8301252e3e3405383b88317019409ac64f027e1d143d080030b7217840138301077207a48b2826f03f2164c07580ca826750141a040d789b606cc06b83ab0b7206f403e85a724ae04cc13a816d05cd04ce461818b01923d3410381e481af136c0d980d7049a0c045eb40d79186193c09f87450f42000c2dc81bd00fa12fc0c785e1021e009c81581fb0772179c33c81cb03f2164c07581a880330094008801901ae00fc7388047118604cc18092972776147c1a64133808e00fc4618e71000604cc9648257177a082c1d581350149082e1dc862503d20a3417580a4826b43bc0f4806d02da0b32099c047007e230c338800302664f8c5918ba31a3633fc59e820104163252099c561178635846368b431a560c3c59e894881af00440e98019041e009400180110b7208fc13982430266016618085e1182a035c1d28ce507720a4c02c826e826719a400894af070616e4a34828d04320d7453d8201026a09dc74f81331dc9090e29b86d308d2070c8b281da847f230c11f866904ae090c038929719a6209c0bc424384ae230c0c0800304760a3410c862502521784811826f1f564014161915922fe3a2211fc5370c4a04a411ec5e120dd083e00881c0803300940088019041d08a62f08ec6841f16e4001803f1ce2011c0c3c049030d06ce0dd81b30229061e46181f307f604ba00cc011004a25c42dc81870cd2136400c8a0f295a1114756808b2af6382c3de940510e20ed46c886ad22b211ea00cc5e1038207f4117801b00e20c04a0e82bb04a6029c00c401b89b219a4107801b06361f2c6968107193e042476d852b050e4d6c287420f839a080ea6081d483fb19a400182dd0432142c1a941fb897e063c2f090690372370431641e5977a01f408786f90316083c13741878b72079450794ad088a022c0c341e58b7201940de41df9776353c6338b390b4620220e9cd630ab235520e0cd630ac633d20dec5e10a6e12fc6e841bb84d606ce77c816d039906c622191d6816f08040de405b8c2a0cca012c025016e016a0a3c393144902de00885b9016e051cac686ab0bc22e6a0d7ce3f16ee0e4c4ec40b78006004407286ab016d051e00180e998f20e2c5ea40e581ca2b3c1c68b7681cb0e441c58af8816739c4023803f035e0c6c6cd405b802200942dc81b100b6004469085b90d56000c6b78bd51ac632ec0748c790b461b940a380b3061e197c67a824f06fa1fbc3a8830101ca13341cb8d55114e5014294405b895e1aac0018e71008e00fc0f382572592016c80a862d252e03fc173828e8363004401280b6835f011c01f81e700e20d1c0d240b78b72178407480b6805312fc1fe852f005106465b487c6828f0f8c14a414383f23d4a097d2a90516239c87240e9973e3482054c5a3002234846b1856117aa193c2dc8d3b0996199486f87710ef21a6c63c83190152093c1be86e11b720c9475940a9802202a45ea40e59ade197c6c9867f1aaa036e2b692b8816f35bc65d852f1a7640f42028b1d20a102a63278549065607da041c4cb0aea444a016c575123900a609d818f207100960148011025a08ec19d836d0e561a7405b85b9005a020c0d38625025217845ae81470a02051470d903f1f0200949ae408383220c047dc87d32b1a02c43198cf70b0e12fc0c780378bc2419a016c029002204b411d833b06da1c9c3ad80b7010600b4312812924a2116407585b90bc200dc29d8bfb0512415c245906108821f4a041c029016e004401680eb24a203a401bc00301ca020a016c0b7005201ec008812d04760cec1b6872b0d3a52b42dc824f025a000c11d84bf031e178474080270152071470883a5028612ea014c0db002204b411d833b06da1cac34e87250d8216e401483010322178431281291d9a408c5ae86271c363c9c0a4812f1f0100a600885b901b60df4096823b06760db4393875b016e000c01684590b2e05842f086250252106482b80290a763d2424583d90bee0a841c1803681fb004407bc5b90321036e2f68011025a08ec19d836d0e521c54393875b016e) (ReplayFast.packedGroup 6 0x188c9d3859b01ea455a044c49f02bd01ce1f8882680d34324a0391ae808f139c8dc87e50a9d00060018000807f113417a801c804f23bc555898729e62a62012c1891f71004618786610aca056c26984532a9a186c3c4878d0f621cd42d09566800300445ea8025008e044c00080110b7200fc3559041074a230c2c388a719ee0abc01385e31f5100fe0898025008e02240f38001002216e401f8673027e0df455a8d631a4231e4038901503fe0c3c0d080eb01be0cbc0aa81cd0e321e14397873906f2231c6aa403f82260094023808903ce000400880691ce200fc0938071202a07fc07580b70ac231b472082230e3e16943d180731ac102de62f801904461c7c2d287a31a3e01ce2e483d9255101a60898025008e022400881e700022ad463c81ff071642f4034941700e50226ad5810d000200442dc85eb031e12fc9b48ec306563e82023c025000200442dc8089008e04fc1be8ab51ac6289469093cf2b1a07fc63c86c30e321c843c2872f0ef24e9c69d8669065a355422284e10aaa03dc0aa87f6808f000404880110112011c00081af156a4f3c0ff8068811300440128113000202dc1b78088816f16e4339813f06fa2ad4ac681ff016e136c168852d17f6311408a40b798f20c3c5128d631aaa056c2b980b70e320cbc07581610bd6161c10b8fa8816f1e148e988e31a75022600080110112051c3278069021642f4075863707b202442328f4919ee047a044c0010022009e0ff8ab4804b00445ea8025022602dc044801103ce000459385b9049e009c06a81379ac6158469041279556158454840d59d36193c03487bb021642f43a287c901d61c242d087750f16358c6b88d2100e606940ee805f1aaa231c3a04027802216e41278b431646158401340b7804a004406a8047000202da06ad37529b502de59385b9049e4f3c034402786622c1a012c01117aa0004048800102260904013801101ca00040898025164e02dc07285b9049e086c2f580d4816f29ec1c180b71449009e00081130482004400080270225047e63c8a250de6355206ac11f024e03ac1ec8f4908ca161c67b8fa8804f16e42f180e5004a2c9c10d80e50b72093c09b80eb004e283ca56816101a9009e07285b9049e049c01383d90d8e162c2b841379d4201a450794ad24a20532012cb270b72093c327835d00d242f407583d908ca3d2401241138226004407e41138002004455a41059b6a33e41ec842d160504061c986be81fb2f541b1897081a32f0c1b18962819f27b45e040b18c9e07da010c235097d002e0b581cc8003000c0088bd5001602c40678011071600041d28c7880030e4c194838b064e0c04148823b00220ee463c8ce5025218940a3819703320d347558eb11d46000416382530fc200846d040cf800600445ea800b071602c4ac6801118f102c6005800300222f54044c01128e9009659c89a315f20224596401997461b0c62f400b8032002c01280110b7204a431280a78a7208f200cc00b004a00442dc80cf0032029c00181868033002c01280110b720064053c53902760ff40c784bf2071006606780190016004401280030c9e16e4024824f0f921e6405380b1129e341c0688d10816356245ea40a78032002c05380cf002216e40018025009202c433487cb0152000c08b40b18b72093c0588d2081ef3be475681c71b4a0d42067c00b004a004406740d7831e12fc76040cf800603bc08d85b9015102c632787c90ef24c8c0ef40a98a7208a2053c011001616e40148025001602a405380030b72061a054c011004a002c299800301de046c0588e9d019a40cc00c80a9027e1d52066c94f1a22073c50040a9804a002c0088533000603bc08d80b11d3a40cc0538019019a033c05a954707b202a46b740cf8b720ee4180824f0eaa3482066cead0c821914324842106a102c601290c904f6002c00880a70b72070c014862d0731029e00580250a660064008864f0b72029c2c38cf701623dec09a913f0006012412787c90ef21e0c3c580cd129e33fc09b86610a2903363d28105027a257a058c0a719ee193c2dc813503961fc412780ca814f14cc001811b01de006e2c38cf71d89002e00c80110036002c820827102520ef46b84059859e165a005c01b0032009400880a70016000c2dc837d0c9e1f243cc8c1500b203346bd83d9016103366b0896f27be033202cc5b9025203dc2f08625182a193c1be879b0fde136433487bd00b2546414692b7085a1534802856d02b23d64340837318ed002e01280110b720df432781290f921e6c3cc87ef0016136c4c8957b085a05646b0896f0202033688f8a228163044c99b40a7802216e400d837d00320094327833b0e8a1e6c3d687ef014e08fc0058c1501624a240bf81bf10ca59041f78476816316e42f08625025243bc7ac916501620c044109296816304a43128003047616e414686f90cfa40147d5837324562ccc3718c76801704a400540a7803603f203ec51f0575019e1a683b92776066415d401b8032009400180110036029c03e806706320e946728db9037e501430180b102d21b2a033c067075a028406684d9280a34b4001881f0d95033603e85b9018b33dc2c380c481974a546b140c58bc214dc835406780fa000c2dc80c5072e0ed41d980cb019a13642f08067219606e403793592b6a4f840bb40cd819a))) (q (ReplayFast.packedGroup 6 0x221c4a180ec80d3250c4d44059970629ca01dc03b001232a201dc009170a01a402c801f00120d9c01d8561126e4944649403b960a1aac1c886570cda1f3483c803b135253d2034c059003e002432b8b0500d202e41c88b8480d315642b0856300d2325c645816918f901a62ba91290986328c0348c868173326c2ba8be123e644a426390e10c2e0b5436b80b909122214444876a811724dc1b38b8480b300040048cac803f32ec004c01f00121af4004801f0002355c6ad8b4100b21aac635911b0f9e1f343d990790076357c7189515272d01666ad86591a52446c3e787d50f9a1dcc3d4877d27b234946af8d4100d2337c3b281131a1d0026000801f001202742f4821304b100ee2d880c906821bb4606834d1f5a04fa004c03b00120164045831901da16c443e408b803e4a143e7805900760024326813902121bd406d90590f36158c45791030115036e5de92850f9a41e4964825704160e5c06d91168273007c94287cf00760024326813902121bd482c814d0f3649446824139803e4a143e787870ee6016401d800902721bd40a6925103ce3414a7a951f03ba18820a6c6f5250a1f3483c814d02fa53d2027c367009d05362ac8c0706ce2ee209ccc6903a903c62d8846e80b3048c01d80090cd2007c07884e100b238bca7a90590b6231a40ec8833063204e202cc4e1250a1f3483c86570cd24b2478b805928d232343de841716f63ce4087814c81e3007c94287cf00760024334864d05ee1ddc07882bd021316c412d40f18246007c3bb94f5001219a417b92850fae1e643e690790f9e1e1c01d815d095e4944084951f193218847ad90e30c3a03c439c818314410576091801f0eee53d494287cd20f205740becd4b2a3e32641b390e302bf18745e8415d803e4a143eb87990f9e1e1c3b9815f18d214e437f8279023605f41b38e9712ba236c0ad8926829b15b40ae403b8012007c0008b471792195c942836707221f344b390790d5612bc9288d1526be00ec946810983e603240848645280a04fe5fb8f3881ef14dc07b413d8ac2328409dc365174102763a58aac8013007c04e822d0bd200240998943027504ce60b82130065027600f80090cae19b43eb809d026614bc09e813b0bca01a401984bf030a1734832905109661014665413b8cae19b43eb813d0dea04ea09ecd330a26346209dc6570cda1f5c09d94f526be082467e84ad1a3904ee09f86210a262caa034c5b109d6230c03441338cae19b43ea87a902d2044c37a85ef20b2224a089c5b10266113422a825a813b007c00486570cda1f5c3cc87cd0efa41e43e787730e36161c11b862b027604f404e8d050a5e16642558113209e105458e8476827f184468e85131a6d044e260841f12b5027611b8113013a2f448078bcc827b04f4676409d87ea2f6c08981f9182e005c075809d0d860e942358c74827b332c6928cd48277195c33687d70f3208dc31587cf0ee614dc04580f71a0a131c09d8367027a126209dc9550a262532045cb9106ce24fa004c6570cda1f5c3cc87cd0efa41e43ea87a9000235946978e390a264f6488b8d25080a18ac2c48d151ace0e5c6a38ce7043a022c0048068803f007c6b140d58b5239b200fc01f17a9009633094890fe64f6200fc653004a007c0008d6b01fa2d541c8813b01aa49440c4413b81fa00046b58561038204fc69040d59a762d541c880fd000235ac32980d5027e0532065c0f5030d009600081d3003e08ec6b58bd501fa2d546aa86530ae60e440128d210e7e33d409d86ab019654740f98556830f0cb487e9322827700046b5801f0476074c07e8bd5004a34841b188c9118a34ec0418d6e804b00945ea8b550722194c3198d3b0276053200fc01f0002074c2b08d6b06de070469083f502d233447a488330882010c0cd9224803f007c5ea417f8c2e1bea00fc01f030e051c0bf865316aa0e440c4cb550cd235bc0c5951d1ae251a40c4418b89c216c402692bf077e0c640d9833e82ff051c06ac65316aa34ec0bf8d210722144c3fa87c90f8e0354a8e4187803e051c329818703521bd40c541a98b6231a4a6089bd089a05da0c5cd6f16aa54746b894e9031304a42d4926f18f1061e00f814702d205fe3298b551a760e440a6416989b603dc1fa85370e2e0b2c246414d831e0efc9cc410b848625a200fc01f17a9032e2668758803f2ad400f833b025a0db40a387290ca62d541c888c5119235546b7865f01960ce4a8e85b101e63484041810b1a75032e2b991850196247434684b7035903ce0db8112803f051c5aa814d1aaa15cc4b883392a3a35bc32f815f1a4216bc079801f02c31dc421690791e8e3b4a0afc5b101ee14dc6348202829b2d541c88653029a35542b987450f3635bc8c287810fde197ca448d251b26063c48e8d711a760e5c30d88050cd24d644208827274a0d3a0a6c6531aaa1e6c3ca857312e2447c5124147800235aa0a0cbdb006504fe11d813b84262f6a08ac4db0a6e3ecca308055097e17a430f406984ba045404383970b59016692884d907ea3d0c034805928ca4b2478b8b7b021e53a47e283b90f264d8a023c441008d049e50794dd023f04343d341138b620fd440a801703de1f4a085c4af0d56032207bc0991b4e518206ac61b016f16c498940838aea144c04192f90fea1dfc3c084b709621f1c8db87730f2e) (q (ReplayFast.packedGroup 6 0x16643ca871b0ee613ec06d8018809347cc0c7403d9f72071c15a8050803f010400d8001007600f429c871d02ee4d2425f801f20c9010600d85e8803f012414f818f003e0a7c25980d1024100ee00080270012006c01d852f0082079ca84915b00a6031c0d281a1176a06e4453807d01fe0b9c36a4045a69203740bb40418a5e17a402a8041097e0cdc0458dd0808301c49f683b5076e11b494b403b8bd250d441581770a6e040c0f38220805f0fc4039803a804f015c0138669005e0024000801b008200fc02c834d0bd232bc388940d1eca013c08c85cf078a3ce417a851f008a563c0a54059804e006c0008057005e018c02c880c80c712fc02a83f709c616cc1e283c70bd214e479c833705ea151202cc5b30aad015e0138001003617a49a48556808b0ec40224041a4ca08cc04a82fd1891009e013802f0036015c69a804080af009c0178001003617a42978419025a096461793b701c601648968063230e456c84c8053215611a402b4063876a054202cc5e9069a08cc5458253013e028c1dc8081280e06aa01dc17718421d32013c02f003608b4024803b0aea01a43b9879501fa009a017c001003600f4017404f904e1ada01ec5e9286a155a017c04f00120004017801b05220cec2f49435182e12343e984bf07b2209c35b865500b24ef40a58469007a456c031807f0cda01d43ea8757012220042ba80b8812304842148365175e10142ba83d480ff12fc2f4818f00eb1a8c78d406386763b8202cc3b5076e0d349328044809f006c0178001009e17a4a1a87d3125d013e00d80090b0e02440178001052217a4a1a8c17151a1f4c0278059046e12fc2f4833b0c4a41c4833905509864c248ad8ee080b350d42d8808f18a603ec27e8165217d013ea1a87d30122078c0bd88151b6205da017c001003600bc08a8243011624e2026c2cf0a0d00be00d802f0a6e161c2f4906a8093167c02c4045817e3122017ca3f19ed000600d8001013a051a00dc0490012006c017820d008a00ca017c0490002006c026804f220600bc1fe89d3097e08ec00482910602079c45383971aae22d44588cad19ce44ac8f9809b0af212cc2bd900905e63da2027c02f009206540fc80012956013400d86ab24a21b34a7a874f18de32b468a8a1b061e026c74c402f80360134004804f00e20c04355802e809f006c02688e3000227e4024800906023ee425786ab0d9a355c5e48c6f1a2a286c07a80cb250a351c3e792c90e361dcc05281432811013603a80498012006c0a386690d32011402484af0d56494414785b118d23a2c12a83f7106a138c17a852a80930114180820d0d3212fc0c78125045e012412693db0d2a013429c82d6809b053c21a828e80930834092822f009203bc29c811b1d81012634c820d0cd2053c17b828e808b1a6425786ab051e16c45388e8a807f19a43a6402f83ce229c94b802f24f613840dd40259f1a00ca00dc009007e083400d8025009234ec67e8d33175e00cc88d80450f9e280c3b9849107b23a2c03f4049804a14bc004803f041a012401984bf031e33d46908d631ade32ec5e38405163a4122024c0250012006c0318025003604b4004803f00922cf433687d70f321f3483c87cf0ee6013402783d900ff08342ea863f0c8e1a6417b8178809334845ea88c51192358c6b7804919750136004803f167a009400d8e8b07b2013433687cf0f9a1f5c3b990790f32013c031c0451919013e86f8301081501360128009003604b469080b317aa23144648d631ade020c65d40258036002401f820d17b600cc096823b06760db439486e7041a2f6c0198d3b041a2f6c019818f097e01346b18d6f197635c42ba8024809b4ffc180820d17b600cc0968e8b07e620540bb87d3104e36c4399814b07724d9c1cb818115a6049c2c38cf70dd201fc7bb403f807e006c0048001009a355c6978cad19ce35ac2b184b30602229c32d8e39072e3f8a026c001007e52ac6ab8cad19ce35ac71c84b321c100fe00d8009008a00fa024c56101050116038830103ce0f5c453403f803604b4000803f13f2355c6978d15195a22d44588bc90106359201fc009003600fc0008e391a5e32b46b280251acd00fe1808fb92b1a205400081a70b2e05dc6d8817b0a523ab4a02856d072e47cc6b5401b80120114024801b041a00cc1808699024a04d4126822f1186133c040828f02da16c401f8176809300240228d4d00350116000804515b206f2022c0090a6e006c0c0823b052201c4022804927da189490e85e1014e018c02781288037002400d804d0a66046c054820d006603bc06b40a9800250a403a82051ab234c450e8bcb12d215d4080407580022b62026c01b0012013410693ff006614dc09a86d308d201d2026c01b0a6e2054375401b818a002429983010152083434c8f53024a08bc00d80c9099e2fec026851f051e17f41dc817303d9032608d8a3f0b0e09e4762401b823614cc077801b0192133c026c5b1009902a608d800111b202a2062c0f700022b64000810b0189036e09d8a8e81a30d8c5c840cd84c21752064c1290c4a3b22034c533023603bc76293a70386033474e405981a22aaa01dc22512ad007e1b485d28013002401d801f100201a4004803b003e08b400080590bd204cc09e40b994de0d945be40698076002400f800100b217a403494f51136) (ReplayFast.packedGroup 6 0x7606c84d9003a140c88180a7018a0004551809907e60f1447540d9803a041c053827502ee13642819103018a0fcc1e285270c8601242f08523093603f200ec0d90a02041c05380ff003a1a84a1780f681ff07341418e8d08120e1a00ec01d031e12fc280862501fe04a4834401d8222440c00080c30039036628080a704ea03dc25f9103018a0444083800101fe040431f886101b2042441d41018002140408080d90a02029c13a80f7097e440c0628111020e000407f883b0a3a04263648176820303fc2e740f780e200846da40c5a18e459405e81a0814f029c0cb819b2206000407b80c5077103fe2f08e530bd103f69b78054814f136428480a7078a0fcc2cb910301fa459490e95c081fb12fc00185e100aa0a6402384bf031e384478d813112e1029e26c85092206000405380fd07f203fc106802e81ff0afc15c8199081903f688180f6814f40541db901509b2141485980fd02ee05b40018f8d003e085c94b81e901fe0a3ca1280a3014d03fe0008281025503f60b5817681f70ecc15c40f7860200ba077c37d28fa007ca8e40c79dda1764786405b8b46016a054c391018d007600e803b15b1010e054800301c64a1c0218001003a00ec47940438e6203bc08e804281df00043268f91052217b407188cf01da245a071c35b0006244a06fc00301bd00260048bd481bf032c55a40dd9ffa1fbc2dd94a881671dcc3c380b281b700041ab8c3e81af0f3c50240cf80021d22064c5b30ba900be001801d805e0072063c6170e8900be0968003005d03163b782ba817f04b405c403b800200ea05cc04506b20d840018bd4816f00044b184b50006243a056c2a3065d02a600180478002030c4884045800600040228b5f16cd011602183670089010e0008922805f0004396928f000202a200ec0010e5a245439e892480130074566802f16ea02fc5d080091772156c062864d00022d941cd831124962f445e085b10cae010a017c00116ca197405f8bc1018a00bc5e885b100122ee45d08043803219b2017c64d0bda2f040008b650cba19b43e7801d159a03b47c889b6803b02fc0008b650cba19b43eb87990f9e1e1c3b984d70012031401286fe801300bc00e80091a8602fc5d08bc104924d7a017c009003a031401980cf0de9007606280090066033c05f8ba100122e442b3856b159a007426794f51e0a1aa4091401d959a00242b580bf17422e445e0801d0ada160c2c280010172135c087802f1e0a048c10a883c805f195c2b3802f27822fb200ec0bf174200245c88acd17821384021801d136e05fc02a40439e0a3a940914009817e01745e08043018a02dc30d85b1174200241ec819104d62eba021c0c508b202fc5d0885710b6031c05689b7112a2f0494287cd20f203245b280d7175e010c0b98e228087011c0218fcd0ada443c1cb886281af4a143eb87990f9a41e48db85752a164f54289839f074243849c481d081a309fc1d38386808f05d40bb804387e23ef4220804700861a94a9140c9863233941d2817502e6218c6db83f1008d02b600f80ac818f2f4406280bf17422dd40008b65018e007c5668ecf1781031e5ba800116ca0c445e880bf112a1f9c94294f507361f3c343912a8033133400c40bf818a02fc06381950192033e10680cb8002135a064c0c7017e2e44091856b1782158c1248dc2818f001c5e480bf000202e426b858114a102fe05f80c5800e2f2205fc0bf023e02e205fc7a7136e02fc5d781b7017102fe5e085650cb619b43eb8799017e2ee42ba94f30b32244c2558fbd0fa502fe32d8747287612ac21690e6817300045af40b3899a125a04ecfdd06863c8a025c61104ee0c4402540959fae41a42ec904c81032c3c2c3405d80023c4c09b800306b6033a022c001187d001e0008006806b09143778cf8802b00d402e8014807f4f3c5ea401f803e35342f4401f812a01c41089349008a007c671947310820ed41bf401fa69205dc00f901501be1a8200fc01f076e4a5a00fc0451a9a47fc0f081e9269205dc04a82af013a028c17082df1bee029c22b801f099e05b4040803f0a7209a452f40a98e5a2ad2053c4c519f10276147809b876a210204ac0710b62401c04a945d008a4fb41db81e903c24a5c14080a5087e4a741aa8ed2812b025480a86a101be026c6208162813717340d88176812b0edc0f481e11f1a4a5c2e6828123ae21bc6da404583ce0112048c5590455022e331839b0d19021e2b993ef0b962472042c271084a152a03fc3932b4501f61ab835f176101d654c835b148d01ce00087ec80d715dc2014069987e001c61a40678a76161a031c1e90149016634c93ff060208342c081528027079c00940578392206a02ac05500062e1202accbb00023c02029c4d30afa1b12027c5b1178a0a0c0b1840f010e56a2025c39b06e90096180820d004901264168384807b0a0c2d8803c80833b54323808c807b0214412853080770c0456d402f8ca218ba013c65307261eea00fc0710086006e55187a680331f3c3e6878720f21e3a004c4450096098c8eb812e8003000c01d801f00120004020801b23e219240139103188e173c33485d1009e0f1479c802f1eca0c641ec81e7007a0bd400c86a5244a2154033807d075601ac34a40199e7215b40fc864b0b1a014c051814b094603ac1cb801923e6358a00cc53d0092)))) (q (q (ReplayFast.packedGroup 6 0x146c0ed402983c2018a010c199035206c200ec07300b60622005c00b0076002c0b7819d003a002c0b780d104ea00d402f882d094202dc014401d801605bc1c2864900a1002e005801d024e00840a6800b027a014c672812480a7053c217857300be01cc2d2864f0cc6014c31d830b25320e143c583970fea51aa010c00b02ce008200ec2831daa0e1c3238098801704f402f80730c9e055400080030012002c09385a5015e00742b981250262198c18680ce803b0074ad58064819f133487c9052815f049c2ac8573024a198c1868053829e10bc3628053099a059400e8130801715cc0aa800b0dee5294216861b015e1e2c3fa867b0cbe0622005c00b013102ce2ac80b280a3034413a81b101c6091425081a1105a0ac41c34035832a066c071402180e2000c35081a301a209d402881e7076a00d45fc838500420c74067811682cf0a0c03892970766059a089c5730279017e02f816f038a044c250819d836206640cb8176822705bc0688275014a012441681130c92191c18e8387056606c441a85d48337066c0ce80a480bf062400f8bc50252189402f84bf030a071a02fcbc50252049c2d4801f029a03bc34c93ff04e2017c0c285f90f72053c3b392fc838f17a483441c582de06cc08e80e307a605da0d9c16f0365062e26584f88113028404b808882a7081c3024139827201840a940258c6a009429a869309a6062c0ae41c3823614120e0c49b268d05362ac855d029906fe0d689bc837b046c06141bb835a06ca02ac3e700a906e62028054836f14ec2c640e38aa2038a0d9c55301c506c62aa80e2835f10f407141ad888a038a0d5c44b01c505ce0b980e28353113407141a7888e038a0d2c44101c506762c180e283371614071417582ea038a0b7c16f01c5066627380e2832f13a4071419589c2038a029c66100a501fe329807e832316d40ce410587e60412047c5b1011d05a6065816880970e34025418f8ac206420b1c16307b21522054c14b0aca04f200cc0190151009600c8024821f0064087418b8032120a07fc01901fd01d600c807480fb006403e40e9803203a2077c01901dd035e00c80d6807f006401f4189803235ba072c01901c900a600c8028830f00649e741858032063a0c1c019077d05fe00c820482fb006412740238032008a015c019005504a600c812882f700640eb4179803253520b6c01906f905a600c836c82cb006469d415d803234aa0a9c0191805053e00c8cf4829b0064670414b803228920a3c01916ed050e00c8b66828300645d1413f80322c8a09ec0191ac504ee00c8c7882730064572413780322b3a09ac019147504ce00c89ca82630064690412f803251f2096c78520f22e54887412b80325472093c0191ae1049600c8c3e824300645aa40e781ce09b208fc41308764ee2064c3f10191047660580e28237136c07141198cd61a3a08ac56d0d3e038a00cc0010031036e7a480e2819f0fbc34140c38a9e038a05bd36301c502a6ac889b8814f0f7c02a4083a11647f448e4069a94a0a0c30391770d65010e0aa827100a24a5a01dc07101c6044c0b780d104ea1a8405283b5087a07d2019c21f00a900965e089b916ee55345d8401b87ea2a7405c801b08861b2a00cc10b000601a402a8019008600cc02e803b0012032c1ad94f51142195c60880250cda2f7c61c8ccf0f9e1f5489585a901ea1c6c3b987a90bba176c27d940909ea10041f284d1014d00ce0018019006600eea768bd08067000c019835b001100ce00c803300d2042c32b803b0006010c4508dc3019e30b408f8cd880871bd401280090726333a01dc0db007500ce00c810b000601a4019820d008603b4091800300d2042c00c80330086083407689bf20b253d2021c003021600640348083006608340549059017e030ca7a89bf14a202dc0218920818702fc32e835b1b86244c52889be815302fc56881c506b629444894083803201a40858033041a4164001805d0dea53d200cc00300d216c408580bf00aa033c004835b0cae19b43e780c31d162b8c1c8801901e6294421189bf2aa900663e8835b185a193402e8c11010602a400c8c1b1802044613580e28187195c33687cd20f21f3c3b9800906b630b41ec811100ba30440619563092213cc071832913921324a7a80251e2e108a088c00906b6033c06d83f514a22b8c60089bf02460442061cb03269610b43b88ed320f239a2039c00300e501a6061800306b601a2061c0c305b5044e0f0941081c7355407180031771044630b94f4821f0e440018a4e800f001c48f410b8196037a084c3e300a902ce2b980b2819b12fc32980cd1af103f62658742819b03f45e040c7818e3c72047c0cd011d041e05f8044820b13748a740a7814e129a080c4a9016903fe6798b1504ee315a042c55f0e5e1e140ad80851aed03f67d8805481ef000c00440dd87360c443278663099615d48db80dd02ad032e00180ca810700046088c3910d2020a065c23b019608ec03e4083814e020a071c0012a41036e1068140808b0114071897080fb002406d80de80eb307403e807481b319447a240b3816604143ca8e62818b1844345404f841a013a05cc43f04be180a053c0011192000c42d835b10d902667468283081100be1748476803b029c00e81a300e2440c000802f0006440c023c047017225c2017c059005d) (q (ReplayFast.packedGroup 6 0x1944005814f0ace1eec3d78745031204842d480c504e209dc09d801d2082059407e8124803f06b40dd81b10c8a0bd2008c1550ada038a005c00b0306032c000812f02fe049406f85b10cc63a2c02793ff0276061486e8f67027a0e6c048817705ea0082007c0f50315002e00780730c1a049c098817d0212000c00480110276002c000814b024a0c3474c87df00f9004600780730c1a049c0be813d0006002409881090ce219cc00f814b016601c40d6847b0956006c09e839b0cc6004408a8fe2803f0c3c2488e990ee2000403e81f90e5e049418094bb2ae100460d68165027a037409d8069011a1bdc32281010185003e008814b0262003c33886730006002401f801f003a0484095813b0b620c3c0df84cd02b6021436c8719015a064a00fc13d052200440a581310b72116400f85ed007a186409d80490e4e1b7444b8168803f00040928011000600fc312812900fa083434c83011ea641d4132801f1d4e0d0c748401f8c4a0a6c04e40118022007c002800f026203bc09e80470ae600cc9f7842d031900ce3c587f50fb2006e00081248023001409d400f801e0594008813b01de052c09884cb027a049c30881210cde000409286671dae002401f830d274e15043b881f90f0a1a4c00c85f12531004600781270c2204840b2900701de04f4098803f274e1dc400090790fba0492007c1650262004409e801b035a3b4c30d800f07b2063a007c1ad1da616c430482e300be11f41438005001d006e01981310b6219c400d83d9101900ce09e81650ade04c4338852f00360f6404785e5031200cc0dc96410382413a00dc13d02ca15bc00d4011803e19bc0b2803d200e052c09d8009027a0044024c5b1035a3b4c304804902ee065c16980c280930fc427780c88073150c0d84035897e06140dc8e74804f052c092814f026200fc1c9830d28a2036200cc01902e6024c05080490c920ea41c38283024e09c401c80090c8e05c400580a9036210b441a85d500ae01ca00cc01905fa09fc15c4019804e20940138647006a2154746801900a204ba01ac027218200d2028c0c900a100d69ab8127001200d403982b90c92002c0548271070206c4216805780b64efa00cd0c1004e002418c80350c92002c180830510aa069c03986530152030c2b692ef033618d409485e3123a3eac1c9801880a3009c18c8649218220940d281b101860e0497782b922ee0c0442a819b094a062409485e320ae06e403a40358c8e175418e86490fd61a641c088350361009e8608009001602a401a8127029604f4028807300ae04bc013807f0f5e1fbc858818880af032402b83b3070a05d40bb4057857e05dc0378175032e02940d781b080a30024005814b0726049c32980a90c1a1d143ba805102ca0114098803f021213ea028c00b015200240a581270c1a01fc3f783930ca615d48db839700fa0c0459a83b8806b0a0c07d8db8803b001400e402b899a00d4843401d81ee0004092830d029604840228131030e0c840918653015200ac3a290f3065e007402b81270f921b7c0c4800d00a20a5c71640578ca61d14879832f03f2058a015c001024a198c09e8121008a04c407b8187015200ac0958057099a15cc3df816109e9017e0d6847680af05f40c180478b620442022c04500ae000c471804680af041c36380032206018c02f805680c701140bf405f8012016e1c9814a80af440c05483d9008a01cc14a8188809704e40994045808a14b408340459dfe02fc02281030095014e138800c80971b1c1f98176805f049c0a18137028e057c025401d803a01cc0038009289e049200ec0e5003a048a010c1990185006e0c48665037243da006c18900a6049a002c005003600ba002c00b0306008400d81310076001407b81550722044c00640538252035200dc01d001603b400d800b00a500d63e4878b0069007607b800b06420864010803b01ee00740bc807300ce08042f08fa880a702fc5288044803b000c023910300ba00ec07b83910039014630e865f01aa52fc936403b8016048201ac5a10c62021a017c005027a002c076800102d6055401085730262049439c86630f161fd433d861b0e2500860b7802080530484004839124d90016672800b01da00d40108005012e00a4017819f2556062411c865f00760e141d98051020e0434172883d00ba073408f83f10bc20f6403986f902fa099c7ca8295021e04d2028c00b01da19ac02881cd02ee07641e480b88077062400586490616190c3238825011202e417a83d907e20fbc039817d0b4614ac0bd86fc805f079c0834029812e002c076843f0892026c955400599ca002c07680350042060401481a1033e03ac01d842d1ede0014049806d018202f40db814d0306113c1e6802f070a0e242ff805302f21efc118804514a24434917817b027e05041c8908a80a70dc428681890d6a02fc0c280c70b5606d46dd8f3f23d63cd2017c00b01da00d401481a100763dbc00280bd004201b422783cd012606dc216819f01d64cb40bc87bf046201145288130800b001403b8049063a00ba01dc00b01da00d4014800b01da00ec028c2e5020d00ee0e686ca8043002c0768035004206ac0d981b10952101a01ac85307120e1c323959c8043002c0768021005206840cf8841104a05dc1c4811d032e0b9402b84690362011405e860101c2) (ReplayFast.packedGroup 5 0x1e401380350242053c030814a803b002c0228185097e042c00884190036062400e80a30042079c01185e100b201ec0789075004e06e401a8fc700960d0c7864027801601140b24023830a12fc0c4800b008a008a010c185097e002c0228011083206241dc80210047006482640219fd2028c00580450cd6178410380f106f612f200ec185097e002c02280110832062400e80210772495c05a802320ea1dbc04a80b70bc2113c76940238312054c35a80948043042c00580450022106400d81eb03c605140a48fcf014a008406d83f9103a039a00ec00b008a004420c801b003a07ac0f18fcf014a00843e981c28043061425f800b008a113c0bc86ed006d00760c284bf0216002c02280110832006c0c483b902a202d400e9559209a06e40ae401da4ae002c2f08153011e3b4c3b782468037062400580450a6e12fc0c29049003306e40b24011801601142da80110322006408286030d96002c022849d095206142f081bd02f2419a00cc00b008a022420d40118016000c02283c700220004335868f000a14dc026401180160f1c00c8045088606a4033817900223a2c0c2803680230f1c00584dd0e2e006402284430352019c0bc8415031201ec0c2904b002239fa00cc443097d00460dc80d6801f027c883400b8016000c004c00901d20e4c1c8803b0295002e0078005027a0174098865100161f243bc801102ca4e9c075910b007d0046098865100ba002c09e87c10f0a003c00e8001024a198c0088573099a4fbc39c812d085a055418580410106049a008c00f003a0004092805d0262194400586770e46001400c81f90006002401f944e801f03dc09d8131001e052c09e865100ba002c3e08785065a1f243bc879b0fde19dc39a8187274e00040b28125032a0042007c13b00ba003c0988651001619dc39a801b00e200040929571008646c200dc13b00360004011401b824204c4328800b00ba04f4007801b011602ac0aa801e801f042c00780210262053c2b38651001604f40148001009e0494013813b02ae0592014c00b0262053c2b386510f921de403980bb02ca0004013c00b000604c40a7856700120084007813d052219443cd87ef0cee1cd4092830d0cc600ac0ca8011027600ec00c81f9004d00468d880110fb1003e098800b029e159c00180a7001e01cc00380b0801f04c40a785670ca2002c3e487790042000c00480a7001e04ec00081250cc619dc39a839b2ae203e4014400f800a00740a5800f02c90086001814f02620084039800b0ca2159c3dd87a30d0a1f243bc9419001100860938131029e159c328800b0196000c06f802100a61a62010c0090262))) (q (ReplayFast.packedGroup 3 0x4c086802f1d9a0cac37c8faa801b04a400580450312197c09385a901521f9c00687c90f361f0414a81591d361e2c3d58055085a07c401285db002a046c0698038802f002c02283f517b6083400b810d0fa6000408c80308033002c00781290c4a042c0018045025e0064066800100b2039452880a9001a03fc0b28da30279006600781290c4a004625f81850bc241a2007c1070002002c00d80f3008a004420c85e10312002c022800f02f2019c00c400f8016011408d801f035a049400e8081001e12a430382390ede01aa00cc01920a900760d681bc8037000400580450022106400d810b03120074180830714a2) (q (ReplayFast.packedGroup 2 0x3c094800b008a062432f8005024e16a4085800707ea2f6c3d3820d020605dc0958031034a10b40bc92b2800f00340078129000a02a4093810b000601cca14816d000e0c043fd80090f75001e0548123000e3a6a006c10b0312003c09385a90006002c31281290032116400b8073285205b42f08001001a) (ReplayFast.packedGroup 1 0x20e003c3128129000e00440078007025e00340948625001601140c4865f000a02a40858003019a000402c812302ca00b409e4007801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38823 : (runProg 6 (evenMask 217) (s38823,get4 s38823 0) p38823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h52 h56 h63 h64 h66 h69 h75 h81 h94 h96 h100 h115 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38823 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4002 u100 100),(R Z7684 u44 44),(R u1 Z4 1)⟩,⟨Z882,(R Z5019 u124 124),Z882,Z882⟩,⟨Z1768,(R (R Z5461 u56 56) u120 120),Z1768,Z1768⟩,⟨Z2764,(R Z6859 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z305 7),(R Z4490 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1053,Z5142,Z1053,Z1053⟩,⟨Z1977,(R (R Z5656 u100 100) u112 112),Z1977,Z1977⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7029 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z469,Z4778,Z469,Z469⟩,⟨(R u96 Z1219 96),(R Z5252 u100 100),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2177,(R Z5761 u112 112),Z2177,Z2177⟩,⟨Z3517,(R (R Z7263 u52 52) u75 75),Z3517,Z3517⟩⟩,⟨⟨Z652,Z4915,Z652,Z652⟩,⟨Z1490,(R (R Z5356 u100 100) u112 112),Z1490,Z1490⟩,⟨Z2423,Z6716,Z2423,Z2423⟩,⟨Z3719,(R Z7488 u52 52),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4098,(R Z7730 u52 52),(R u1 Z37 1)⟩,⟨Z926,(R (R Z5051 u56 56) u120 120),Z926,Z926⟩,⟨Z1822,Z5482,Z1822,Z1822⟩,⟨(R u63 Z2840 63),Z6886,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4637 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1093,(R (R Z5169 u56 56) u120 120),Z1093,Z1093⟩,⟨(R u71 Z2018 71),(R Z5681 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3359,(R Z7093 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z503,Z4809,Z503,Z503⟩,⟨Z1288,(R (R Z5274 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2236,(R (R (R Z5786 u56 56) u120 120) u124 124),Z2236,Z2236⟩,⟨Z3569,(R (R (R Z7288 u44 44) u52 52) u75 75),Z3569,Z3569⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4934 u56 56) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u63 Z1572 63),(R (R Z5379 u56 56) u120 120),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2507,Z6747,Z2507,Z2507⟩,⟨Z3778,(R Z7559 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4242 u56 56) u120 120),Z7818,Z161⟩,⟨Z973,(R Z5076 u100 100),Z973,Z973⟩,⟨Z1902,(R Z5521 u100 100),Z1902,Z1902⟩,⟨(R u121 Z2956 121),(R Z6906 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4710 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,Z5199,Z1129,Z1129⟩,⟨(R (R Z2078 u100 100) u112 112),Z5711,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3422,(R Z7163 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u28 Z563 28),(R Z4857 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1347 28),(R (R (R Z5295 u56 56) u112 112) u120 120),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2310,(R (R (R Z5820 u56 56) u112 112) u120 120),Z2310,Z2310⟩,⟨Z3613,Z7364,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z739 71),Z4956,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R (R (R Z5400 u56 56) u112 112) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2581 u52 52),Z6786,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3833,Z7606,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z267,(R Z4322 u100 100),(R Z7842 u52 52),Z267⟩,⟨Z1012,(R Z5103 u100 100),Z1012,Z1012⟩,⟨Z1931,(R Z5557 u124 124),Z1931,Z1931⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6963,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4752,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),Z5218,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),(R (R Z5736 u112 112) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3467,(R Z7199 u75 75),Z3467,Z3467⟩⟩,⟨⟨Z623,(R (R (R Z4886 u56 56) u112 112) u120 120),Z623,Z623⟩,⟨(R u28 Z1404 28),(R Z5320 u112 112),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u62 Z2360 62),(R (R Z5848 u112 112) u124 124),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3672,(R Z7421 u52 52),Z3672,Z3672⟩⟩,⟨⟨(R u96 Z787 96),(R Z4996 u100 100),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1724,Z5425,Z1724,Z1724⟩,⟨(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124),Z6810,(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124),(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124)⟩,⟨Z3875,(R Z7632 u52 52),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4038 u56 56) u120 120),Z7707,(R u1 Z12 1)⟩,⟨Z888,(R Z5031 u115 115),Z888,Z888⟩,⟨Z1782,(R Z5466 u112 112),Z1782,Z1782⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6867 u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4503 u56 56) u100 100) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z5150 u112 112),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u7 Z1987 7),(R (R Z5661 u100 100) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3321,(R Z7036 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z476,Z4785,Z476,Z476⟩,⟨(R Z1231 u120 120),Z5258,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5768 u112 112),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3524,(R (R Z7270 u52 52) u75 75),Z3524,Z3524⟩⟩,⟨⟨Z657,Z4921,Z657,Z657⟩,⟨(R (R Z1498 u94 94) u125 125),Z5363,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2449 u112 112),Z6725,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3737,(R Z7499 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4126,(R Z7787 u44 44),(R u1 Z41 1)⟩,⟨Z941,Z5058,Z941,Z941⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5488 u112 112),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z2874 u115 115) u120 120),Z6890,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4662 u56 56) u112 112) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1100,(R (R (R Z5175 u56 56) u112 112) u120 120),Z1100,Z1100⟩,⟨(R u71 Z2023 71),(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3376,Z7112,Z3376,Z3376⟩⟩,⟨⟨Z518,(R Z4838 u100 100),Z518,Z518⟩,⟨(R u28 Z1300 28),Z5279,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2240 u75 75),(R (R (R Z5799 u56 56) u112 112) u120 120),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3583,Z7294,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z707 7),(R Z4940 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1582 96),Z5384,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 Z2518 57),(R Z6757 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3784,(R Z7564 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z165,Z4257,(R Z7823 u44 44),Z165⟩,⟨(R u28 Z981 28),(R Z5081 u112 112),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1909,(R Z5526 u100 100),Z1909,Z1909⟩,⟨(R u121 Z2963 121),(R (R Z6915 u52 52) u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4723 u56 56) u120 120) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),(R Z5203 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z5715 u124 124),Z2083,Z2083⟩,⟨Z3428,(R Z7169 u44 44),Z3428,Z3428⟩⟩,⟨⟨Z590,Z4862,Z590,Z590⟩,⟨Z1378,(R Z5301 u124 124),Z1378,Z1378⟩,⟨(R Z2319 u61 61),(R Z5826 u124 124),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3642,Z7383,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4963 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R (R Z5405 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2586 u52 52),Z6790,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3841,Z7615,Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z271,(R (R Z4357 u56 56) u120 120),(R Z7848 u52 52),Z271⟩,⟨Z1019,(R (R Z5112 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1948,(R Z5566 u112 112),Z1948,Z1948⟩,⟨(R u121 Z3060 121),Z6976,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z436 u75 75),Z4759,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u71 Z1175 71),Z5224,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R Z5741 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3472,(R Z7209 u75 75),Z3472,Z3472⟩⟩,⟨⟨Z629,(R Z4892 u124 124),Z629,Z629⟩,⟨(R u28 Z1414 28),(R Z5328 u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u62 Z2367 62),(R Z5858 u124 124),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3679,Z7463,Z3679,Z3679⟩⟩,⟨⟨(R u96 Z798 96),(R Z5005 u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1729,(R Z5445 u100 100),Z1729,Z1729⟩,⟨(R (R (R (R Z2717 u100 100) u115 115) u120 120) u124 124),(R Z6814 u44 44),(R (R (R (R Z2717 u100 100) u115 115) u120 120) u124 124),(R (R (R (R Z2717 u100 100) u115 115) u120 120) u124 124)⟩,⟨Z3879,(R Z7665 u52 52),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4054,Z7718,(R u1 Z16 1)⟩,⟨Z908,(R Z5036 u112 112),Z908,Z908⟩,⟨Z1791,(R (R Z5470 u56 56) u120 120),Z1791,Z1791⟩,⟨(R u62 Z2781 62),(R Z6876 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4570 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,(R Z5155 u124 124),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5666 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3326,(R Z7052 u75 75),Z3326,Z3326⟩⟩,⟨⟨Z485,Z4793,Z485,Z485⟩,⟨(R u57 Z1248 57),Z5264,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R (R Z5772 u112 112) u124 124),Z2207,Z2207⟩,⟨Z3545,(R (R Z7276 u52 52) u75 75),Z3545,Z3545⟩⟩,⟨⟨Z675,Z4926,Z675,Z675⟩,⟨(R u62 Z1518 62),(R (R Z5370 u56 56) u120 120),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2453 u127 127),(R Z6731 u75 75),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3757,Z7516,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4150,(R Z7796 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z964 u81 81),Z5064,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1885,(R Z5494 u115 115),Z1885,Z1885⟩,⟨(R u57 Z2939 57),Z6895,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4681 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,(R (R Z5187 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2035,(R (R Z5698 u100 100) u115 115),Z2035,Z2035⟩,⟨Z3385,Z7144,Z3385,Z3385⟩⟩,⟨⟨Z548,(R (R Z4842 u100 100) u112 112),Z548,Z548⟩,⟨Z1322,Z5286,Z1322,Z1322⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z5805 u124 124),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3591,(R Z7316 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R Z4945 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1640 96),(R Z5388 u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2538 121),(R Z6761 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3801,(R Z7576 u52 52),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4274,(R (R Z7828 u44 44) u52 52),(R (R Z189 u66 66) u100 100)⟩,⟨Z997,Z5088,Z997,Z997⟩,⟨(R Z1920 u69 69),(R Z5535 u112 112),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6939,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z386,(R Z4739 u100 100),Z386,Z386⟩,⟨(R u7 Z1146 7),Z5208,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),(R Z5727 u115 115),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3445,(R Z7176 u75 75),Z3445,Z3445⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z4868,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R Z5307 u56 56) u120 120),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5832 u56 56) u120 120),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3649,(R Z7390 u52 52),Z3649,Z3649⟩⟩,⟨⟨Z773,Z4973,Z773,Z773⟩,⟨(R u65 Z1701 65),(R (R Z5412 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6799,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3860,Z7620,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z293,Z4382,(R Z7852 u52 52),Z293⟩,⟨Z1023,(R (R Z5131 u100 100) u112 112),Z1023,Z1023⟩,⟨Z1954,(R Z5575 u124 124),Z1954,Z1954⟩,⟨(R u62 Z3191 62),(R Z6988 u44 44),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z453,Z4768,Z453,Z453⟩,⟨(R (R Z1204 u32 32) u56 56),Z5229,(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2154,(R (R Z5747 u56 56) u120 120),Z2154,Z2154⟩,⟨Z3493,(R Z7224 u75 75),Z3493,Z3493⟩⟩,⟨⟨Z637,(R (R (R Z4901 u56 56) u120 120) u124 124),Z637,Z637⟩,⟨Z1447,(R Z5333 u112 112),Z1447,Z1447⟩,⟨Z2403,(R (R (R Z5869 u56 56) u120 120) u124 124),Z2403,Z2403⟩,⟨Z3707,(R Z7472 u52 52),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z817 1),(R Z5010 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1744,Z1744⟩,⟨Z2725,(R Z6827 u52 52),Z2725,Z2725⟩,⟨Z3883,(R Z7674 u44 44),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4066,(R Z7725 u52 52),(R u65 Z27 65)⟩,⟨(R (R Z915 u66 66) u81 81),(R (R Z5040 u112 112) u124 124),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5476 u115 115),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R Z2795 u56 56),(R Z6881 u52 52),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4598,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1084,(R Z5163 u124 124),Z1084,Z1084⟩,⟨(R u71 Z2010 71),(R (R Z5673 u100 100) u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3351,Z7069,Z3351,Z3351⟩⟩,⟨⟨(R Z491 u66 66),(R Z4801 u100 100),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u121 Z1274 121),Z5269,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,(R (R (R Z5780 u56 56) u115 115) u120 120),Z2220,Z2220⟩,⟨Z3563,(R (R Z7283 u44 44) u75 75),Z3563,Z3563⟩⟩,⟨⟨Z680,(R Z4930 u112 112),Z680,Z680⟩,⟨Z1565,(R Z5375 u112 112),Z1565,Z1565⟩,⟨(R (R Z2475 u44 44) u64 64),Z6741,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3762,(R Z7548 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4179 u56 56) u120 120),(R Z7808 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z969 u81 81) u115 115),(R (R Z5070 u56 56) u120 120),(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,⟨Z1897,(R (R (R Z5500 u56 56) u115 115) u120 120),Z1897,Z1897⟩,⟨(R u57 Z2946 57),(R Z6899 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4686 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5194,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2052,(R (R Z5703 u100 100) u124 124),Z2052,Z2052⟩,⟨Z3412,(R Z7150 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4847 u100 100) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5290 u124 124),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z5812 u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3608,Z7337,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z723 7),(R Z4950 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R Z5394 u56 56) u120 120),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2560,Z6773,Z2560,Z2560⟩,⟨Z3808,Z7599,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4302 u56 56) u120 120),Z7834,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1003,(R Z5095 u112 112),Z1003,Z1003⟩,⟨Z1924,Z5543,Z1924,Z1924⟩,⟨(R u57 Z3020 57),Z6946,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4745,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z5213,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),(R Z5732 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3451,(R Z7194 u75 75),Z3451,Z3451⟩⟩,⟨⟨Z605,(R Z4876 u112 112),Z605,Z605⟩,⟨(R u28 Z1397 28),Z5316,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2351 62),(R (R Z5841 u112 112) u124 124),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3661,(R Z7397 u52 52),Z3661,Z3661⟩⟩,⟨⟨(R Z781 u32 32),(R Z4977 u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1712,Z5420,Z1712,Z1712⟩,⟨Z2632,Z6803,Z2632,Z2632⟩,⟨Z3866,(R Z7627 u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4470 u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1046,(R (R Z5136 u100 100) u124 124),Z1046,Z1046⟩,⟨(R Z1973 u118 118),(R (R (R Z5584 u56 56) u120 120) u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u63 Z3231 63),(R Z7020 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z462,Z4773,Z462,Z462⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5233 u124 124),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2161,(R Z5754 u112 112),Z2161,Z2161⟩,⟨Z3501,(R Z7242 u75 75),Z3501,Z3501⟩⟩,⟨⟨(R Z647 u69 69),Z4910,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1472 u61 61),(R Z5352 u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2409 63),Z6685,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3713,(R Z7481 u52 52),Z3713,Z3713⟩⟩,⟨⟨Z864,Z5015,Z864,Z864⟩,⟨(R (R Z1761 u66 66) u100 100),Z5456,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R Z2741 u61 61),Z6850,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3978,(R Z7678 u44 44),Z3978,Z3978⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4014,(R Z7685 u52 52),(R u1 Z5 1)⟩,⟨Z883,(R (R Z5026 u56 56) u120 120),Z883,Z883⟩,⟨Z1770,(R Z5462 u124 124),Z1770,Z1770⟩,⟨(R (R Z2766 u118 118) u125 125),Z6860,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4498 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1058,Z5144,Z1058,Z1058⟩,⟨(R u7 Z1981 7),(R (R Z5658 u100 100) u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3317,(R Z7031 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z470,(R (R Z4781 u56 56) u120 120),Z470,Z470⟩,⟨Z1220,(R Z5254 u100 100),Z1220,Z1220⟩,⟨(R (R Z2183 u110 110) u122 122),Z5764,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3519,(R Z7265 u75 75),Z3519,Z3519⟩⟩,⟨⟨Z653,Z4917,Z653,Z653⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5357 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2438,Z6718,Z2438,Z2438⟩,⟨Z3722,Z7489,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4102 u115 115),(R Z7732 u52 52),(R u1 Z38 1)⟩,⟨Z935,(R Z5052 u124 124),Z935,Z935⟩,⟨Z1825,Z5484,Z1825,Z1825⟩,⟨(R u63 Z2843 63),Z6887,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4638 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1095,(R Z5172 u112 112),Z1095,Z1095⟩,⟨(R u71 Z2019 71),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3372,Z7094,Z3372,Z3372⟩⟩,⟨⟨Z512,(R (R Z4810 u56 56) u120 120),Z512,Z512⟩,⟨(R u28 Z1289 28),(R Z5275 u124 124),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R Z2237 u75 75),Z5790,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3570,(R (R Z7289 u44 44) u75 75),Z3570,Z3570⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4935 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1574 u32 32),(R Z5380 u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2509 57),(R Z6748 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3780,(R Z7561 u44 44),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4243 u56 56) u120 120),Z7820,Z162⟩,⟨(R u28 Z975 28),Z5077,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1903,(R Z5522 u100 100),Z1903,Z1903⟩,⟨(R u121 Z2957 121),(R Z6909 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4714 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z5200,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5712 u115 115),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3424,(R Z7165 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z583,Z4859,Z583,Z583⟩,⟨(R u28 Z1349 28),(R (R Z5296 u112 112) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2313,(R (R Z5821 u112 112) u124 124),Z2313,Z2313⟩,⟨Z3620,Z7367,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z740 71),Z4957,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1680,(R (R Z5401 u112 112) u124 124),Z1680,Z1680⟩,⟨(R Z2582 u52 52),Z6787,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3835,Z7607,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z268,Z4330,(R Z7843 u44 44),Z268⟩,⟨Z1015,Z5104,Z1015,Z1015⟩,⟨Z1936,(R Z5559 u112 112),Z1936,Z1936⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6965,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4753,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R (R Z5219 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R Z5738 u115 115),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3469,(R (R Z7200 u52 52) u75 75),Z3469,Z3469⟩⟩,⟨⟨Z625,(R (R Z4887 u112 112) u124 124),Z625,Z625⟩,⟨(R u28 Z1408 28),Z5321,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u62 Z2362 62),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3674,Z7428,Z3674,Z3674⟩⟩,⟨⟨(R u96 Z790 96),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1726,(R (R Z5428 u56 56) u120 120),Z1726,Z1726⟩,⟨(R (R (R Z2714 u115 115) u120 120) u124 124),Z6811,(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R (R Z2714 u115 115) u120 120) u124 124)⟩,⟨Z3876,Z7637,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4042 u124 124),Z7712,(R u1 Z13 1)⟩,⟨Z901,Z5032,Z901,Z901⟩,⟨Z1787,Z5467,Z1787,Z1787⟩,⟨(R Z2771 u125 125),Z6869,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4506 u100 100) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1073 u69 69),Z5151,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1990 7),(R Z5663 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,(R Z7038 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z478,Z4789,Z478,Z478⟩,⟨Z1235,Z5260,Z1235,Z1235⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5769 u112 112) u115 115),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3528,(R Z7272 u75 75),Z3528,Z3528⟩⟩,⟨⟨Z659,Z4922,Z659,Z659⟩,⟨(R u62 Z1507 62),Z5365,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6726,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3739,Z7500,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4130,(R Z7789 u52 52),(R u1 Z42 1)⟩,⟨Z942,Z5059,Z942,Z942⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5490 u112 112),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6892,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4665 u112 112) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1101,(R (R Z5176 u112 112) u124 124),Z1101,Z1101⟩,⟨Z2030,(R (R (R Z5691 u100 100) u112 112) u124 124),Z2030,Z2030⟩,⟨Z3378,Z7127,Z3378,Z3378⟩⟩,⟨⟨Z519,(R Z4839 u100 100),Z519,Z519⟩,⟨(R u28 Z1302 28),(R (R Z5282 u56 56) u120 120),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2241 u75 75),(R (R Z5800 u112 112) u124 124),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3585,Z7301,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z710 7),Z4941,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1584 96),(R Z5385 u115 115),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 Z2521 57),(R Z6758 u75 75),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3786,(R Z7566 u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z166,Z4258,Z7824,Z166⟩,⟨Z982,Z5082,Z982,Z982⟩,⟨Z1911,(R (R (R Z5529 u56 56) u100 100) u120 120),Z1911,Z1911⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6919,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4734,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),Z5204,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R (R Z5722 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3430,(R Z7170 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R Z4863 u115 115),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨Z1385,(R Z5303 u115 115),Z1385,Z1385⟩,⟨(R Z2320 u61 61),(R Z5828 u115 115),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3644,(R Z7384 u44 44),Z3644,Z3644⟩⟩,⟨⟨Z758,(R Z4964 u124 124),Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5406 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2589,(R Z6791 u52 52),Z2589,Z2589⟩,⟨Z3854,(R Z7616 u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4358 u56 56) u120 120),(R (R Z7849 u44 44) u52 52),Z287⟩,⟨(R Z1020 u92 92),(R Z5127 u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1949,(R (R (R Z5569 u56 56) u112 112) u120 120),Z1949,Z1949⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z6978 u44 44),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨Z440,(R Z4761 u112 112),Z440,Z440⟩,⟨Z1177,Z5225,Z1177,Z1177⟩,⟨Z2131,(R Z5743 u115 115),Z2131,Z2131⟩,⟨Z3473,(R Z7221 u75 75),Z3473,Z3473⟩⟩,⟨⟨Z631,(R (R (R Z4895 u56 56) u115 115) u120 120),Z631,Z631⟩,⟨(R (R u28 Z1415 28) u32 32),Z5329,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u62 Z2368 62),(R (R (R Z5860 u56 56) u120 120) u124 124),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3689,(R Z7464 u44 44),Z3689,Z3689⟩⟩,⟨⟨(R u96 Z801 96),Z5006,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1732,(R (R Z5447 u100 100) u112 112),Z1732,Z1732⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z6816 u52 52),(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,⟨Z3880,Z7667,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4055,(R Z7721 u52 52),(R u1 Z17 1)⟩,⟨(R (R Z911 u66 66) u81 81),(R (R Z5037 u112 112) u115 115),(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨Z1802,Z5473,Z1802,Z1802⟩,⟨(R u62 Z2789 62),(R Z6878 u44 44),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4578 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1077,Z5159,Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3327,Z7055,Z3327,Z3327⟩⟩,⟨⟨(R Z487 u66 66),(R (R Z4796 u56 56) u120 120),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u121 Z1265 121),(R (R Z5265 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2210 u44 44),Z5775,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3546,(R Z7278 u75 75),Z3546,Z3546⟩⟩,⟨⟨Z677,Z4927,Z677,Z677⟩,⟨(R u62 Z1519 62),(R Z5371 u124 124),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2458,Z6732,Z2458,Z2458⟩,⟨Z3758,(R Z7518 u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4154,(R Z7799 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z966 u81 81) u115 115),Z5065,(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,⟨Z1893,Z5495,Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z6896,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4682 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,(R Z5188 u124 124),Z1108,Z1108⟩,⟨Z2041,(R (R (R (R Z5699 u56 56) u100 100) u115 115) u120 120),Z2041,Z2041⟩,⟨Z3386,Z7145,Z3386,Z3386⟩⟩,⟨⟨(R u28 Z549 28),(R Z4843 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5287 u115 115),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R (R Z5808 u56 56) u115 115) u120 120),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3594,Z7326,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z719 7),Z4946,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5390 u112 112),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 Z2541 121),(R (R Z6762 u52 52) u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3803,Z7582,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4278,(R Z7829 u44 44),(R (R Z190 u66 66) u100 100)⟩,⟨Z999,(R Z5090 u100 100),Z999,Z999⟩,⟨(R Z1921 u69 69),Z5536,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6940,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z387,Z4741,Z387,Z387⟩,⟨(R u7 Z1148 7),(R Z5210 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z5728,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3446,(R Z7179 u75 75),Z3446,Z3446⟩⟩,⟨⟨(R Z598 u92 92),(R Z4869 u112 112),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5308 u124 124),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5833 u124 124),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3651,(R Z7392 u44 44),Z3651,Z3651⟩⟩,⟨⟨Z776,(R Z4974 u115 115),Z776,Z776⟩,⟨(R u65 Z1703 65),(R Z5413 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u122 122),Z6800,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3861,(R Z7621 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4386,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1025,(R Z5132 u100 100),Z1025,Z1025⟩,⟨Z1957,(R (R (R Z5578 u56 56) u115 115) u120 120),Z1957,Z1957⟩,⟨(R u62 Z3192 62),Z7003,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z456,Z4769,Z456,Z456⟩,⟨(R Z1205 u56 56),(R Z5230 u115 115),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2157 u44 44),(R Z5748 u124 124),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3495,(R (R Z7225 u52 52) u75 75),Z3495,Z3495⟩⟩,⟨⟨Z641,Z4904,Z641,Z641⟩,⟨Z1461,Z5334,Z1461,Z1461⟩,⟨(R u63 Z2404 63),Z6005,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3708,Z7474,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z823 1),Z5012,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R (R Z5452 u100 100) u124 124),Z1746,Z1746⟩,⟨Z2731,Z6833,Z2731,Z2731⟩,⟨Z3884,Z7675,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4082,(R Z7727 u44 44),(R u65 Z32 65)⟩,⟨(R Z916 u66 66),(R (R Z5044 u56 56) u120 120),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z5478 u56 56) u120 120),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2825,(R Z6883 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R Z4602 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1086,(R Z5165 u112 112),Z1086,Z1086⟩,⟨(R u71 Z2012 71),(R (R (R Z5677 u56 56) u100 100) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3353,Z7076,Z3353,Z3353⟩⟩,⟨⟨(R Z492 u66 66),Z4802,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u121 Z1277 121),(R Z5270 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2221,(R (R Z5781 u115 115) u124 124),Z2221,Z2221⟩,⟨Z3564,(R (R Z7285 u52 52) u75 75),Z3564,Z3564⟩⟩,⟨⟨Z683,Z4931,Z683,Z683⟩,⟨(R u63 Z1566 63),Z5376,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6743,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3763,(R Z7553 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4198,(R Z7810 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z970,(R Z5071 u124 124),Z970,Z970⟩,⟨Z1898,(R (R Z5503 u56 56) u120 120),Z1898,Z1898⟩,⟨(R u57 Z2947 57),Z6900,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4687 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5196 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2053 u56 56),(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3413,Z7153,Z3413,Z3413⟩⟩,⟨⟨Z557,Z4851,Z557,Z557⟩,⟨Z1341,(R Z5292 u112 112),Z1341,Z1341⟩,⟨Z2295,(R (R (R Z5814 u56 56) u120 120) u124 124),Z2295,Z2295⟩,⟨Z3609,(R Z7341 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z725 7),Z4952,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R Z5395 u124 124),Z1659,Z1659⟩,⟨Z2566,Z6774,Z2566,Z2566⟩,⟨Z3811,(R Z7601 u44 44),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4303 u56 56) u120 120),(R Z7835 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1006,Z5096,Z1006,Z1006⟩,⟨Z1925,(R Z5544 u112 112),Z1925,Z1925⟩,⟨(R u57 Z3021 57),Z6947,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4748 u56 56) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1163 71),Z5214,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R (R Z5733 u112 112) u115 115),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3452,(R Z7196 u75 75),Z3452,Z3452⟩⟩,⟨⟨Z609,Z4877,Z609,Z609⟩,⟨(R u28 Z1398 28),Z5317,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2354 62),(R (R (R (R Z5844 u56 56) u112 112) u115 115) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3663,Z7405,Z3663,Z3663⟩⟩,⟨⟨(R Z783 u32 32),(R Z4992 u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1715,Z5421,Z1715,Z1715⟩,⟨(R Z2634 u52 52),(R Z6804 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3868,(R (R Z7628 u44 44) u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4474 u100 100),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1047,Z5138,Z1047,Z1047⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5653 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7023 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z464,Z4774,Z464,Z464⟩,⟨Z1209,(R Z5247 u100 100),Z1209,Z1209⟩,⟨(R Z2162 u44 44),Z5757,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3503,(R Z7259 u75 75),Z3503,Z3503⟩⟩,⟨⟨(R Z649 u69 69),Z4911,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1484,(R Z5353 u100 100),Z1484,Z1484⟩,⟨(R u63 Z2411 63),Z6713,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3715,(R Z7483 u44 44),Z3715,Z3715⟩⟩,⟨⟨Z871,(R Z5016 u115 115),Z871,Z871⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z5457 u112 112),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R Z2744 u61 61),(R Z6854 u52 52),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3982,(R Z7680 u52 52),Z3982,Z3982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4018,(R Z7687 u52 52),(R u1 Z6 1)⟩,⟨Z885,(R Z5027 u124 124),Z885,Z885⟩,⟨Z1773,Z5464,Z1773,Z1773⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6861 u52 52),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4501 u56 56) u100 100) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1064,(R (R Z5145 u56 56) u120 120),Z1064,Z1064⟩,⟨(R u7 Z1984 7),(R Z5659 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3318,(R (R Z7032 u44 44) u52 52),Z3318,Z3318⟩⟩,⟨⟨Z472,(R Z4782 u124 124),Z472,Z472⟩,⟨(R u96 Z1222 96),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5765 u56 56) u120 120),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3521,(R Z7266 u75 75),Z3521,Z3521⟩⟩,⟨⟨Z654,(R (R Z4918 u56 56) u120 120),Z654,Z654⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5360 u56 56) u100 100) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2440,Z6723,Z2440,Z2440⟩,⟨Z3733,Z7495,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4110 u56 56) u120 120),Z7776,(R u1 Z39 1)⟩,⟨Z938,(R (R (R Z5054 u56 56) u120 120) u124 124),Z938,Z938⟩,⟨Z1831,(R (R Z5485 u56 56) u120 120),Z1831,Z1831⟩,⟨(R (R (R Z2872 u115 115) u120 120) u127 127),Z6888,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z2872 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4639 u56 56) u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1098,(R (R Z5173 u112 112) u115 115),Z1098,Z1098⟩,⟨(R u71 Z2021 71),(R (R Z5685 u100 100) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3373,Z7101,Z3373,Z3373⟩⟩,⟨⟨Z514,(R Z4811 u124 124),Z514,Z514⟩,⟨(R u28 Z1291 28),Z5277,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2238 u75 75),(R (R Z5793 u56 56) u120 120),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3581,(R (R Z7290 u52 52) u75 75),Z3581,Z3581⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4937,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u96 Z1580 96),Z5382,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u57 Z2512 57),(R Z6749 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3782,(R (R Z7562 u44 44) u52 52),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z163,(R Z4246 u124 124),(R Z7821 u52 52),Z163⟩,⟨Z976,Z5078,Z976,Z976⟩,⟨Z1905,(R Z5524 u100 100),Z1905,Z1905⟩,⟨(R u121 Z2961 121),(R Z6911 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4721 u56 56) u120 120) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z5201 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z5713,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3425,(R Z7167 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z585,Z4860,Z585,Z585⟩,⟨(R u28 Z1350 28),Z5299,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2316 u61 61),Z5824,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3627,Z7371,Z3627,Z3627⟩⟩,⟨⟨(R u71 Z745 71),Z4958,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R Z5403 u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u52 52),Z6788,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3837,Z7612,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z269,Z4334,(R (R Z7844 u44 44) u52 52),Z269⟩,⟨(R Z1017 u92 92),Z5109,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1937,(R (R Z5563 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u57 Z3032 57),Z6966,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4756 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R Z5220 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z5739,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3470,(R Z7203 u75 75),Z3470,Z3470⟩⟩,⟨⟨Z626,Z4890,Z626,Z626⟩,⟨(R u28 Z1409 28),(R (R Z5324 u56 56) u120 120),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 Z2364 62),(R (R (R Z5854 u56 56) u115 115) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3675,Z7438,Z3675,Z3675⟩⟩,⟨⟨Z795,Z5002,Z795,Z795⟩,⟨Z1727,(R Z5443 u100 100),Z1727,Z1727⟩,⟨(R (R (R Z2715 u100 100) u115 115) u120 120),Z6812,(R (R (R Z2715 u100 100) u115 115) u120 120),(R (R (R Z2715 u100 100) u115 115) u120 120)⟩,⟨Z3877,(R Z7639 u44 44),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4050,(R Z7714 u44 44),(R u1 Z14 1)⟩,⟨Z903,(R (R Z5033 u56 56) u120 120),Z903,Z903⟩,⟨Z1788,(R Z5468 u115 115),Z1788,Z1788⟩,⟨(R u62 Z2777 62),(R Z6872 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4541 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1074 u69 69) u81 81),Z5153,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u7 Z1992 7),(R Z5664 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3323,(R Z7047 u75 75),Z3323,Z3323⟩⟩,⟨⟨Z479,Z4791,Z479,Z479⟩,⟨(R u57 Z1239 57),(R Z5261 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R Z5770 u112 112),Z2189,Z2189⟩,⟨Z3531,(R Z7273 u75 75),Z3531,Z3531⟩⟩,⟨⟨Z663,Z4923,Z663,Z663⟩,⟨(R u62 Z1509 62),(R Z5366 u112 112),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6727 u44 44),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3741,Z7506,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4134,(R (R Z7792 u44 44) u52 52),(R u1 Z43 1)⟩,⟨Z943,(R Z5061 u100 100),Z943,Z943⟩,⟨Z1871,(R (R (R Z5491 u56 56) u112 112) u120 120),Z1871,Z1871⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),Z6893,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4666 u112 112) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1102,(R (R Z5180 u56 56) u120 120),Z1102,Z1102⟩,⟨Z2031,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2031,Z2031⟩,⟨Z3382,Z7139,Z3382,Z3382⟩⟩,⟨⟨Z546,(R Z4840 u100 100),Z546,Z546⟩,⟨Z1305,(R Z5283 u124 124),Z1305,Z1305⟩,⟨Z2272,Z5803,Z2272,Z2272⟩,⟨Z3586,Z7304,Z3586,Z3586⟩⟩,⟨⟨(R u7 Z713 7),Z4942,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1585 96),Z5386,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u57 Z2524 57),(R Z6759 u75 75),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3787,Z7572,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z184,Z4259,(R Z7825 u52 52),Z184⟩,⟨(R u28 Z984 28),(R (R Z5085 u56 56) u120 120),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1914,(R (R Z5530 u100 100) u124 124),Z1914,Z1914⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6926,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4735,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),(R (R Z5205 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R Z5723 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3441,(R Z7172 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z4865 u56 56) u120 120),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R (R Z5304 u56 56) u115 115) u120 120),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2336,(R (R (R Z5829 u56 56) u115 115) u120 120),Z2336,Z2336⟩,⟨Z3645,Z7385,Z3645,Z3645⟩⟩,⟨⟨Z762,Z4969,Z762,Z762⟩,⟨(R u65 Z1698 65),(R (R (R Z5409 u56 56) u115 115) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z6794,Z2602,Z2602⟩,⟨Z3858,Z7618,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4359 u56 56) u120 120),(R Z7850 u44 44),Z288⟩,⟨(R Z1021 u92 92),(R Z5128 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1950,(R (R Z5570 u112 112) u124 124),Z1950,Z1950⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6986,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z450,(R (R Z4765 u56 56) u120 120),Z450,Z450⟩,⟨Z1182,Z5226,Z1182,Z1182⟩,⟨Z2136,(R (R (R Z5744 u56 56) u115 115) u120 120),Z2136,Z2136⟩,⟨Z3489,(R Z7222 u75 75),Z3489,Z3489⟩⟩,⟨⟨Z632,(R (R Z4898 u56 56) u120 120),Z632,Z632⟩,⟨(R (R u28 Z1419 28) u32 32),Z5330,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2401,(R (R (R Z5863 u56 56) u115 115) u120 120),Z2401,Z2401⟩,⟨Z3690,(R Z7466 u52 52),Z3690,Z3690⟩⟩,⟨⟨(R Z806 u112 112),Z5008,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1735,(R Z5448 u100 100),Z1735,Z1735⟩,⟨Z2719,Z6817,Z2719,Z2719⟩,⟨Z3881,(R Z7671 u52 52),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4058,Z7722,(R u1 Z18 1)⟩,⟨(R (R Z913 u66 66) u81 81),(R Z5038 u112 112),(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨(R Z1813 u100 100),(R Z5474 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u62 Z2790 62),(R (R Z6879 u44 44) u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4582 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,Z5161,Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R Z5670 u100 100) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3328,Z7062,Z3328,Z3328⟩⟩,⟨⟨(R Z488 u66 66),(R Z4797 u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u121 Z1268 121),(R Z5266 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u44 44),(R (R Z5776 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3547,(R (R Z7279 u44 44) u75 75),Z3547,Z3547⟩⟩,⟨⟨Z678,Z4928,Z678,Z678⟩,⟨(R u62 Z1520 62),Z5373,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2463,Z6733,Z2463,Z2463⟩,⟨Z3759,(R Z7520 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4170 u115 115),(R Z7801 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z967 u81 81) u115 115),(R Z5066 u112 112),(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨Z1894,(R (R Z5496 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u57 Z2941 57),(R Z6897 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4683 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,(R (R (R Z5190 u56 56) u120 120) u124 124),Z1114,Z1114⟩,⟨Z2045,(R (R (R Z5700 u100 100) u115 115) u124 124),Z2045,Z2045⟩,⟨Z3388,Z7146,Z3388,Z3388⟩⟩,⟨⟨Z551,(R Z4845 u100 100),Z551,Z551⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5288,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5809 u115 115) u124 124),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3596,Z7327,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),(R Z4947 u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5391,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 Z2550 121),Z6764,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3805,(R Z7584 u44 44),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4282,(R Z7830 u52 52),(R (R Z191 u66 66) u100 100)⟩,⟨Z1000,Z5091,Z1000,Z1000⟩,⟨(R Z1922 u69 69),(R (R Z5539 u56 56) u120 120),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z3018,Z6941,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),Z4743,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),Z5211,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),(R (R Z5729 u56 56) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3447,(R Z7182 u75 75),Z3447,Z3447⟩⟩,⟨⟨Z599,(R (R Z4873 u56 56) u120 120),Z599,Z599⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R (R Z5310 u56 56) u120 120) u124 124),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z5835 u56 56) u120 120) u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3654,(R (R Z7393 u44 44) u52 52),Z3654,Z3654⟩⟩,⟨⟨(R Z779 u32 32),Z4975,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1704 65),(R (R (R Z5415 u56 56) u120 120) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6801,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3862,Z7622,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4398,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1028,(R Z5134 u100 100),Z1028,Z1028⟩,⟨Z1963,(R (R Z5581 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u62 Z3193 62),Z7017,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z459,Z4770,Z459,Z459⟩,⟨(R (R Z1206 u32 32) u56 56),Z5231,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R Z2159 u44 44),(R (R (R Z5750 u56 56) u120 120) u124 124),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3498,(R Z7227 u75 75),Z3498,Z3498⟩⟩,⟨⟨Z644,Z4906,Z644,Z644⟩,⟨(R Z1469 u61 61),(R (R Z5337 u56 56) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2407 63),Z6269,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3710,(R Z7479 u44 44),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z825 1),Z5013,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1755,Z5454,Z1755,Z1755⟩,⟨Z2735,(R Z6835 u44 44),Z2735,Z2735⟩,⟨Z3885,(R Z7676 u52 52),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4086,(R (R Z7728 u44 44) u52 52),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z917,(R Z5045 u124 124),Z917,Z917⟩,⟨(R Z1817 u115 115),(R Z5479 u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u63 Z2836 63),(R Z6884 u75 75),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4610 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,Z5166,Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R (R Z5678 u100 100) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3355,(R Z7078 u44 44),Z3355,Z3355⟩⟩,⟨⟨Z499,(R Z4806 u112 112),Z499,Z499⟩,⟨(R u121 Z1280 121),Z5271,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R (R Z5783 u56 56) u120 120),Z2223,Z2223⟩,⟨Z3566,(R Z7286 u75 75),Z3566,Z3566⟩⟩,⟨⟨Z689,(R Z4932 u115 115),Z689,Z689⟩,⟨(R u63 Z1568 63),(R Z5377 u115 115),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2478 u64 64),(R Z6744 u44 44),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3775,(R Z7557 u44 44),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z141,Z4214,(R (R Z7813 u44 44) u52 52),Z141⟩,⟨Z971,Z5073,Z971,Z971⟩,⟨Z1899,(R Z5504 u124 124),Z1899,Z1899⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6903 u75 75),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4698 u56 56) u115 115) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5197,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2055 u56 56),Z5709,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3415,(R Z7156 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u28 Z558 28),(R Z4852 u112 112),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1344 28),(R (R Z5293 u112 112) u115 115),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2304,(R (R Z5818 u112 112) u115 115),Z2304,Z2304⟩,⟨Z3610,Z7347,Z3610,Z3610⟩⟩,⟨⟨Z728,(R Z4954 u100 100),Z728,Z728⟩,⟨(R u1 Z1663 1),(R Z5397 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2570,(R Z6777 u52 52),Z2570,Z2570⟩,⟨Z3823,(R Z7603 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4306 u124 124),(R (R Z7838 u44 44) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1008,Z5098,Z1008,Z1008⟩,⟨Z1928,(R (R Z5548 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u57 Z3022 57),Z6951,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4749 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1165 71),(R Z5215 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R Z5734 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3454,(R Z7197 u75 75),Z3454,Z3454⟩⟩,⟨⟨Z620,(R (R Z4880 u56 56) u120 120),Z620,Z620⟩,⟨(R u28 Z1402 28),Z5318,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u62 Z2356 62),(R (R (R Z5845 u112 112) u115 115) u124 124),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3665,(R Z7407 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R Z784 u32 32),(R Z4994 u100 100),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1717,Z5422,Z1717,Z1717⟩,⟨(R Z2635 u52 52),Z6805,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3873,(R Z7629 u44 44),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4478 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1049,Z5140,Z1049,Z1049⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5654 u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7027 u44 44),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z466,Z4776,Z466,Z466⟩,⟨(R u96 Z1210 96),(R Z5250 u100 100),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2164,(R (R Z5758 u56 56) u120 120),Z2164,Z2164⟩,⟨Z3505,(R (R Z7261 u44 44) u75 75),Z3505,Z3505⟩⟩,⟨⟨(R Z650 u69 69),Z4912,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1485,(R Z5354 u100 100),Z1485,Z1485⟩,⟨(R u63 Z2413 63),(R Z6714 u75 75),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3716,(R (R Z7484 u44 44) u52 52),Z3716,Z3716⟩⟩,⟨⟨Z877,Z5017,Z877,Z877⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z5459 u115 115),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2758,Z6857,Z2758,Z2758⟩,⟨Z3986,(R Z7682 u44 44),Z3986,Z3986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4026,Z7699,(R u1 Z7 1)⟩,⟨Z887,(R Z5029 u112 112),Z887,Z887⟩,⟨Z1777,Z5465,Z1777,Z1777⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6865 u44 44),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1070 u69 69) u81 81),Z5149,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u7 Z1986 7),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3319,(R Z7034 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z473,Z4784,Z473,Z473⟩,⟨(R u96 Z1225 96),(R (R Z5256 u100 100) u124 124),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R Z2186 u122 122),(R Z5766 u124 124),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3522,(R Z7267 u75 75),Z3522,Z3522⟩⟩,⟨⟨Z655,(R Z4919 u124 124),Z655,Z655⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5361 u100 100) u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6724,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3735,(R Z7497 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4114 u124 124),(R Z7780 u52 52),(R u1 Z40 1)⟩,⟨Z940,Z5057,Z940,Z940⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5486 u124 124),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R (R Z2873 u115 115) u120 120) u127 127),Z6889,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z2873 u115 115) u120 120) u127 127)⟩⟩,⟨⟨Z334,(R Z4642 u124 124),Z334,Z334⟩,⟨Z1099,(R Z5174 u112 112),Z1099,Z1099⟩,⟨(R u71 Z2022 71),(R (R Z5687 u100 100) u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3375,Z7106,Z3375,Z3375⟩⟩,⟨⟨Z515,(R (R Z4823 u56 56) u120 120),Z515,Z515⟩,⟨(R u28 Z1299 28),(R Z5278 u112 112),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2239 u75 75),(R Z5794 u124 124),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3582,(R (R Z7292 u52 52) u75 75),Z3582,Z3582⟩⟩,⟨⟨Z705,Z4938,Z705,Z705⟩,⟨(R u96 Z1581 96),(R Z5383 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 Z2515 57),(R Z6756 u75 75),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3783,(R Z7563 u44 44),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z164,Z4254,Z7822,Z164⟩,⟨(R u28 Z978 28),Z5079,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1908,(R (R Z5525 u100 100) u112 112),Z1908,Z1908⟩,⟨(R u121 Z2962 121),(R Z6912 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4722 u56 56) u120 120) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),Z5202,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z5714 u56 56) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3427,(R (R Z7168 u44 44) u52 52),Z3427,Z3427⟩⟩,⟨⟨Z587,(R Z4861 u112 112),Z587,Z587⟩,⟨Z1358,(R (R Z5300 u56 56) u120 120),Z1358,Z1358⟩,⟨(R Z2318 u61 61),(R (R Z5825 u56 56) u120 120),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3635,Z7377,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z746 71),(R Z4959 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),Z5404,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z6789 u44 44),Z2585,Z2585⟩,⟨Z3840,Z7613,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z270,Z4338,(R Z7846 u52 52),Z270⟩,⟨(R Z1018 u92 92),Z5111,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1945,(R Z5564 u124 124),Z1945,Z1945⟩,⟨(R u57 Z3034 57),(R Z6969 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4758,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R Z5223 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R (R Z5740 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3471,(R Z7204 u75 75),Z3471,Z3471⟩⟩,⟨⟨Z628,(R (R Z4891 u56 56) u120 120),Z628,Z628⟩,⟨(R u28 Z1410 28),(R Z5325 u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2365 62),(R (R Z5857 u56 56) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3677,Z7455,Z3677,Z3677⟩⟩,⟨⟨(R u96 Z796 96),Z5004,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1728,(R Z5444 u100 100),Z1728,Z1728⟩,⟨(R (R (R Z2716 u100 100) u115 115) u124 124),Z6813,(R (R (R Z2716 u100 100) u115 115) u124 124),(R (R (R Z2716 u100 100) u115 115) u124 124)⟩,⟨Z3878,Z7654,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4053,(R Z7716 u52 52),(R u1 Z15 1)⟩,⟨Z905,(R Z5034 u124 124),Z905,Z905⟩,⟨Z1790,Z5469,Z1790,Z1790⟩,⟨(R u62 Z2780 62),(R Z6874 u44 44),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4566,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z5154 u56 56) u120 120),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u7 Z1993 7),(R (R Z5665 u100 100) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3325,(R (R Z7049 u44 44) u75 75),Z3325,Z3325⟩⟩,⟨⟨Z482,(R Z4792 u112 112),Z482,Z482⟩,⟨(R u57 Z1242 57),Z5262,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,(R (R (R Z5771 u56 56) u112 112) u120 120),Z2204,Z2204⟩,⟨Z3534,(R Z7275 u75 75),Z3534,Z3534⟩⟩,⟨⟨Z664,(R Z4925 u100 100),Z664,Z664⟩,⟨(R u62 Z1510 62),Z5369,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6729 u52 52),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3756,(R Z7508 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4142 u100 100),(R Z7794 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z948,Z5063,Z948,Z948⟩,⟨Z1879,(R (R Z5492 u112 112) u124 124),Z1879,Z1879⟩,⟨(R (R Z2877 u115 115) u127 127),Z6894,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4667 u112 112) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,(R (R (R Z5184 u56 56) u115 115) u120 120),Z1103,Z1103⟩,⟨Z2032,(R (R Z5696 u100 100) u124 124),Z2032,Z2032⟩,⟨Z3384,(R Z7143 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z547,(R Z4841 u100 100),Z547,Z547⟩,⟨Z1313,(R Z5285 u112 112),Z1313,Z1313⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z5804 u56 56) u120 120),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3589,Z7314,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),Z4944,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1605 u127 127),(R (R Z5387 u56 56) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2525 57),(R (R Z6760 u44 44) u75 75),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3789,(R Z7574 u44 44),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4266 u100 100),(R Z7827 u44 44),(R Z188 u66 66)⟩,⟨(R u28 Z987 28),(R Z5086 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1919 u69 69),Z5534,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6933,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4736,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),(R Z5206 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),(R Z5725 u112 112),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3443,(R Z7173 u75 75),Z3443,Z3443⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z4866 u124 124),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R Z1389 u92 92),(R (R Z5305 u115 115) u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5830 u115 115) u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3647,(R Z7386 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z771,(R Z4972 u112 112),Z771,Z771⟩,⟨(R u65 Z1700 65),(R (R Z5410 u115 115) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6798,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3859,(R Z7619 u44 44),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z289,(R Z4362 u124 124),(R (R Z7851 u44 44) u52 52),Z289⟩,⟨(R Z1022 u92 92),(R Z5129 u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1951,(R (R Z5574 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u62 Z3188 62),Z6987,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z452,(R Z4766 u124 124),Z452,Z452⟩,⟨(R Z1203 u32 32),(R Z5228 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2145,(R (R Z5745 u115 115) u124 124),Z2145,Z2145⟩,⟨Z3491,(R (R Z7223 u44 44) u75 75),Z3491,Z3491⟩⟩,⟨⟨Z635,(R Z4899 u124 124),Z635,Z635⟩,⟨(R (R u28 Z1420 28) u32 32),Z5332,(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨Z2402,(R (R (R (R Z5866 u56 56) u115 115) u120 120) u124 124),Z2402,Z2402⟩,⟨Z3691,Z7468,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5009 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R Z5450 u100 100),Z1743,Z1743⟩,⟨Z2723,Z6823,Z2723,Z2723⟩,⟨Z3882,Z7673,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R Z7723 u44 44),(R u65 Z25 65)⟩,⟨(R (R Z914 u66 66) u81 81),(R (R (R Z5039 u56 56) u112 112) u120 120),(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨(R (R Z1814 u100 100) u115 115),Z5475,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u62 Z2792 62),(R Z6880 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4590,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,(R (R Z5162 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R Z5672 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3337,(R Z7064 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R Z490 u66 66),Z4799,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u121 Z1271 121),Z5268,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,(R Z5777 u124 124),Z2217,Z2217⟩,⟨Z3550,(R (R Z7281 u52 52) u75 75),Z3550,Z3550⟩⟩,⟨⟨Z679,Z4929,Z679,Z679⟩,⟨Z1553,Z5374,Z1553,Z1553⟩,⟨Z2469,Z6740,Z2469,Z2469⟩,⟨Z3760,Z7533,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4178 u56 56) u120 120),(R Z7806 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z968 u115 115),Z5069,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1895,(R Z5497 u124 124),Z1895,Z1895⟩,⟨(R u57 Z2945 57),Z6898,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4685 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1123 u94 94),Z5193,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2048,(R (R (R Z5702 u56 56) u100 100) u120 120),Z2048,Z2048⟩,⟨Z3390,Z7147,Z3390,Z3390⟩⟩,⟨⟨(R u28 Z552 28),(R (R (R Z4846 u56 56) u100 100) u120 120),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5289 u56 56) u120 120),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z5811 u56 56) u120 120),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3606,(R Z7330 u52 52),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4949 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5393,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2556 u81 81) u115 115),Z6772,(R (R Z2556 u81 81) u115 115),(R (R Z2556 u81 81) u115 115)⟩,⟨Z3806,(R Z7586 u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4301 u56 56) u120 120),(R Z7832 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1002,Z5092,Z1002,Z1002⟩,⟨(R Z1923 u69 69),(R Z5540 u124 124),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6944 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4744 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z5212,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),(R Z5730 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3449,(R Z7185 u75 75),Z3449,Z3449⟩⟩,⟨⟨Z602,(R Z4874 u124 124),Z602,Z602⟩,⟨(R u28 Z1396 28),Z5313,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2347 u125 125),(R (R (R Z5840 u56 56) u112 112) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3656,(R Z7395 u52 52),Z3656,Z3656⟩⟩,⟨⟨Z780,(R (R Z4976 u56 56) u120 120),Z780,Z780⟩,⟨Z1706,(R Z5419 u100 100),Z1706,Z1706⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6802 u44 44),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3863,(R Z7625 u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4414 u124 124),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1032,(R (R (R Z5135 u56 56) u100 100) u120 120),Z1032,Z1032⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5582 u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7018 u44 44),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z461,(R Z4772 u100 100),Z461,Z461⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5232 u56 56) u120 120),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2160 u44 44),Z5753,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3500,(R Z7232 u75 75),Z3500,Z3500⟩⟩,⟨⟨(R Z646 u69 69),(R Z4909 u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1470 u61 61),(R Z5338 u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2408,Z6469,Z2408,Z2408⟩,⟨Z3712,Z7480,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z827 1),(R Z5014 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1760 u66 66) u100 100),Z5455,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R Z2740 u61 61),(R Z6837 u52 52),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨(R Z3927 u100 100),Z7677,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4090,(R Z7729 u44 44),(R u1 Z36 1)⟩,⟨Z924,(R (R (R Z5048 u56 56) u115 115) u120 120),Z924,Z924⟩,⟨Z1819,(R Z5481 u112 112),Z1819,Z1819⟩,⟨(R u63 Z2839 63),Z6885,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4614 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1090,Z5168,Z1090,Z1090⟩,⟨(R u71 Z2016 71),(R (R Z5680 u100 100) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3357,Z7083,Z3357,Z3357⟩⟩,⟨⟨Z500,Z4807,Z500,Z500⟩,⟨(R Z1282 u81 81),Z5273,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2232,(R Z5784 u124 124),Z2232,Z2232⟩,⟨Z3568,(R (R Z7287 u44 44) u75 75),Z3568,Z3568⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4933,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u63 Z1571 63),Z5378,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6746 u52 52),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3776,Z7558,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4241 u56 56) u120 120),(R Z7817 u52 52),Z156⟩,⟨(R u28 Z972 28),Z5074,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1900,(R (R (R Z5506 u56 56) u120 120) u124 124),Z1900,Z1900⟩,⟨(R u121 Z2955 121),(R Z6905 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4702 u115 115) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5198,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z5710 u112 112),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3418,Z7158,Z3418,Z3418⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4856 u56 56) u120 120),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1346 28),(R Z5294 u112 112),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2308,(R Z5819 u112 112),Z2308,Z2308⟩,⟨Z3611,Z7348,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z733 71),Z4955,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R (R Z5398 u112 112) u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2579,Z6785,Z2579,Z2579⟩,⟨Z3830,Z7605,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z247,Z4314,(R Z7840 u52 52),Z247⟩,⟨Z1009,(R (R Z5099 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1929,(R Z5549 u124 124),Z1929,Z1929⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6955 u44 44),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4751,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z5216,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R (R (R Z5735 u56 56) u112 112) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3456,(R (R Z7198 u44 44) u75 75),Z3456,Z3456⟩⟩,⟨⟨Z621,(R Z4881 u124 124),Z621,Z621⟩,⟨(R u28 Z1403 28),Z5319,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 Z2358 62),(R (R (R Z5847 u56 56) u112 112) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3670,Z7417,Z3670,Z3670⟩⟩,⟨⟨Z785,(R (R Z4995 u100 100) u112 112),Z785,Z785⟩,⟨Z1723,(R Z5424 u112 112),Z1723,Z1723⟩,⟨(R Z2637 u52 52),Z6806,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3874,(R Z7630 u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4482 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,(R Z5141 u112 112),Z1051,Z1051⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5655 u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7028,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z467,(R Z4777 u112 112),Z467,Z467⟩,⟨(R u96 Z1213 96),(R (R Z5251 u100 100) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2166,(R Z5759 u124 124),Z2166,Z2166⟩,⟨Z3506,(R Z7262 u75 75),Z3506,Z3506⟩⟩,⟨⟨(R Z651 u69 69),(R Z4914 u112 112),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1487,(R Z5355 u100 100),Z1487,Z1487⟩,⟨(R u63 Z2415 63),Z6715,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3718,(R Z7486 u52 52),Z3718,Z3718⟩⟩,⟨⟨Z879,(R (R Z5018 u56 56) u120 120),Z879,Z879⟩,⟨Z1765,Z5460,Z1765,Z1765⟩,⟨Z2761,Z6858,Z2761,Z2761⟩,⟨Z3990,(R (R Z7683 u44 44) u52 52),Z3990,Z3990⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38823 ok38823)
