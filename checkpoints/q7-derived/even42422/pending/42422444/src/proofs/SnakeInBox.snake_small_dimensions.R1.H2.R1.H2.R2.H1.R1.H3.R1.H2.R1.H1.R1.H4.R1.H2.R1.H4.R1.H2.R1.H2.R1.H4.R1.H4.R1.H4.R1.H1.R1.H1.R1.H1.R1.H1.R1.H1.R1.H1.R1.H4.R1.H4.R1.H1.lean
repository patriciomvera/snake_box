import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s28448 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954848888546885643) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 125354795368476) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 1117021358502264918) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 675621309711040532) (lf 8523817079) (lf 8523817079))) (node (node (lf 6346382602072256233604) (lf 112159514869836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995944592) (lf 105564659515436) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241755165) (lf 792710508485935116) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 7674638250666331865110) (lf 3187075) (lf 3187075))) (node (node (lf 10256524826167014998022) (lf 1008892084880637976) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115557171377) (lf 119852807929908) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604257418583777378) (lf 1071938084302340116) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3424565) (lf 7305703376888051138596) (lf 3424565) (lf 3424565))) (node (node (lf 123705863938193) (lf 85765396955164) (lf 123705863938193) (lf 123705863938193)) (node (lf 99740291179273090748661770) (lf 9371927886321861476428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062978719843958954) (lf 1071953477465129008) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3309929) (lf 1044957171689521246) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335431) (lf 123151745089547) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 105557411659816) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098997070630109332) (lf 139652607492186) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1693419988130267224) (lf 828750302298767380) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302663) (lf 1117009264881107028) (lf 1302663) (lf 1302663)) (node (lf 104465954029718) (lf 981879282807259180) (lf 104465954029718) (lf 104465954029718)) (node (lf 140202699612367) (lf 1103500666699710496) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326223) (lf 7969903249436533407766) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 94563771711512) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 1144037459110920244) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 91268592222234) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260743) (lf 7305703377987562766374) (lf 3260743) (lf 3260743))) (node (node (lf 15235080355) (lf 9150359765465805717532) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 1008922871206690900) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 666609712409772044) (lf 1957999) (lf 1957999)) (lf 3375481))) (node (node (node (lf 1155205) (lf 1026915282100977708) (lf 1155205) (lf 1155205)) (node (lf 3154468903) (lf 1008922871206674472) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332377) (lf 9371999957110039068772) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007725) (lf 999900282278887444) (lf 1007725) (lf 1007725))) (node (node (lf 11879456909) (lf 14630838362) (lf 11879456909) (lf 11879456909)) (node (lf 12953559213) (lf 9371972904725949218860) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 1103500669920936016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375389) (lf 111063023042586) (lf 3375389) (lf 3375389))) (node (node (lf 2214846491) (lf 13690830872) (lf 2214846491) (lf 2214846491)) (node (lf 15369609349) (lf 9371900858127027437632) (lf 15369609349) (lf 15369609349)) (node (lf 9076870067985174806694) (lf 1044923083607834656) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342673) (lf 8781541985277836836906) (lf 3342673) (lf 3342673))) (node (node (lf 1368103) (lf 8043699236229295472668) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 9150593983432754987092) (lf 6375989323) (lf 6375989323)) (node (lf 1076488969238724782) (lf 828744804203675660) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3359103))) (node (node (node (lf 352267) (lf 126452897726516) (lf 352267) (lf 352267)) (node (lf 35737416622125) (lf 15704342568) (lf 35737416622125) (lf 35737416622125)) (node (lf 104576584816600607743361050) (lf 134701181370404) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544365527102) (lf 972859988789903382) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 115458788458643) (lf 15436177510) (lf 115458788458643) (lf 115458788458643)) (node (lf 17114325167) (lf 981896874993221684) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214162190496) (lf 936825697434468364) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162411) (lf 7969849211738563002400) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293663) (lf 1026940568519524376) (lf 53330676293663) (lf 53330676293663)) (node (lf 14027382921) (lf 8634031101774372962380) (lf 14027382921) (lf 14027382921)) (node (lf 109412288176133265261609034) (lf 936839991085629478) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3277151) (lf 8560226095687728234544) (lf 3277151) (lf 3277151))) (node (node (lf 10994466657705893576714) (lf 9371900838335818137628) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712209) (lf 14630469718) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 7010483400919983849484) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9060401176)))) (node (node (node (node (lf 286731) (lf 10470121500) (lf 286731) (lf 286731)) (node (lf 11068262641749675245580) (lf 128653330300956) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569875) (lf 1144050653250650198) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 7010438369321756573716) (lf 8523800663) (lf 8523800663))) (node (node (lf 647185) (lf 1026932871938015243) (lf 647185) (lf 647185)) (node (lf 1387172460461703204) (lf 8265060173910305767468) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825498701911) (lf 792714906532446228) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 909828289865531414) (lf 3514795) (lf 3514795))) (node (node (lf 10256777031044682629126) (lf 1116978477548142616) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 141300197695665) (lf 704564) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604257418583777316) (lf 747680010642702358) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3277119) (lf 8191147092427720228900) (lf 3277119) (lf 3277119))) (node (node (lf 1008894837821505680) (lf 1008892084880736284) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129206509478091) (lf 9150593979034708475980) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742797) (lf 122058139828318) (lf 7315742797) (lf 7315742797)) (node (lf 3457387) (lf 7969930293024530235454) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335443) (lf 1105960) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 426024) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 9371972933313251541088) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775456441) (lf 7674566191972782178324) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695903) (lf 125353386082390) (lf 1695903) (lf 1695903)) (node (lf 135252682260630) (lf 1116987273641639980) (lf 135252682260630) (lf 135252682260630)) (node (lf 1144037465621479582) (lf 792723702625468452) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227927) (lf 8191327228716233981974) (lf 3227927) (lf 3227927))) (node (node (lf 10478164982626875817996) (lf 119852807651352) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15235375299) (lf 15435874356) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 108860778528794) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195211) (lf 972878685722574886) (lf 3195211) (lf 3195211))) (node (node (lf 29140078370853) (lf 981870486713958428) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980237) (lf 14227783764) (lf 13758980237) (lf 13758980237)) (node (lf 69826438291503) (lf 6272559594774731063308) (lf 69826438291503) (lf 69826438291503)) (lf 3473785))) (node (node (node (lf 1105927) (lf 1053936880133685292) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 1144030862041055272) (lf 7449600047) (lf 7449600047)) (node (lf 12691792317210438565912) (lf 136354877866086) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2105589) (lf 8191246162823429537812) (lf 2105589) (lf 2105589))) (node (node (lf 14026940553) (lf 1144034161180262490) (lf 14026940553) (lf 14026940553)) (node (lf 69823350956079) (lf 9150638997438796218412) (lf 69823350956079) (lf 69823350956079)) (node (lf 141302345490649) (lf 1103509466550960216) (lf 141302345490649) (lf 141302345490649)) (node (lf 3490077) (lf 7969732118148251156512) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 1026937269984591896) (lf 2080595991) (lf 2080595991)) (node (lf 12027664488512300269574) (lf 123158187999296) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500754985) (lf 792723703497883684) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473749) (lf 909828291610361904) (lf 3473749) (lf 3473749))) (node (node (lf 10847144907794593103878) (lf 8633995046589074866204) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 9371972926716181774420) (lf 7449862223) (lf 7449862223)) (node (lf 974965) (lf 8559964867118130970636) (lf 974965) (lf 974965)) (lf 3473791))) (node (node (node (lf 1663115) (lf 1138740) (lf 1663115) (lf 1663115)) (node (lf 35737416572945) (lf 918828887084269612) (lf 35737416572945) (lf 35737416572945)) (node (lf 14899962066) (lf 16443179144) (lf 14899962066) (lf 14899962066)) (node (lf 140203773386943) (lf 7010483406417541988374) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46732801155093) (lf 1117021359777448042) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581121) (lf 13690830900) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 720657313366802452) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 7969885240535582031904) (lf 3391789) (lf 3391789))) (node (node (lf 53328528777233) (lf 1026943867054456856) (lf 53328528777233) (lf 53328528777233)) (node (lf 1908945) (lf 981896874993303628) (lf 1908945) (lf 1908945)) (node (lf 109412288176132714901618730) (lf 1071947979906990118) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3440993) (lf 909835988728627270) (lf 3440993) (lf 3440993))) (node (node (lf 11745468587) (lf 1035913683047989276) (lf 11745468587) (lf 11745468587)) (node (lf 14027448525) (lf 1035951066443415638) (lf 14027448525) (lf 14027448525)) (node (lf 2023651) (lf 7969732107153134878732) (lf 2023651) (lf 2023651)) (lf 196619)))) (node (node (node (node (lf 548899) (lf 94567328481320) (lf 548899) (lf 548899)) (node (lf 11068532859376786243596) (lf 864785690750451752) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544308438262711230546) (lf 8634103167064992415834) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2040055) (lf 101165002080276) (lf 2040055) (lf 2040055))) (node (node (lf 1187979) (lf 116557292945492) (lf 1187979) (lf 1187979)) (node (lf 12819308711) (lf 9150503889449974857772) (lf 12819308711) (lf 12819308711)) (node (lf 69825364418591) (lf 1103469879702585366) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244301) (lf 7305766419586253045782) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233367) (lf 112155286634520) (lf 48930482233367) (lf 48930482233367)) (node (lf 9445602264933595480224) (lf 1053962166686400564) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15638241445) (lf 855766401699790870) (lf 15638241445) (lf 15638241445)) (node (lf 3408193) (lf 999900283352629284) (lf 3408193) (lf 3408193))) (node (node (lf 1008911880453062800) (lf 7527046286976412385308) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129207314768067) (lf 9150611993433217990732) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315497005) (lf 1071965572093034566) (lf 7315497005) (lf 7315497005)) (node (lf 3244399) (lf 8781560015069509140550) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1409392645) (lf 94561490010123) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 1026926274868150312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777753) (lf 9150639026026098540640) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 6493992585651732906004) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214731789) (lf 1106006) (lf 2214731789) (lf 2214731789)) (node (lf 12752224426) (lf 9150566939844758159404) (lf 12752224426) (lf 12752224426)) (node (lf 1843297) (lf 1103500667773452336) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 891800691847462938) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638229) (lf 139646432870424) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369674947) (lf 16643981364) (lf 15369674947) (lf 15369674947)) (node (lf 135805726941351) (lf 738678308946083872) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342667) (lf 7453376409769309945894) (lf 3342667) (lf 3342667))) (node (node (lf 125905692565667) (lf 10469408796) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906480269) (lf 8486484175180238897236) (lf 15906480269) (lf 15906480269)) (node (lf 140203773485287) (lf 7305577262904345001996) (lf 140203773485287) (lf 140203773485287)) (lf 3219847))) (node (node (node (lf 1122439) (lf 105562176487476) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 136347495612456) (lf 16040468655) (lf 16040468655)) (node (lf 16711885013) (lf 139653681234026) (lf 16711885013) (lf 16711885013)) (node (lf 2007229) (lf 8560226080294565445652) (lf 2007229) (lf 2007229))) (node (node (lf 7674638256168252833928) (lf 15033491552) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1432213954964602910) (lf 9372062976718496792620) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 141302345490593) (lf 666609719791747084) (lf 141302345490593) (lf 141302345490593)) (node (lf 3277089) (lf 7969786161343779700768) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 1144030862041055256) (lf 6375596055) (lf 6375596055)) (node (lf 15503777987) (lf 128655746220096) (lf 15503777987) (lf 15503777987)) (node (lf 136904835916005) (lf 936838891574001700) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490135) (lf 1071957878195994672) (lf 3490135) (lf 3490135))) (node (node (lf 1035923583015338118) (lf 954848888681562140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 9150639019429028773972) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 855760899175301132) (lf 974931) (lf 974931)) (lf 85771235328024))) (node (node (node (lf 81000833945388945089052676) (lf 105562176667712) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681310224) (lf 1008900880973856812) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6241869909) (lf 134704134160464) (lf 6241869909) (lf 6241869909)) (node (lf 1148553160883421374) (lf 7969714098252183502870) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 117108525670547) (lf 17046757502) (lf 117108525670547) (lf 117108525670547)) (node (lf 1441187619047604256) (lf 981901273039798324) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772475619) (lf 792714907404861460) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 7969903254934091546656) (lf 3522861) (lf 3522861))) (node (node (lf 87046200935750735069642768) (lf 1144039658134208536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1908873) (lf 13690912844) (lf 1908873) (lf 1908873)) (node (lf 130307900137643) (lf 999892584892186666) (lf 130307900137643) (lf 130307900137643)) (node (lf 3391845) (lf 999910180299456586) (lf 3391845) (lf 3391845))) (node (node (lf 11745452195) (lf 1144000075715493916) (lf 11745452195) (lf 11745452195)) (node (lf 14027432081) (lf 1144037459110920278) (lf 14027432081) (lf 14027432081)) (node (lf 991349) (lf 7305703363693911605260) (lf 991349) (lf 991349)) (lf 139646432641035)))) (node (node (node (node (lf 1204357) (lf 112155286634507) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 1008900880973791272) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262711230484) (lf 128657491050586) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2039929) (lf 972858889278275604) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 1035944471588290644) (lf 1695889) (lf 1695889)) (node (lf 16577405095) (lf 8412670155297269645356) (lf 16577405095) (lf 16577405095)) (node (lf 140202833862875) (lf 1103472079396962336) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211535) (lf 8191210135125922136086) (lf 3211535) (lf 3211535))) (node (node (lf 10404098780955983101962) (lf 139646432772120) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1630403) (lf 1026943867054456884) (lf 1630403) (lf 1630403)) (node (lf 61029942616135) (lf 999881589775908886) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 828755801064947750) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 8412490002516081475612) (lf 11208532131) (lf 11208532131)) (node (lf 8634058123378647646346) (lf 136353133035596) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906676941) (lf 1044953869933412440) (lf 15906676941) (lf 15906676941)) (node (lf 3342703) (lf 8560226109981379395658) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074084997) (lf 954857688331354156) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 13690830888) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769431) (lf 9372063005305799114848) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854496202495295672) (lf 8560081965106489327636) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5436088337) (lf 139646433148939) (lf 5436088337) (lf 5436088337)) (node (lf 1556650) (lf 9371954890327439704108) (lf 1556650) (lf 1556650)) (node (lf 53332689952801) (lf 130854232694894) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 101166210138138) (lf 3244315) (lf 3244315))) (node (node (lf 103364831715468) (lf 954875276826345496) (lf 103364831715468) (lf 103364831715468)) (node (lf 1876181) (lf 9371864829330008408128) (lf 1876181) (lf 1876181)) (node (lf 9076870068535266394278) (lf 891800696276959264) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211601) (lf 8191327237512327004198) (lf 3211601) (lf 3211601))) (node (node (lf 1026915284114751620) (lf 105563585773596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 9371927890719907987540) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452495) (lf 8191020978444014092300) (lf 140203773452495) (lf 140203773452495)) (lf 3441021))) (node (node (node (lf 79174032212100) (lf 9060401204) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 15301640232) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 134699570757644) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826438225983) (lf 792716001010728982) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812127763) (lf 1035953267949748324) (lf 1812127763) (lf 1812127763)) (node (lf 17114341567) (lf 12885426228) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564909264) (lf 747674513084563468) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260711) (lf 909828290536620064) (lf 3260711) (lf 3260711))) (node (node (lf 12819095703) (lf 128649974693912) (lf 12819095703) (lf 12819095703)) (node (lf 1777863) (lf 954875276960628812) (lf 1777863) (lf 1777863)) (node (lf 136355080093924) (lf 792724803009511462) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359067) (lf 8191246178216592326704) (lf 3359067) (lf 3359067))) (node (node (lf 57727649128485) (lf 8486457122796149047324) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972615) (lf 9372062998708729348180) (lf 14966972615) (lf 14966972615)) (node (lf 1007667) (lf 972854491231764492) (lf 1007667) (lf 1007667)) (lf 9060122648))) (node (node (node (lf 112710479126669) (lf 1144019867529101376) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995961004) (lf 1144008871808237612) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510321741) (lf 134706147426414) (lf 6510321741) (lf 6510321741)) (node (lf 17249018081) (lf 8560054944608236683286) (lf 17249018081) (lf 17249018081))) (node (node (lf 116558232961156) (lf 85764591550488) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691389089) (lf 1053958868151468084) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442787) (lf 936830095480979476) (lf 15772442787) (lf 15772442787)) (node (lf 3260721) (lf 8781623044573571514400) (lf 3260721) (lf 3260721))) (node (node (lf 106113677910173) (lf 16643981336) (lf 106113677910173) (lf 106113677910173)) (node (lf 1044953874766020744) (lf 8486484170782192386124) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 129207851638955) (lf 936845488643768368) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539301) (lf 999913478834339920) (lf 3539301) (lf 3539301))) (node (node (lf 1417261) (lf 8412724189696705167388) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1144039658134208598) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 7453376395475658784780) (lf 2040053) (lf 2040053)) (lf 85770967089180))))) (node (node (node (node (node (lf 286725) (lf 954848892238331932) (lf 286725) (lf 286725)) (node (lf 59926672416805) (lf 9371972895929856196636) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916739) (lf 1144042956669141078) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 5903633724897170210836) (lf 8121147495) (lf 8121147495))) (node (node (lf 7526974222789667537028) (lf 981896874993221643) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557187619) (lf 7822338316140471222316) (lf 3557187619) (lf 3557187619)) (node (lf 1826911) (lf 1103500665357533196) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 7969786155846221561878) (lf 3195139) (lf 3195139))) (node (node (lf 84023517438318590189256710) (lf 1026906483658555416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115557171361) (lf 123151745466420) (lf 106115557171361) (lf 106115557171361)) (node (lf 107598678076773038304280612) (lf 82472499101718) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473717) (lf 7453277329477995986980) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454621) (lf 918820090991149084) (lf 123708011454621) (lf 123708011454621)) (node (lf 99740291233317385788735498) (lf 8412724216084984234060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071985919098699946) (lf 108864000294982) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3359083) (lf 1071978769453793374) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204363) (lf 125353654517800) (lf 1204363) (lf 1204363)) (node (lf 130304007577765) (lf 112155286732840) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775721031) (lf 9372063002007264231514) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956300009) (lf 7010483405318030360596) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1433735) (lf 1144030862645379156) (lf 1433735) (lf 1433735)) (node (lf 135252682408102) (lf 1026915279752052780) (lf 135252682408102) (lf 135252682408102)) (node (lf 140202699612319) (lf 972865488697360416) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195157) (lf 8560199059796312801302) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236557) (lf 11543085080) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 15301640244) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 93467615510554) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293511) (lf 891813892429758502) (lf 3293511) (lf 3293511))) (node (node (lf 15235113123) (lf 918820090991247388) (lf 15235113123) (lf 15235113123)) (node (lf 12249124504285601153036) (lf 1026937269984608340) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826438324327) (lf 5903624713299868942348) (lf 69826438324327) (lf 69826438324327)) (lf 3408249))) (node (node (node (lf 11074183301) (lf 1026915279751708683) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 1053958868151468072) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865689) (lf 136354743648356) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007709) (lf 1044936278552674324) (lf 1007709) (lf 1007709))) (node (node (lf 14026940557) (lf 14630469643) (lf 14026940557) (lf 14026940557)) (node (lf 12953559197) (lf 8634112148975479734316) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517664) (lf 1103503968455868496) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391773) (lf 114361557975066) (lf 3391773) (lf 3391773))) (node (node (lf 2214846487) (lf 1144026463994478616) (lf 2214846487) (lf 2214846487)) (node (lf 15369674885) (lf 12885606464) (lf 15369674885) (lf 15369674885)) (node (lf 1908841) (lf 1071944681372106784) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 8560226092389193351210) (lf 3375445) (lf 3375445))) (node (node (lf 10846892702916925472774) (lf 8265060165114212745244) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7449731147) (lf 9371954912317672259668) (lf 7449731147) (lf 7449731147)) (node (lf 1144045712696787118) (lf 7010438364923710062604) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3383707))) (node (node (node (lf 614411) (lf 126453166161972) (lf 614411) (lf 614411)) (node (lf 35737416622121) (lf 16643981352) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584825607806998102042) (lf 134701315588134) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358887647) (lf 1044917583901573142) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1220629) (lf 15704342535) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 1008918473160097844) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 1044912088491556876) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 8191210140623480274976) (lf 3195179) (lf 3195179))) (node (node (lf 35736342732825) (lf 1053962166686400536) (lf 35736342732825) (lf 35736342732825)) (node (lf 14564253833) (lf 116561923440716) (lf 14564253833) (lf 14564253833)) (node (lf 109412288176133265261609002) (lf 972868788104658982) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3318163) (lf 8191327243009885143088) (lf 3318163) (lf 3318163))) (node (node (lf 90068884478223274941366282) (lf 981870486714236956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502292496) (lf 1117012562409111638) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023669) (lf 7305631306099873546252) (lf 2023669) (lf 2023669)) (lf 123154362794008)))) (node (node (node (node (lf 548875) (lf 1116978478555529244) (lf 548875) (lf 548875)) (node (lf 11068532859376786292772) (lf 9371999917527620468764) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 981901281160872082) (lf 8634085152666482901082) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798679) (lf 7674521155976508391444) (lf 7986798679) (lf 7986798679))) (node (node (lf 385055) (lf 13690830859) (lf 385055) (lf 385055)) (node (lf 1387172460461703188) (lf 8412634126500250615852) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690001951) (lf 134702523645972) (lf 53332690001951) (lf 53332690001951)) (node (lf 3383707) (lf 936849887629803542) (lf 3383707) (lf 3383707))) (node (node (lf 86871553228934) (lf 1144000075715018776) (lf 86871553228934) (lf 86871553228934)) (node (lf 141300197630113) (lf 136347495612468) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638241507) (lf 765694409152217110) (lf 15638241507) (lf 15638241507)) (node (lf 3309887) (lf 8560081973902582349860) (lf 3309887) (lf 3309887))) (node (node (lf 1008911880453079196) (lf 1026906483658653724) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 120410282221763) (lf 9371954907919625748556) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742765) (lf 127555697967208) (lf 7315742765) (lf 7315742765)) (node (lf 3506539) (lf 8191291221909447508030) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597587) (lf 327691) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 136347495333928) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103367511432038939215151174) (lf 8634112177562782056544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956185273) (lf 7969714097152671875092) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695919) (lf 125351037157387) (lf 1695919) (lf 1695919)) (node (lf 16711688377) (lf 1144008871808516140) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 134702523777060) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277079) (lf 8560289131788860375062) (lf 3277079) (lf 3277079))) (node (node (lf 10478164980977407000588) (lf 125351036878872) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1679555) (lf 15704342580) (lf 1679555) (lf 1679555)) (node (lf 131407143526567) (lf 111059801817114) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244363) (lf 999900283486847014) (lf 3244363) (lf 3244363))) (node (node (lf 55528357437477) (lf 1008892084880834588) (lf 55528357437477) (lf 55528357437477)) (node (lf 130305886871693) (lf 1117009263874195540) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503516619794991923246) (lf 6493920523659648335884) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506553))) (node (node (node (lf 188423) (lf 11543830572) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 123151745466408) (lf 11879702699) (lf 11879702699)) (node (lf 12691900407449987498008) (lf 139653412798566) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2105581) (lf 8560181044298291658772) (lf 2105581) (lf 2105581))) (node (node (lf 11879587985) (lf 1144034160575987723) (lf 11879587985) (lf 11879587985)) (node (lf 69823350956063) (lf 9371999926323713490988) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025179297) (lf 1103512765085892696) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522845) (lf 828753601639006240) (lf 3522845) (lf 3522845))) (node (node (lf 4228112411) (lf 1053958868151468056) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 9371954901322555981888) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738601) (lf 101166076723236) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490133) (lf 936849889374634032) (lf 3490133) (lf 3490133))) (node (node (lf 11745419427) (lf 112160655638556) (lf 11745419427) (lf 11745419427)) (node (lf 14027448523) (lf 8634112170965712289876) (lf 14027448523) (lf 14027448523)) (node (lf 958563) (lf 747674506507796492) (lf 958563) (lf 958563)) (lf 3506559))) (node (node (node (lf 1155085) (lf 136348502523956) (lf 1155085) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 954857684640104492) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14899962058) (lf 134702926200894) (lf 14899962058) (lf 14899962058)) (node (lf 1153061708850118878) (lf 7305631311597431685142) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 29139004465157) (lf 16644104312) (lf 29139004465157) (lf 29139004465157)) (node (lf 35738356162593) (lf 1117004865827602484) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 738671711876317204) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 8560181050895361425440) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293661) (lf 15033171992) (lf 53330676293661) (lf 53330676293661)) (node (lf 1712265) (lf 1008918473160179788) (lf 1712265) (lf 1712265)) (node (lf 131407546245323) (lf 792727002032767018) (lf 131407546245323) (lf 131407546245323)) (node (lf 3490145) (lf 999907981276201030) (lf 3490145) (lf 3490145))) (node (node (lf 11611234467) (lf 1053928081825906716) (lf 11611234467) (lf 11611234467)) (node (lf 123709085573325) (lf 1053965465221333078) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 828753600296828940) (lf 2023635) (lf 2023635)) (lf 1138712)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3489988619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 954857684640038952) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632852) (lf 125358956118106) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 855765297221812244) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187975) (lf 981901273039798283) (lf 1187975) (lf 1187975)) (node (lf 12819308695) (lf 9371864818334892130348) (lf 12819308695) (lf 12819308695)) (node (lf 105784551419033653416149022) (lf 134702523662358) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260685) (lf 7453340372176197894166) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233365) (lf 116553870016536) (lf 48930482233365) (lf 48930482233365)) (node (lf 9445602263833815416992) (lf 14630469684) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15906676901) (lf 909809597228335126) (lf 15906676901) (lf 15906676901)) (node (lf 3440961) (lf 1071957877390688292) (lf 3440961) (lf 3440961))) (node (node (lf 1335331) (lf 7822194192156302082076) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 126457528238156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726117) (lf 999910177078231114) (lf 15906726117) (lf 15906726117)) (node (lf 3260783) (lf 8560226107782356140102) (lf 3260783) (lf 3260783)))) (node (node (node (lf 2483134469) (lf 94567328546860) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 12885426216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287348821) (lf 9371999954911015813216) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360888) (lf 828753600833699860) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3288473613) (lf 1138774) (lf 3288473613) (lf 3288473613)) (node (lf 1556668) (lf 8412724198492798189612) (lf 1556668) (lf 1556668)) (node (lf 53332690051161) (lf 1103509463866605616) (lf 53332690051161) (lf 53332690051161)) (node (lf 3424537) (lf 936836688792256538) (lf 3424537) (lf 3424537))) (node (node (lf 103914654638221) (lf 1026926274868150296) (lf 103914654638221) (lf 103914654638221)) (node (lf 1745101) (lf 17046683700) (lf 1745101) (lf 1745101)) (node (lf 131407143297191) (lf 747685508200841248) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391821) (lf 7674737338654227218470) (lf 3391821) (lf 3391821))) (node (node (lf 125905692565637) (lf 1116978477548339228) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062963875027697804) (lf 8634058127770183745620) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407411994831) (lf 7453151215494289850380) (lf 131407411994831) (lf 131407411994831)) (lf 3375485))) (node (node (node (lf 1237127) (lf 116557292929076) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 14630469672) (lf 11745452199) (lf 11745452199)) (node (lf 16711950553) (lf 9372063010803357253738) (lf 16711950553) (lf 16711950553)) (node (lf 1941693) (lf 8191327227616722354196) (lf 1941693) (lf 1941693))) (node (node (lf 1204243) (lf 15033171979) (lf 1204243) (lf 1204243)) (node (lf 1581247) (lf 918839882200645684) (lf 1581247) (lf 1581247)) (node (lf 123709622460577) (lf 675616919046504460) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326241) (lf 8560081971703559094304) (lf 3326241) (lf 3326241))) (node (node (lf 10805829783) (lf 119852807929880) (lf 10805829783) (lf 10805829783)) (node (lf 15503843527) (lf 136352327729216) (lf 15503843527) (lf 15503843527)) (node (lf 15638257893) (lf 972867688593031204) (lf 15638257893) (lf 15638257893)) (node (lf 3178841) (lf 8560145030894435418160) (lf 3178841) (lf 3178841))) (node (node (lf 26940786663461) (lf 8043735265026314502172) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 9371999948313946046548) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 891789696731136012) (lf 974899) (lf 974899)) (lf 9060024344))) (node (node (node (lf 81000834017446539126980612) (lf 12886007872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 1053936877918650412) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241869901) (lf 134704671031384) (lf 6241869901) (lf 6241869901)) (node (lf 17249067257) (lf 8191075027137100775446) (lf 17249067257) (lf 17249067257))) (node (node (lf 117108525670533) (lf 17046683659) (lf 117108525670533) (lf 117108525670533)) (node (lf 175926222913568) (lf 1008922871206674484) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 101165002981396) (lf 15504007363) (lf 15504007363)) (node (lf 3178801) (lf 7969930276531855818784) (lf 3178801) (lf 3178801))) (node (node (lf 87046201075363972919820304) (lf 15435874328) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14564335753) (lf 1117004865827684428) (lf 14564335753) (lf 14564335753)) (node (lf 131407411962059) (lf 101166882029616) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424613) (lf 1044946176573243466) (lf 3424613) (lf 3424613))) (node (node (lf 15772016811) (lf 8412697168098940895260) (lf 15772016811) (lf 15772016811)) (node (lf 123709085556881) (lf 1053967664244621398) (lf 123709085556881) (lf 123709085556881)) (node (lf 958565) (lf 7969786150348663422988) (lf 958565) (lf 958565)) (lf 774704906874748956)))) (node (node (node (node (lf 1335429) (lf 116553870016523) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 11543085096) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564368595) (lf 9150639022727563657306) (lf 14564368595) (lf 14564368595)) (node (lf 13872496543863466164312) (lf 6051252713483388846100) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302667) (lf 1053958868151468043) (lf 1302667) (lf 1302667)) (node (lf 16577405079) (lf 8634031084182186917932) (lf 16577405079) (lf 16577405079)) (node (lf 123710025195679) (lf 738678308073668640) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244303) (lf 8560145016600784257046) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 94561490010136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1663171) (lf 1053965465221333044) (lf 1663171) (lf 1663171)) (node (lf 61029942616103) (lf 1044917586049695766) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162439) (lf 7305676356389798494246) (lf 3162439) (lf 3162439))) (node (node (lf 11476967587) (lf 8486276978811053899804) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478159274122) (lf 139651667968076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676909) (lf 1071975467697684568) (lf 15906676909) (lf 15906676909)) (node (lf 3482023) (lf 8560262138778398425162) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122437) (lf 94563771711499) (lf 1122437) (lf 1122437)) (node (lf 3288719399) (lf 1117004865827602472) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348761) (lf 126459138850916) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040507) (lf 891813891221798932) (lf 1040507) (lf 1040507))) (node (node (lf 5436219409) (lf 1008926172627337306) (lf 5436219409) (lf 5436219409)) (node (lf 1581245) (lf 8634103141776224976940) (lf 1581245) (lf 1581245)) (node (lf 53332555800657) (lf 1103500669249847366) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277083) (lf 909818389160312858) (lf 3277083) (lf 3277083))) (node (node (lf 103364630315148) (lf 112155958018072) (lf 103364630315148) (lf 103364630315148)) (node (lf 1745029) (lf 954868679890862144) (lf 1745029) (lf 1745029)) (node (lf 8781695141208057757862) (lf 936836692550746144) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244369) (lf 7969786166841337839658) (lf 3244369) (lf 3244369))) (node (node (lf 125355399856260) (lf 9371810766343270563868) (lf 125355399856260) (lf 125355399856260)) (node (lf 6376005711) (lf 8412724220483030745172) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 8559955859918876213260) (lf 140203773452463) (lf 140203773452463)) (lf 3473789))) (node (node (node (lf 1138699) (lf 5771788299) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 1117018059967332392) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357961290) (lf 134700107628564) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902529118) (lf 101165136298006) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10134659219) (lf 15301927012) (lf 10134659219) (lf 10134659219)) (node (lf 1564847) (lf 1144019866924613684) (lf 1564847) (lf 1564847)) (node (lf 1013431976446263456) (lf 765688911594078220) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309863) (lf 936849888300892192) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 704536) (lf 14966579351) (lf 14966579351)) (node (lf 1908935) (lf 8043735291414593568844) (lf 1908935) (lf 1908935)) (node (lf 1925227) (lf 101166210940966) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 7969903263730184568880) (lf 3391835) (lf 3391835))) (node (node (lf 1333122667058085924) (lf 8634031075386093895708) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 16040714439) (lf 1008926169741606998) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 1044912086343434252) (lf 811091) (lf 811091)) (lf 9328558104))) (node (node (node (lf 112711552868493) (lf 1144019866924613643) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318457409680) (lf 7527136367765052981292) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510321693) (lf 666609718516678668) (lf 6510321693) (lf 6510321693)) (node (lf 17249018049) (lf 828759098526138390) (lf 17249018049) (lf 17249018049))) (node (node (lf 954848892909928580) (lf 774704900767711256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 141300197744825) (lf 14227767348) (lf 141300197744825) (lf 141300197744825)) (node (lf 8634112179769926238370) (lf 972858892500008980) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309873) (lf 828753601907441700) (lf 3309873) (lf 3309873))) (node (node (lf 123705863954589) (lf 17046683672) (lf 123705863954589) (lf 123705863954589)) (node (lf 1663051) (lf 8634058123372137234508) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690250) (lf 972874285662797872) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3457383) (lf 1044949475108126800) (lf 3457383) (lf 3457383))) (node (node (lf 26941055131685) (lf 123155772080156) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 15435874390) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 8560181039900245147660) (lf 2007269) (lf 2007269)) (lf 85771235524636))))) (node (node (node (node (node (lf 548869) (lf 1026906486007955484) (lf 548869) (lf 548869)) (node (lf 59926672416781) (lf 8634112140179386712092) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 16643981398) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 6493929535256949604372) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046280383705464964) (lf 981896878281670732) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 918828887755554860) (lf 3557187603) (lf 3557187603)) (node (lf 53332690034775) (lf 720657312494387220) (lf 53332690034775) (lf 53332690034775)) (node (lf 3252619) (lf 8191147084731138834454) (lf 3252619) (lf 3252619))) (node (node (lf 10256777027746147745798) (lf 1053928081825431576) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 106115557105825) (lf 125351037157428) (lf 106115557105825) (lf 106115557105825)) (node (lf 13134604255219359170596) (lf 720658412878430230) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3506485) (lf 7674638258362913259556) (lf 3506485) (lf 3506485))) (node (node (lf 123708011454609) (lf 954848888546983964) (lf 123708011454609) (lf 123708011454609)) (node (lf 113813212455107) (lf 8634085144969901506636) (lf 113813212455107) (lf 113813212455107)) (node (lf 1941613) (lf 114361558433872) (lf 1941613) (lf 1941613)) (node (lf 3391851) (lf 1071984267011932264) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335435) (lf 126453166161960) (lf 1335435) (lf 1335435)) (node (lf 130304007577741) (lf 5771788328) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775720983) (lf 125359358771296) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956299961) (lf 7305631310497920057364) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1695879) (lf 1144030862041055243) (lf 1695879) (lf 1695879)) (node (lf 135252682408086) (lf 1053936877918928940) (lf 135252682408086) (lf 135252682408086)) (node (lf 1144037465621479630) (lf 1103503965234642976) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227925) (lf 7969930271034297679894) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 112155286732824) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 1117018059967332404) (lf 15235342531) (lf 15235342531)) (node (lf 135805726957799) (lf 96766150443034) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342663) (lf 909828290939273254) (lf 3342663) (lf 3342663))) (node (node (lf 1017906985415508131) (lf 954848888547082268) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14027432139) (lf 1035944469373567060) (lf 14027432139) (lf 14027432139)) (node (lf 69826438324303) (lf 6051198665889813790732) (lf 69826438324303) (lf 69826438324303)) (lf 3424633))) (node (node (node (lf 1220741) (lf 1026915282369413164) (lf 1220741) (lf 1220741)) (node (lf 7449468971) (lf 14227767336) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769369) (lf 139653278580836) (lf 66526963769369) (lf 66526963769369)) (node (lf 893021) (lf 7453376399873705295892) (lf 893021) (lf 893021))) (node (node (lf 10805715081) (lf 14630871130) (lf 10805715081) (lf 10805715081)) (node (lf 12684992669) (lf 126455380754476) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738332016672) (lf 1103509466014089296) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440925) (lf 6493992592248802672672) (lf 3440925) (lf 3440925))) (node (node (lf 4228128799) (lf 116554004594712) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276964814980) (lf 119859653066816) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 66527500755045) (lf 747687707224096804) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 855785096081817648) (lf 3391829) (lf 3391829))) (node (node (lf 88859811084653856798556166) (lf 8412634117704157593628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 125358553464916) (lf 6375989319) (lf 6375989319)) (node (lf 1144045712428351662) (lf 7674521151578461880332) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3408255))) (node (node (node (lf 1155211) (lf 1105972) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 17046683688) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245066955) (lf 134701584023594) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310388959) (lf 6493974572352735019030) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 29139004497941) (lf 15704342539) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325167) (lf 1035940071326974004) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 675621317093015572) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 7453376406470775062560) (lf 3309867) (lf 3309867))) (node (node (lf 53328528777241) (lf 14630469656) (lf 53328528777241) (lf 53328528777241)) (node (lf 15637995657) (lf 9150539935839179931724) (lf 15637995657) (lf 15637995657)) (node (lf 109412288176133265261412394) (lf 999890385868931110) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3342687) (lf 891817192172601406) (lf 3342687) (lf 3342687))) (node (node (lf 10994736874783114616842) (lf 1008892084881113116) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1513254010252525584) (lf 1144034160575987798) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007267) (lf 7674566187574735667212) (lf 2007267) (lf 2007267)) (lf 125353386082328)))) (node (node (node (node (lf 286739) (lf 1144000075715018763) (lf 286739) (lf 286739)) (node (lf 11068532859376786292748) (lf 136349911810076) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1744981) (lf 123159932829786) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 8191029990041315360788) (lf 17114800375) (lf 17114800375))) (node (node (lf 647215) (lf 13691347020) (lf 647215) (lf 647215)) (node (lf 11363716796102272647188) (lf 8633995055385167888428) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701855) (lf 1103500665894404116) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178765) (lf 999900282413105174) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768341) (lf 94560953106456) (lf 18143619768341) (lf 18143619768341)) (node (lf 9445602264933595545776) (lf 139646433148980) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676963) (lf 792716006916489238) (lf 15906676963) (lf 15906676963)) (node (lf 3350935) (lf 891813892295540772) (lf 3350935) (lf 3350935))) (node (node (lf 8265006124671624773776) (lf 10469310492) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129207314784459) (lf 8634103159368411021388) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315693645) (lf 130854232850542) (lf 7315693645) (lf 7315693645)) (node (lf 3539307) (lf 8191327250706466537534) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597603) (lf 1138728) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 139646432870440) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103367511432038939215151126) (lf 126458870415456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956054201) (lf 8191075026037589147668) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7600842271574581133446) (lf 126452897726550) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16644571321) (lf 8634058105779951190060) (lf 16644571321) (lf 16644571321)) (node (lf 1144037465621381278) (lf 1103500666968145956) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293463) (lf 101165807435802) (lf 3293463) (lf 3293463))) (node (node (lf 10478164982626875768844) (lf 426008) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1745091) (lf 1117021358502264884) (lf 1745091) (lf 1745091)) (node (lf 127008828350631) (lf 118756383326234) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260747) (lf 1044936279760633894) (lf 3260747) (lf 3260747))) (node (node (lf 55528894308389) (lf 1026906483658752028) (lf 55528894308389) (lf 55528894308389)) (node (lf 15906513101) (lf 1144030862041071700) (lf 15906513101) (lf 15906513101)) (node (lf 13503584176538181550126) (lf 828743704692031500) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539321))) (node (node (node (lf 319495) (lf 11543085067) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 128649974693928) (lf 11879702695) (lf 11879702695)) (node (lf 15101272277) (lf 9372063008604333998182) (lf 15101272277) (lf 15101272277)) (node (lf 2105533) (lf 8781541973183208931348) (lf 2105533) (lf 2105533))) (node (node (lf 14027071633) (lf 1026943869403299936) (lf 14027071633) (lf 14027071633)) (node (lf 1432179870104141854) (lf 136350985551916) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 141302345490641) (lf 1103509466953613406) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211553) (lf 828759099197227040) (lf 3211553) (lf 3211553))) (node (node (lf 6375596059) (lf 14227767320) (lf 6375596059) (lf 6375596059)) (node (lf 12027736550504854511622) (lf 125357211287616) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1621353597059760168) (lf 891802895300214820) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3539285) (lf 972878686393663536) (lf 3539285) (lf 3539285))) (node (node (lf 15503515811) (lf 9150503880653881835548) (lf 15503515811) (lf 15503515811)) (node (lf 14027448519) (lf 126458065109076) (lf 14027448519) (lf 14027448519)) (node (lf 1007735) (lf 765688905285713932) (lf 1007735) (lf 1007735)) (lf 3539327))) (node (node (node (lf 42334217805837) (lf 139647037456436) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215841098488869093392) (lf 94563771777068) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698561738) (lf 134703463071814) (lf 14698561738) (lf 14698561738)) (node (lf 1153061708850118846) (lf 7453205264187376533526) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 46732801187861) (lf 16643981323) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926223028272) (lf 1144026463994478644) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772459235) (lf 747678911131074580) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 8781541979780278698016) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293657) (lf 1144037459110920216) (lf 53330676293657) (lf 53330676293657)) (node (lf 1908953) (lf 1035940071327055948) (lf 1908953) (lf 1908953)) (node (lf 131407546245291) (lf 891806193835098154) (lf 131407546245291) (lf 131407546245291)) (node (lf 3514795) (lf 1044943977549987910) (lf 3514795) (lf 3514795))) (node (node (lf 129204227498147) (lf 10469687324) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101206735) (lf 15033172054) (lf 15101206735) (lf 15101206735)) (node (lf 1859795) (lf 7305658327697637818380) (lf 1859795) (lf 1859795)) (lf 136348502523928)))) (node (node (node (node (lf 1106053) (lf 9328558120) (lf 1106053) (lf 1106053)) (node (lf 97318390292621) (lf 94563771711528) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623764) (lf 9371972930014716657754) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2089207) (lf 891794094777647124) (lf 2089207) (lf 2089207))) (node (node (lf 1302673) (lf 1008922873824018516) (lf 1302673) (lf 1302673)) (node (lf 16577454265) (lf 954857684774584364) (lf 16577454265) (lf 16577454265)) (node (lf 105785658228184424664121374) (lf 1103500666028621846) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293453) (lf 7674701301061115166742) (lf 3293453) (lf 3293453))) (node (node (lf 10330573015638421454868) (lf 119852807553048) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1597507) (lf 1117012562409111604) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 936831194992607254) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506497) (lf 8191327236412815376420) (lf 3506497) (lf 3506497))) (node (node (lf 2617548835) (lf 8043555121041219354652) (lf 2617548835) (lf 2617548835)) (node (lf 8634004080183119200394) (lf 128656551526476) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726093) (lf 972891877848842320) (lf 15906726093) (lf 15906726093)) (node (lf 3285391) (lf 8191327255104513048646) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 918828887084204043) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 954875276826345512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426882133) (lf 136354475212896) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812229816) (lf 7305703368091958116372) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5435957261) (lf 136348502523990) (lf 5435957261) (lf 5435957261)) (node (lf 12752224426) (lf 8634085127377715462188) (lf 12752224426) (lf 12752224426)) (node (lf 53332690018385) (lf 134704671424600) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490073) (lf 972865486348091418) (lf 3490073) (lf 3490073))) (node (node (lf 87971467526284) (lf 12885426200) (lf 87971467526284) (lf 87971467526284)) (node (lf 1876173) (lf 1144050653250650164) (lf 1876173) (lf 1876173)) (node (lf 135805189808295) (lf 792721504474628128) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490125) (lf 8781541983078813581350) (lf 3490125) (lf 3490125))) (node (node (lf 94569074278532) (lf 1144000075715215388) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 119860995244116) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 7674512144379207122956) (lf 140203773485263) (lf 140203773485263)) (lf 3391869))) (node (node (node (lf 1368199) (lf 116553870114827) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 1026943867054456872) (lf 12819226795) (lf 12819226795)) (node (lf 136354476007636) (lf 139654620758136) (lf 136354476007636) (lf 136354476007636)) (node (lf 140753864851644) (lf 8560262109091584475156) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1543675923) (lf 15033524320) (lf 1543675923) (lf 1543675923)) (node (lf 12953575599) (lf 981890277923356724) (lf 12953575599) (lf 12953575599)) (node (lf 141302345441441) (lf 720652915320291340) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211559) (lf 8781442900588476366880) (lf 3211559) (lf 3211559))) (node (node (lf 12819112095) (lf 123151745466392) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177349128326) (lf 139650862661696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712016103) (lf 999889286357303332) (lf 16712016103) (lf 16712016103)) (node (lf 3227993) (lf 7674737344151785357360) (lf 3227993) (lf 3227993))) (node (node (lf 57727112241189) (lf 8265096193911231774748) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972619) (lf 136353669906516) (lf 14966972619) (lf 14966972619)) (node (lf 1007715) (lf 909804095509053452) (lf 1007715) (lf 1007715)) (lf 2684551179))) (node (node (node (lf 81000834017453136398098442) (lf 12885426187) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 106114751766673) (lf 11543150636) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241869853) (lf 134705073684574) (lf 6241869853) (lf 6241869853)) (node (lf 17249067233) (lf 6493992586751244533782) (lf 17249067233) (lf 17249067233))) (node (node (lf 85771907383428) (lf 17046790270) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691421881) (lf 1026937269984591924) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 855765302188163092) (lf 15504007331) (lf 15504007331)) (node (lf 3211569) (lf 8191327234213792120864) (lf 3211569) (lf 3211569))) (node (node (lf 87046201075363972919787536) (lf 15704342552) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15638077577) (lf 1144026463994560588) (lf 15638077577) (lf 15638077577)) (node (lf 131407411962027) (lf 891809492369981488) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457381) (lf 1071967774337515594) (lf 3457381) (lf 3457381))) (node (node (lf 15771984035) (lf 8634058096983858167836) (lf 15771984035) (lf 15771984035)) (node (lf 15101206673) (lf 15301640278) (lf 15101206673) (lf 15101206673)) (node (lf 958549) (lf 1044936278015803404) (lf 958549) (lf 958549)) (lf 774704900767711243)))) (node (node (node (node (lf 1597573) (lf 9060401192) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 1116987273641295912) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916693) (lf 9371999951612480929882) (lf 14295916693) (lf 14295916693)) (node (lf 1693419988264583272) (lf 6125039689778361270292) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433739) (lf 14227767307) (lf 1433739) (lf 1433739)) (node (lf 12819161239) (lf 116559775957036) (lf 12819161239) (lf 12819161239)) (node (lf 140202833862863) (lf 134702523744288) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260687) (lf 8191246163922941165590) (lf 3260687) (lf 3260687))) (node (node (lf 10404368998033136959498) (lf 864785690750451736) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1728707) (lf 15033172020) (lf 1728707) (lf 1728707)) (node (lf 57731273252903) (lf 1071939183813967894) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 8781415882289246978086) (lf 3211591) (lf 3211591))) (node (node (lf 15235063971) (lf 8633850931400998748188) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 9372062994310682837068) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 1071978766232567902) (lf 15906480301) (lf 15906480301)) (node (lf 3391859) (lf 8560262142076933308496) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 94567328825388) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 116554004594728) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882073) (lf 128658162139236) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007723) (lf 936849887495585812) (lf 1007723) (lf 1007723))) (node (node (lf 9731940489) (lf 1026940568519524363) (lf 9731940489) (lf 9731940489)) (node (lf 1548461) (lf 125355869110316) (lf 1548461) (lf 1548461)) (node (lf 53332555800609) (lf 1103509465343000646) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293467) (lf 909820588183601178) (lf 3293467) (lf 3293467))) (node (node (lf 846764701413179532) (lf 1008918473160097816) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1876101) (lf 8634031095177303195712) (lf 1876101) (lf 1876101)) (node (lf 9076843046387410583718) (lf 972865489569775648) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260753) (lf 999900283755282474) (lf 3260753) (lf 3260753))) (node (node (lf 1026915284114751620) (lf 7822338307344378200092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 8486511196778003169364) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696983758) (lf 8781316788803793485836) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3506557))) (node (node (node (lf 106507) (lf 123154362794036) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 1144039658134208552) (lf 16040583343) (lf 16040583343)) (node (lf 104576584825608357357961242) (lf 134700241846294) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529086) (lf 855766396733440022) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161191059) (lf 15301640203) (lf 14161191059) (lf 14161191059)) (node (lf 1564831) (lf 954875276826345524) (lf 1564831) (lf 1564831)) (node (lf 1153045214564909216) (lf 792710509358350348) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3408169) (lf 999900283084193824) (lf 3408169) (lf 3408169))) (node (node (lf 14966841503) (lf 139646433148952) (lf 14966841503) (lf 14966841503)) (node (lf 1630345) (lf 8265096220299510841420) (lf 1630345) (lf 1630345)) (node (lf 61030076801099) (lf 891803994811842598) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473755) (lf 8560199074089963962416) (lf 3473755) (lf 3473755))) (node (node (lf 1333122667527872548) (lf 116558702215196) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 16040845519) (lf 1026940568519524438) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 1071933684510310412) (lf 811059) (lf 811059)) (lf 116557292929048))) (node (node (node (lf 95118293049477) (lf 954875276826345483) (lf 95118293049477) (lf 95118293049477)) (node (lf 864788446912544912) (lf 8412580083304722071596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241820749) (lf 1103463281961631756) (lf 6241820749) (lf 6241820749)) (node (lf 17248821441) (lf 7305703369191469744150) (lf 17248821441) (lf 17248821441))) (node (node (lf 116558702747780) (lf 954848888546885656) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115691323553) (lf 1117009263874179124) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 999880490264281108) (lf 1876069) (lf 1876069)) (node (lf 3326257) (lf 7969759141945038684196) (lf 3326257) (lf 3326257))) (node (node (lf 123708011454623) (lf 1144050653250650136) (lf 123708011454623) (lf 123708011454623)) (node (lf 58829979623499) (lf 119860458373196) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690218) (lf 999895883427070000) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3178857) (lf 999917876880851032) (lf 3178857) (lf 3178857))) (node (node (lf 26941055131661) (lf 9150593952646429409308) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1144040757645852758) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 8781541968785162420236) (lf 2007253) (lf 2007253)) (lf 918820090991050763))))) (node (node (node (node (node (lf 155659) (lf 10469212171) (lf 155659) (lf 155659)) (node (lf 59926403915789) (lf 126454307012636) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569923) (lf 17046683734) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 828744804740546580) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046286980775231620) (lf 1008918476045942860) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 29140480991253) (lf 8043699245025388494892) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825498701915) (lf 1103472078591655956) (lf 69825498701915) (lf 69825498701915)) (node (lf 3318163) (lf 8560081966206000955414) (lf 3318163) (lf 3318163))) (node (node (lf 10256777031044749778950) (lf 10469212184) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 106115288670369) (lf 126450683002932) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134604257418382426148) (lf 738672811387944982) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522869) (lf 7969786163542802956324) (lf 3522869) (lf 3522869))) (node (node (lf 864779649745649808) (lf 85767678656540) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 120410416455883) (lf 123158993305676) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742821) (lf 118759604944984) (lf 7315742821) (lf 7315742821)) (node (lf 3441003) (lf 7674737351848366751806) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597579) (lf 327687) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 123151745187880) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106488855) (lf 9150612004428334268512) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456473) (lf 7453205263087864905748) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1433759) (lf 119855827861590) (lf 1433759) (lf 1433759)) (node (lf 135252279607446) (lf 11543429164) (lf 135252279607446) (lf 135252279607446)) (node (lf 1008928926708908190) (lf 1103509462792863776) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162391) (lf 8560226081394077073430) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 5771788312) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 1144039658134208564) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 12349145114) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162443) (lf 936849888703545382) (lf 3162443) (lf 3162443))) (node (node (lf 1351717) (lf 85767678754844) (lf 1351717) (lf 1351717)) (node (lf 15906480331) (lf 1053958868151484500) (lf 15906480331) (lf 15906480331)) (node (lf 69826438291535) (lf 6124985642184786214924) (lf 69826438291535) (lf 69826438291535)) (lf 3449251))) (node (node (node (lf 1351813) (lf 1035922481624170540) (lf 1351813) (lf 1351813)) (node (lf 7449468967) (lf 1117009263874179112) (lf 7449468967) (lf 7449468967)) (node (lf 12691900407449987498068) (lf 128658296356966) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1711434936395595868) (lf 7674737328758622568468) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11879456905) (lf 1117012563684425818) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 128654404042796) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 1103503968992739416) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473693) (lf 828752502127362080) (lf 3473693) (lf 3473693))) (node (node (lf 6375612447) (lf 981901273039798296) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 8412724209487914467392) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 765702105733611556) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424597) (lf 891813893100847152) (lf 3424597) (lf 3424597))) (node (node (lf 10847144907794660253702) (lf 8486421093999130017820) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7449731143) (lf 9150611997831264501844) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 7969669056758351577100) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3441023))) (node (node (node (lf 1400971) (lf 425995) (lf 1400971) (lf 1400971)) (node (lf 35737416605713) (lf 864785690750517292) (lf 35737416605713) (lf 35737416605713)) (node (lf 122060489244874) (lf 134701986676784) (lf 122060489244874) (lf 122060489244874)) (node (lf 140204310257855) (lf 828750302432985110) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 46731190542357) (lf 15704612970) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325151) (lf 1053954470104891444) (lf 17114325151) (lf 17114325151)) (node (lf 7181475939) (lf 81372987473940) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 7674737335355692335136) (lf 3375405) (lf 3375405))) (node (node (lf 35736342732817) (lf 1144034160575987736) (lf 35736342732817) (lf 35736342732817)) (node (lf 1777873) (lf 9371900864724097204300) (lf 1777873) (lf 1777873)) (node (lf 109412288167125515646877738) (lf 1044926382142717990) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408225) (lf 999903583229689918) (lf 3408225) (lf 3408225))) (node (node (lf 10994736874783047434250) (lf 1026906483659030556) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1513262256791076880) (lf 1026943867054456918) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007251) (lf 7969714092754625363980) (lf 2007251) (lf 2007251)) (lf 1105944)))) (node (node (node (node (lf 548883) (lf 94560953106443) (lf 548883) (lf 548883)) (node (lf 11068532857727317475340) (lf 139648446742556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51133264076821) (lf 9150593986731289870426) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130791) (lf 8559964871516177481748) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 1117004867103031372) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461588500) (lf 112161729380396) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825364451415) (lf 1103509461987557396) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 1071957876451164182) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 3489988632) (lf 48929945346069) (lf 48929945346069)) (node (lf 9445602264933595545760) (lf 1026940568519524404) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789605) (lf 101165137199126) (lf 15369789605) (lf 15369789605)) (node (lf 3375425) (lf 936849888569327652) (lf 3375425) (lf 3375425))) (node (node (lf 1008911880453079184) (lf 774704901304713244) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 129207314800843) (lf 125358016593996) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315693613) (lf 999907978054975558) (lf 7315693613) (lf 7315693613)) (node (lf 3162479) (lf 7969903275824812474438) (lf 3162479) (lf 3162479)))) (node (node (node (lf 7158066364012550996100) (lf 139646432772107) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 954868679756480552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511405016791359471638) (lf 128657893703776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136904835801273) (lf 8560009907512451268628) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1187857) (lf 128649974693899) (lf 1187857) (lf 1187857)) (node (lf 12819341483) (lf 119858310889516) (lf 12819341483) (lf 12819341483)) (node (lf 1144036915530023070) (lf 1103509463061299236) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326231) (lf 855771894291628058) (lf 3326231) (lf 3326231))) (node (node (lf 88521223348365) (lf 136347495333912) (lf 88521223348365) (lf 88521223348365)) (node (lf 1876163) (lf 1144042956669141044) (lf 1876163) (lf 1876163)) (node (lf 135805726941383) (lf 130851011411994) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293515) (lf 1071957877524906022) (lf 3293515) (lf 3293515))) (node (node (lf 55528894341157) (lf 1035913683047710748) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027432077) (lf 8265123246295321624660) (lf 14027432077) (lf 14027432077)) (node (lf 110621361574202983892762670) (lf 7010429357724455305228) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3187075))) (node (node (node (lf 581639) (lf 11543863340) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 704552) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930389) (lf 136355146301546) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007277) (lf 7969930269934786052116) (lf 2007277) (lf 2007277))) (node (node (lf 14027202705) (lf 15033171975) (lf 14027202705) (lf 14027202705)) (node (lf 11732696719620923834398) (lf 139649520484396) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025113761) (lf 1103512766159634536) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244321) (lf 7305703374689027883040) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 1117009263874179096) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 126456722931776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361843598311464) (lf 909817293809729572) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3359063) (lf 999900284157935664) (lf 3359063) (lf 3359063))) (node (node (lf 15503581351) (lf 9371864809538799108124) (lf 15503581351) (lf 15503581351)) (node (lf 14966989007) (lf 128657088397396) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 101164465209356) (lf 974947) (lf 974947)) (lf 85770966892568))) (node (node (node (lf 80999653353768227677749252) (lf 954868683179196480) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 981879282806980652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321755) (lf 134703731507274) (lf 6510321755) (lf 6510321755)) (node (lf 1153061708849987774) (lf 7674566193072293806102) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 83418980732527781374738436) (lf 16644137080) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 175926223028256) (lf 116554004594740) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 765693309640589332) (lf 15369789603) (lf 15369789603)) (node (lf 3506477) (lf 7674755349754201849888) (lf 3506477) (lf 3506477))) (node (node (lf 87045020344130017658339344) (lf 15301640216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1777801) (lf 1053954470104973388) (lf 1777801) (lf 1777801)) (node (lf 130307900334283) (lf 972870987127914538) (lf 130307900334283) (lf 130307900334283)) (node (lf 3375461) (lf 1071965575314260038) (lf 3375461) (lf 3375461))) (node (node (lf 15772000427) (lf 1116978477548617756) (lf 15772000427) (lf 15772000427)) (node (lf 15101206733) (lf 1117015860944044118) (lf 15101206733) (lf 15101206733)) (node (lf 135256306630866) (lf 7969759128750899150860) (lf 135256306630866) (lf 135256306630866)) (lf 139647037456408)))) (node (node (node (node (lf 1138821) (lf 105562176487464) (lf 1138821) (lf 1138821)) (node (lf 130304007577771) (lf 981879282806915112) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544308438262509879316) (lf 126458467762266) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023655) (lf 936830091722440724) (lf 2023655) (lf 2023655))) (node (node (lf 1433745) (lf 1026937269984591883) (lf 1433745) (lf 1433745)) (node (lf 12416508055) (lf 8043735273822407524396) (lf 12416508055) (lf 12416508055)) (node (lf 123710025195727) (lf 1103509462121775126) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162383) (lf 7969849206241004863510) (lf 3162383) (lf 3162383))) (node (node (lf 1261056276323049492) (lf 327704) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 5033746499) (lf 1144034160575987764) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 972859992011636758) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 8560262117887677497380) (lf 3522881) (lf 3522881))) (node (node (lf 2886000675) (lf 8264916049926136627228) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478226456714) (lf 9150639015030982262860) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906726061) (lf 999917873659625560) (lf 15906726061) (lf 15906726061)) (node (lf 3309935) (lf 8560262136579375169606) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000343173) (lf 954857684640038923) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 1008918473160097832) (lf 1433647) (lf 1433647)) (node (lf 48934106603545) (lf 139653010145376) (lf 48934106603545) (lf 48934106603545)) (node (lf 9187586568371679461560) (lf 7969786154746709934100) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3288604689) (lf 139647037456470) (lf 3288604689) (lf 3288604689)) (node (lf 1540266) (lf 123156845821996) (lf 1540266) (lf 1540266)) (node (lf 53332690018337) (lf 134705745166440) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195163) (lf 999887084514967578) (lf 3195163) (lf 3195163))) (node (node (lf 103364831715476) (lf 1144019866924613656) (lf 103364831715476) (lf 103364831715476)) (node (lf 1679493) (lf 112163071557696) (lf 1679493) (lf 1679493)) (node (lf 9076870068535266394310) (lf 101165808287776) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178833) (lf 8781559997477323096102) (lf 3178833) (lf 3178833))) (node (node (lf 125355869642914) (lf 8412580074508629049372) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465227) (lf 9150566961834990714964) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485231) (lf 7969660049559096819724) (lf 140203773485231) (lf 140203773485231)) (lf 3416479))) (node (node (node (lf 1630343) (lf 116557561364532) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 15033172008) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 134704670924888) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 720658405899059222) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 1144037459715145824) (lf 1812111379) (lf 1812111379)) (node (lf 17114341567) (lf 1026926274868150324) (lf 17114341567) (lf 17114341567)) (node (lf 141302345375905) (lf 738667313829806092) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227943) (lf 891813892027105312) (lf 3227943) (lf 3227943))) (node (node (lf 14966595743) (lf 125351037157400) (lf 14966595743) (lf 14966595743)) (node (lf 1712327) (lf 9372062987713613070400) (lf 1712327) (lf 1712327)) (node (lf 16712016101) (lf 1044925282631090212) (lf 16712016101) (lf 16712016101)) (node (lf 3277145) (lf 7969885249331675054128) (lf 3277145) (lf 3277145))) (node (node (lf 57727649128487) (lf 8412670146501176623132) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040714443) (lf 139652204838996) (lf 16040714443) (lf 16040714443)) (node (lf 1007699) (lf 936825693675929612) (lf 1007699) (lf 1007699)) (lf 94567328481304))) (node (node (node (lf 95118293082253) (lf 1116998269764829248) (lf 95118293082253) (lf 95118293082253)) (node (lf 864788446912544912) (lf 1116987273641361452) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321749) (lf 134705744773224) (lf 6510321749) (lf 6510321749)) (node (lf 17249067201) (lf 828753600967917590) (lf 17249067201) (lf 17249067201))) (node (node (lf 116558702747794) (lf 1144050653854679160) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691389105) (lf 1035944469373550644) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442819) (lf 891794099207192596) (lf 15772442819) (lf 15772442819)) (node (lf 3244337) (lf 8560262115688654241824) (lf 3244337) (lf 3244337))) (node (node (lf 87046201075363972785569808) (lf 1144042956669141016) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15638143113) (lf 8265123241897275113548) (lf 15638143113) (lf 15638143113)) (node (lf 131407411765419) (lf 909823890879496240) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506533) (lf 972891881070067792) (lf 3506533) (lf 3506533))) (node (node (lf 8633859947400709554314) (lf 119857237147676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1008921229322190992) (lf 1117018059967332438) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958517) (lf 8560145011103226118156) (lf 958517) (lf 958517)) (lf 774704907143184412)))) (node (node (node (node (lf 1204359) (lf 123154362794024) (lf 1204359) (lf 1204359)) (node (lf 103915728511141) (lf 1144008871808172072) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564368533) (lf 136354072559706) (lf 14564368533) (lf 14564368533)) (node (lf 1693419988264583256) (lf 6493974571253223391252) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695883) (lf 14228217940) (lf 1695883) (lf 1695883)) (node (lf 16577257623) (lf 9150539918246993887276) (lf 16577257623) (lf 16577257623)) (node (lf 140202833862815) (lf 1103496268653133856) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293455) (lf 8560181045397803286550) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 954857684640038936) (lf 1286173) (lf 1286173)) (node (lf 1859779) (lf 1117015860944044084) (lf 1859779) (lf 1859779)) (node (lf 61029808136231) (lf 90169080578074) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 828759099599880230) (lf 3227975) (lf 3227975))) (node (node (lf 11476983971) (lf 94568469331996) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140427) (lf 981901273039814740) (lf 51132727140427) (lf 51132727140427)) (node (lf 1067481769849749676) (lf 5534689831825006821388) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3252619) (lf 8560289168072744091736) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 981879282806915083) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 981901273039798312) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 9150639028225121796196) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007707) (lf 972878684514615316) (lf 1007707) (lf 1007707))) (node (node (lf 10805715085) (lf 1053962166686400523) (lf 10805715085) (lf 10805715085)) (node (lf 1548445) (lf 9150611975841031946284) (lf 1548445) (lf 1548445)) (node (lf 53332287299617) (lf 1071967769841221706) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326235) (lf 972874282441244698) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 1053954470104891416) (lf 1302559) (lf 1302559)) (node (lf 15369674957) (lf 116561118134336) (lf 15369674957) (lf 15369674957)) (node (lf 9076870068535266164902) (lf 999887087334047776) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293521) (lf 1044936280029069354) (lf 3293521) (lf 3293521))) (node (node (lf 125355869642884) (lf 918820091662532636) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 123159530176596) (lf 5302214727) (lf 5302214727)) (node (lf 1144045712696983726) (lf 6493929530858903093260) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3539325))) (node (node (node (lf 221195) (lf 125353654517812) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 15435874344) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357895706) (lf 134700912934944) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902398014) (lf 936831191234068502) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161207443) (lf 15435874315) (lf 14161207443) (lf 14161207443)) (node (lf 2089151) (lf 112155958018100) (lf 2089151) (lf 2089151)) (node (lf 1153045214564843680) (lf 891789701160681484) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3457321) (lf 7674701306558673305632) (lf 3457321) (lf 3457321))) (node (node (lf 1318945) (lf 1008926169741606936) (lf 1318945) (lf 1318945)) (node (lf 15638077639) (lf 8486457149184428113996) (lf 15638077639) (lf 15638077639)) (node (lf 61030076604459) (lf 909818393321357350) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490139) (lf 7969930285327948841008) (lf 3490139) (lf 3490139))) (node (node (lf 1400875) (lf 9150539909450900865052) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 1053962166686400598) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 828750301761896460) (lf 679987) (lf 679987)) (lf 116557561364504))) (node (node (node (lf 112711552966797) (lf 112159246434380) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995960976) (lf 8633941012189639344172) (lf 105564995960976) (lf 105564995960976)) (node (lf 6241820701) (lf 666609718919331852) (lf 6241820701) (lf 6241820701)) (node (lf 1157564758855778496) (lf 7453277321781414592534) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1237015) (lf 85767678558232) (lf 1237015) (lf 1237015)) (node (lf 141300197744801) (lf 1144030862041055284) (lf 141300197744801) (lf 141300197744801)) (node (lf 59930430971941) (lf 1044916486538067988) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391797) (lf 828759099465662500) (lf 3391797) (lf 3391797))) (node (node (lf 106113677893777) (lf 774704900767809564) (lf 106113677893777) (lf 106113677893777)) (node (lf 99739700883462732043010058) (lf 9150566957436944203852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458493610) (lf 1044931879700856880) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3228009) (lf 1044953873154637912) (lf 3228009) (lf 3228009))) (node (node (lf 24741897609229) (lf 9371954881531346681884) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 15704342614) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 8560226075896518934540) (lf 2023543) (lf 2023543)) (lf 954848891969896476))))))
set_option maxRecDepth 524288 in
private def p28448 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19404245158bf614521cac06907290e66034839883a301540e841f780ce07da318c5f90c6110862fe842081070194041408180ca0202085c053021518ce2fc86328c6f17e431b46358bf218d2875c6750ca943a62cc8654a1cf07e40da44f789ee00ba7e7c7030ddb1e6c3764227817e01940418081030e089c2ce82c10459089e05f8065010602040c481870b3a089c7e7426b847a02dc175826aa1cb132c0c5435580ae0d52871c15709591c2e3b1870a9543122455047318e1a1cc2870c05d01660804019806e820303540868100a1bf08cc060827ea1bb00ac1a250db835a3f0286cc1530159435e0cc81baa1ab06640dc5003812a026425746e38dc6079a3cec03920051a76054879c811f1a7404750d3806a3f72823c03500a2411a868c0391fb9433e1ff8fc4a19b033c82dc3cf01591a5e82d80728d03023c3408696a1971adc38e50b1862e42c23d8c71d0e531ec439450c980ce092c056439780d20e5a826c08f209a040a863c0c121850e6e034839aa18b297c53085a314c9430e02a824d0159430604c80ab04f542fe1ee825b0b8542f61e784aea1770f7425750b9813209fa85bc25d0b8542d612b85c28d431a8404750b3812a029c13d50b18abe0e0a384c08f0d3a1e5438482cca15f1a5c04741bf837e07123cec0a70b8517863db879d0bc142b616382a8a157010c07a50a985d609c2853c4b907cd42963ca8708a147029c13f50498d521ae2341c24f0545004e009808f20921a0a372c7630dc9428606d909aa13f12e41dd8fd4a13b1cdc1f3509b80a6056c085509985f20ab284ac05301b6425284bc19b046142560a9810a8e4b1c34392505ba0b6023a849c03f043242460cd81b48d331a640474fd5811e0f9c7ea8696a11f41ec179508d818209da845c2f7055142261488310a10f18641565039814e40e20f0c06103c141ce2f89072a10b099417950838d521b3a81cc09504fd00de0288037207140060288037200141e60609078a10318bc156507f819609fa34ac6e50ec61a5283ec0c1044209da83dc7a50e2541e6110827aa0ef187483ac6470f461edc3da46df8f361b7a02cc0950142016230fc5f107fa110c238861e8d131a243a547698ed2130a839c6010c391d6e3db875a8f4b1e9c3d2469f8d3e023a838c7510eda1f2a3a2c7b70e89197e30484890cbd40fe05f903e8f831f0c3e0902ea0df0f4405644ab87ba12aa82cc0bd20b141b60cc81b4a0d702642e146e3811e412437146e18f5e1b82834c06906360e6a833c1970a3e072236bc79f0dad41960258100a0c7012c047904d0211134e06684d3031d41862fb8289205a1872347c7b10d1d417e820826c8d371a2c32f46858be21a2c81741c7811e1a6c34286d7038d41763d886e2a0ab013482a505b8d2e1ebc346505980ca00d404050578d36023a38fc79f0e3d41560cb81c4a0a704bc0c3434f862e10a41a7505192e625ec2d189748deb01bc135868f0f621bd202cc03700b1413e03483cb01591bee37d808e8d531e7c354504d8d521e7c34d46fb8d3a3fc408046878d0e1bea81fc065025e40fa353c7af0d4d412e0d68a748d771e5435d46b78f621ada38dc7af0e3541263d88698a08f02f402c46ab8d561e5436c46a38d9a1ec43514fe780d23f9a36dc6870db541163e287858f6e1e12821c0c104f506fe36d808f0d0e1a7a0dbc1b7003606fa820c08f0de61ebc34b503f807a020281ecfb10c3540ee00e802d03691a2e3e0868b0f671ecc3235039818a01627d9c6011f6540de0d085eea06b17e422885550c61187e209874b0c3e1a2634487aaa06717f432a503188f60594261502f8c023faa816c7a30dff1edc37f46818d021cdc1f2502b815612b2814c6110bf219ec1558634a04f3fa4017502582da0bba811c4c120431d143db87669fd718ec32f47018516191c7f58700a03f17c430f47478f4e1d1a3acc7590f861b0280ec60d0cd9406e06683128d6b1a2435a50198f861d6280bc18309c1405621587430e9f1f0c3a750138f4e1c02808c029005613ea807c079030204e2806c1a304ae07da805c25303ed1da63d287a70ed140263398632a00f066c15b500585660adc033819b04aa07da16bc2d70565400e0289001818e01627e8c3211fa13ffe06d80f48c7319e431c4ffd81ea00a40dd4ffb857a0ada7fcc6771fef0b0432a4ff5813202a40c44ff38e423fc63ca86aa9fdf17cc2848fed8c8e1dcc7f5c7a70f713fa60ce85ee9fcf0f541cd4fe580ae18c430783549fc70f740564fe181ba102a7efc60f0c6d3f76062819180a201620c5c191012a062a7edc4530c713f662fc86389faf17e430686349fab1ebc39b4fd384a217127e8c06907a60e4a26bc4d70ca9133626686549f9f19f432a44a980d20c6c7e744a5895202a42524fcf874a0f2c1c94fcd8c8e0bb43da87b70e213f2e2ce85e71f930b1432a4fc7858619527e2c4730c7e0df42c4845b0c8e1d643e187b29f8718fc2c4837d0ac93f062f8861d0a063efe3d187718f6e1dc27dec20b1f77191c376879b0f753ee606e81369f6f0fb41fa80ac9f6b17c4300863b0a7a15042a185a11f67187432e8fb18f423ebe3e187c09f5b17c4302843d0c3d3eae7d38fa9977e10d45f64fa7887210fc5d44fa5880610140174fa38be2187c2e982889f4311bc31f848507fe116a30dc5f10c35) (ReplayFast.packedGroup 6 0x47e604e809104f545c68b887b89c27464c2084dd19c26049c6e851f78242048c6d751f5824a379a8f9c253033e07428f8c24d23c947be0208084a3db17dc37f878f040e0a3a8f5c64923d3068c2f751e78bde068c15b51e5833207428f1c4ad23c302541fb51df819e0fda8eec0cb060e09da66ac0b3016e33528edc6070cb9476606591d782aa02b28eac0cb23a7055c05651d1849609ea7d1c2ef0e221c4c37f87a51f45473e3e087a0a39b3efc30e450789ce141a8e5c3a100e1472622c837e8d2b07f434a51c7808603e234ac06f0d2a07828e2c14901b204628e1c76b0f7947060338255015946fe38882eea09b012c82651bd808e00ba8ddc6750cd546e630b85eea36f0f1c28c834aa36b158c8d9c2c703be0ac2140c2250182021213cc281012e09e28d8d0130e2546be16982b0a35b01fc09e51ab966228a42a58b22a3530c4c86684e0a34f139428151a587f610cc209519d87f646728d1c4890cbe4686261919f8ed61f2a8cec4330cbe104c3a387c681fb19ec32a40f781fa006407b519b892e0e528ccc44f2319465e1ee85c4a32b177428351938e961ef28c8c487231f11bc261518d880210828c5c58722a146262ee8500a30f1d143b885010bb610428c2c47d0745460e2478462a30301fc09d517f891210e4261517d8f761e242b346e78f061b9a8bdc1ef1ff545ce21a9173082545e6276857aa2ef060c1875175858e0aca22fc48708bd45ce3a587ab203d45c63a38412a2df180480f50e98bf643a28b6c7a50826174480f516ba2d60a2a8a6c47b229945ae2e9901ea2d310042335167857a19528a3c471228d45963029163a03e41ee83d82eea2c306040bd80ac825703b409546f18de2083a8afc435229d45763c487baa2b70b1c177515983de15f28abc6470b9a407a8aac1ef0561454e0cd81f6a2a3018c0309148a29f41d480f514d80be01740b58128a2971e9480f514989ce159a8a3c3fd08c1002602687230e3e1b6c82b80090389451603183c30ed9450e03280bf0159450600c81b4a22705bc889806ea27f0104041513d808606ea89dc68f0e3944e60ab80cd20b544de0258429069e3fcc08451358062012c058913502021a9e353868ca26b049c0375133847a0bac16651318bf606ea897c4f10af51c2611e82eb0e1144b627885c2a21714642d550a38b26442a829c0cb2146414a895c155031d13de27c84f6a253115c253452f879e12b2294c5290a5e17ba851d03f025e00f411280fd0bfa0c12192d0a3030d0c8e19283230bdd1b8e03082430dc50c1618583050ca9449e067827ea24b0eec3b65123899e063a890c797005203d2180c3010ca9447e2ca8580a23b0afc15b50d980a6436288dc0a7030d44660a58118a19b093c0ae90cc9fc705747f151178b8a170c2788580a22b12fc1f151138d1e1b32888c1c5221f00441a5510987ba4422886c3d906a93f8e12e8fe2a21713b42c051098cd2440a883c4bf02e10bee17d8654a20b10a4084510384ba1712880d007036943fe18c8354a1fb00840da50fb8902429a87cc669095d08be01c8190845708bc329822aa1ef19a425650f58b2a1952879cfed0a0d43c628e834ca1df00a40de4295852a17ba858c511036d42be06183af010942a62cb8230a14f191c833c71705dd3ff618f831d0bdd3f960a6876c9faf19cc7eb4fdb88e61e3a7d9c7bd0ed6130202cc0db00b2042a37ac0b30066080437a47c381b6042a113c03d025e089a37ac05d0de91a5e02e8696837f01340df41c7809a071a34dc63b0d351efe05d83e48f6f0eec85347b5847a42a23d7c06321611e9e0279066869f0f041a746858c761a123cfc63b1f651e6e2fc8fe48f33010c7fe4101828604023cbc04303691e562fc8fda8ad318f42b445658c7a15922b3c63d0acd158e31e85628ac318f42b044638c7e118a22fc63f08bd116e31f845a8a0b17cc28245078be6141a08cc05f0231070e02681c280e7017403941e380c2078a08dc05f0235047602f811c8697013c1a5406f80ba01ba1c0c06307010d260278348869b013c1a641c9809a07220e2c04d0389042602581088207012c081410580960412083c04b020d0dfe031837e80e30174038407580ba01d2146c5f705190a2e2fb828a851f17dc14744158bea105220cc5f50831105e2fa8416882717d420942898bee0a220f3c06103cd0e0e03183828c3b17c430e465b8c76196a230c63f08c1117631f845c8c4317c431044118bea104232ec63b0cb9198631d866083cb01840f245098be61422280c5f30a01140e2f985028d671e9c35947738f4e1dca3c7c7b70f691cce3db87328dd31edc37446c38f6e1b0a3bfc79f0efd1d563cf87548d4b1e7c352476d8f5e42ba393c7af0f1d1c663d787268e2f1c6438b47078e321c1a378c7190de11b2e38c86ca8ed71db43b5475f8eda1d7a3a8c76d0ea11d2e3b6874a8e6b1db439a46c98eda1b223c4c79b0f111dee3cd877a8eeb1e6c3ba47838f861e0a386c70d0f311d9638687648e831c343a047638ec61e5a3c0c7630f011d863ca87608eaf1e543ab46d18f2a1b42323c7bf0c8d1ef63de86468f6b1ed432347bb8f76191a3dcc7b90c8d43b60a582430599197e31d865ea06b183c81a500d80ce4032805c067201540262fc90088c7317e431c4fdf8bf23f7a1c9c0690725021e0328086810b)) (q (ReplayFast.packedGroup 6 0x367a758d2831d6204946f15283824e04846e952818c02196a93fc38d0af549e62f582a8a4e70c5c1bf522d8f4641f637f82889a7317f492348998ee21f4e0d7858f0a11189e0508093031e49ca10fc7d3043e189c317886180aa014c153481787f610543a287670fff11dc261421f814248b404987e7031e1f4c051805500a6014400f801510c2346c6848d0508a203e440b8ce503ae07543ff8d0d1a0e09dc10f907d02792186050922d01261f9c0c787d3014a01449408d3f24f212b40288d4100ae34e402a8d330a3a014c93f801f002a114444c80f910c203a44285281a45a024c3f387d301460154028801f002a043422880f919fe33b440b81d704fe33c293fc53f0cd20aa2804c60d201149f615f8136a4e70144939527b85a60a82916c0530fa63654317862700aa0a9a89dd13b00e1365630882ab245920760dd87d98b3619523e9c7d901460284049805500a200540108d971ac649e440e86730c6240a40c78d3d0aae09fc6bd81bb1aa6074c40b87d290bb03a467d47dd87f610423ecc8290fba0f8402b8051002a00843ec837924f6155c0dd8d948fb31f6442e843b10b149ee1f0805700a20de42ab88da9b2b06b402b805300a2341c93f8d4c9ac301540288d60919b074c6bd481fa2da0a223eec7dd0fcd207605280a109591f7694087dd103a49e405280a10aae49f4318481da4f60284049818f0fba028c0288015004206ec466881d103e365469e881703a6449c6bd481f80a2354a40ec8cd002a00840dd805300a2007c40e9283103e03e4945cceb021e341a40fc0a50126014419983f71aa1207640f843b10394a0e051809300a6014400f801503a64a0c07c827f251334340878cf0a5070294051809300a20ccc13f83f71af1233600a802103764a2494292830876207c42e81ad11994a2602a80511ac54a1e02a805300a2342402a8051021e33b2942c05500a23512941c015004206ec02a8051103a216445481ad1a8949e605280a124f149ee155927aa50322c43ee8d8f80ae014c0288d971a32109c6c7527b8fba49ec7be80571ed6014c746927f884e22c293dc0a5014249ec93ec673095949ee05280a10c6a49e630684aca4ef361c0888d0ea4e749cc679805300a249d60868d0ea4e7014469b52718556063a67ec05300a2346469f810d19f9205e40f816d102d1f763ee91aca25b14f4896853ea35b01540298611054d408e17687170f9935fe0e98d7e9a770b148d64cf98dfe0a2a44ac1d71a911f76218845106ce1f72437c0a3012609fa3e7c7ff0f9d21060d481ad108121460288ce88fc7015402982df05511f760508093003e0054155818f01f234ec3f187dd112a05b443747e380a2214442e8cf90fc5214623b88510fc20fec811841090a301440b6885119f303a467c4d3b80a234ea937c4eb0a7949b600a8021037549ae02a805305b20a82934c0e9234948063289200a4cf15dc2bc8536a267051489952658bda0692931c1f724c30af4159525f832a091c0e2525d815202640c7525b8b6613c429b469586360e4a006c6150cd900060fe925b023200040068694a4b71af435d86e50d260784001806ea4b30afc32a525788b2047234ac2390d2949560a480d90211494e19485eea4a3006c07a524f84820722926c045068a107c1bc51afa0f618822ffc3d70ae60ca41ca445d8cea18142ff845d17c2126416f866e88bb0b7c30285cf0ba217fc2e98603235e2d0c5fd86750b9a17c4337866d090616842d88bff05660af415f8b09154e27b42c584750c8e1eec3d987170e0e1e2480c82890516158c22e81fb02420bca925d069076546be5fd88b3116219d491f82d9093e127433685bb0b6202b40c282bb062246bc13a81f700520734924c10b055124ae15d91ae90a7214c495890301d2275a495c0e501da2522429c92b135a039c57a47cf8f9e1f7407687d88fff214c3fc80e90ffd214e07380e510a51d663d187710a0104a63ac8128a48f0aec32a52458c2619aa7fbc67d1fed490e2738500a48317442e99210a47f1854903c2d9240d48f60aa91c0a477180430d519d88ee467291cc653027204dc01e8084a46f404c3b99189051548d6237848708b548ce162859d00fe08c2918c32f067a00ba86ec01921b948be2c781ab04ca0842916c67b0c6548ae3a7842c9c03039c700522988fe039c90a522780d211aa009c3170025470e8e184c2a44b0fbc270521b80d201942ca921aa447038c20b52218e96104290fc47d229d48761be8fa09c23388470881231b59486e1f783b2a4330a2c38387ad203d380e0718e02a42f140c8b6c7750e05217e161806522d9208e42f81a9035e208a42fc8150356217a905c4e70a0545b60c181389c0711dc2f8843f0f7a1ee43a5916c90af019401180170ff5200e1be845a8ff703e409d47df81c604ea3edc06924151f463e887fb0fb603b43ef47fb81ce039442b47d18fa21fec07488029c0338046cf81231c0548561fd84370825484e1be8566a423104c907c28b0e9b1c1c3a6520d80ca04e2905c40108d9482600b80250369481e33b866ea40b148c2f752038582019400b8067004a3fe4900d131046547fe3dd87750a0147f6118809d012209fa8fbc017004a06ea711d15d0ac53786473858b109d37466e891f71c4604946f04dd19ba23aba8fdc6890825375e09381211bad) (ReplayFast.packedGroup 6 0x46c4147537d92fe0a8a9bdc74b258d483e90792c6a6f318343354087807e021a929c32724a54a6e94d8646a6ef1eec3c4856097cf10d421f8be69517161c545456189d2168c2b052d78b16162453452d5a5aa4b5c37782bf0ff54dd62348b8d8bce195255dc2bb05a60aca546cabb0b1e16345464abb957616445c64a8b8b16162454552d5805200ac96a537381da4cca9b8d36f26e226f423c89d4a6e311ec2408b5ca6df11f423b847f13854db64ef848116c94dae21c89d0a6d305ac8535367887e4cce920933293e3180430289f0972316242c38b90a4774ab47df923aa6cb10242345363835a469a9b0c3cb07294d7e0358234a6bb1c14383874b0c8e175c20b535b8b1a1d629acc2df0c2a19ba972d2e5082d309e2fb914e902f122440b4bf797ee309a9abc48923854d5619083d307294d4e01d8378a6a340bc9a7d0670f994ca60aa82b493cb10d44f24ddd8c7a139c2c38dd39fda140a6e5c05d00be37746e9932900be017446f91f30a3e372a977c86725de23729a6c16b02c625a29a5d31b203d116e247845aa6931824247869aa68f01a418d802e926724cc4db514b8c02452a9a2c7870ee6490a9a1c67325d54b3e30292cea68300ac00e80f887e30fc4056533f82be0bba99ec5f90cf21952847d08f203d4cee21c8ba28c3f03a430f4bf98c0a2fe28a4c58722912fde2198bf6a6730ca41cd467185be185433853378346066c28a5303a6061f1a5f5c43517d54cd621a8b08a667407c973c7a30dfe1d1497353318bbe104a916d22d0c414bee31d92faa65f0b1c32e52918f1e1ee43d1901325221872996c2c724c14ca62a884eb26514cae0b5812ca327464c20b53298c1e14da993d013051d4c962d18c2ca647168c5e65321890e12245cf531f81da03a4485531d8b462ca298dc53f0f454c661fe9234a62f3ebc32f5315808e06ea989c0bb0d01436e2a590daa2e70fec8b95311803a06ea07ec5f901f94c3e053818ea39f473c80f530d89d2168c2b4530ba476186c3028b0ca613197c8cf87fea60f0fbc22984d8a2e703b43029172a60b1c1c1454fb19f62197a3e4c7890f921972981c7a520e54c0650680ed17a94bfe809828aa5fb17c42fa8afca5f71e3c3d19072a5f310cc600517d8c7a45f297bc63b0f1e1e8c91d52f5849609fa979c7a30c3524ce0b2893288331064978c74d051d4b8e2f992e2a5df17dc97152ed81da05ac71552eb8c1a19ba652c5871849328665084b5097e3292971c63d0b0e4b8a729ce2b1c9e12e472952e99652168c59952e788264b962ef828aa5c7139c8be52e18c764b7e300914ea0eb41d43104ca1994212e466352dd8c7618f459752cf8872453a000c23d00011b8e0a586e28eb315143ac52018c9e4802961c0bb04e1478e1e791e2a26f054489b52b584860b42885c3c7221540fe2cb92b481af035c81f476580661d92934c47724d1495e0a69256a52b161c92151d9849e47628c1c3ff2305117e237845ea3030afc8c051a5848607823dbc0b90f6d1ed605b87b48f5f0efc3d747a7848a1e9a1a7c04f069d1e7e2f8879ea0a700c482945078b0e141a8bcc47723490406025810085af0aec16b47958cf21e528a8c677258540762c99178a01b19cc94a47358aea4032378c67320390eae2b883ab043a1bbe96792d701090e8e8a8859311ba219c378805d00c616140308597109a06bc10786ef0e6a0e8a96dc31b07294b661cb8395064e11a296bc01b003a4b560fb92d381560e52968c64b0cd617ac23452cf812e02640fb802d07294546472915110cd35de1ee82570159353e6a781d31aed45462fb91510c7a161442687bb00ba0184376820f035220aa8a8c63d0b0a166c46e915d22a14b360d7820ea5971a247d652c9889a1362378c6f10b32222a378c8dd0b0a017403092c911161654472884d22a206bc378878ca593167444552c781d24852962c44f0c694b0e16c800ca583151c0d5858f234d4afe2a381ab0b1e4af60ed91a70ee21b7295dc029003206ea95cc2b305720af480652b789da164c28a506d807241b2927c197249d47d633a866e938311c44e04eb59ee63e142af8f3e9bb3376461e858d172937662c48587171d270623f847d138131366ec91f51d69182e30586050c123132867c48f219d40f630b84eb0a6d402e25f83e6935b1004234499989ea00ba4c5c601207a196a4bfc19f201516fe2df897f131e06b44cc497f835206ac4d645bf92fe262c0d789808b7b16f405585bea56b07bc11652b3849a0742958d04902393f5611e80bb1fa902060208080a55f10dc21d843d178106260c48ff7030d4ab62c685008eb3180c27287590c394aae23883fd08214aa6234839a9f633ec480f52a786020ab2952c4c72251444e05891129bb3049c0908dd8a547087c3f652a19f063dc42af8f3ca53f1a3c03750fd802a43f2829c127016201c281fc031024a03ba113d053207e08741134765840201ca184c4930eca1aba180c30906014a763448620a5371c1c14752998c0a407a816c61d205a0a2a82ac197037d14262c781af051e45b428442418482415294bd1cf20e54a563068630a527007c00a85fd01f11f8e30a87e2a523174c145528f8222109c3f040078e421c7c7f89057000e040a946c4e70b0e140a6bfc4eb0a29359e6bf8d668a7f1bfc147453b8a7e17a429d52838286))) (q (q (ReplayFast.packedGroup 6 0x2dde3c787c50cb52d760af8e03026d2a2615f8a8916ba4fe419a8b76981718ec31e8c5296ef0ce45ea82bf05664f4c163801b288a038c62a919d18092d765448c34965b0f541ca4a89857e4fe45444b1588fa2e1a544c2bf0bb60cd419c8af909062a2499382c7162a4fac575868517ad2a265bb8b8708fa30dc54482bf22ea1a1258ac43f08ee4ccc0718b11a88a2c06020813a95f34e242354aeb88f22d8a2edc33506722d742ed92fd15ce2bac58a833915e22c446198b0095d70ce42ed8af915fa0cd45758b1f25fa0ff4596942b1f892be619a85db06724bf46058b1106722d7457c915f15ce2b741be87bd0ebe4eea57cc33922be2be2605c33916ba2bcc5738b11178330cc58145db866a176c60f941f06722d745e08c0b18620ff42fb8fa108665064a0487bd0ebe2dcc1be931918113e865c48c3927ae3f12618d2f91861302e5e0833916ba50249d44bc186722d74a0c85f728121ef43af8bc117a22d941be8fa08bb70cd42ed833916ba501c605917d087e501c2fb833916ba306431e9157229d45f619c8bb49817302c19c8baf0bee30cc5ed4b8b88864e8a2edc3350bb62e2c8afc43f06722d749f593a89717507c5c54c338c0a457a5f5c4830cdd2e2e19c8b5d0c7e17dc5448beb057e2e2c1be82b703be45f42ee82bf27a6006c38080e328892e2e5c5938d086a2daa5f5cc3306722d745448beb2719176ea0f944916ee0ce496b863f0bee2d7415f944d06fa490c2fb82bf0bb551362fb8bd30c02121ca25d1750d35512619c8b6296ef0ce45df4b5d96ee2d7296bd2d70b22162454d52d796c2162c5414ae7a5ae2b9c539544786722beaa22c137027602fc0424c0b8c7e18f46054b5d96ba11e42378b5a96bb2d742398baea2af17447094b858bf613ac8dc47fb8c7a1fea55ad1570e0e0a242ec85d3229d2a2655a85890b162a2255acb850b222ad2a21c5d9051151065e7858b153950fe31f863d17652f0e5e1844512a14a7694e8414a87b13bc9e9543b81f25092a1cc26505d950de1fd8e12a86b00a407c540f8052102ca075433804a4f4aa18c489090e2f82a17c10b054150b61cb83d507ae4de2588c63f0c7a2c42a15c48516152c5e1ea84ac961b50ac58b8485161950ae2448487160150a658e9427888a10e44935421a84228a2a12c2bf28360acca11c155026d410e15883110496410aa10c54916513e362f8907495cf16445734f8b8122026c0c7920c9dc70afc9e94edf9dbe3e2c25f8ee29dbf12dc25a8ede9dc33b847c484b91f19507e15f93f88e0317dc380541d887211144ad541b826e04ec05f818ea83318fc31e8c1aa2af1eb48ab541784ae19b2a0ac5eb05be0a92a09c46d07aa5046a0084aca81f17ec27785eea81b31442c58acea817038c90c53eba7d616242c58a8ea36b13a42d191b523b55026a0485890b162a42a04cac90b222e5aa03d3eb0b122df2811d0230cb949261699248a80b06a414454038b162adaa00c15d05654ffe2fd859924b148d616393268bb711bc31e87b320321eec3c48487246a176c2e8856723661a6a4c5c4890872262a9fecfe90369116e1ff845aa64f0afc159420d857e1bac38982ed05e60b1c0af82b1027a077c035820c983b4c9c37547fb8c7618fc60e47df827604dc377838722851bb603483d326aa1fec056428d8bee1ee43dd90130dda0a34107806b0fbd4fee071815f026d4fe616f82b2a7ef0b7c15853a98c7e4ea29fac78f27e71c4417953f182d61b1409648178866205a9c4d11d27124b529f7c48920614fb6100828ea7d72e542c88ac6a7d305948e153e786360e629bcc67326f14f9661e858f158d4f8e21c844512b14bfe3028c26a4334bfc2e685d924314f867e087a30bba41f240fc5d3103d4f7e98d86208d8b17dc36286cb2026191c2ec828aa7bb06bc0d68a18a7b7185c27a85eea7b306bc0d68a1ca7af123c2438beea7ab25fc15853cf8bda17ac9e753d3856e0acc12a81f6a5ff17c497f53d18be2453a5f2c6010c0a2f929e7c1cd0a814f360ef917ca5ff309c3dc85d325fd4f2e80f81a7263529560d48a54a7934e3c28353c78356289a5c1c2db056127165c1847908f627129e2c48113112e0e5c1848113f126ae9e28ae3090226aa9e2c47908f6268a9e1d175205d2ec65d8847316bd4f062d18561208a476a5dccbb908e62d9a9dfc5f90c2217ba7d0cfa11755490e3de875f1f422eb28e6c587239a490a9dec3ff17554eee7d08aeea443163c3c74777a48648843bb4a11835e06b450853b99fda490a9dbc47127194ed60748412a76703a49a553a58e0e4e925c0c47108fa2e029d8c7730e254ebe2c587bca75b077c15b53ab8b46181c32d53a987fa384a9d3c1ab1f810a1e1438506a74b174c1444b7788e211f423b8b7697e310d45f853a381d24cca9d0c0e712614e7e2f185e50a6d4e763d180e50a7d4b4696c83d725a14e6e0ef9148a6fb24ac169861105564df250fc1ad143d4e6616e91c0a72f122432d539592fe24aa9c9c2e308d217ac337539182be456a98bc2b3203e0b1c98b87a0a71f45b4147538d8c761804613538b89121a6a9c4c2bf26ca0e1c88e82b304aa0ea41a081f702721fec010923ca70f185c15353858e2e4212984c4892611384e2fa8e12a6f717d49bd87bca707407c3d193818ee2141a9bac2bf26e91fee03c87faa6ff) (ReplayFast.packedGroup 6 0x1dca539ca73184e4e345fc47df81fa08342628a19283e0afc15982c70fbe162c54c8ac1154646749fd93088fbf0afc9e9802105660b7416d82c7283e50241fc82b701fa08342628a190be218f43de938b0e96104c07181370fbe057c5ab846a94e717c496f8b2694332f9c99d499997ea25f62f892ce898b03f4a07820d841a1314617481f903e140a262c97d098a08342c384e71332180486d8a190b0e25f427384c51332180486d820d149613141068a17145f10f44b54a17835e18049c14999841a507c61b44f389e626624bec20d2415254e9c087c4926345d49a445a58b0e18f42d244bd891e12f2262c93128521312498c20d163613141068a71160618147df44c5841a2d7458f428da0e210b2106c2bf12fa083423784c508720a344988487154a18042f9858f289524c6146897d098a10e4a0f8c02851b25f4262844508720a34106846f0c7e24842c385a58be606bc54444c5898a0a34106897d01fa11bc31f85a5154a4f9497f45a58be6163c9e344c5851a08344be85a509891b4e3a086d28ee712f480f45a58b0e11bc9c644c5851a08344be858708de18fc15f84c527f21692262c5870989169697f8aaa898b17cc9e344bd8f423ebc9e1428d95760a32259c4e70b0e4e9a146c97d284e08344be85f3057e0a34539858f08de18fc96f93f9165d10ae30091ce851b08344be941f0b0e17cc1468457161a161c237863f0be62b6c8e1816d12610a3623792e0841b2aec10642678cbe452c3e342618f461e843c28faf229240bc1bd848308d508364be943b22ae18041468667041a2ab42c384e7142d0836146866712fa254c2598479287606bc2c79157051a199c4be8601168a407c9a587a30f421eac3d280e30dfe1e147d7874f0ed60834144826104ce177c60c918b17c21804244865f08564a0416582eb009e169434084c4896750ec2c7828d0cce455c4be895327190a364be91570c0218eca1d828d097a12cc5568a970b0e11dc61344b3897a483c25944bd887210fc5cf44b38b1e453a146c97d0c02195ca2482bf28120acc9e982b70bd617b416382db05ba006c01081df12fe0a3425984bd08ee4e342c38aa514fe122437684ff252d12f625986011f622a52259c439087e2a52146c601057e163c0d7828d08ee1dcc21c84bd09664d4459d47738dda2cf427390db145d1bb67d193fb26950a360d7858f0c0218ec2f982bf051a1ee43c7869b0bba1dcc3e284830912140c32e846b0a8a1684376854117f5285e86d8a16a2af455c333941f184148ae91587a0a877455c3338b12a32b2cd43dc4b578906470a59ac77320264654144497d9576513c2378b5d15920afc59a897d090e0adc0ef85f30c7e1e3c3e282bf05660b1c9a48feb1552174c146497d96ba513c237863f159217cc15f93f905662d5c16386470e2e40944be4b358c7e2b242f98b0b28764fe459a544fa2ae2d743338c1ea3cf0b7c30a93d48ccf0afc15985fd080226b4a04866723cd254e21c844512a54e9e2a593a6a2af2aec8ab4ac98b1e161c564544d81fa3092a07cb5d18854f1e0d78ab4a68b4d14a074fbf8b0e289c9e3854b1f7d4f260ef85a10ac5103e9c1840f2791482e5ae8c348417077c1054fbf8c363efc905514f8be6453a6eecddd2019124e047876109254f1e0d793c6a7ab4f541515449857e00a49e95447981a11c45df52eb8ce64bac92184a6a64b4c9461b4a1f835e287a5aed37d16b950f62428c06a1df46847f55045808643ba50fca1f14f11986a0790450cc150ee237878f0f8a45d432f5331888203a43dc87010e8e4cc29f2d3e50b16161c55e5435a46a3faaa15c16d0876470a146c1af05192a862438aa0a833121c244895296bb0afc9e982b703462d749df47c98f92503e273856296bb50945ae82bf27a600b4014841d081530760d78c1d041d479e8f393d296bb507c5ae9408a5ab4b542355409857e504c234538b97922e8c304938aa77711dc54e53b98c7a4ee25aec40116b9457e23b915e921f06ac48753af8c7e18f460c4c118c7e18f4608539ba04a46c414552438ce61bc41ee92eaa42f12841c3846aa2af0afc8ab93d287e30fa41f84ddd8512150c90b4af986fa4aac3a4878927360ada546c59f0ca92a2e5458a8c95cf4f4c15b8029005a102c8f44ae38be63772544cfed0a0d176e09b8139007a03e220cc0e9083103f607e8a89288d03f65448b1d15122cac19a85db15c62a2407e8ae70862501a07ed24306722be42ed82bf01fa19eca0084ad01320f54159923908da0be42f585570c652b9e15f85fb0ce619549dd848314ea2b9c31e84770bea0afc9d791c30e96057c09b80e322f22c22a03c55720194eee968846aa75f18f49d753898c2619b29c2c0cd031e02a41fb53198e22421297cc5f125c14b5e0b693850c8d0e5e1e583969f43006ca1a4a8995124b5c7d08d9496bb0afc5ae52d795c6490e15f85db067250f45ae93bea41f11dc5da4ae395c6176a8bec29105612b8e19c82bf15c52c5e58b846ca2bf11bc5da5157803600a4a1d4fa18aae176a701c029005a102a618c0e9241d2d7620493d3003650ea571c61127a600b4a0745db95122cc415f93f915c60ce415f85db066a2a2497e8af909064b749f58afb16ba4b7457d8477087e470a5e0c09909592b8e19c833515122c6c31e8af315c611f497e93eb1781)) (q (ReplayFast.packedGroup 6 0x822564c2a71563037c2f74aad89da160484885149553010485748c9919235ca552c25b03a12a567ca851f1e71235e9908a949193074c6ad48b791ae232424288b695433e9401780f108412a5e03f83b2952b2e842478bae952350644af848f12a9259e4b38a8d890a2572544c04501f1285e06e85ee92b303a440b45a58b4a35ca4a5c18f02691b8e0cb86e2924311cc9a4466180ee04e22f0c60317f916960eb8d5a896717c421a921e87d70b140f782b6875b4c0c940432b8b2e3fda130cb81177108364a585e083ef083421881f7075a09820fbc33327ca083421883eb03ee17cc15f84b30b4a0cac2838b0c8b4b2a6c5658aad15922a92259c20d08620fac0fb8661124212cc21a894b08e21694584494b886a2f82259ca1909662912330c20d27ca10c40fb83eb0be60afc330894b183e2b4454f8ac91551252e21883eb057e17e43088ae68cc34f94106832b0cc1141e4a58435088625621f5c0fd057e141c80782b727a60acc1f580212731198621881f7057e2f5450b8c1f08e2198462a4a1781fa0afc283900f056e0acc47583eb273117864a3843d173d141e15f82b727a617840f88a888657083421881f701fa2a842fc86110cf218c42a19327058e4f94a248a99260e057c241832b081617bc27185010ede1de47d787170a0e0bbc5a184371269141e5818506870b0e141d942e397aa25e421b8c0483ef0afca1980fd0cea4fdc16f800d05c6095c0fb4385a0d20e147f34921942e10d42218920942f2a5421e891e8eef24c43bb494b974e10f44a547778eee2ea2498c4350886256a3bbc43d129919862f98a968bc303f415f940102f6136a283cb41210a29221d6c0fd0bfa0afc33e865503060eb4270428786f24d4c0c8420d8a0e083450b86610eee4f942f982bf15f22a44546842114320fe41438b9517fe30644988c50850f1fec27385f3203e2ac43d18771050e1782546c0e3151a1804558d219269606bc5578473151d2a36a058b9b08e6308250cc6010f9318146034777942e08343308b2b06662a442f98b3316262c248678ae88cc317f407e82bf0cea1f8c54682bf286603f417187c905c21dda283cab127ca507c10685f3057e2be45488a19041a2be4548941f1562302c9f285f3057e2cc433085070eea1eec60f847317312a4607e82bf08024f4c0168a9095f30ccc1064ab1841a03f415f933d0666167a548c9ad233611b2545c10b055a0a8250ccc1b18a630044988b968cc317cc33081af15522ac44988ad0942f083422680fc8fbf0ab415347c981fa0afca1982e3056207dc0f88ee283ef07dc3bbc67507e61bb626c84e1093a4582330c7df1521103e1be8b72841b098410641f7804207da130d44901fa19f40c182bf12560b4c188824b03ee410c00d80f90279083633082bf27ca0834a0f87fb0dda09842078b2b18a24edc60c4261959e1804130440f8be61ddc0d78ab508e22f9420747778be62ccc5898ac916111bb65eb8bcf153a285c57d426194ea2abc2388c26841b4f9433082bf041a0acc9e982b70eee0b1c0d181df12fe01ac37687c9143245bc3d182610dd22cac9668ac694332ccc5678c51180e06bc302840e8f9328649c68b2b0c0209843e4930b0b424c742a18a3b8c2e14e250cc5f316664f1c56746ed967e2f5c54e8afb035e180437649998c7618f45e94953976a11cc5b148c18a9628ca3efc1ab14751ddea2482bf27a604ec00d80f88ee709947834661a83e230454587df18160afc5ea866114e626643b98c0b0be61ddc57c8a188eef2e745648b728cc32f54605866118022e5c1fd847d1431198615f82b712fe077c9e981a3005a0acc1638bd501fa4b542418497072a11b41fc85eb18aa19842d085a318922e6429c847d0eed24c623989309183507c460895296370afca004b0d97a230046298c1b159311c4498495398aa2b242f982bf17aa254c60f8471152f24c46024953a89203f415f82b327a60adc00d8255151205ec07c813691834df454b88c108e22f3c2388bd7153a2ea42478b0312a606ac5224b0397521824a1a48c19542306458180fd057e2a8433c9433168a2abc5f088c10c124c9c16d82dd058e0fcc58d84df09063fac58689529637057c586850720ce1de2586c1af16252c0e5508c2095b7183c56d4aa1857e0acc16d82dd15112a5e9f28a9727522a823bbc5430eed2b6e33c8453155715543184aa1857e17cc5eb893117512a6633c845324492a5e9f28a97264e0b6c16e8a890ff650dc5f04a97a64e0b6c16e8bb515130afca1980fd27a6403c01080ad070e29fe24b846a94e729cc238847316c929ce5db847d16fd0b8e15f82e3056528667098bd0933350dc5f147df857e03f42cf933c8ee70ff49de44c585c2505c15843f387e60fac056420d81fa19d415f943309320acc9e9939308d64dd4170802125a2403c90b80ac81fb0834a26820d16ba03f42628c3f0ee610e45f9477381fa2d7410684c5187e507c6208601057e4c5c5f94667887229ca262d41f098a083407e877308de1f7c3338c1517ba180421c901f0f423ebc91a865e8fbf11dc10680fd057e28645e48ba30c024c5a3b9d41f098a083407e82bf0fbe199c4cc858b15822a8c550860108721dca4ccc4c50c7a083407e899894e711144ab47dfa83e131431e820d01fa0afc50c87df14e6162c56086011542) (ReplayFast.packedGroup 6 0x2c487086f50d26022c3688172a41f04446bd4e5d9aa60444683429983a20a6481b4d2982be112403580ef120d1a9650b80f4898f3fa489e41778cfa057c06b841f21421372077c2c30271035e8ea815f0cfa131c06b8113089a138426e8d2916ad035e05891d50892131c20684b105d203bc0af867d02ee1b3c35280d7089a138426e8d291a05131e0af867d098e483a67bc3d50d29131e33e91d5089201ac600815f1e76131c6948e5d06ae33da72eccfb19ca34e60888d2d884e23fa694c4c702b61084202810a9a4f011407a4755828a3972224cd390ca619f40af812323aa11243aa831106260a4c6814755a3aa34e4329812305660bdc6934449a43e489420f91d505d212c42068143008a048c05892751a5a05d436787550892109c1ab8d289a7319f469c52758246047c07a80db249349246965271862e0efc1a552498222340a912d1d5024e048c6735221889e40a290fc15f0cfa483a90bc67d248d483e22684e0a417018402f8dcca3f7143c47b5041847e410483340ef81aa050c0868127006203bc0ba51d582be19f41b5836f09c1473e16285972679463e0628153031d441e33c84e09dc302e48834edf9dbe3b82882c4eb0aa21452856c03920eb025c0c84b4ba836054c09b49ff818a063a4ddc3d306420d52004c0090696002c00881be926f27fc5a5893702ca26ea4ffd07513fe058c4b6507582da05ac4854fd384a242e47e9505b8b1616aa6c7c46d08d234fe18d8b2c90db164c43645af879216ba67ec38d08d9207e67e85cf103d33f69f0861c97d703b45cbc47f26652a2e242918e91ef011c0de48f1839a06d2133c43904cd23462f6846908da0ca459648b78be2120483a48b18cf2114c31848a7886a45548b7472f8a3e146c7b646e18b1228e20f9c58d172d078e0f981e901f901ce2ce82788007157c11f83c3074201cc0fe800500060e040f186e50e5d01ce1d081fd0abe08fc05d80730d1a1b840f24891819201440ae905a90f30efc18b834890ef054488246a7a0a61a9c08048718aee42d2436c4ed0af91d363a6917890c30b1c5f548518fc6087e43b821f10c218640508055003e492415647e1803e492233dc4f1215d087e33d821f116a1f8400f801508a203e23f0c21f0fc2087c45a88590cf6214407484511121214610f88b510ee2344050809310c20aac438818f02da214210fc8d110f221ac4368489043d21e645888a70cf6029405084ad10ee234443c88f7116e33f402a805310c20be415448b78142024c0c78cfc90f302844688093043e122445b818f10f205b4428845101d2228a45bc05500a60aac15348b18cf6234400f801501f222c422888f69163087c47548a79516234233dc87711a2014445b88a7116219ec4788a8b8fda473c10f48f18876361a33dc8b50fc218d433d86269163014445887e1088a361a458c0510872361a453c0a5014212b446888f1151622c44788d3f22de1e8c3a288d1116e029405084ad10b2363c453918d112211dc3f080e908260fe42344d8f80a2365a69fd1d5116323444788d3f1162122421d92a29a7f23c445b80a5014212b402980511a7e22d43f08b570142024c9384d3f91a22a2e2448d8e916f23c400f801501f221dc4688a8b114e087c69f88b500aa014c85688b7085534fe54588a7014a02842568d8e9517029405084ad135921de308887723aa21dc45a88d108761fb243bc61515762a2c69f80a5014212b410f887711a2024c3f6818f02da0ab476e4d3f8c222a2c468861511ed21de4688877043e183443c848910e12a2e5458d3f0c2a229a69fca8b0bd6120c2344a8b9a7e028455d861900aa007c21582c7151534fe55d80930142063c46880a500a2185443c84ad0fde05b469f51d5a3aa23428f6c577072922a69ad88a8a3ab10e445bc4450fc1229e46888b70912121c45351cf8fde12243f048f791ee122445a4fed9fda4ab28cfc05500a617a4153519b9ab6147c6c15159a3f6186a8abc47d0fb945563d1914f8e8a1f728a5c05500a6450630b82a8a19f0af48aa50af8b2e4562838c6170a8141ae12b91e924c541a62998aa4844f193c1135067847e4b0a821c14b25693efe0868fbea07f0af481f476581661d925f9c59b17e51bee02586fa8e13051438440078096001a7dfc14302053ece7d98641040a47b49f94fb38f1e1ee4388901327da0bca7d8c5f324411306260919f1fd53e8e13a827301593e5623987b89ae719d46b94f3b889a13722ddc6130b7619b279cc49f09bd3bf60f482b49bdf41ec30e4de984a247526b9c49909bd34f662785891731345e04b906a92970194048809b1295314e2f580e0987f019c88e4c1b817a021260ac5e90549303e29885ee98030b0c0c1813c97fb0ff420b4bf98c2e14f24bec47912f92fce27781b10a292f9e06e813a8c17025c98745e18c1617825f1c4891f652f2614d85ee8d4734dc93a8cf281df1a8c0774bb980ce0ada5d7c64d02792e765ce8f3b1be607fc7834b9d973a07ec1008dee973b37a40fe8efc9703024404e827696ff12b42354aad89da14540238aac96e700a48a0440f97c6103c6004b5d8be24bda5abcb5719f5040e06a810296af345c5a0c10d1a792cf6193839296774f5c5f18489181d2cbe2fb92fc961b09640e84b03881211a457ccb2d08d92b9e2c88210919323246a54ad184ca)))) (q (q (q (ReplayFast.packedGroup 6 0x405882770a8623bc30888b10e56027c04e8f370b820cd4012809d03a2027c04883f711c2000c3eb8d688007019c40a80690df2019428d85190005205640a851b0a323c6a40acf410a3a3c723ebc51d1b211f46162920c8313019c7fd40b1813a02442a1827f1b2a23ba000c277013a02442a184eb207a2fe40008abb04fd00063958f37013e02742a185c3000223bc79b8de1002e00942a191d5036a2e146bf88150836166442488330fae20f441c8a8f0c7a11f49bd40018c2e17ec04d809100ca008c033859b045608c4901864d058a23bc8048631052242ac0588189170a106c3e88cf519e233446778ce90002339a2a2ceb10a892056032806703ff336c0ff8cd703f633720ffc1fd03fe3522408c06500ce36a46d281fb1b5509de13b872b8122005c0c8455f80ce0d3e16f82b884ef0d3c5c0809d002e019c0128ffb037a09dc28e855f108a208c0e88d448abf2e0428e8017004a06f41a78547013a00940e88815102206bc6a24277802e00940338ffb037a24ac04e809111b2218c42381af03a2209413b88951a890d3e30b8d03118e1cac28b8b8100d2150c1a7853709e2239c2af8d93085222ca2afccd50abe36746708d2e99ab019c6b58d22869f150c1a78d1319be3352689c09f013a44b2681c34f19aa01a42a1846d0bd617b429b853d19bf0a4404f809d00d2019c2a191170c9618cc477472b99aa0d3c04f809b00d2009c00b85430e56231c3ed84ad08da17ac2f68537068a486c22448c7869e337a395c72b19aa0d3c04f809d0a86185c14e912c8e57145c5c080691a0634646898459078a0c5c463837f0e561c7c1a548c79a3201a46898d0308b2019466983a11a2a351c91388c69a8f027c048839d15b60fda670c0d9226d0d3e1a78cd48003052c091800099ab019c15c434f869e150c80488ee869f351c47740b3869e432c92b40b1813601940588cdd19aa02ec2698ce0816302cc05a80b11af2134c69a4d6b81b244dc6b84d478a8619cc148853b0cd24d6266dccdb1a8e08046b54b81970223ba66fc09f013612ba5c0c065013a024400b8067004a150c6ca81bb1a9a2e0413f822a9703019466f80671ada07fc5c0881103b235d28eac09f013a40342e151d18a9606b498d9072a14718f42c484810f1d41f694a91cd0ef2174c9824215857a085415b4fbf8c8a37b62a58dec9e6f019c03490a2998707bc15e903f046603040414c9d8c8a104264cc79d0625324e1eb9102952317e42fe8b3115222f52648c771163341f42ee850495e7430c29c4ab381aa0412538c3d507ba15ea513ca27163206ac5384a55a7ba295455949b38bba0a22493cf370862194432485f912b6043c08989b3088611144938c9d1922329c62f82ad05260c443ce8c9915e60dd42704927963e249a579c5fb0bfa2eec52081ad15e52c7e062920e924f256c79b89b30886111408980e30bf217f463482ad124e47545d049b38226043c07185fb0bf217f44d98fbf163e291c57e8bc7035a324c8e8817f19860c1c9078c61036e011c0dd802d033648cc1a2520f807606428e8c65123a204f2649c5f9055a324c64e918f18d13efe071920e936726cc7df520f8bf247541568cc2a3ab060c60091d1a08e317a661ccb706e231a240fc58f103d2c2e0c184dc936717e422180e901ce26ca493c5fd124e2c2c22189d101ca2bba64fc4311942327c25b84bf198544fe1d48344928b0de44a283af227d44ee05a8879074244ea866c4e523fd41060658234961717e458550158b0e4ee2585cb0b0bf217f45d580ed13dd2c7e2fc844101d22c7a7dfc5f90bfa2bf44a780e513bd3e464ef80e913653cde52785f9180a17ec2a58bf49e6b110c4ab4a9181d225e24a2c0c3017a0de2493c5fd124e23fc076894492cf2a444b3896c9e6702ec8204f3183de07d40dc4f218bfa3f22756c32708ca0e6a755c5fd02b30a8c15381591592042a40fc1af103d38660f58ffa9bdb06b440f4de98b3614526efc3dd1bd1359e1c6846a9aaf359c6ab40039e663cd479080031bd905360a4814d1d5535be0a48141029a39ca694c6530271306e0cc913c8cbf121c940428d87f6182432f848908660a3201ac03518351f763ee83fb2029200e1ff880288930f7485b408b9a52022c2244d29824e1122688c5eb0545342e2138fbe964b16f42e083dd0cdd28ae26c80cd09b928762fa847f0f1d1fde33c844f0c611be637c8f310a323cda37cc51d0a363e422a2c5451b611b366db8e19024638aa2a2ce2502463852224cddf0242373a045c1251d5901ae045806b14c505de52d8a2b035e287206bc1a903562c92045c08b14b2151452f408b8a92152c61d406b9886151c624403382be01ac07791d501ae107c0bb8d2908920ba425885fd011607e47fb859b00661e6472e406f82e61b4437c4033816200cc03786930da205cc0a092488117475406b841f02ee34a4045920f1cb9022e25882e923aa112406b841f02be19f427084dd02ee34a404580330d9a07fc06787f7022247446b747f7a3a2342a366c0b10fe61fdc03790cd0d261b440b9814502863442045cd2902ee057c33e80d7083e138422491d505d212c437a86cd241e397404581d906d2346a907c0d72243011489046cd8162475406b841f02ee34a4022844905d212c40a181730d9a1a3c87091211cb91bd69078d0c8117) (ReplayFast.packedGroup 6 0x36a214dc52d005644346d88dad0e1a369c28f804d1b42017c046814b0d3e1b6c16380df003200a463e829b249e07242f78da9032a498c6d284ed1e6114b61e383c30a990a7e30b82c701be00a463e85ef09e234ba123c52d0a6a17ba046cb7f1b7a29ac6d8829f048e02340698b9718fa344c28b85b10b66303c06f84091b3e12bc6dc8bbb10ed344e1238237173b00a40e84b7f84922e746d74a6b848e29ac123802b04922dfc6de4b9d837e091a14fc247053e2e746de41099a26042214fc0d31a8e0f6c1ee83d71b6236e46d9829f1b3e10a443b8d139fe621e214fc24718fa037c14f829d1b5e41ac6894d4b853a352a6a3c237048e00a463e8d4703a2303e2958c0e9a8f00ac123823701a600a45cb80df0812367c1cd8da11b66351c28b85331b62352c05990f91b71352e930897f0571351e2e382df1a5f498c15c4247846e008c5cb8da7047636ac12387278f023342123cda7048e36f41eb8db307b636c418b83dd1b7202340698da124ae1ae438f8cd106e21c9a691c409237134660a3909e9a2b4f3c9ed46ab848e10a428f86aa9a27090c6d44d03877a092482b4bc981be2f2248fc3db172e09443c08001123d33d6128906e99df001c1a44ce7972e08dc11f87811b5533861ad8dba99ab02e466a4cdf86de36da66ec3771b75288605c8a21020f04440834cdb816e33566d18b1f19a12e061e28b8098f71abc392834c97771abc3928b80973b09245354b9799a202549074b8188520d323c8c19119a109160cf8da9005a009401082451b7a1e447f18db9085236c45bfc53310651e4611c87911b5529ae0df8dae94630f546dc4a21909e1d04357498f819643624a8c0550bde3ff406f8fa50815247e1b28dba91f70c5c1a548f786d636d247ac237049a369c0cb86ab83921aac92a48ef8e1644ca473c1431b3e0514470c29d1b5d1e460638cd08a9b36cc4dd8db087c3097c1f0815f01a21e442a648919b6a1efe0648cd08f23031c6d583650f2236ec0eb81bf1b4d1e460628da306c636dc08889168f03014406380ac8427084c13c477f9ffa46f2393c34b0a3a36ea2d5c3c50b5636e2391c0bb07cd1c3614b8dac8dfb0f5475641bf852236b2008c04d0d4206fc398801107051a1603090548b570efc1dc8db31b6a01a444842af8a36075c157805f1b410abe11d804d037e1a7c82f8193032e1d8c0fc8da90b560abc2ad93d28d0309ac6d145ad9f56298a2a6cd9f091b0a4c6d6448b81be46e218ac35d19a109ae0a08da082c308fc05d83b9009e09ac0b0906703ae07646688dad1b4e369486882911b4636bc0a2848b236e0c5400583170d423f543408db30e1a12e41ce910b1b72156c596448b84d6058483381d91b4a33446d690d11b46075c6d382911b5e051405d823f04de07e41dc804f0e461c7c3b19057221601842ad897f1b5105860b081d703b233446d68da71b4a43441488da305d636ba0b0c26b0a3208fc05d83b9009e31ec63f826d02c20d2c391871f0f021d8c39d854d0a9e442c2d6905b0f7e0f9c23c8fb10f661f143c1918b20ae0b2c246902e82c308fc05d826b04da14641dc804f001605841a687230e3e1e043b1873b20ae153c2d6905b0f7e0f9c165848d08f21a120b0c00b047e02ec135826d0a320ee40278c7b02c21cec3c890570f7e0f9c2d6905b08f2122c30482cb0d350586008800b047e02ec135826d03f214641dc804f18f631fc36b877f038a15342a78cd11b4e13f42c7803b21aa36940fd8da912fe156c885870d0e4e1a8439b87bf07ce11e40b0848b0872470a135c519047e02ec1dc86f70de61bf438f87270e8246dc1a6910b0b5a1efc1f38315062e12242ad839d1b662cb46dc406f84d60bac0a2806e91b3495482491c48a4b149490248c7858a01dc09e48bba87246c4a02489f888611145dd408b8116384244ace6f096a39ca446c81112a1221e443888d132603a44c7488d81ca039c5354887923e23ec076891a90c70f6c43148858bf6435a431d0690a6600b41aa41078286109c083484f8772402a37dc0d50df5212622a8cb4908f17e42fe8454908b011c1a24839808217ec2fe883881f7011407d4839863644fa419c3db06a920962fc82ad18d1003e8268007001e0d2240acd8b1ab607546a545a58b4a362a408d31f274226d2404cd3103aa34ca3e8ccf119fe075c67646cd9aae1f4436687d11a911fae5108a1114611f466ab81d903aa3562366c1d71a891a9e2c8820e89670e743534413805a23da13ec47f09022d7a13bc6050965081e1fd8435082500060008868837b3134366409d81ca4862000c0010fd620cc40a81bd000220e404e8206837b01940718135104902763ed88c5013a0244032801700ce009423a84731012223409a87d101de213c13e833f083e06f45ce42078002205441c87db118a18fc10387070f5a45bc2af88f4840f02740488023002e019c147828b034e174c13b82b71ff609f415f884f27a203d4103881090731fac0328023002e03e444f8135088603a45cb8808906710f445948258fd6039440448239046221c2378884904711cc23c88ba902b026c0488c3f04ee061a3ebc2ad05491e6e29c806a80030004477472b813e026c0348b7e8df319347c540018002150c5dc809f004e19341ac879a84ef0aec5dc40b18b3a3f22009c47b26d1000e1df80128003)) (q (ReplayFast.packedGroup 6 0x1b5c37b87b4809b2c7c6d180891b7a09746d7814504ae36a4030891f1b560dc46dd825b1b4e075c026823719b60d846da87b50de61db41db8db3064220ca044c3711b76022428c835d1b61022604488f6823b185c29b408999be047446f80891b620dc46dd8cd5078e013c0008b1f1b46213c39d87410e3e0d2c1a68317084636cc6dc868107aa339c350411d811236c41b88dbb02c236ac0638cd5078e16840008b1f1b462e5c29d90c306de36dc427873b0e3e0d2c1a68317084628c46d9408981120d4c04483cd1b6a2c7c6d183d91b7212e4616836309b502261b88dbb000201440088089023a36ac0eb81d91b4e369401c819902d30c64017411d86e236ec0008ce7163e368c0288b97018e43243c090c31b52093c6d38061032e36bc026814506c236d40e48cd50dae340a044c3711b7600045cb80891b4e04746d580c7218504760448da7163e368c0df8daf028a0bac1b08db5077a36d441588271e65022658f8da304d60dc46dd800119ce2c7c6d180891b56336c08e87b51b5e0abc1de83611b69047602683711b76000402880110dee1bcc36b9145038a497c6d981931b4a0c8401c802e81130dc46dd800119ce01445cb80c721921e046d4824f1b5e090436c90a5059a0ba412086d520ba065c0444119877205d43698722811f08ec1dc851d0e461cec38f86d72221003e1dc81430222109c047800b001d023e088808e819f2c7c6d180110972426c6dc408f8286109c677408d819e33d2008c0111b4102260f081f904f1004608c8daf02d236ac04483151b62070c02f808f1b4e00446cf814902d236ac66d811d0a2e0c546d8808d01a6418c0e3842703ae36dc66e8cd0823305a408c8daa82d3094c6de8023172e09440b4872704a636f40088d9f0292017c18a8db1009602341da83d707ba1a846d98db90e4a0c5c2148348823b36ac04483151b6204646d7811d038716ac668411d9b5604646d78cdb04a636f40088d9f0292017c18a8db1011a034c8318429221236e208cc08919b6046418a8db1003e008c5cb81e68113336c1298dbd011e369c0088d9f02920c546d8808d01a600ac5cb80ab04ba095c6d78da90112070c08e83c5077e115c6dc8db3073616dc257425384a636ac66d829e84a7094c05583151b62023c6d3851f0022367c0a480d3172e092c6d4819711ea1aac21387a7053e36e46db86d519aa1adc6da92a502390a7e18a8db1078e00446cf8149011a017c02586a10e4a1a7c36d808f1b4e147c14f4253862a36c41e3808f1b4e147c0088d9f0292017c025808d04a61a7c35086db0e4a0a7e88781c884a70c546d880111b3e034c00f8023172e02bc66a80ad1b6a0f3c1e58db9226e36ca047c029011e094c66d92b31b55094e14f82d104a609641268da91b5e070c6d542d1811e2e7214fc3151b62007c0118b97076a0f1c1dc8dbd1b6a096c3df80ac811f06fc047429b8cd2400a047c08f1b760a6c66a8db506ea334214dc08f1b76149c18a8db11b7a0f1c0088d9f0292017c04680d320c6109c1b68db682330c546d880111b3e017c0a480d3011a418c2138db7085236e4025869f0e161a6435b8709059a04646d182e9023e43920e1c3151b6200446cf805f0292034c0469063084e36dc2148db900961a7c38586990d6e4464876811f0e120ba48728da2811f36bc18a8db10022007c0118b970a86070c12d808f03cf0ed41dc829e811f004418a85430386096c0b4852b1b3e052402f8db1009602340698b9718fa1a7c047870b1fe221dc6dc83dd05a2195c69184ae8387314c29b85ed01c1022635e870b0dca1ae436b8197234a070c13290ec8023004400c80970f210046008848d1b5d00466d080d30112125435d801107ba0f5c2d78db88023125435d808902d236840a582c70e1a369c02f80df011a008c0148b9718fa0a6c28b85290a4a36c46dd853503ce36a4931852d0ab615dc6dc8db3078a116400841e782960234069802b032e1a14120811d077e1b5422b8db320ba0e6c2ad81e68a6b2e5c0eb87271b5514b693185750aee17bc23686648537125435d808902d236840a5870d1b4e037c069802b053615342968db30a6a3f9c22b811c8a5b00ac044854d106636c40b48da100be02340a5870d1b4e013406f829b0d421cc424a90a5058e00a418b852d24c6171c6d48657208514b60268b9718fa156c1c184570cca17bc2ba852c8ccb1994257454d811205a46d0870d1b4e00ac06f829b092a1aec0698db90a9a16be92b8db28a9b36849548535809a156c2bb852d8dc636a214dc29b1b720f144198db0853731f44198db105360efc6d94495811205a46d0814b0e1a369c026805f01be023463e808f092a0ee41db8db11b6614a44dd4495811236840a5805f011a1c346d3804d02d2023c011801f172e0ed414fc89101590a6e2e085c50ae619942f74169803e008c5cb80af19aa02b41e88db4811336840a582c70e1a369c04680d3003e008c0148b971b7a0a6c0578cd5015a36d41e683cf079636c46dc8db30a3e196422c80890f261cb42d787af0ab6498c6d4408999aa36d41e78db9079636cc22c80890d761d8408d8495023e12c40b48ff51b450a6e6de829f1b42017c046814b0e1a369c026852d0d3e1d8c36d829b1b7214d428f851b19c236c229ac659058e1c346d3808d005216bc2ad9263249e) (ReplayFast.packedGroup 6 0xdc471f8e43084643c2516d09b0551287e50f8a2d035606b453c472f9f0a1cbc7964cf9a6da11fc23e89cc99eb0b444838cef81da24b22b7c5ed0ade11b2673c3bd262533967a18dff03fa3d82670c66d1bbe19ba66fc2791e951b5636a8c548f632dfc3d8887899bb07bc4364cdb88461094748408181020eca547c58f0b1a2a3a03dc64d0b6216ec1f9807b0159335630384871fd533462f9901480f701ec329924a98ff17c49484c7d85e6423c38885d319f1314e2ee85209873180c2a4861c9867154c6bf4947979e16245b148618ece1c440b6902510c2130a494c113111b044467248118b122ba2249c811111a27840728afe833b06740dd445997e648c21e0c05f08b20f0424942cd859a251c07689288d2f0e841db8696945728ac0c384dc929f0bbc38887130dfe1e948b5492f925e3e4407380e515f924be4a7890901da24ba611c479090227ea60ecfaf23b52fbe31882ac97cb25bc2c38974977725ac49a816b120d2eb62ff8466975728045918bc526e6310a5d0cb3b18451c9e2c6872682d303340b448278d0a209a007c0b9001d213e05c884e973b18249cb480388e6200a5cbc157224507de27e81f6825711fc0954b7f877e49ca585c67d16152d062588318889319a42244ab580ca431a54bc19d23f521c61eb88708bc318642f04a6b8cf24c1a187c675061d125609784949463017490549bb8bea30ca4bec5f7156925762fa935c8e1302dc384491f8b1e4b3247bc58f183923d60878b408bc318042f044a38b0e4d12184c4a32725040e18481028087010c81348e78bd60a9a470c44f112319e426c487781e603c4279482b890626b2260c4890981209e05880fc8ed31da494c47d98c0a10fc23b9155203d1efe87f83788f6b47cc15847afa5824ec484247a789d649bc85f8536834b07340d24793889e10823c8c77109c614023bec44f0216036c06f842083f719f416191a903f51d8e915861a8ec316747904731858a1cb603f81388e4f11f48c3470d81ce4562379c5f125f51b962ce91668dc717ec3ec416987a205a2103c47f01ce4b2c10346db88fa229a36cc5511b291b5662485a3189d084603684811f760842369c1a903562c8a35ec2bf28891aee5d6844312b916062c0857b0d73095c2e246b78132025c60785c48d6b032c0c746ab83ea069234fc47b27d11a4e15282a704b2002231cc44f0c711a1e2fa91708d0b165492c46818be241da186c30d240d199625f93f28bab06b4281c5f70f76191c3ba87071366140a2e3c4770bee4cc22dcc1930a7116be21c92988b57044c7704315862a13ec8089250861f184c24e85b90cd50c3633b830f061a377c336454f812e446a2a6c3c1239114ee05491e0807b04e401e81368a6b010c01f813a8007018c001418d8122026c0c6452d8f7217542804495817e00f4041448d967630e21f2c59524fd0c860d68321051d0f866988d3503a634ca0dcc029003206e21ecc59703de0af4119432986520e621e3c5d51f810ed60b190fa8753058c8d7439b858a04da190d16d0a09045631081150d6a1eaa18ccbe508ba303218ac02b003a03d2168c2d101ce03a44d842d193ba039457d42cd859a274c0728af0859b039c07489a8853f4abc14f8443088a2e82157c06907aa474a14fd2af17de4abc2208baa84e32df42c68c1284db121c5f6426b981a50c46104253985a121c62542459b0e343c0878cf2848317ac1524237954a15f20fdc67d058645da0f3c0550015078693b8d36839308247e78288838f057425641c58b2e07bc2c041c3871a447a0dfc5950b3a03f20cbc2bf206506562ce8a96832717a4151416984ba475a0b0ce5b02463702067c2c30621023e1dd80b50742116408d86bf0d761cc4349837f000a01c2044c0b9224901362de85c507ae160201dc3a923dd0046017832f0375001e0038cd0801340dc0e84007a41e05840448dbd06e236ec0008051002231f40638dab0012369c298800703b23694005c1990efd001e0048da7018e36ac0648db5009a36c41dc8b1f1b46001c6cf80cf0e461cfc34387b511c1001e0048da7018e36ac0648db5009a36c41dc80af02c2145c0278b1f1b4601440088143000e1c8c39d873f0e6e1c7c343834b069a1ed400583171b5e1db46d9803b048a4d1a003c161011236f40648db5018e36ac05780990a2e01346d883711b762c7c6d18b9718fe12c425c8db9000e08f487b8dae800f050c1dc804f000e1c6c3b6800b0695001e0a183b90de61cdc3be827104da0f942a7816d0b2225f4003834c801301346d883711b7603246da83b9018e36ac0578099012e058428b8001163e368c29a823b0012023a0b0c04d1b620dc46dd8001163e368c0b08da70a3a483c04b8099015e031c06485351b5636d4047823b077200260679283001105860448dbd163e368c12d91f3154a47944738da9003636940c88061009a36c402783711b7602bc06380c91b5636d411c81fb03b20ee482f404d809a02246de8319106501361b88dbb011236f448f8dab0002014400885170a66369c11d81d7009a1bdc36b81c5032606546d2803902d101360448dbd123e36ac1b88dbb0a66369c0eb804d019236d458f8da30f6a0f846d7404d811236f448f8dab07b60dc46dd8001163e368c0288b97015a08dc12d825704ba369c6d48daf03ae065c0268517038a))) (q (q (ReplayFast.packedGroup 6 0x54475b410786de00e40c8829b208e145c1ae8135037a041c2a2413586de411c09a836b09b627ec1b5836f09b60dc47ef9047026a27b44fb8d4b090a3df2059c36f06e2004401c8191012e014400091e50c2e22141ae800b0166053429b85ef081235dc289836b0f3a00e40c8809723ca0a4486890471ba204d430b8199029e498c09f41078916041a0a7c5b12006136c76f89fa829b00e40c8809723ca185c0008885033201440058109942e040627581ba8167014401c8371002200040c8809723ca185c442800b0166285c2758c1a8167014401c8199110a0dc41ae80110002064404b91e50c2e0b1c0a681fd0016034c1b7814f0a2e02bc823879d21a20dac0118171048617b42048537026a498c2d89003016615140808907021a043c7744101800e3854722808f1c9102ce09a814f01fe012c080805d0212122c62680b30e1227b42148ef48213053c02581071ca63f5471b4107820e109c08881088487012c28b8885181e2e1486a81f90486040402e84b3226a1c245108e368967053c02584b3084e122c084c1091c4d12ce02e8ef91da23bc412483a119cd04060a780070202379c245c10f020d04060a7810d0202041c35688ef1be5090e02582431bc637c46fc80630e11090e0a7804b04863b3c7128ee5047a00c434b424380ba012c38491351c6907f6933926112fd05c61b880390322025c8f28023029a221430b8051002200047fe800b029e411c868836f06ba0ef41dc816f0dfa33cc7768dfd096639320b7c3b7077239146fc8f8f1dca049c2d590830201053601c8191058e025c8f2861706e20dbc3ce904701fe0a946bb8513027f41b4118864d05822fba059ce831d7e3d5c7ad80b31ec504964de89cd137e27044dd410798f64192070c121011d03560cc903d0375008e008800106de0d741b5803921a21e740c89047015e04d409f814b004603543aa80e1020204346eb86a90d9e05bc47f81071f120bac7af4107820e109c1758f5481c33acc7798ee71bca04940878d2c81ab0d741b78011027e00e41b590d10f3a411c000814b0046035409a8191015e185c442805105223f7c00580e10bda101429b86fd029a3acc7798ee71dde05246bc414d8286040408686a90d9e375c7bb89091f4e05c2011c1991cbe3a947408dc51cde0504089802305d63a541488e8a829700e430b88850332014400580df1b2504fe8689047026a0dac70b8e29000e048c09f8e0b052e38f209fce471a72393a083ce95084e3e1a082cb4d11822d4a008c36b020a0044753836b052e3dea011c1210062439c8894011807206640dd810704b60664552852b0a2e14c43ce872506ba004408286af077200e4442832f066a008c0338d2312a2383c7518e871cc623ec05d871d0d1e04fc6e48219006904fe01881252395008e19c832f0332041c55285170f3a1c941ae8011020a1abc1dc813f00ca008c7078ea31d0e39e47318dc911f602ec01881fd024a4a7c38e40238072008c0cc8aa50a2e22147ee829d052e303c20584571e7e05347698f5d1ea602e4121814a829b02ec11c8f730297019402d83b9009e23ec38e871f0e52415c5bf83a11bee052c6ed413f820e0664552852b0f3a1c941ae81050d5e00e444280512462122c1978aa50a2e096c1dc804f1d463a1c73c8d2300c623ec05d82391cc61c7c82b813f029a052c1ee84af0cd23a6a083c039033235c408347258dfa0c6c0cc80391ae247cc0e880ab03760cd443683948dfb00e40288199268e221468983351aed1abe74f82971ed90d361de83e6820b00441b7835d06d600e4442819900a204147288f9d1f26043c2138ab303761abc19783350e4a21e47cc934719e6344c81e886d25a60742082c19900720414083d07503a10416083836f00a2145c0e786fd0772041435787251b3e2e041a684271dee3e7c06282ae820b041c008836f21a238bc77b80d5021e109c08246fd820e0d748688eea820f00441b7835d007222140a18ce51a1647cc28b8d710a56041c08086af0d521c9436786fd1f2e16ac08f81271bf6086482c46fd8a2e0ee46cf8b81069a15dc21391b90dfa3e7a083ce551c960ee40838c7b884e31ea685c79d20da0dbc85691e50c2e004401c8d770a26342c0c84d9f8772367a685c1f9017a08c432682c10c620ab46fa91351c8533961b5835d1f260dbc7ce84270022394468586af0e4a21e47cc80390f3a064482380971bfe479489a861703f23394933897e8023004406e81990072064404b8d9323c9004601c80110321367e1a688fb084e3e6a008c0390332014404880109b272e140dd4d719ae235da6c8c039037535e621381089aef00e486b4d7186ba40f26b6c4e102ae13620b4c67523ea13740b484d89ad7194c325858505be4fdc9e4866c9ad307141eb90ae807f00fc0dd4d5788f24f126a5cfab186a30142198bd49a8f30945fa8489188907b62cb84f903da15f23aac7550292050c0a78eae8eab1d540a0814b1cd11d563aa8e569a6f0af40f790a89a6717dc23f80ed253534be9928c2e9847308c4e5847b170d348e02a802f03a210245c24d1387ae2a9434a8409181d340e1eb91ec99e747cc30b92670732352c20480e094f3019c6bb40b59c8202d41ae8cf287c7017c7f240b599e638ec71e83bb14f21c7c39d836f1c7e12d41f180b5208e001a53cc3bb06de) (ReplayFast.packedGroup 6 0x46ea049c2e10b6e19b2041c5970ca9015e0f5807f063a005415f8be7005d015600a911d08d207ac0084053866603da028c0cb25e901260e68a3a80672ac40854015802a012415584d280430fec3434015802a20a200fc1d318c5005642887e700aa01440108015010600cc0da80a3012609ec366801f00a621ac40580e9014a2282029c01f00aa01440108015036a028c049827b0d9a150c02987f30ff21f3c40f83391009014e051809304f6012433e8222803f01540288021002a06d4051809304f61b3400f8053014a03e402b8864814b01240c1867d089a02861b484e080af0154028804903060f8433e8093002a300413480a1010a21042cc924680a7008400a81b5003e1fcc07a87f9035209a2019c049014a19f402b805500a601440b880331fee178c2f285fb25260aa416382f905ee0b641f086cd0ab202843f68fb50fdd0286029805118ba043462d4033809219f405281710106015c0298051003e00542c2859b01420c1c17b8225078a300407c844d09c20da48a5852b00d600cc6cc8cd3251e37ea1e2c80b100a37b43fc40a1809219f40b880a08447060c16980ce8143166c02a80510d9a156430b804901421f820b8c04905820054010913110390296024867d00aa014400a802104460f1416086550b3602940b843c58146024c02a8051002a008413d81b51191088e02a80530bc60a9a052d19f009249ac05280a300ae015402885970446170c40a90710ab1020e3f383c509a61514289808301ca2192041c0150092007c08f80f50126014424580830b3a316c7fb448b8092015402980510b5624ac16982172282122a2d5c049058201540298ff7046a178c8454513809217ec2894545878a008400a9131009206ec289c59b1fed134e02a804900a649ea1e2d0fd078a23ac02a80510146024c13d86cd0a86212c46d881f10c90f161e280490cfa17ec92344b38c7e1a021e2c585023e007c00a802110ca06d407a83c504d203943e787ed067237b43f243c590ca06a4425426980a233aa0b9c6f312e102d66a78d5e809302d40b990810a8a012441480511aa612cc4378d7a8093028c26988290a8a41fc02a805300a20124686812f9a12074c68340498146134c41480a10a8a16ac83f8093030e04bc08f885110e6015c02a805100920f146ac8d5d1a423364942826904c6017c0a490e10d1a1db41dc8513099e35821e2c0a309a620a4050907f0126061c08f805700a20f140e98d751a4a109c46c43c58146134c414854520fe2144439805700a235346a48d1f084e09a4131805f0292036483183c5077235542678d508b571f9c41480a300a60144943907f0b56074c94545ab80a601449444545804200540dd81730a8a02d2269c1730fce02d40298051004216ec2d5892909a516ee43787e710520154029805107c21bd40888e5d03a634222d5d13d0a8b155c15645318fee113c2f584208a570154028829b901235020b9c8290146024c02a805104fe1b3493680b500a2024c0528057055a05cc308837911620a6a289c05700aa01446b283c51ab9134e02980511a0a043c67444b380aa01440e98d628917156436643c18c7e3e52190c4e506410b3e162807f0b3a08d2158c2c50b364cf214dc33507ed090e33a9388847b16342728fec816b02d43f3421f8b1a1a020fec43522c902d68d688730142015c0298051003e00540fe840d01f20914351862709a6132c05a886b116a03a47038e3b0852390205ac05300a2005400f840d01f2091435184cb0862015410f80e9266638cc23e80b4843f01440298015003e103407c86a302be015442c82a11f5a0b1c83d41fd8fc646b4475887300a601440fe823d03c2113410f423d80a6057c02a82a1058e0ccc9c383390bc208f421e88ad115221fa11ed16310e507f602a805300a2007c00a80f91146091435186010862057c80f87ad0e2e456c1504175883e2a220b9c45310a105c60dd88c882df05fc330416183ea0ada0a7c045160105364ae828b0bb2177c8c9414b89de066428a413f94aa289a09ac64d026d049e2478802823301740318dd4821311941ea8b3c820f10d45eb4101959e09945aa40e1857a0ac206ac265159902ce21384251eb1023e05c8d18806319d42dd40238bde00462048407005d002e01c8885033201441b880110002064404b91e50c2e002c08480b30072064404b91e50c2e0dc40088001110a01440cc835d0016034c7fe904721a2008c0a5803121ae0a9481e8d230dfa0a6c7338e5b1d12370474681610282023a018c3710022000401c8191012e47940a580230166185c442805106ba1e7400580af0132025482390d106de0dac08080e1006203546078409095e129c33184e081c30dc439240318522038474c8e091cd23a4474b8e931b86336c01881272275038626d829101a6221406a8c0f08121d5408380e1023206f47308dc71d42023c75440e19b7e3a1473f8e5901c2381208cc4bf05d604d47068e9d0226046209ac2eb047a1edc39f873d0e161b44167817302ea380446b41079cca39ac7388e6d1ce6395c11e804f112a108c1e041018072066419c81ba816700e40c8809723ca066408083710072064404b91e506ba0dbc00880510002185c0a6802301fe221400580d3208e434429b85ef0dfa101420480b3054a0a6c09a816f020d04d607f81431ade)) (q (ReplayFast.packedGroup 6 0x2f3423b8c2c85eb15244b98b29179a200c61641bd94ae11dc5224153812e02ac1fb408580f60ce430b807b0a860cf4042819106ba21cc04b8099207a4adc2e1408580f617ec27583cd00020cf41978fab0c3211542a1837906a621dc30b85390d3a05648dc82ad010a2fcc22c802301be0aa417c842e810b01ec27586170bf63eac30c845502b20ab42a192b70b260cd45b98a8906020bd48a0810b02a6025404291ef037a22543e882d1120d1a7630b869d216e00cc8a0487780f617ec19e800109d60cbc7d5861908aa46e430b81cd005e008c50b80df10ee1c9e55d82ac885f129421742fb86b21e9a17ac2f505f51ade27583430e4d12ae2758617029601241ed926e879b01ec27586170bf618640008543079a22a45f98de903660dac19a845906720d5c197836707ee40f49378023012a033435b84ab01be352c217c42f1b2d22a62a1807b079a0cd4454859307ee345c1ab903c915b0fdc06691df211222b21e6c3cd07a240f2456d1df20360fda454c6170a8635fc1ab833d11e249ba11bd1f3046d228e00086ae912b261c4c4898513021a2447c487f914621fc21c8894914710fc21a8be90a92292a450cbb30b122d6a44acbbd0a92290243fcba50a9228f243bc4a5048a259c7be487386ba002c937486f93ca2752435c5e9054e0a940a58b0c85cf1854173849f0cdd20264048f351745219607184fe90bf11f44e348598b120df49bb44ff89fe4c9a428c969087e2522352c32d0d9d0c56120800885870c54352408582f20b0c01e808501dd212e2b685ee908311cc4e9480b812a2f02402c5fd080217ba3b9caed08f22c82393c5fd0ada46e2384d14f0f891aee17280ac885f3f845ab896688570b6c16e80ac842317b43848420807f08b401f8230820f01142104105820e1aea04ec47f171501ee30c806b00f608442a58001149e027448b843d020a2914226842b14ca0aec8b784bd100a294a215c67d061e00c491f849f0b561c9c056410580f6152c5278619122e46ac21e8772813b01ec30c8211020a46ac2a58a4f122e10f430b881d0c321dcc1568a45085e2634215809d08ea294a217c44d149e245c7d687ad0e2e1e843a7843d103a000440282bf14a610bc0e784bd14ca0c3c405442f8c2e00042a18eab085e1c2409b4829a69e197240ec45d1431205618780311017189c405442f82be0bbc163842f22824254210477387f603a494c87a30e8a105227fd39124f9084630c821100d5134e91f83dd22a1099e23784d2813b039404e84ff2695084603d854b149e2aec03d854b14ae245c21c8619000204147d6816d0f561dac5458a5304222014522421180f6152c52b89170c3210e440191aa840f50745178bec80f7186403d806a83fb1644108407b95762fd44b7843d0c2e18140fe8a0104ce17c40008b4d1f5a081c0b187ad178a1c5c2fe82ef058e1dcc33a830f23ea19b4241849f093216c46098c11187a11d41ff8fc527a22e3c2c293e500f643aa3b9c1fd17ea099c500896f188a081c5e2843d089a20543b98c12902b185c2154773969a29648b784bd057a2af413c81b70da61dca404c43d086a25222dcc47f22e510be30b83f90bda2fe4154834701fe10ba127c617049d10ae2fe844d066646346938a1709e22342127c24f04a216e20fec61903fa01aa0b4c67502d107f6000826703fa00c4187862717ea181430b880b101225bc2268c13178a187c59141fd97ea2aec30c8c450c0a185c4b7843d1f5a1e843a781fd18260ffc247842b085a0b1c07f87d683fb2d344b7843d188a0afc99382c70856120c4d69365178a176c0af81fc901719d424584dd093e16aa404c4991ae647d417385aa84cf099c6124799839a2fe2133c79904ce2fd2402c5fd08024f6c19d8333065a00bc8dc84f11605099e15f93f9264e31141638266900711dc9d14799984a1e643fccabb210d1e6655d8a01164629645a6816b12de062c22280e51c4231f43cc81d91d8d1fce31d863d18811fbe30b853917f20d4c2e1470d88861c32067c67d0306033a3f6c47d0de507ee0c1885f03f62c2a2d9c5b324b60f4c89747e784623fa401f47e58be647fa3f1c58f25ad134e21c84d2825304a423047e1964a19b23e7c585206505a60b4866a8f6f026405481868eff18546b5476d9cba34c2385c67705fa1c2a3b4c25106211d561f9848a80630b94018473f8c1a05a49bc42e1858a0b8239ed0df04591a2693486890b5d1c9e0c284e08e4b18143404015802a29e2011c0150045004600a801082d300540b44043802a010a385c01519c101ee00a807a88b3005422c4709802a21da0fdc01503f50c3600a830c855f005415744f3802a13ca37ec015209d1bb600a877e811b005404646d1802a3e8a367c01515410fce00a83f287e300541f846af802a48c2356c01524791aa600a91c08d2f00548ec4661802a450a313c01522c1174600a91388b7700547f140ad802a02b22d5c0151f6d00be00a802e8adb00547d24545a5e24b1a295c16305e5144e24c822489ef0b7c9fb856d0de1134e24287688917005433a86ec87c31b9434281f6878b384c2e893d0863b1c9c97942e18b3a01fc11942ab8af20ada134c3dd0959070e00a8f3709da070c1a081f50045089623593750ae24472111c2bf027505c605285ee81eb126433a9358814b005427b40a38932) (q (ReplayFast.packedGroup 6 0x26524edc99108ea2a1a4ecc9d9135211c44d249d988fe11d457849838802260c4eac31b08d9270e23a8473138513ce27991b8939b038c8c4902c933b26740768a9a878f18743d187a50ee20f1a4e3c06700ca47f24e0d3eb0d01190e322864290471f6c41149b788fa2e6a4c2c9a308e626a24c1c40115f226b24c0c8d3229a201a4bfc163126525de1328aa692e30b3c02882e092d318f47c6496794221fac0d58a6685a333d4168894c92bb16244a049518ada07ac9324933937205b44fd490392064d344998b46849f09341274055a44e015227bc65309ed05be160816e869b02ec1a640b78b9a02da48cc0b91231037620e80dc809313d40244949819a2e5a49cc02b16050b9e33a82e68233017c08c49318bee3eca296c63d1c450f1e2f9852c828f18ec8534003809e000a05bc641078d02260a3808880df02dc03749298b2e330a48cc3b9222924566e58a30920726dc481816d13f1244e23a8ae090df21bc21f936a9223352c7bf4909808a0d12386c5d70c7a2664505870d12ed23ee4e88475173d23e631e8999086a300a478c4551efd23be47789f508e62722477c47509022dea475c1d71e99236e8688c9891b3077c7fd48d7927210f45ac48c18c961934116414b88e2052a45acbed08f22dc242fc8e523162372408d2e91655190e4e08643090211d45ad427d902209f442f48ad915a269423e89a2915b11fc2408adc908321044ed847d1391210623f848116c1190e32189c110820492454c4811401227e584843d125922569f18c2e8ccf199c612487f90fe277423d8bbe90ff11dc23f89fa90ef2c7421f8afa8a5314a45b1848113b9218e5e1843f17e121461bc8351068920cea00846a902309f44ec47ef913e21423eeca9308f22ae23ebc7d713c211f44e747d788fe12045b347c19aae28dc23d8982894f0d4c25347a78fde11fc3d346ed8f0646d2356c2c5264e04ec7fd813700ee135417f925d0d59028e2f480a28d3b20ac529468b8d12272c23989f68d13120423a8b7c878b10044d6846d092e4b6a0e7c1cf078919de80b8aa9180115269558b128a5311fc23e89ca839f175c208407b839e01ea286c3310d9d028e2f68499175a028a277c2c50dc50c363028603160d0c06419910d0cd50216498894680f7021416f807a83274a64584407b8326021430a807b0bf618642a1830d008e0c0433a91f5093219b4277859b17e62a941518ff9055913be5b9903b036a102c7f44301861a0c02232c615145a48fa186c193010a185403d85fb0c320004275830d0cea0c3c01882e723ea1264056803308ca1f5c368818505820c42232cb732076102c8dc430d80f6064c04286150bf618640008543008e0cd418682ad08ca2fcc5c286ed0957037c1524465836a0734151430d8a8613ac00086150bf619dc269923f22a211945f982c1061a228c5e480232282218c255446596e606d40e68a2c837b20445954193810a0b7c294854300f64adc04286150bf6064c325850d0fc20bd40538032832714a4a1080850c2a01ec30c85430a2a13bc55d82ad037a064c33a84648a5301ec04285431afe194c9fc44ab88aa129c4568095050d0bd630a87e10cda096c15441bd837a21fc17a8a452746245a232caa50cd910be23c868b17390f362c88b86865f19f47e342f992ea162c491427784ee2bac5df427788ee2c5212ec63b0c7a3142042c085039f0ce403d417d809a21b20a5c47d16f9021603d814b0a9202145e68c4b0c7605f42c28599172609dc5fd417d8c021524594807b0a8625cc22180e90c3e073c60b85ed09da0cd46c7408580f6021432985930b3601ec2a1817d039a4f4a042c07b065e01ec2a18d7f09d602142fd86190be2000419a842f129a2ea47d687a30f5a1c5c8dc80dd242e0ab459f825d0d5e0f3417c442f9432150c498842f01d2073a217c95b12f61b6c4a0432f95f62ccc58483350db62ba217ccb63179e428c27f89dc839f4f2c28a414b8296200c2f082f9034e2914514807b066a407c3d186ff0e8a0a242ef8c9d039d0be603d8543256e0cd453086e1039f200c217414b9006052a0bec4eb0c2e17ec937853906a61a720a5c07b0296161419a842e829705f403d85fb0a86021430c81cf055a19f47fb832f008e13ac30b85fb16e606d40a58049095649bc1ab83590a521a742058aad08ca13620e7c00100f605f42a1861710e613ac2fd825d0d5e073c21891b9142e037c1228913086a256a0e7c61702fa01ec02385fb000213ac12e80230d5e06d42a1887300f60be4000833509d6185c04285fb0a8646e450b8ac901be073c15281550b561a2412283791232244c488891512b60d1c300847d091e1f72344c4d522cd0be603d84eb0c2e17ec8dc8a1701be0a9435182c71232244c48a895b2556123c3e0874284bb13ac30b85fb0a86052c0ac417d80f613ac30b80850bf618642a192b71bd2097415682fb05f205f4019939522810bee344836705f5037606e8a8884bb01ec2a18d7f0ca613ac6f492b704ba4f4a17dcd7f0c964adc27082fb09bd200e5228435149d1fbe51a848113091e9e23e8982885f10bc51446899afe192c95b84e109ba0d5c3d3425d8c2e073402487ef04ba0a8a217ca3914ca291423e938c810b01ec19c8085060321fc17a8a571452245c1808a44879b45ec5b943018d12293a0dec1bd0a92) (ReplayFast.packedGroup 6 0x26bc27187a78c2e20122f0c5e10f4d27964f891cc93a317f420080a30bdd27362c689c380f60f1a4dfc58d078d02de2a58a69137e02da1e3c5f1078e173c2e691fe8967207c4ed84b3150d264640f89908d7b1af459148f9a0e61e8c3b888f9139a46324d7cae5090226ba4dfc58f0b1a29a24cec9f508fa11fc4c8496998fe17342ec902c91f341cc37987a313b62264489454581d21512478c6751e7107ce27e81f28d5713e435541a589ea0692439c5fd21e921ae23789c290b318f442c412988ea04a20e1c5fb03851f6e1b8887288cb0b6423246778cfa19da02bc06700ad130630484c0859b047c16646bd8b1a2ba235bc81f143502de0d580b6848716c412143938b1a2e6a0e2c1c51ad20e4a1ecd3710b1a2a3c4e5861b16c50b4e6f687a70de5033e16980cf1255085681f821507b10cae2fe832a816f02dc59d86808c87207c54945e19f7e22b22d5d4151709136e2cd8c32810b0ce404244d58bf61f6c2008191a7b61ada0bec2ad23cd02160428abb00f61ddc30c82ad0aa63dfc1b78d8a81f30afc9fb4085867203e430c8abb010a01ec2f082ad11e1052e0d48efe81f33eac042c0850cea0b9c32185fb02f9021619c8777010a190c61f807b01f223e42cd93e70bf6459c2de932705ba0b6c2d5814b09aa134426d835d06b636620a5c0850c862aec03d80f9057e4c9c16e861902720e6c03b87c3067a166c156819110d60db46c340f9829624e4771801b01f21af247cc2c51ff607ac6c787fb829e00420a5c7fb27d6052c7c646438672190a386ca3109c1190e3bb8abb0c324adc2f0c36d06e20ab46c3417d8c2a0b7c00682f5257200ca042c33900f61864042817d13d617844a389e90c7a2f3a2f0c27d26e1073e5ac8589174d05f6042817d00f627ac30a82bd05be4fdc0f487e10cea3eac30c85e1039e190c386863d13751c36595861b1411190e4b4899c8bc34dbc13ec0f50c85021603d85f10bc218743d187a90f421dec7d7870d010a27ac4a389d111f2210413e89e50fad021638685e100f618743d1817d086a24a404288f908fa11fc4df470d80f627ac0e7870c93d724a40be49d193a22d648518ba6933b2cac30d89ea839f1914620417d82fa01ec0e7937127d627a42e685d90c7a187459587a3205a1bfc4ce9405149a26342dc8a42839f073c0be807b01ea4fac30c8643275e27a634086050c062c1c4f48bf11749073e0be807b27d6073c2f0861d0f4614a447cc5f10f1e1bcc47c41cf82fa4fac03d870c82fb2aec30c8593256e13b40be8b5d06da0ab46a58d86821304242bd417d839e0b7c0be41cf8c322aec15684ed0bf605f430a82e700660a920bec777157601ec0be81ce951716dc6a6470d8e1a17345454b5d86e21452386c52915162d7438649b7936e2f5a620c947037a186c5c58906951714a47c6486b90d6145246bc8d7151610d449d40a186da028217dc55305f5306e367841f0d59304652b8479147115263d187450a9114361a1850c98132fdc58983c115d1300e1b4836d09b130062c48c508a93152457d4bf794ea1644574461b81da4904973861a97e303b463f4befa1462caa003c2d1000d2fa630c8642946f0e340e24929925201041ec41cf8c421e8c3a289fd0f4e073c51b4581871a0f942c08ab907a2020226dc4db07be189a0e5d1f322f905f627692b70b260db41b88279119a47cc11b81cb02f92f9e21d93ee820705440814bc9a7762ada06ac0d514c51d8e3028762978f3294617457d8afa29825c0cd4f1d75009e012802709f50fce1f98b810cc21382309d0470f3a08c2143c153224d085e22a8286819f085c06745b79aba074c6ba40d581aa2d4a2dac5b70b6a02b2253c613248a19b429b815d094d2f0e5b1859115392e7e5cf8a5897832e4c2c68c3a977b06ac54d4bb18b5613825d6cbf7178d198e1c68cfd08d617b433183e4974716345b14ba18bda15ea5cfc58d147127f650d8591147127be4fe89df086627ba5cbcb5b15992e46491859112812c065808c2497030fcc1d94b7f989e161c6214b7b84be4d7a57ccaf909b12de62f990f296ef1854152909b0cdd2dae0aa866e96b716445cc4b47984a16345c3491188aa244257cd00315f12cf65d8847108fa2de259dc5cf1535254e4a9847f08e227da592c59521d52c868af9446962f163432341f3972207ca58ac5f321992c2e23e8b8e96070e241ef42e38eee0b8a525ca4b15992c062c78ab695f335b40c384e095d711c423f89e295cf163c4cf4acf97ae4c8c5e74ab19562310a55cc09701321712559c63b16ed2ac62c68b98955b19e431a4aa1928216344b74a9b8be6374a547cb87087e2d8a545c44311ad29fe1ea857e94f300d409c430b962e11a2077c30b01dd299e5478abd0b222e3a520ca411245292e2c78c42891b2cec2468ba1090a3022524c43d088a2daa520c58f12dd28f60368ae6947733ac0e98cec8afb161c52c451d8afa146c28e8f6e8afb3c8c28c8f2e814b15f42bf8069014923366b188cd1aa528de5ae8a4894630f3c26e4a2f980a307c2478c5484d728bc5f68c37091e09aa517d431287a09aa513c0cd07ed288636e81dc92a72ed423a89dc8297052c4a94a1196d211d44df49f59326120454149e589d2168c9d584230a41278615f846d14fe00444c2c6270079244e4c284811225276e4ed848108e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c5e4472b84d203f2021cb210bf221fc1628277066a26d439591810e5a18444b882b709664aec29a8057008523d62ab8bf2831f23d40c743db8a7214f41ed90b48a5f056c2974ad3836e09e47854ac38b3617ec8b34abf92662eea55cc16b0e2e1b2c1798b7b2655231e32582c500ee4104463414d8bea05321f8c3f103292ab62fb863d0a5a17743804a9f83a62332549c47122aa4a624cac5f313292a3e22b84a4950f02341ee84de94ef0e846fa4989931229da0bfc17f015905de0db8caf01af035c0bb4a5b81e615b206bca5b01ae4f6453b4a5b94b6035c55f4a8582ba1aa22b4c1df0ad1118e2d08659203a0dec2314a838c8e4e9434049d18c1e27424acc16d12b129f62fc867922cd218623b80e9088221844f7c6ff0e8a27ba53dc7450dfe178623f85e094d3168c2c3812493df0a2c2ef93b4939f0b1c867497f81ca4dfc295490ba3663ef2480c07b0de521be4e78b4c8c87190c4b7430f955e09945294031861e0b9c01880ac895333dc25484d88ac316242b047eb836606c401747098c220ab2351c86f13dd022e351808b120223fc485870911f90a6612d8c0f0531146e28d81d714bd16c62d887eb15ae06a453e4933926605944bf8b48949b15446f44a37977213ca4fdc06500d20eca419c1111a81160603d86010d01144e2ca8a370b01133633a8512802b0afc2ca838d19fa359c41985e70bda133400a485988e6216248ec5f7253516de07b8e20816702cc7b143238646293448e40b381663a142118e7c83a727ec53481d30b6e109c6844a699a9a109c68348f582aa055c9a145c5a4ba2ae498785c4911b2d5c44688f502263412446c88d19d12936132892294872a741328b3e8647099449a430186460c024fdc9fb084e343251ac43b149d28c69a186f1093e16d2511ca4f12ef25dc5a14a0b815642e2502c6b5014e41fa3e8c7d1140a282c0878d0d03ae3422505cd6303ae35ea502cd99021e346a4fdc5b71e0127d64a4816893e3184455649eb8c9a04ea4f4c64d056527961e885c493b715b41b7842093a701ec3cf46638be6198a474c0671d6a23a24e8c5510c65273e52c8265157907ee21881fb1a9527360f581a49393185433f40518466014411a49c58cc208d24e1c5571b2926ee1a1856c936b17e44da44ab895617ba4dac6730161028e0518022935703fc15249678c22259a4d1c60721dd26868188a0c933b10042fe804727f908de0cc8236933707447018008932f17d42fb8afa932b17d42fb8af493230af49fc4989953e03b44d049678cf24b124abc1ad15c524a65a1919d16a924968bc902117cd246e1328a74921f243c8258a1a921f06ac0d78a28921b163c50d43158c2217e418a82a091f318ec9ab46438c8624340d6891a91df00a45bb48ad8f862d2a454c0332022042a189c64b0ca60c4a11ec5f308fa08f23e0c1070d491e4631d8be28e131c245ce44c58e4a0af426282df0fc101e630a80788e4b0b7c867466399a23fbc8668b2b035e2b0a185c4010615190e0d7890e8b6313f44b34501a63a2caa1f2c06700ca08c203cc2df054500562ca83b30af6447c03c801484d30f9415f8cfd0bda09a21f2c595057e198c5c68cfc84d30e341f28d67106609a2259c02d2621129e2448b0887b3163c5de43c7936211fc57d43c58b6213c425343a98b1e29d20b9c17308de11d44fd4173981a11ec4fb4125a34e30743b740b7810a02dc5c78085016e05cc4e2807b024a2c8c500896901ca25ba0b9c085016e22a404280b700f6049437983a9078a1814340863f078e25a4072817301ea304a1e3cb2701ea2c3a1e2c07b160a25a40728956875301ec37989e714061814340863f01ea27ca169c61910122eaa13ec67505ce18542da866b001a127435d40b7816e049413e8ded0f82270a13ec50115d1049604281251bb102de05b850100f62aec042827d075237641e2881f05a618544e882df078e49844ed42d380f6207c59c89cf15262dd44a1843d05a50f1603d8b2b15da18f41e243a984fa02dc280807b024a24a41d443c58c2a274456f89130e490ea6574881f0c8618544e88a850c0a12ca13ec0b700f6021413e8dd90de60f1434542d3a65a0ea213ec07b0c0202dc2808abb024a09f449482d307b2113447c43d980f629a483987ad0e2e24940b1908514450b4e569881f14f509f603d892911dd0496042892914cd02de05b937100f60f1c05b807b010a0f6435e40b78c320b4c05b827d0fad02de16980b70a0201ec30c8791115a273c4e480f50c7a161c09248ad915a37b44b480ed146922b62c38b610b722dba3c8cadd165618f42c3879085a702dc280807b1312191416988ac931341cc3d187450dfe1bcc2c38b2b16c217844e440b780f602dc456881f22f6267205bc50100f602148bd8a6711de02dc40f896901da2a0a05bc0b7144523be4c889a28f2326ec56f45e181da4b92280c5e10a0216344e6847909021e4447789ab1bda2622477c47308f2185403d89d111dd1e4630a807b12521e444d5881f132d1e464e8868a8bc314044e6848108e611f49b880f513a514062c6807b139a11e424084730bc2140440f8759132a1e44477c8ef063247323c8c75900f6279403d8a0b140a41cc30b87a30f2220124cac929132a266c4d7c61709e22012280c4810b1a01ec4da891320e61e8c3b887590a02) (ReplayFast.packedGroup 6 0x297c8da8a648d8b19e43b045099576286c51482ad0c221fdc2a186c514b2243c48686db14721424071919914a618fc23985028db719e42fe83e08d8b18441d3c5570fed0a2e5c5891684071adc2fc898d02c60a2c33c8203148a113c36d86110fee150c36288050a1629642848a1b22f60e9c8b346c5931a294c23a8a650c760ba457c86c505ba42f451546c5a4c20ae450d81df126204b447b86c514b20cfc4fe46db889e20b4306900d0e7e127c16f877d0de20aa424cc5270931080e4c686db0e2211fc1018545149d1b6e4c687452452293a101c98d02c60bcc17782c7149e11fc2e8820324c2286a145c98d02c60ba435b8a5703160a2c52280f70882388497687090c5a218453286c9902e293a145c98d14ae11ec174818b02c60a2c14787050dfe1b24388932b204a0b1c9308a1b126232148908c9a851711ec2fb86db05e61c4436186ff26560a2c2ec89310f1e286c8bd872314c11b6e0d3825f0db6286c23d85f7207e298431e87230e5f4cb485347238afa0cfc37046db88f6080410193f08d6f26345318a2901ca1adc522807b157628cc0b186db14ae11ec222862112d24f7c63e87ad0b0a080c0d38a1b057a2ae236dca630db61e8c839861d08ba299236dca331452298c37f828f0516069c2e980b71bde0b1c93086bf867e048a35bc98d1452027453146b18be22a0a34fc07b20e510ae21590ce8d37162490944c58ce6183426241018202299230dc323122d174661885d926f516be0d68265113228822bbcbbf008615121d3c40108da0e9c4c1454da5e210522a4c1ff1425091612289788a3b0cfc042407995760ab403c4515a77e0b7c93c80df0ba1135615f933d01f9133615e91b48657025c12b832a898703b40a644b9808e14520eac1d519b112668f982b887c716443dc43bd83e22e0a1d0c51d0e5d0cae21582b885ab287c52e8ac103522c9a133c47f0c35064e32885ee832317dc34f41458c1212241fd84330c7617d49ab80210f221ef4559869b028a02e43a883bd04921bec216411b8322001c08d88770a92064a08dc92d023611740c88afb000e110c2a4901e837b01ec30e411b83222bec99a8b330322001c2a4916e81470cd404240078236001c595863d065606f403d819115f62ba423e86f30d021174599400783220cac0038b3315f62ba436d8b08800f099c19580850bf621a408d8007036206cc30a80a2800f29d41958267023612640c88ae9010a13349b289b1010e03ec036800682372c240c88877163a2bec1958ae908fa046a15dc2bb03d20b5415a432b866a099e5918b090c0a0cac1f18b1d0742099c584819115f610d494c87a30e8a455c00a8ae887c72c240c887d915f50e86584819115f610d494c87a30e8a26c4914892c84cf2c240c88afb086a2a4c589419195762c2456c833315d2064458e847908724a643d5876b125a05b413384c310562c4a195cb2b04a301ec8e64191913e0ccc574825116260cac03d83a1166618ec1f182c7032226b424183ad0b42140466e932717ee12e20c8c4010bfa21a40c844b9916e26c21f1c3a116660944589833306560214023886913a61cb42d0848322d20f8c280839110da066c9b2802e87c7094458984d506550e8612880f516250cae591825116260cac07a8b32865701ec1288b1306662ba491d84e309ca1e9c594425187422ccc8b7832b04a22c22195c3a1166645bc3d287a308ae0ccc57485f113620f8c604832b17dd0f8e4d883a1166645bc3d687170f4a0ccc574847308ae17c456c92f9181206f44968163139e0bba1d0c33315d211cc31f85fd0cea11749e8858522ce2fda128c2bf097908e648d8a288357466c6c64175834e44120a5d1a70ef21c1c14485d90a05050651281ab14d9048e0db8123157a2c8c156814a824705d40a0890f024629d411c8c910f4508e630e8605154d048e0a081750472243c0db827904a22b6448d812284a305040ba881e84731adc514417580f605020a5c27910de052c52c414184f203540db80d702470ab477f411ba2aa16ba069d403185d03162ec8ddc815f025c1288af2800b00149078d5a811f1ac408b407181b605d2002cd5b000a0d747914005817a37ac0628ecb015e3ca40478ae51e4e00141ce83a11e4a33dc22b8eb902460504038811b01a6036484d8e7680e31afc3a0884e800b2b9479383b9018a3b2c05e8deb015e3ca404a89190e761ce438f868f20a638cc03880050692109c56f4071817a37ac06280711d9502be1b78d5a80e302bc5718070811f023c5728f271e5612e439b408f9e562bb47918af51bd61cdc02e804f15ca3c9c04783e315ca3c9c1dd8d5b018e3c7c11c8f190e461ce4394868f0aee3c9418b83a10a9a3ae22bbc0af012e15dc58387651df6454c0fc8ae300e92c1e1ce831b1a050f8e79783e3160d1a5622b869487c7013c5728f27077602bc11f83e306992c1e78f80c71ab52bd605e8d5a8e472b943918f268e6f3b2c0628d5a87c71cdc1f18eb895db0d746ad4ae58192356a571c1231d712b7e3e18e7695af323c32a4a2d834e4ada13bc5f904ed26d681d8b73081521fe2e990228e574ec496045d18c2a28b49a142778ce6209a021c27700862c840fc872b10fd010e55d8042832b0abc2e88194808709dc0218bc910fe26d433f8fcb28122c824dad41f10fd1cb603d92968087)) (q (ReplayFast.packedGroup 6 0x2c7444a833920fa199a04bc04300e6025c21e8bdb08e60ccc52440978086257c2398333127901ce222847908720ccc49d40278c2a0fbc013830100e6114c54c8a6b012e194c4fd80f50eaa04cc0c082e514620e1204bc0730a12009c54c830307de194c2298a6b093a19d432889fb06020ccc07a81870a9e02fc4cd83f3070a0b7c37882a90ae600ca039c3ef0cea009c328865313f60c04199806b0ab2025c1688e43055a4a9c181915100e6045427085b506de034208ad04719fd025e3288653058a0cbc091407387de009c32989fb0ca20c0419988a90cea03d417a811505b2266c3ef402787de0c0433a802700e643ac592859d1152048c16c82f480e7009c1f7867500e6127403585590cde137c84c8cb680e70fbc32789fb004e01cc1808337012e19d40358559196e0ab416c818506221e0463b43378cea02b40358559196e0ab491f82d922a2132c3b443018cea127c5b588f080e70fbc33a84e109b2127458f85590f7d009e19983ef0cea03d425885f91162114c54c8a6b267a0c045928d6d093a167445485490bde009c99c83711ffa0ec419b8581034247a41a48073022a1d521a4c1b70cee0d222a4d33d0b3a17e4592833301ea380c9e943498e1600c4168844a80e70dc42ce81b70c3201cc1a481ff110e112c67d8a15086e15221a4c1b70062186c32183491e05111e2ba85c0816b23345458a9f088e1d4c38d8879016904be2259289021e04ba225ca3b19e10d2654588cd153e0efc18b834912ee1c843ab928908951b2636680308d8b099455b46b7956e09945a4469d8e0e26ca30fc5890c7a11cc1be8fc3197e45722e8d325185516062fc8557267a17bc1a2859509f515f63078aaa89ef114c33c85570c621c247ec44f5858a020a279c5d3037913be86d8030885b1caca1c43bd925a0e9e0d680308663161c2c0428b8b1a11e42ea427d8ee206b458c4175919200c20b4c44f0c1a05a424f877d093a19e41d38115812e0b9413e82f481f3114ca034041808213ca018cabb006201060ba828b0ce617e415f800d022a304402080e314520b7c07c86f109ea077c2d08655155a13dc530428b801a0454608804101c628a4531807b09ea25a20bac11514ca05d45cf863b001a304451c804101c628a42fb8a57157628cc38087bd0bbe1d2c216828b148905d6532863b001a0454608804101c628a42fb817513fa03f43c787b90f46404c34f828f14c6069c2ab92b682eb04541f58a610dc2166c532863b001a0afc608804101c628a42fb85810f761ecc3dc8a630f123ebc80991b5051e05d452f41158082038c514800d14ae0afc0df8115104e40cc2fc8a4500864d9c5314115801a2aec08a8a6304ee29945148a3314ae0cc4522891712b2293a198c00d15760454531827714ca28cc52b828b922e28d40068a570082245c0b68a2901c64c9c163902527361c3c38a85d31f5e1dac7f591910d3904565148a330082038c0068a570c3219fc48b82ad088a05b44a782c700f618544d58114808320b4145857d0c3e0cc415f8041008e0c7e80381ba80832aec2e8882d051615f430f8331173e003460882bf0bfa28a42fb8a330082020c530863d0f1e1c4427f4041857e17f446383bd00a2010460d856d063e3ff49df89c880a3192c0288bae877b07ac1de827f11810cc615f84ef06620d0c60d81eb03620ef4460892b118e09fa30fc57d0ba20afc58845d186660a2a2becabb006328cc48b898d006228a227ac6e113fa45ec530428b945213d4531800d148a010c14544f59576003427a8a65148a28a452b8a330afa26340b580ed0d9115f6006942489eb2914514800d14ae18343398abb1466218448b44f38d6e245a217c7db186510b623e8416882b13d43cc42a189d62932134c47117f9005600a82688407046c59841079046010a07fc63b085d003648b8a29001a263455d8a3300630394101400d820e00345328031148a13cc53189f1149e10c430483fb05421d0c7d7874f082a294c2478feb085a0b1c07f8241182a4efa20ac2a10e863ebc3a4877509e6298c083800d14ca293c30487950a8619e499382c70cba3fac241822514c2431494a855114b10a862798a63020e00c4522891713e2293c1fd843105421052279c91700622914150807b0886293c1fd929c854303a451440318542298c2fe882d089a00c452984010666463419d8339173e03c452c875909e6297a150c10712cd00c6527800d14ca0ffc2478107001a299448b843d00f61cb43b182c701fe0a9415082bf0c2e1ed2006c107105a19d407a8a53001a14245278a6307fe17c40188a451e76113424184e107ea0fbc51c8fc504fa2982018c1070a12298c514845d01ea294c30f8916801b245c0c0815f0cea041c55d8a33105a293c2848a631f5a1eb438b82ef058e18544778031001a2a94151450988a63f5a1d3c6271761041e1d381070ff2298c33c850903ee4ffc52c45098cf217e434241079452041c52283a7122e28e423e89fd0ba2293a1d3c727020e29142fc8679239e245c51483a70afa14240588a388a1303a423e814c874f166c8b341078e4e18441d385090e4e473c530863d0c221fdc2a18a2914b215f427386c51472041c2008a5308e61f92083d1cf14c22964273857d0c221fdc2a1844f0cf20b142fe8793020e038c07892370f0e1f1c8b38a370efe) (ReplayFast.packedGroup 6 0x207c39288368447015403d8733037e16343d6871700ae050402e80610de61204400917b09fe20dc07188f710a9015e111805500f6239402b918a8447239402a807b0446015e3c387a500ad088e111805500f6018c03088dd111602142c481a70ace1774003922d10cd088e19a88dc83eb07ac4dd41bf80c601742c69184830f028c02a4057800e188202acabb10ea015c02a884c80af015c4338129835200c202bc86700ae016e132803080af016c02e806104121bac809828f01ca1fa202ac991030e01544068abb10f6015c465805f00c6017445c83ff0252058c3f84187830e234c0df88ed0cf217e415e8082837f23b433c805b00ae018c03081f50f161d7c11181bf044a11d4977422580ae23b42fc806300c222f497184810dca220a111c05f00c622fc8c188ae83eb217c0dfc59b14fa23b20c3c05b1576015c02f806300ba061c465887b02d604a41ff88b8830f017c0318141229a1b0480c845f1186015e02b899111e505ee2f98b1680b701544034057a2f6050402d88e5057a015c44588ed02f601540318061100e120497186e311b905ee33c88d280af01541d8863b02f6201c0318061229a1b1c365878900ad05ee2c4888a82832aec43a405b957621d447682bd0b3a4cf40a08409080e016a0a0c657028223b415e859d267a504a0a0c8ed057a167499e936508ce0e2c02dc8ed00aa016c0318061100e234c472898108f61b1c971878911ba4c343f582a080ab01544764119889a1a9202acabb02f6509402a811900be018c8238d2a80ab015407e911d03ea18440a085f900b6494c2bc93bf142e296c205414781d22efa0a0c05501fa0afc2fc81410c1a19cc32a856f07462014021414180aa03f400a8875057e17e4308932704460adc16382dd052207d4a128797030e0504407881310421f5440c882f0bee05b42c88479028d05062fc805f00c601740a0862b0caa09e42b88b8082831b340df8140830f03f415f89ff030d088e15f805b00be018c02e932705ba0b6c7608dcf056e0e3c33081f50af200f401141bf8496423202bc5670b96191a02ac055037e088c162811900be01740308dcd0e6204ec0f7804500ae4efc92e93388447015408c81bf07d608920dfc055058a016c8bd8119027206fc92e92da837f0b1409c81bf04ee0e1c11390e3058a04e41119365238e08d434b9260844f0b1409c89ad02ae0c2a02ac05b0bf2089c339832900ee01f4162830924b2015410e84a10d760ad2194c2c522f619cc03f85f900be018c030942d1d7a087432a4227858a089c02f806311a623cc461845f0eba1d7c3c487cb24c20adc8bd82c70432217c66a82a18542237a113c07f00fa016c8bd89390606101c4ea422586520e6419393be82f7017c0318061044a0b1499e8397043a3af48e785f90cf202c49f391cf0bf219e40588d3f0cf20b1499e83ab02f6089c8cc83ee875719e422984dc872f04648e785f90cf202c469f91cf0bf219e4058839711c20eaa1cbc39726c2101c23443ab858a19e41f742258cf2017c02e806108a60eac1f98225220e13646b683ed044e373408c85711a7d0fb63298b10844b0fcc1d5867907da0fd40bd84cf080608946018530844b0fcc1d183ab07ea222c23e84cf0ca60892201c05f00ba01841138dcd023215c496c43f587ea48e21d5c6790bf20fcc2cc83aa87e719e42fc925887b306a440d43ab87c22372112d33d10ce0e8c33c883707b221f4239889301ea0894235911d0b3e4d5443883ab12290fbe2fc933d01620e8c44e847d11150f662ca90e91136225c02e806123161b9c48f43b188f611e43fe43858a4e2a920e2c5ed0802100c0e2434989fa0cde30c81228663186403d881f040508b63f3822c8623425c11a43039c3200ba0c6cf8b03190c064878abc85eb36644198d1a85d73d1c7b282eb1dad0b66301861d0f461ea437f877b18a60a22128c4e50a8e0f62106cb7f066a34f20eacc8b0ca9061e00a8a78830b25cc2a3896e8283338c0ea8cd6826710dc21d8bbe822b03dc8238037027104162a392bc812f025c0a08b04812f06b404b40d1a576471a05fc7090fed025e0d48aa2800f1ddc19c800680e70a3c1014007800e25bc21e8bf4800f025c3bb833300e6045431f800700f602fc21e8605043e24fa05fc0970eee0ccc003807b137e2dba04bc2070b0e18f4003807b103a1a02039c0bf0c32352c07a8105012e01cc46b8589000e240205fc0731305025e03989830a0d01ce03983330c32352c07a8105017e18f41988007800e0ccc3bb40738666141a003c7771306025c09980d108e610c403980070c8a061421e888116de1d641288b6d0c0220545ba418580f624fc49d86052399025e19980968267025c1998097067203442398b8e81a303440398b4104a204565ef843d12c5034604b833917ba10f44b04097841a11cc2388b63017e141c039807b012e11c45a091cc812f2ea43028250800f025c00380d1087a181408a82511209045623a843d12c9034600380d108ea2f82068c097134e3efc4c34097800e025c068811513c6279c239833f14210456068848108ea2da419f8bdc81a32bac47d4097800e10d404b8475176a11d4345833f1825025e4ee868b067e2802003c097000e14a405fc3351011001e32288031bda001a04bc333130501ce021843100f601cc04b918d01c6))) (q (q (ReplayFast.packedGroup 6 0xaf40de8991039d008e107917b057a008c0de93f9039f1e847d785f1287e090c1228243039e22842c484bd16cd09163c2878f167a46d4130424397a62e9c25e8bb28047083c3c280230bd6184430a8b6517a231245978bd9133216242b0878f06f611b45394023841e1e140c485fb0bde090c2fb802316ca2f4431e8245176e1024203830280470af40c4859b0bf623d4011943f128e1e3c99e8042848b16247ed42438bf62bf456e8af7165623d4274802315e2236434d420f8eb606242cd85fb0c2e13ac107820704862bf456e8551097245ec0118aef15b62ed4595921d177d090e2cd8243036630ca121c20f09d6185c3c286ff0312166c2fd80231866069c4d9917b040e13ac30b899124c23fec0ef82250aa2089e008829107b508965b28bd10d362eda0b4c1af02d1088e38085df0d0d08662e982890619083e0d889cc840f1fe400841bd841e01ec31081bd08ba081a107c07b20e61f240de420b87c62e6a104c1b3068202120e4c1b7016d069635885cd0bb2418200ac0150df5051600a8144811300540444173802a1a82045c0150d3100460b980110aa613ac2fd861706721f6c5c281a5082a40f445185a101be285c0e48d95116240247ef804308622dcc7fd94250432062c04541c98c2e004403d81730fb600042a981a5207a13ac19e8b85082a228c06f85fb0956008c16e85ab217628bc6c441a58c2e05cc3ed801100022e1403d855309d617ec1ac8fdf0412079c0ac4173802201ec000855309d617ec30b8173186637a495b8653237207241ac835d04121abc0e681a523ce0f6a0e4cc3309d6194c2a992b71bd210549e940118aa613ac00884150392082c6198de90ca64f4a105c55309d6004410541c98022154c10792b68023154c30b80110b2610bc6c5401186b2154c0e48011066a4d547b983571ef6185c27585fb0a662b247ef822308b2019453b888e8447154c1ae80110a66072419c83531efe3f7c30b84eb0bf62b2411185a514a2291c21b8978844709e412784650b8500460e485530c2e40f4024822309d6154c19a85fb0b263cdc80e84b9237200447e84223866a4d541ac835d09d6154c2fd8fdf11d246e4357820981be285c12241c9839213ac051855317f2154c104420f8aa613ac105cbf90413002c6c541c9839213ac2fd86170a6605620e4c4eb0aa60cd430b903d009207241ac8f7e839317ec0038f37203a0cf40118fd0837f03a429f41878dea34d20b9c9d10c9644120b4c58f0a0503e61878b44818b3084049c187183e024c0628bb5162603e46098a53035a2b6c60b88c512ca0ccc0b4827113ee0174072938e818b2c4c04980f918262b6c60b8a53035a259407480c5051e1914381877500b903160498b1301f2304c52981ad12ca15145f040938ce618345898c0d0126304c19c8965176a21844e18b4481273034589809318324ebc0628451201a150c529828b12ae2df413b8172818b024c60c8587275e30345da8b130b8e2592049cc0d1626072460b84e50ce618342fc8093037e1144806854314a606b4062828b16fa21cc34282bd02e6094455740c58c8203120e4c6730aaa0f120dfc6730c1a17e416f935913360aa40ad92ea80a7014c0134187957626440c3814180f605020c3c33513220cdc04281a705be2abc5be8b450b22061c5a081bd0f461ba4187820b0571061e5898c0d08f22f8421c897c82832c4c557881f182504ae07489ee812341148e3406380f624ba030cd950582411c018806111b608bc3ce800b0072192c33e8091000a0c44031812b13b611546a588eb122104ae19c811480c7411c030879d0582236c32583111b210186823806105820c4c11a406184ea483a02fc74d051d01762a3936280af038c48e40559a86044468e401580aa1864101805f00aa00543d18141037a180c46f805700c61c440c382ed058e090c095807b0c42174c02e80610392069c0d4851d104210fc40d41878282016c031412b80c6015400a87a3037a181403d88ab103e216a031c055002a1e8c0de8605049620ea02fc055002a1e8c031401580be005402b80550e4a018e34f81870379017e374805500c606fc104822500be04ac05141bf80c606fc41b83d910a906fe02a81a70146018c399805f037e088c421406380c6083c426822390ce06bc46e420f80c61ba402e80610412083c2c788dc80c71ba402a851d034e018a104c0150dfe015441884f30511061e30288b880c7050402e8061109a2b44018401590ce061c1258055002a1e9437480570be201740308063010a237448f88350b1a4d6c1e088df135e20fa031c6e9034e018c19c820880c7015437f82890bba1dc403142099086089444441878496050402a801505d2186435f40158446092c00a406380f6141200ac05f030e069c03180150257069c374814100aa186402e80610412099402040638dd2050402e8061106e0824132881a80bf1ba40a0805d11ba017c41b922f1035017e46e86e9028201740308015123e48bc4094015906a20c4031805f0eb6451c41f86c300ae017409580150fe9088e3d6871700aa0e74111822704960a8404288dc8543017c37f86e90d86050402e81a7044a20c4095828f10ca1fd2125d17b00ad089e1ce86e900ae015444b8085034e08948bd8836844b017403086a684471ccc0df805700aa01ec1118855114a) (ReplayFast.packedGroup 6 0xd840308063199a332465e8423124d018e2fe85f900c501862fd86510c9217e42fe864f191a2b5c04a854b0b59010601285f90bfa11540128041193e0182032c5fd01ed01862fe8fa88083007c1b8807b1991009600f864909be0dcc26e401f8bf20104063806500c2009400f80c318e2318c632823b017617ec0db81f90a2e2094174924f0dae1bdc13740c7818e066c0239130818f01842fc8041003f030c00f8c6080cb17ec2fc806480c317ec2fc806100cb15640358c7680c301842fc85fb00dd018603280170bf6179432885f90c9e31dc293806106da318411a8c73049e20e4621857b000d030e00b8c6680df2aec0914065802e319c01881d918c201860238884804b009406b835702ee01bc328806518de20e41d28061029e03ea037c5430bca178c12d8537018d01960ea80d7002e319c0128c6103b20d9c1ab81830002150c32480650186251455483f7015a047c0fc84b10c4e317c26e806f02ba31aa032c1d506ae31b40128c61002e319c06b85fb0bf2316407d811f21c21a4438f806524e103ee630801718ce3164100864f0ca208d42fd85fd21ba17e407d80b71312316a0eac35718da0c5c1df836703060094630801718ce05dc06b839d075e31643b286910d1a1c7c38c91b724e20e0463c85170ab6096c2e0417781ae150c2fd85e50bc617e40bb418398da31cc2f285f90c9e179c1e583d1079e0fa4637857b18ea119c0038423081d035e1b48c76818f17ec13040658a2e01aa030c5fb0bfa0c6c1d28344804b011c00b85fb0ca217f432781b7096644c41a283af0621005e030801700ce0094032920123f102563f78bac80c3194432485fd0c9e025403080f7011a0c1c16881d4811b032c1924061812a01840468371104902362fc85fd060e0232057d047027102560308649014217f42fc865108aa352c04a8cb4811b060c0fd884880c3018404685f90ca2025615682f70565023603d8cb680c3178c04680a7015240e4030830705fa263c1524061811a40e404a80af018e018463440c7a0720bdc32882b2811b17e404a85fb0c92031c06b8245015a09fc11784d3042e01ac13b830b011a333418484df0919085e04a86490bf217f41a9939f07a22a1c10b422f8bf225e42fd85e30ca219242fe864f060e0bf465b91ab17aa03a40ea90950549031e2fc8979012a17ec32886490bfa193c063824504fe08bc1838cb7195646ac5ea92bb056908be04a80c7048a02b42fc89790c9217f411784310e1a0a7a122c5f9049a09cc15682a0845f17e404a85fb0ca217f4056824520f24aec11791c7027224bc62d42458bf619242fc85fd195e32b4035845506a62a1c9cf40c7815e02562fc85fb012a0264063824504ea0b0413d80d718c109ee03d8c76848b031c41241778a7a01aa057c5fb0bca178c2fc90b3218209ec0bb80af00d50236054809901561794327808d04890c2e2f2864f14e10c262f3838f08cd0b062fd91f70da206da15ad1c701d20752150c5e30d0505de2fd85f902ed09de2fc85bd0daa333a130c5f900d5093e2fc83a70405092e61e85a31889091637e857a844b035c64340e781ce2492104d4111de9070e0d6897e817f02fc31c41b1841217ec01186150a3a06c442541b988fe130a0bec2791dfd05060d694430ba9008e4c886150046091416f855f028219b4112832b0fc1050601182d70c3219340be40238372050427685fb0086185405181a70236008c2f7824b0e4a2f0c0e189b4849706f43d186ff0146069c08d941f051e03b414485df0282010c30c87450d461042122c207044d090e3c786410c7a008c595422785ae264419b41eb800e2faa0dcc141283e07ac198811b0e4a06e20f5c07b0fde07aa0a0d41f0281064e07a80928283064c0a041b9953a2a9c2dc899e828306f43d189910282191408d82d315ce163c53d8a9c828326440de80f50f4617c44a9878f0c7e05020c9c335023602dc4c8867501ea185416f866d044e18540dc8413069e102c39a819327f1089e4c880b7034e185411380f50bf6008c9f584ed136a17ba113c0f517d105d60db817481a7034c21f9440844b19bc1ee866c841f01ec0f5ca010236099c5e241cf8b1628220d9c043123906962ab88b0804701ec0d2401d803a1e8c0de87c522f60af42cd899124c23fec16381df0046073c0d98043267a33e20e7d26122f626447fd801d0f4606f40e74023803a008c7fd926113221e8c0de917b039f073c2a88bd4839f13ac30b822680473fec0ef9261058e264400e87a3037a1f148bd8023008606ce4a38acf17ae19748ed85c90b9e14b45e5402385622b3c62491db17b100768bd82bd0312166c3c2820f003a3fec0ef81eb03d2264493082c700461feca048bcf13c2251c567837b0ac9008e4cc81b300464cf44a38acf165e09143c789d30fad008e59f8043177e073c2c4878f0b96008a0e7cb5f16ce26f430385a302d620a20d9c9991656210413040238f0a1e3c2b185f715ee168c57f401d9ff60af49fc81df004606cc042917b003a0e64107824b0b7a2b3c0e782b116ca2f4430f8bb6839f251ca1f82428047073c01184e322f650fc3c2824b1ff6077c11282b10086093c130c5f7128e1e3a127cadd16561a6c578424ba2f650fc15e859b048a251c99e8242848b2d945e88b2f2146277a121c043132e1e3a0e7c20f22f6)) (q (ReplayFast.packedGroup 6 0x76103833517aa1b6400e40538672030c5ea820706722f3415e8bd5037a008c3d187a117ae1e147d791b5066a251a013cb6310b2018200fc50f003d006661e8339179d0036229900d06b64034173860d001a1bc402987c30efa042c01980190056142c29180270689014e00686f1201a1264006860d05510036006900d06d2441c1338fd7201a40a413c829305220dc41388a9f12ee2d0c1b4855704ea4de424e82e5058e0b9c07a80610cf21864258815f0cc20bc4388874500ce122c02984a9016a04bc23883fd2445019e03381ff107909d613390291fae0a44806829306e209c43068669112200c413c8a9f116625dc4ad89f5030d09ce53a80ed153909c68068267216109be446861a84d74a348d38c4684cf19e4229857d098904be4668a9f016a04bc2258cef11fd098649c8458849f0af40414017802e0b0a116c0170459093600b84f4848f005c14c4245802e22a2004c0170011020e00b808282e3005c0b84235802e494a117c017065d056600b81588067005c0194225802e0f8210fc0170529085e00b8684840b005c4134201802e1a4a0fdc017048d07d600b8d1483cf005c0f341d5802e303a0e1c0170a4906ce00b91b88363005c26340b1802e02c20d7c0171591066e00b8a168307005c9ed417b802e459a0bbc01723d105ce00b830482d3005c7f4415d802e135a0a8c0170ca904b600b85ee824317cc3f1405395b6014a07dc9a1186903e62cb8189219e07bc21585bb14fd031e5b193b3128101ae308863280c30184035409388a627c2030cb1301262594063816d00c200c40d7858f210a2cd438940c7812601844b280fb035e30340638bb501d20a3c38187750c2222c42a187d2818f03ec2278061035e13f40fc82e90c221fdc2a181b701f209e444c871105e6057c88383751a91031620680e9036501865f0896500c2031c062895901f611445da406180c23032063c061181a024c1d3896500c2031432b84a52862031c0b68be108763bd48688d96818f3c5421d8be080c32abc03082c522ea005c07d867900c213d404980c501f61844458854315b630640068c17035a29a2049c093155e03ec60980c705620182063cc13181a031419c8965176a25645f0409381f6304c2ab8c13018e024c61081f905d2018407c803101fa164c27692b709724244993886d058e168443f88ba818f031c07d4119835209942fb890b1f9903ee08c8c19025a048460f806101f60cd416281bd0f423ebc3d1878516fa16248da8207182d04b60908c1f00c203ec19a808515760b142cd89c71842143c0d84121983e04640de87a30ee201ec60c92951825046603083eb01f701ac60f8061157603e40de87ad0e2e48d417640d78676046204ec58d0c762de434e817a812b10cc2604063857e05e409c406192ca02540308063066602dc0d3833913e62c3c9ce81bc80c727dc5898095013a2ed2030c06b012a03140de87a30d86035c4d4816300c20ccc16689d915e204b4221806280c3035c04a807b018a018425883190c76244c10f8ae081af27dc04a80c5037a1e8c37f809d01ca0a3c8e881a7016e0ccc51f409595762d1460f806116260254063c6111162155c609409593ee02540308abb001a03e40e140c38aae02be30888b0812b307c4fb8b131576018427b8c1300c219e404a801709fa1b941384095812a031431d8bb517c2254c9bd409580c219e4062863b0c22013c3fb80310d12150c2ea407582c61cba035cabb1689018e55d8ad500c212c418c901f0f5a1c5c17782c7211e4be4102926114dd01860308c1f01262c4c4fb896501ca2aec0c58b45181a05ac13584a517c238b421d80f708a23bd2030c09318422aec4fb8c0d037a1eac3b5847b168a05ac8bf8be0809f005c372404b82561d9a020c587099900963d187ad0dfe1c5c14781212109007e00b82bd0c2a4fdc0fa85ee802f17f400b85f905c5005e00b8041004a007c2fd85e50bc617e41bb83650ab2150414b8cb4802f005c0278cb11992012c0278cc9004a007c2fd85e50bc617e4005879a8083007c1b880410bf233242fd806b004a005c6588cc9003e17942f185390016012e65681d9006101060208025003e17ec2fc806100c64e7c1b988470962132c0358025002e333c64b8cb3198a32f4653804b028608fc1a680bb077201963a0817280c70ddc00f406186c6007a020c01f00820dcc031801f008232546638361199200946658cbb273e0182031c01f06ea010600f804100c60ddc012801f0bf617e41b18cbd273e01aa031c041003e0d7465d4041804a0d1c020939f009e332c64a8cc719920186214851917f5013e1b7801e8083007c1bb8543009e009400b86490bc619ac00f85fb0bf217f46658cb118ae325426c8cc7198208fc1e4804302a210a405d808b04062fd46028a1917522fb4347831d02d2099c650807521a6320a012c01f0bf619443278025007206dc898819b0c25009602080251521010600f86510bfa045432780170ca2010411a80250bf617e41124025803e2c7c2fe80230b420094241806300f60eb4030849280c701ec031806100ca323401284830bfa008c2d0801f0ca219243278ad7075a0dd4270886280c7007c2fe837700c6018407b40638c92193c328807b15ad00960128061803e19440574041a08e007a012c025003e0194020837506e6) (ReplayFast.packedGroup 6 0xb1c03b80031ff645ec0ef80eb09ce02b43c3878d0e8e1c5c077811b84d202da077c20301d20bbc59f40858736038c04240ad8d3604ba042c1e900ee07fc101812f016e11cc0a64077857e01dc09d8085004a0384544408580c60afc03b8139264e0604056407780c630fc15f807d00ee03bc133811b04c2021208dcc3f00fa03bc03b80ac81df00940398257060502b60318267150a4472031c2bf015a046c2ce807f040a19fc07783e500c5046e55d82bf0cfe05ec15981e9000645ec0f980ad018e0afc163911d043a04e40aa811b00c24974256411b81d60dec9e0820f0c2e08d492e8394815b45ec0f4800301d6139c05681f3023617cc097837d279a3fea056c2050cfe081415f873105fe0aca031c07f00c61cc415d816f032a02b413b806083d307a410185f707d603ac31e833500f604bc1be84730f7a1d7c150845b02e50a864c880c683d3264455d8c3f057e0a84371867f04c2099c268813900ee02b40f482b685430afc030802500e601a4193814f06050a7e15f82b7056609545dc85eb01fa40140c982670c4e0bea14cc5f323290a5600f842080ab01546cd40bfa44202fa144c1572251046e237847302350a1613a80608507115c257427f88ae102a030c46b00c109ee236806084ef0e1c0304275871a0182139c38f00c109c61c8806084cf125c03042618936018212bc40700c1092e20480608367095c223418f801a063a004c1b30011051623b81448487195c862423784860ccc11b4243825e120407a4237816e11fc07a4013827e16c400985be844f03dc0c5890310a638aa084c5ed021105a60b493148007000c62140fb800603ea10cc00312f1083e0018c48841b000c980420b80062d6a0f9c00303e5081e0018b9683ff000c55841f78006292a06ac00301a907ae001892e83bb000c36a41cf8006302a0dec00316fd05ce0018c0482cf000c5a9412f80062e6208dc003171103d60018a0c81d7000c62740d3800630d2063c00318a902de0018bd4816b000c69e40a3800607dc9ff8c42810b3bf4056407b8006083203cc003159901ce2348060804b4d940304023849630ea00fc40100c1001e5c784791849000e0018007003e028c1f5812e803f001c8bd80228007001c8bd811b004601cc01881a9037a1ea436f807b1576001c276801f00f2021419f851300c2254c00189b904ca0772001c03103521e8c37f828905060a142ef828f0f5a1c5c3ad801f000e03b40758bcd167e2f5ca1c9085004a0b24165816708c2118c00182d8810b01cc01881a9037a1e8c37f828f00f20a242ec87a500f617c419c852904161bcc1f18bc301da272a03cc0070b2613b400f80a3046e186403c4073803e00c403980a3158a267c19f81a7187209cc98d4073816e069c00f8031158a267c61c87a30dfe0a3c0728922804f2b141328b4e803f007c10380238c3201ba00fd17b000f2aec30c801f000e008c33f8ac30c32001c013820300e6034ca208beb01fa073c4cf4073804e02149f5402780f601cc00386f3004e010a042c33f004501ce00381bd0f461bfc00f8023006217c4a068101010a01cc3c7833f00850216a0681bd0f4617c404281a7048602140d387dd0ee602d45cd400780460cd400340738bb218f4565940525b9001e011801f00e62e6c6008085034e001c599897d067226da05ac1bd0f461ba451e87ad0e2e1bfc14780e316aa13fc5074073816a01cc01183390c0218ec03d83350a52270205ac02300e601ec83987a11f5e1e8c3c2863b01ea081c00e80b5143a28242668a06816b008c07a801d023601cc32281eb114e27b2039c0b500460ce40b98085034e180403d80f5000e046c03980c70fda0072039c11b00ce01ec83987ad0e2e1e8c37f86190c8a251c0398b8b01c613fc49a40b5816a05ce19a8022816b008c0978084804f0ce4011c173004e008c05a41738046001c07a820e804f03d461e802301ea009c00c80f5140211fc1694023957618640918023037a1eb438b80f5169a4c9c163933f0e61008e00f80f5188a376403d80f5171e1bcc23e8018803f089c0118173283e007c0ff417382e6008ca0f81ff034e185430c899d000e080c10381bd0f461bfc10c868b00c218fc9f58c2683ff0cfc05b401f8abe007a0e4c40d003105ce19f8022825f0afc29a910081eb03d42c6811b1bda00c2093cabb166d03d607a8991024e2e6c300812709fa04bc6ec8b9509ce13bc08d412fa2f603d2093c333023606f43d687170f461d1407a859d024e0b1442b918101c614fc0d382e1059e07a4930873105ba1a5c09783f1070e09a4030412f82be097c0b982f3167d049e19982d1023606f43d183a70a7d03d655d834881c326b403040cf82aa1a5c4e240b586660722033c67d019e05ea029c5f70f65006600c801d178a009e5fa863d066637645c7802700a6310c0de87a30eb626446228983024e0182029c333171e2fd455d903515b62d343398c251a8e2c8c23c896f0bee50aa013c333171e30ec0138611098a2c8c62285f710b201844688804804f30ec6ec8c43037a1e8c3d087851f5e26442668c44803b006415e833900a62efc00e8bcd09d2009c5ea807b037a008c30187a30f521e845eb8acf0f0a1dec7d7879f131646d4290865f058e16243d8856901c1009e19c801d179a06242ab84c5132e2f5c19a8261004d)))) (q (q (q (ReplayFast.packedGroup 6 0xa0c2c61100050606307800282ff2aec59f417d957626e20bccabb169905ce55d818a82df2aec49a416b95762d420b3cabb169d05962a8800282c31554001415d957609e20a7c557000505263178002828f18dc00141398c6a000a09bcabb150104be55d8b4882532aec5aa41238c5a000a08dcabb157d045e16280b1027a054403e8280815f02bc00141118222044e1368c068223123c2428c36811b2aec04640fb8006150c45840f580322772077c01913ad036e00c88fc81b32aec5a14059957644aa01ccabb042500be00c89a4805706b4408400180060164496803101ea0af40008557005606b47879007037600e46c2402b80b225ba000c02b005e3dec0008059006203bc22c8184805f000c307855515b63b0c07d802f00b203bc930917b1ff601cc2f683db053a3a2c06c814925624192015c00301f601640158adb01de00bc930824b00e701cc13d83d5038d00ae001802b005203ec02c8611012600bc077824b22f6080409684fb01b60ce42ab8e3d00d618dc35682d081f7000c804836d1fad024e049800281eb0164077402f80b201ec01740599b0a03d476d836f1eee04440898e8b00b238f207ac00301262aec0018037208e062c30589ff231e27ac0aa806b0aaa0c52079c9f1000503be55d861b19bd03ae0d1822a81af2aec042829505aa06dc06b810104f2352206bc00315760dac01b9107200224dc0808ec481ab2aec080817c810b1144001403b8006007c01d82c500d20214325862301ae143428891eb01a9035e00f803b058a03cc034816901aa05dc35240d595761cf40128072810b00ec0428f208077000c33c91cf016200ea069cabb186e05b45aa4085803e038413d911d07aa438c04240c795762b62060cabb0f6e055c14140198062000c55d80d3167e00645df8679001a2bec4a68bd702c618ec0618bc5018e03045d1804f1539030e06180028033035455d8b3f02d60064388876705de0b1c55d80030962062c07b8b3f02d618445d482d1129a028c099903117ce38ac2418bd70c5a19ba00ccabb15f61bfc1688a43051e06b48bd801881ab2aec59f816b05e61c4c3598abb167e05ac2588ba905a22534099811681a72bec4a680d30a5200c455d80e5167e035429587110dfe0a3c0d68bc481ab000c0218679009e2aec52140d38006030c02140a395760b4405140c7835a0b4448e40c19f624c6205bc6070c122fea05ac147163902b62bb8bec8147062c55f85b6811f03a4095808e80f701ec546896c80f7123c03d4087986e01b44bd407b890e255203cc0032052186c00190291446000c814818b00622afc00190290d6e01b621d84851de9019e496864312390086001902904f2223413786431a91000e0108339000500f62c68b1480072aec0018021066600f201ac025055d00be5478f78804b029c81540219576080c012820d016e08dc010814c8007000c0914025805e031c01e8035004900be1018167016e008431d80ad004a0afc01a812f08fa00ba031c04308e2064a010c07b00420cd400181f68043080c0b980b70042115402182e300c603dc10c92c70e8a1d9c03180e901a603ec07a8165090638ac91f818a8043064c033803d0cea01b40f582e300f202dc01e81930c7e0cd40fb802080f319d4027803c80db02c410b80a2807b26440978abb016a01ec03680ad007a018c15f80eb032600c410184730c7a17dc0d493ad1f7901b605a827900f2080c01880f50bee06a40fe806d010e32a205ac2d701a901ee05a917b040d018e01e806301f900fe01f8199118101be037827a800745ec03d81bd039e000c2f98063046e1ee410183a7166901ee101807b016e030403181b901e903068bd8335016901ee8bd807a817b16245a8406d80da09e406a8c8103f9007627e917b003901ee07584fd0ab6072201ec03d0b260092037cb2d00e5009601e80ad004a0cd4105402580de02dc2fa802508e218fc15f82b3058e018c55d816701aa3f32037c20300de04a4056406f815a01bc03d820a80df009403d806f08e604ba03dc33f007901be012863f00de038c48e820280df00f403182bf06865112034c06904f500f6031806e8077007c070827b04ce4b6a01ac64b00c61654051402f823200c2012cc3f057e0544012807b0076058406b803504960acc15b802f04aa261201ac2bf00c2035c0b0806300e609ec26484d104ea04e409b803d006a4c9c01780db043e078410c40618bda0aac13d403b804a01ec15f81510076018413d84d102720acc15b8a85018202f42248063045e048c117941f00c60a7c0ee80d51b0100ee012807b057e0544031803b00e62c6c2688139056e0afc377900f0d520aca01dc02500f6018c15f8257056e4f4c1ca81f1201e189c01d813880f70afca0f806304ce01841bd827307a60f5c15980eb00f64f4c16381f5041e4f040634025857e0544a0f806301fa03bc012827300c209ec1ee8ba081df0afc0f182b6804b018c07e80d7057e0584077803d264e00bc15b802510162a12077c67f02f205fa06bc25704e209ea056c07900c7507c0314085843a34a2033c471016d018e930806300ce30fc15f814f00ee0c0c01680d680ef00a406b406780ee018c0f48003057e019c2ce807f0e62057409d83b301c60dec88e917b03be03ac8a487870e8e046a033c06300ce021410c815f03d2) (ReplayFast.packedGroup 6 0x120c00283e906b60f7c13b8035891e044a002c04d090600b413880f3059a00fc00280a7001e07241bd8f51006a0f7a053c18506b6051a026c185028e0d6c01680a9013206140a3814f039e00fc153804d1f0603e4122404d830a01940e780b7014e0b1c7f587c503fe00b404c8147029e150c02683e9017603e4581404d830a00b41388099028e053c0e7854301e60b3401f800500ca07fc01a800f0002013407c80bb8486008c13e8500814f061401f82a2814b0dec1c4800e805b06140a380a506d200b2052c18506e2051a016c0f3030a00fc0ff80bb014a00b40e382a2814b06140a3814f039e04e4326864b007e07fc88186b91a2208b2016c0bb030a051c0a7803f005a07b40189315119100b605d80a5030a051c0a781cf0272192c32680a70192035400f81cf01e60b3401f81ff1b1a06ac01640d5807e061409c864b0c9a073c0a3814f0176029400080a70192239c06f80f303fe09fc199800f1b1a06ac129804c81930614116817709f604b2052c1cf007e02941aa40bb839e43fc0ff81cf0416000401f8031035606140a3814f039e30ec12f81cf030a051c2a180f3059a2ca40b38c2d04fa1992053c03f014b00c42d288c9029e12ca01fc0a5007e09a41388ab4807f029c0c281390c9a192c0a3814f007d029e0c280a7028d02960c28139028e192c32680a5014f05848f940a5846608c40b091f081132a6c2ea84e51651019616481cf03fe312c0ff80f3029e150c16680311666311461b8c07035a10cc5eb833300ca0e4c052814a80cb07fc000823502a6073c4f280bb014e0224164835f06ea06ac6254035839e08d4032800f0a3e0dec01a842317f502ee0a782c8814f07fc0db82d501a9029625d82cc8117053c533854303fe00140e783c3151e022c03283170a3e0d2c38e872907060dfc2ad863d0aba0e7c3f280228117053c1b28174805b2fec2e88433159d006e5ca8b9b0b462e4a004c1cf03a2006c01681a1030a00240a3801f029e0d12026c5a1076e0dec0e781ff1e9e02ec11f8031014a00148f9804d25423cf4169825918a2238c0b582cb04ca022c82e81e4814b146c7c083711b1100d60e781ff23c6054c7a789e51f06013401a8004809b3e0c7a781ff23e602248f292a105a604047888501048606a456340358a360da47c0400f83fe098c00791e302a614ec7b886fd01923622007c1ff059a073c03282630492000416c80a5000a08ec053804d10160b0c7ba803507aa0b8c256800f02b63a3a026cf831ee216f42b585ff10e20132053c1ff039e029405380251f063dc42ff8c93030a06bca1740a583fe0294012825b1f0502960e791f303a2006c014802d030a04e40a3864b059e02947ba8b2d1f050b660ff82cd039e0194131824900620b84172800504b2022416c802684b3009412c8f6685cb147c5fd8c2d087625ca170c1cf00020b841718031058e0b6401382e5030a0a8a16cc1cf00020b8417181ff0a32147c00282e505b20b9e7c0814f036e0a1c4878f1085cb073c155808885c707fc76e8ed9004a0f5412bc1c704ae12b2170c0310b42073c0ff82cd097e04bc6168d2f0d8a147c0f68005161a433a124cf491e9e0f5440591e3006a0b0c0e384ad00023b347a88f4502b609240078e7a84c70194166842303923d2413180010796289c76684b717d907260e78065059a108c5fd82ad03920004131c4b517d907260e781ff02a6279404480050742147c1ba8d8c811347cc8f28185118204e2032c0650002054c29d80891ed21bf40648d828113073c0ff91e31ed60b3404484b705023b5a044c37b02a607fc4f28f6f06d207240a3864b0bd215ec6974065859a07fc03284bf096a0b8476b406580623d1c05d81ff186e2fb409788cf04c6022476b82e30776124403283e685c707fc170cf6b05b3078c871408980623d1c09782630d8a233c46a80bb03fe057c17580891ed6202c2dd8f6f030a03e40a381611a5d02261dd808921390b5e21182ac839f05840e742d38afe160c32585e902710b361668f7f06e2361a12bc15b04ad0b3e0ff91f3070a096c0c281a1009a192c09c42cd8a860b260c28146858700948cb416583020594937402f8bea17dc01742c1837a0a740e442bb82da01b215ac1fb0d9104563268114844f0a843218f0483ab03740ea40139576004a05ecabb044d003655d80bc8007003400140279576009a035c06b000506960d28002817f02fc00142b187e6000a157c4d500050ab655d8a2285572aec305418d95760632152c57d0005014655d805082032aec08042a19576186a14fc5150005063e0018abb031d0a7655d8708850f2aec437428195764e1213ccabb140909d655d8ad284e32aec505426f95761712136cabb064509a655d903884cf2aec4944261957622b212bc3150005095655d86b484972aec4e342379576252a11acabb050d08be55d8970843f2aec5a5421d957624ca10ccabb1205085e298800284272384001420f9576153a106cabb0df1082e55d8fd2840f473c001420595762522101cabb13fd07fe7eb800283fb22c400141f7a486000a0facabb284907ce55d8f8a83e32aeca0d41eba77e000a0f4d00d0005078e55d925c83c340d400141dd8de2000a0e7cfdf000507267ec8002837b18c400141a38c56000a0ccc6730005065633c8002832718a4001418b8c4a)) (q (ReplayFast.packedGroup 6 0x954210840502160a2433881730c7e009404080b3010600f402f800e8107008c0e28286807b0a54239863f007902065fd85a300622fd45ff8251038a2a9a03dc29503c60a24040867100f63672040cd011a3a043c6cd407f805210842f581fd0666000c14a8195180603040ab8283013e101419d832d057e0c0ca224037865a00941aa835b042e078a014c32d004a00a41aa8357221a084c0f14029806e00a2000c1cb000101f614b800080ef068c000407583260002037c18b000101ae0a4800080d30a4c000404582460002014c333065a0ce420e804500d600a4926820501c100a6199806f04f600041398193067206c40348333092a4254012815f01c200d40b8848321c604b401480770af2083c046822b03a2035c15480b7058e3fac3e680310e2e23340e982ef01b101ae199832d067201d403e8001083a01140c981a306d200d4035813101e205c404d809f00fe07ca03ac00106660cb419c80750196063c03e81a306d209a413c827100ff0a0c964407d80fa493203ac333065a0ce403a924d066601f60c281fd050101d60008333065a0ce420e80450326068c0d88495004a005c0988151025a167c07584fa80d705cc0608212804b0584012405b9656334459140518032264a012c05b02e60afc0358001004a01440db805b055647740b986c900e3411c01b813a80d7000414882b280b305fc02c93f4804b0004012812300b605cc162806b006e054493082b704f20a4410d86c880d7016c0fa817280c32c7435e88f916110146000802500a20d64030816480b706040fe4051830207f40b9404d9a6e07bc9948660804b01340c081bd032a19340b9805b004a08bc19a807f01a204ea012c181037a06540b9805b004a0134326828106f20d440358851108a242403e805080d706040de81950c9a192c1258bf309d61abc0cd81f480b701340c081bd0c9a192c125819502e608440f182ab03d20ccc096833b0ada07142e18048809b06040de81950c9a01340c6817304220ccc58880dd025901660bf805b153901360c081bd032a05cc012804d06f2033402c9326809b06040de819503d2078c8718173055619341a8804d0052060c7d0804904fe170c1428b1080cb04cc2208ba8809b06040de802502ba192c02681b7056a06040de864b009a06dc1ab815d032a19340f480dd043e0194018826d0c86089c7838e751e1238c425a807b0776109408140658062000406e8181037a19340ca821f004a05743e8806185224c9a026c33d036a30ca01ac04d006a07a416f829f03ee07742f681c303660ae2026c001006a07a4148849903b900d61b78035283e000c0b980f705a20134674405f858a07c201ac00100c20dbc01881490006066420d841f006a1b340ae8279022e017a030c991030a2a5c5b9920903ce0a7a005ce2f19d2387c00581d71c39017e08d829a809b000c08d403580020a4412381dc805f00bc00c847f057a00d403a8003032a020c12e403f80060654143803f049e1fca01fc28702c611fc01a872e805b0064016803f02c60bcc38886ff0e8a11fc90a85e1161100fe026815c805b0064016803f009b24b40268aa1037101360ca804e807f00b407b8019005e058c644847f05e61c5c3238035832a16140bd402d81ee006423f8011036e38c4321816305e61c443a29215012e2852008c00101ee0a740fc82d1002200b40ae805b006206940db80131c6100b6016801105a203dc02d81f902ba05cc10e8e1e805b00440188265125a06a416881f901ee00b40db815d1c6100b6000892d03f20b4401881a9051e1c143a5801104ca03dc14e815d1912241c00c81a903f211fc69982f909da04b41fc8416802300440b7402780be0362008c03105a2031c0d4828f0e0a1d2c0bf80d9245205f2002cdd9049a299a000c093000202140518005004e05844f4806a800b009c0b0806b0c9a0b741309387000a07540fa4005804e0584035864d05ba09849c381cd05b608343258011000a078c01680cf0a6a06ea016c00101fa13c41ac811c800b009c000816100d6193416e8261270e00d40428011000a04d42ed93411f7207ec016924c806b0d9c000402d83d613c439880fc804f0004042836d00d619340138071043e028a013c00106da01ac3268085004e037412080a3284607c2013c18504010096823811513d500260b6808e800b0dbc000c0f303fe000400282cd0592053c1af8375036e00c400480131e1a109c2118d0f0a5e3c42009c6d30601003e01380308003073c0004009800a06dc0ae8097055a3bfa000c185028e0d6c0028185028e053c2a180f302ba0004004800f00260b9c7a7401381e607fc0128256801f00140db82cd02ba12d409f8f0d05ae3bfa004c185028e053c2a180f3000a057403280b703fe00b49f2800906f6003c1998277006a004a004c02d03fe16f404c80ab00120f7a009c63b132a010c55987b90486008c2809013028100260ff80f3151e00140c28147029e4f9409c864d0c96057400093d5055e0b1c040800f002600240454013800a06dc032863b1972004c789402d800a06140a3815d005a00fc1678159030a04e43268575056d00fe0c281390c9a192c07981ff07be15ec5478060805b03cc052400583fe06140a381cf029e00b413880050b7a35a481f84f9262900160c2802d028e03cc03281ff009a) (ReplayFast.packedGroup 6 0x5c14a800f000e0284199801b10d62a3c1b8833b0c7e10840f083390a8615b400f8001004201e4533815d00fa1aac2de86630432008c76a400180d600d400b833b084215b400f800703c20af40008950803f401c15e90b0803701ac0078007006a005c050833b084207840cb82bf046e04f4000801f045242c200bc41d00ea0cec00d812d001e001c05081e10672009400b807304f615e415c4025801e001c0508a8f003601ac007800701420ccc435863f00ea0ce420e81b106e20cec07181e1002e3ffc10a807914ce05740c38066803701d419c841d036201ac007800701420dc419d833303c2150c15f80f1241a0acc0b8803500d216f400d876d00aa008c01590c4803f15b4199833912a21aac2cf401b803600c2007c06b001d006e01e897a800f0ccc0cc819500de011419c8031005200ec00d800704be05741348271095a007c012848f0072031c0bc812f035a10ec0368f15023605a411080dd175d00960ca800704d2066413884ad01c1007e0cc8195008a2e6c5998c45186e04a41c984790bee05b421d8ca327e9001e01d801b005200c419c8199032a01140038b33188a30dc09481ad02da10ec764833b0049001e01d801b003e411c01480310672065431d8007018e05e40978127035a10ec244858d08f206440be8057175d001e01d8029067206540038b1d16462ba40b6843b0be611e4030403b833203645848007180d007e014801f01c206640ca80450076034c043403b8052007c0708195008a123c01c812f0876365a01cc029032a011400382bb163900a60cc892d02de001c4bd401f80620ce403b8199032a01bc0228a8f003e0a540b490a1030e0bd40ec876c804b193418f401b832a078c0124007832a195c00d80290072182419c896f1a8e001c612865b02da10ec8d0403986722fd2014c01b0b42005419c8c3b17ea00a4533867b1bb100a62fb81950cae18ec4b78d47000e50ac612401b806201dc0ca80450c7613f40d6803b0036168400a802903c6011c01c8941170e2e4c0b6843b00924c54764404780ee01bc3258dd90b662f0200dc63b006206b401d84fd0036012c5338dd9042a35a4023819c8097065431d8031035a00ec00d81e30152026404f804b170e2e7459a87c6809718ec01881ad007617dc3268195008a03fc907896b0532308c2398261264e03842dd8054807706545b888b50b1a0a6200dc031035a006c012c64d00ee06540228025144e05cc87f807106f100a631d85a1002a00a42c6803880532e4c0128028807301dc0ca80450532308c083847908e630b400f80490f81006e014858d003500a63268195008a195c4a08b8702da10ec2448208803719340ca86570c760a64a08847301c1005600d80150a86053c0188029125a248c0b785af12dd00a600d80150062053c00981b702ba150c01b8287007207041b8835b005100e60ed92bf020a1b7453a8a670a7e03a41998a9c806f0dc46a4402f9236031a00dc01b002a01dc127401b802a168c2a18b2b006205ac32b89750a2e053c01185af158e06b403b801b0a7e0a3c38887030eea09ac3228dd9066602c45e78a09006e00bc697401b802a168c2a18b2b006205ac32b89750a2e053c01185af158e006c0728a09058a0aca014cd450a3e353200dc5a3002a00c41638b2b0bee01dc2a185170cae18ec0b58975029e008c2168ac7057a00a45e7823d009e006a014c0150b46195c0b5807700d618ec19987cf17fe2e5449083b5052a00ec504401580be168c2d08029002a00e4595402980be00a428b86570b422b3c01cc86d0b2613b495b9337212600e425c8d370369005602f80c30a2e195c2d0801520a225ac4ad814510da0cd40f78b90802b0054014804300be145c32b807b1a5e2fb45168576806f00dc025405f806201fc2a3805e80ff00a400a8bc5030a2c8c0fe896f0086309403dc16d0882012c0958659237d017e05780310052017c58e896b035a02b202fc031002a18ec014804304a2017c03d892d14ea2bec0b68441094e273c4d1407b8062005431d8029008609440d685d500f645ec520407b80f6012c8bd8a9c809705b4220804b0ffd01ee32c8489204a2ea40df871080bf00a401880150b46145c32b8023179e061428081fd12ea06b40748d2f0a7e05b422087110ece1ffc01bc659204900a601885a30a2e195c31d80bf006e0ce4199917b0a02008c6978029172900f631d896f125a25ac1458940806f005431d80bf00620ce4199808514ce00dc591896f157a309400385f725ad00de0188013036e299c28b8547011209d478b88b504da10ec36240158062168c2d385a90cae16840c281fd02d6031c0b7812f002a06f4325803706720ccc06c8179091210ec2a381ad1f3e3c5c0848168806f06140de864d03fa04bc0bf816f01d245d41334015825e05bc218808501b205fc02180e7002a48d40be40298a8e0a2a00ac095051a468c8ce80b90286043400a400f80520a54199833b065a0ce4012803700fe078c34a800f006a09ba007c173001e0554993400f88420a540f182890ce205cc11b86cf06660a04202863f004a042c101825506f2150c03d8111007a35f45c3846f00be2e6c33885ed003602040e285830876003c0cf8a9480bf00c413681ed003500f612a8203052a078c144867102e600f46be805f020100f614a847303c6))) (q (q (ReplayFast.packedGroup 5 0x400480770a86007405883c700b5007e0008afb0012150c574847d19a20074595401b800200242a1917b1656334400d83c6803b168400a867b1651006e00485430946077c88e401180022bea007c14f00110036035800880170dc4004c0af000200340058035001224b4021897b0c76003c491803100220afc08c83351721003e000800b001200d44bd896b129a45ec4ba833512ba05144ad400d801205ba005c001006a0024496897b129a25bc1de800b128211f404e400b800200244b7892d006a25ec1de81850c76002c1508a4104ea03ec021829880170004004896f125a00d4005897b077a18ec2ce82b100864604071917b17ca2472005c009125a003c00680ed12de29ec3888001001205bc07b818500620ef40fe817302360bcc70d825f001500364838009830a07f400080090c76006c00680e902fe17dc02180b502da00c400e8a9d00b204845e1833517890076000800d05a2006c074817f016a05b400480e3003e00745e2401f8002010c31d817f0bee007c91a90a6803f0004162858717462f3c69d82790556078c02640098002002400dc001001a0b4491a8001001a00d40578043163a2ccc57d844116120a3408691a2802f00d4599400d800206140068afb006a2ccc00b81fd163a46745844017858e49840068017005e00c200bc001002e0574018801b1c7202440098f0a803700c400b800d006a006c000804314ea2ccc0638b23163a18ec090401b830a03ea00bc001001a00d40618b1d16662bec063816d102e2c22006c001003605fc06c83fb086e00c4006801f026d00360008031003600340bf80d9086e0fec00b81790b3606540bd4017800205fc0d6854c801b000400d817f004200c40068179035a009a006c001003605fc01084410086005c011800d066a049a011d2b7034e1062010c12f003702bc0158039006602bc0158023003618ec01a803b066a008201dcbed0002161402184370c1215dc09581a70f8a085415e803b18662f1a019c001015e010c0158023003618ec01a8033156e00e45a38bed086e18242bb812b034e1f1410a84db057a00ee1598d2f265d00e60008043029900ce1e6803103520312015c001004602bc5df40298002004402840238036008c00084b1008600960b68441011d008e000816d0962010c0328ba901ea48d48d140218002010c52a8b011239006e0008009806a2f5c00d8035015e002200fc1a90a9900266038001008610dc0048c36803700d409440178446175c2ec9210801f000406d400781ea00060008085000e0b02000c06b00ea0ce40078035002e10841b885ed0002026c0c491f700660082000c06b006a) (ReplayFast.packedGroup 4 0x8400280191616006e0008bc4803300d43f985f70f1e014c61e87c50dd9004e00780128013000408f800900d60064001800f12de006c61284410179006e00080030022047c007896f003203b42fb803f0059001e018800f00060a1c0034013800625ba003c00902ba06dc009803680070004008801b0006001c0188547035a0074014801f16c50076000801b000600540088031035a151c003801d003226f415e858d22ea049200ec0010036001c00e85870b1a45ec5b0401d8002006c0018011006206b42a3800700ba00743b782071f5e1e0c00f804116c1007e2c68015246a0492003c0210036089400340038042006c00382250022006c018800100062f5a00ec0010086052a001c001035a151c00180431746052a00dc0210022006c01a80e9003e4c7c00e8225128500760088031035a151c23e801c803f0084008801b01d200c42a3863b003e089411e8940804301dc004401f8022006c07680e9120d00762c6814a8037004401885470641005e0008bc5188a000c4308c24802300c4008800f16450046000801b0022005c1d4815d09fa06dc0638239001201dc035854300262ccc6548063054a022200dc00900ee01ac15280010012031c00b84fd002629d431d83a900ee150c59480890f5e010c0af80a0802f005c27e801b003e)) (q (ReplayFast.packedGroup 2 0xc002800f02f100160008011000600d40078013000a010c0038009178a00946144009803600242208c248013000400a804302561f1491a91da800f00040028013001e00d40048011000627e40778a0312b2279a002c013001e06140048011000e000c5008021058a081c00c8005002d006601080b0800b) (q (ReplayFast.packedGroup 1 0x1c002843717f50006006800f0062001c0088003001206b40028d5312e6000442e4009801e001c61d400180020342003c021054900160008bcc8007) (ReplayFast.packedGroup 0 0x58001000610c400389730862)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28448 : (runProg 6 (evenMask 217) (s28448,get4 s28448 0) p28448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h76 h77 h84 h90 h91 h93 h98 h100 h107 h110 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28448 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4083,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,(R (R Z5044 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u121 Z2115 121),(R Z5812 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),(R Z7037 u77 77),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z294,(R Z4520 u107 107),Z294,Z294⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5244 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2368 62),Z6059,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3318,Z7243,Z3318,Z3318⟩⟩,⟨⟨(R Z514 u27 27),(R Z4744 u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1643,(R (R Z5382 u90 90) u107 107),Z1643,Z1643⟩,⟨(R Z2581 u34 34),(R Z6747 u4 4),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3566,Z7515,Z3566,Z3566⟩⟩,⟨⟨Z799,(R (R Z4905 u84 84) u90 90),Z799,Z799⟩,⟨Z1894,Z5731,Z1894,Z1894⟩,⟨(R Z2770 u125 125),(R Z6838 u4 4),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3799,(R Z7766 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4163 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R (R Z5075 u84 84) u90 90),Z1114,Z1114⟩,⟨(R Z2185 u110 110),(R (R Z5836 u56 56) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7072 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4582,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5277 u107 107),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2441,Z6334,Z2441,Z2441⟩,⟨Z3390,Z7279,Z3390,Z3390⟩⟩,⟨⟨Z653,(R (R Z4775 u76 76) u107 107),Z653,Z653⟩,⟨(R u65 Z1698 65),(R Z5402 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R (R Z6766 u4 4) u77 77),Z2634,Z2634⟩,⟨Z3647,Z7581,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z853 65),Z4935,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R Z5754 u107 107),Z1928,Z1928⟩,⟨Z2825,(R Z6885 u77 77),Z2825,Z2825⟩,Z3858⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4230,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u7 Z1141 7),(R Z5150 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2255,Z5859,Z2255,Z2255⟩,⟨(R u62 Z3181 62),(R Z7134 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4638 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1541 126),Z5302,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2475 u64 64),Z6674,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3451,(R (R Z7356 u28 28) u77 77),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1757 98),Z5616,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2665,(R Z6791 u4 4),Z2665,Z2665⟩,⟨Z3696,Z7672,Z3696,Z3696⟩⟩,⟨⟨Z917,Z5004,Z917,Z917⟩,⟨(R u7 Z1992 7),Z5772,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2874 u120 120),(R Z6907 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1184,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1184,Z1184⟩,⟨Z2320,(R Z5974 u4 4),Z2320,Z2320⟩,⟨(R Z3235 u64 64),(R Z7184 u77 77),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z436 u77 77) u89 89),(R (R Z4700 u56 56) u120 120),(R (R Z436 u77 77) u89 89),(R (R Z436 u77 77) u89 89)⟩,⟨(R u93 Z1594 93),(R Z5365 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2506 u110 110),(R Z6726 u4 4),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3517,Z7457,Z3517,Z3517⟩⟩,⟨⟨Z768,(R Z4877 u76 76),Z768,Z768⟩,⟨(R u100 Z1851 100),Z5713,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2740,(R Z6813 u4 4),Z2740,Z2740⟩,⟨Z3754,Z7725,Z3754,Z3754⟩⟩,⟨⟨(R Z1044 u29 29),Z5020,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2030,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2948 57),Z6937,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4112 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1097 u30 30),(R (R Z5051 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5816 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3030 57),Z7044,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4531,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5261,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2407,Z6127,Z2407,Z2407⟩,⟨Z3337,(R Z7251 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z519 u27 27),(R Z4749 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1650,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1650,Z1650⟩,⟨(R Z2586 u34 34),(R Z6751 u4 4),(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3610,Z7519,Z3610,Z3610⟩⟩,⟨⟨(R Z806 u76 76),(R Z4914 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1900,Z5736,Z1900,Z1900⟩,⟨(R u62 Z2780 62),(R (R Z6845 u4 4) u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3806,Z7787,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1121,Z1121⟩,⟨Z2207,Z5842,Z2207,Z2207⟩,⟨Z3106,Z7077,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z331 71),(R Z4598 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5283 u107 107),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R Z2450 u107 107),Z6359,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3425,Z7287,Z3425,Z3425⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4791 u76 76) u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1704 65),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,(R (R Z6772 u4 4) u77 77),Z2651,Z2651⟩,⟨Z3663,(R Z7593 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z875,(R Z4944 u90 90),Z875,Z875⟩,⟨(R u98 Z1957 98),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2843,Z6889,Z2843,Z2843⟩,Z3862⟩⟩,⟨⟨⟨Z88,Z4240,Z88,Z88⟩,⟨(R u7 Z1149 7),(R Z5156 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2264 u36 36),(R (R Z5866 u56 56) u120 120),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u126 Z3200 126),Z7155,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4646,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1562,Z5308,Z1562,Z1562⟩,⟨Z2486,Z6694,Z2486,Z2486⟩,⟨Z3456,Z7407,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),(R Z4862 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u36 36),(R (R Z5635 u56 56) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2675,(R Z6795 u4 4),Z2675,Z2675⟩,⟨Z3712,(R Z7691 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R Z943 u27 27),Z5008,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1997 7),Z5778,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2933 57),Z6915,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1199,(R Z5197 u90 90),Z1199,Z1199⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R Z5990 u4 4) u28 28),(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,⟨Z3257,Z7193,Z3257,Z3257⟩⟩,⟨⟨Z456,Z4716,Z456,Z456⟩,⟨Z1606,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R Z6733 u4 4),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,Z7470,Z3528,Z3528⟩⟩,⟨⟨Z773,(R Z4883 u76 76),Z773,Z773⟩,⟨(R u100 (R u98 Z1856 98) 100),(R Z5717 u107 107),(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨Z2745,(R Z6817 u4 4),Z2745,Z2745⟩,⟨Z3760,(R Z7748 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u93 Z1051 93),(R Z5024 u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u100 Z2057 100),(R Z5797 u107 107),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2955 121),Z6955,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4039 u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4124 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1102 u30 30),(R Z5060 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2157 u34 34),Z5824,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z7058 u28 28) u77 77),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4554 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1372 91),Z5266,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2420,Z6174,Z2420,Z2420⟩,⟨Z3375,Z7258,Z3375,Z3375⟩⟩,⟨⟨Z553,(R (R Z4757 u76 76) u84 84),Z553,Z553⟩,⟨Z1656,(R Z5393 u90 90),Z1656,Z1656⟩,⟨(R u98 Z2602 98),(R Z6755 u4 4),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3615,(R Z7528 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R Z810 u76 76),Z4926,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1914,Z5741,Z1914,Z1914⟩,⟨(R u62 Z2792 62),(R Z6868 u4 4),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3821,Z7822,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4191 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1126,(R Z5121 u84 84),Z1126,Z1126⟩,⟨Z2242,Z5848,Z2242,Z2242⟩,⟨Z3118,Z7084,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z5290,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨Z2454,Z6518,Z2454,Z2454⟩,⟨Z3433,(R Z7300 u77 77),Z3433,Z3433⟩⟩,⟨⟨Z690,(R (R Z4798 u76 76) u90 90),Z690,Z690⟩,⟨(R u98 Z1746 98),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2657,(R Z6779 u4 4),Z2657,Z2657⟩,⟨Z3670,Z7612,Z3670,Z3670⟩⟩,⟨⟨Z897,(R (R (R Z4949 u56 56) u90 90) u120 120),Z897,Z897⟩,⟨(R u98 Z1969 98),Z5763,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2862,Z6894,Z2862,Z2862⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4262 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5163 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2282 100),(R (R Z5870 u56 56) u120 120),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3206 126),Z7165,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z386,(R (R Z4662 u56 56) u120 120),Z386,Z386⟩,⟨(R (R Z1579 u27 27) u29 29),Z5312,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨Z2490,(R Z6713 u4 4),Z2490,Z2490⟩,⟨Z3472,Z7440,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),(R Z4867 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1794 100),(R (R Z5647 u56 56) u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2694,(R Z6801 u4 4),Z2694,Z2694⟩,⟨Z3722,(R Z7696 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R Z966 u84 84),(R Z5012 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2013 71),Z5784,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),(R Z6923 u77 77),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z269,(R Z4434 u107 107),Z269,Z269⟩,⟨(R Z1207 u56 56),(R Z5201 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2354 62),(R Z6010 u4 4),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R Z3263 u125 125),Z7198,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z473,(R (R Z4726 u56 56) u120 120),Z473,Z473⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5374 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2544 121),(R Z6737 u4 4),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,Z7475,Z3534,Z3534⟩⟩,⟨⟨Z780,(R Z4893 u76 76),Z780,Z780⟩,⟨(R u100 (R u98 Z1860 98) 100),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨Z2755,(R Z6826 u4 4),Z2755,Z2755⟩,⟨Z3776,(R Z7756 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u93 Z1060 93),(R Z5028 u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u100 Z2069 100),(R Z5801 u107 107),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6985,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4047 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4147 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R Z5066 u84 84),Z1108,Z1108⟩,⟨(R Z2162 u34 34),(R (R Z5832 u56 56) u120 120),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3071,(R Z7064 u77 77),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),Z4570,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1376 91),Z5271,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2430,Z6294,Z2430,Z2430⟩,⟨Z3384,Z7262,Z3384,Z3384⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4767 u76 76) u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5397 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2619,(R Z6761 u4 4),Z2619,Z2619⟩,⟨Z3620,(R Z7568 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),Z4931,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1922,(R (R Z5750 u56 56) u120 120),Z1922,Z1922⟩,⟨(R u126 Z2815 126),(R Z6879 u4 4),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3825,Z7835,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4216,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2248,Z5852,Z2248,Z2248⟩,⟨Z3123,Z7126,Z3123,Z3123⟩⟩,⟨⟨(R u7 Z343 7),(R Z4619 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u93 (R (R Z1499 u77 77) u89 89) 93) u125 125),Z5297,(R (R u93 (R (R Z1499 u77 77) u89 89) 93) u125 125),(R (R u93 (R (R Z1499 u77 77) u89 89) 93) u125 125)⟩,⟨Z2463,(R Z6565 u28 28),Z2463,Z2463⟩,⟨Z3445,(R (R Z7322 u28 28) u77 77),Z3445,Z3445⟩⟩,⟨⟨(R (R Z702 u77 77) u110 110),(R Z4849 u76 76),(R (R Z702 u77 77) u110 110),(R (R Z702 u77 77) u110 110)⟩,⟨(R u100 (R u98 Z1752 98) 100),Z5607,(R u100 (R u98 Z1752 98) 100),(R u100 (R u98 Z1752 98) 100)⟩,⟨Z2661,(R Z6786 u4 4),Z2661,Z2661⟩,⟨Z3690,Z7627,Z3690,Z3690⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4988 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1984 7),Z5767,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2868,Z6898,Z2868,Z2868⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4278 u90 90) u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,(R Z5954 u4 4),Z2310,Z2310⟩,⟨Z3231,(R Z7177 u77 77),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z398 1),Z4676,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1586 91),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2501 u110 110),(R Z6718 u4 4),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3503,(R Z7447 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4872 u76 76) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 (R u98 Z1846 98) 100),(R Z5708 u107 107),(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6807 u4 4),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3733,Z7715,Z3733,Z3733⟩⟩,⟨⟨Z983,Z5016,Z983,Z983⟩,⟨(R u71 Z2021 71),Z5788,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2944 57),(R Z6928 u77 77),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨Z288,Z4466,Z288,Z288⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5207 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2362 62),(R Z6026 u4 4),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3302 126),Z7236,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4733 u76 76) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1638,(R Z5378 u90 90),Z1638,Z1638⟩,⟨(R u121 Z2551 121),(R Z6743 u4 4),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3548,Z7485,Z3548,Z3548⟩⟩,⟨⟨Z787,(R (R (R Z4901 u56 56) u76 76) u120 120),Z787,Z787⟩,⟨(R u100 Z1869 100),Z5727,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2764,(R Z6834 u4 4),Z2764,Z2764⟩,⟨Z3783,(R Z7760 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z1076,Z5036,Z1076,Z1076⟩,⟨Z2083,(R Z5806 u107 107),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7016,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4084,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1089,Z5046,Z1089,Z1089⟩,⟨(R u121 Z2117 121),(R Z5813 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z7038,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z295,Z4523,Z295,Z295⟩,⟨(R u57 Z1244 57),Z5258,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2401,Z6086,Z2401,Z2401⟩,⟨Z3319,Z7244,Z3319,Z3319⟩⟩,⟨⟨Z515,(R Z4745 u76 76),Z515,Z515⟩,⟨Z1644,(R (R Z5383 u90 90) u107 107),Z1644,Z1644⟩,⟨Z2582,(R (R Z6748 u4 4) u77 77),Z2582,Z2582⟩,⟨Z3568,Z7516,Z3568,Z3568⟩⟩,⟨⟨Z800,(R Z4910 u84 84),Z800,Z800⟩,⟨Z1897,Z5732,Z1897,Z1897⟩,⟨(R Z2771 u125 125),(R (R Z6841 u4 4) u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3801,(R Z7767 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4168 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1115,(R (R Z5077 u84 84) u90 90),Z1115,Z1115⟩,⟨Z2194,Z5837,Z2194,Z2194⟩,⟨Z3102,Z7073,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z328 71),Z4586,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5279 u107 107),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2443,Z6335,Z2443,Z2443⟩,⟨Z3413,Z7281,Z3413,Z3413⟩⟩,⟨⟨Z654,(R (R (R Z4781 u56 56) u76 76) u120 120),Z654,Z654⟩,⟨(R u65 Z1700 65),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,(R (R Z6767 u4 4) u77 77),Z2640,Z2640⟩,⟨Z3649,(R Z7590 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z856 65),(R Z4941 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1949 u34 34),(R Z5755 u107 107),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2836,Z6886,Z2836,Z2836⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4231,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R Z5153 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2258,(R (R Z5860 u56 56) u120 120),Z2258,Z2258⟩,⟨(R u62 Z3182 62),(R Z7135 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4639 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1542 126),Z5303,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2477 u64 64),Z6678,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3452,(R (R Z7357 u28 28) u77 77),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z710 7),(R Z4858 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1758 98),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2666,(R Z6792 u4 4),Z2666,Z2666⟩,⟨Z3707,Z7680,Z3707,Z3707⟩⟩,⟨⟨(R Z938 u27 27),Z5005,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1993 7),Z5773,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2875 u120 120),Z6908,(R Z2875 u120 120),(R Z2875 u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4296 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1187,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1187,Z1187⟩,⟨Z2321,(R Z5978 u4 4),Z2321,Z2321⟩,⟨Z3245,(R Z7186 u77 77),Z3245,Z3245⟩⟩,⟨⟨Z440,(R (R Z4709 u56 56) u120 120),Z440,Z440⟩,⟨(R u93 Z1595 93),(R Z5366 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2507,(R Z6729 u4 4),Z2507,Z2507⟩,⟨Z3519,Z7458,Z3519,Z3519⟩⟩,⟨⟨Z770,(R Z4879 u76 76),Z770,Z770⟩,⟨(R u100 Z1853 100),(R (R Z5714 u56 56) u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2741,(R Z6814 u4 4),Z2741,Z2741⟩,⟨Z3756,Z7727,Z3756,Z3756⟩⟩,⟨⟨Z1046,(R Z5021 u107 107),Z1046,Z1046⟩,⟨(R Z2052 u36 36),(R Z5794 u107 107),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2949 121),Z6939,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4114,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1098 u30 30),Z5053,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2131 u107 107),Z5819,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3032 57),Z7048,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4543 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5262,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2408,(R Z6130 u28 28),Z2408,Z2408⟩,⟨Z3341,(R Z7252 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4750 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1652,(R (R Z5388 u90 90) u107 107),Z1652,Z1652⟩,⟨(R u98 Z2589 98),(R Z6752 u4 4),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3611,Z7520,Z3611,Z3611⟩⟩,⟨⟨(R Z807 u76 76),(R Z4915 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1902,Z5737,Z1902,Z1902⟩,⟨(R u62 Z2781 62),(R (R Z6846 u4 4) u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3808,Z7788,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,(R (R Z5086 u84 84) u90 90),Z1123,Z1123⟩,⟨Z2210,Z5843,Z2210,Z2210⟩,⟨Z3115,Z7078,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z332 71),(R Z4599 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1427 91),(R Z5284 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2451,(R Z6362 u28 28),Z2451,Z2451⟩,⟨Z3427,Z7290,Z3427,Z3427⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4793 u76 76) u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u100 (R u98 Z1739 98) 100),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u100 (R u98 Z1739 98) 100),(R u100 (R u98 Z1739 98) 100)⟩,⟨Z2652,(R (R Z6773 u4 4) u77 77),Z2652,Z2652⟩,⟨Z3665,(R Z7594 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z877,(R Z4945 u90 90),Z877,Z877⟩,⟨Z1960,(R Z5759 u107 107),Z1960,Z1960⟩,⟨(R Z2848 u56 56),Z6890,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4242 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5158 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2267 u36 36),(R (R Z5867 u56 56) u120 120),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 Z3201 126),Z7156,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4647,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1563,Z5309,Z1563,Z1563⟩,⟨Z2487,Z6698,Z2487,Z2487⟩,⟨Z3458,(R Z7413 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z719 7),(R Z4864 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1788 u36 36),Z5637,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2681,(R (R Z6796 u4 4) u28 28),Z2681,Z2681⟩,⟨Z3713,(R Z7692 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z5009 u56 56) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u71 Z2007 71),Z5779,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2935 57),(R Z6919 u77 77),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3885⟩⟩,⟨⟨⟨Z247,(R Z4306 u90 90),Z247,Z247⟩,⟨Z1203,(R Z5198 u90 90),Z1203,Z1203⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),(R Z5994 u4 4),(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,⟨(R Z3258 u125 125),Z7195,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z457,(R (R Z4722 u56 56) u120 120),Z457,Z457⟩,⟨Z1614,(R Z5371 u90 90),Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R Z6734 u4 4),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z7472,Z3530,Z3530⟩⟩,⟨⟨Z774,(R (R (R Z4886 u56 56) u76 76) u120 120),Z774,Z774⟩,⟨(R u100 (R u98 Z1857 98) 100),(R Z5718 u107 107),(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨Z2748,(R Z6818 u4 4),Z2748,Z2748⟩,⟨Z3762,(R Z7751 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u93 Z1054 93),(R Z5025 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2058,(R Z5798 u107 107),Z2058,Z2058⟩,⟨(R u121 Z2956 121),(R Z6961 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4040 u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4127 u84 84) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,(R Z5063 u84 84),Z1103,Z1103⟩,⟨Z2159,(R (R Z5825 u56 56) u120 120),Z2159,Z2159⟩,⟨(R u121 Z3055 121),(R Z7059 u77 77),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4559,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1373 91),Z5267,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2423,(R Z6194 u28 28),Z2423,Z2423⟩,⟨Z3376,Z7259,Z3376,Z3376⟩⟩,⟨⟨Z559,(R (R Z4758 u76 76) u84 84),Z559,Z559⟩,⟨Z1658,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1658,Z1658⟩,⟨(R u98 Z2605 98),(R Z6758 u4 4),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3616,(R Z7530 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z811,Z4927,Z811,Z811⟩,⟨Z1919,(R (R Z5744 u56 56) u120 120),Z1919,Z1919⟩,⟨(R u126 Z2803 126),(R Z6871 u4 4),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3822,Z7825,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4192 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1127,Z1127⟩,⟨Z2243,Z5849,Z2243,Z2243⟩,⟨Z3119,(R Z7097 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u93 (R (R Z1496 u77 77) u89 89) 93) u125 125),Z5292,(R (R u93 (R (R Z1496 u77 77) u89 89) 93) u125 125),(R (R u93 (R (R Z1496 u77 77) u89 89) 93) u125 125)⟩,⟨Z2455,Z6526,Z2455,Z2455⟩,⟨Z3434,(R Z7302 u77 77),Z3434,Z3434⟩⟩,⟨⟨Z692,(R Z4832 u76 76),Z692,Z692⟩,⟨(R u100 (R u98 Z1749 98) 100),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨Z2658,(R Z6780 u4 4),Z2658,Z2658⟩,⟨Z3672,Z7613,Z3672,Z3672⟩⟩,⟨⟨Z909,(R Z4950 u90 90),Z909,Z909⟩,⟨(R Z1974 u110 110),Z5764,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2863,Z6895,Z2863,Z2863⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4274 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2285 100),Z5871,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3208 126),Z7167,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z387,(R (R Z4663 u56 56) u120 120),Z387,Z387⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5341 u90 90),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2498,(R Z6714 u4 4),Z2498,Z2498⟩,⟨Z3475,Z7442,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4868 u76 76) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1797 100),(R (R Z5650 u56 56) u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2695 100),(R Z6802 u4 4),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3725,Z7703,Z3725,Z3725⟩⟩,⟨⟨Z971,Z5013,Z971,Z971⟩,⟨(R u71 Z2016 71),Z5785,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),(R Z6925 u77 77),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨Z270,(R (R Z4458 u56 56) u120 120),Z270,Z270⟩,⟨Z1210,(R Z5204 u90 90),Z1210,Z1210⟩,⟨(R u62 Z2356 62),(R Z6014 u4 4),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3291 126),Z7199,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z484,(R (R Z4727 u56 56) u120 120),Z484,Z484⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5375 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R (R Z6738 u4 4) u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3545,Z7479,Z3545,Z3545⟩⟩,⟨⟨Z782,(R (R (R Z4895 u56 56) u76 76) u120 120),Z782,Z782⟩,⟨(R u100 Z1862 100),(R Z5723 u107 107),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2757,(R (R Z6829 u4 4) u28 28),Z2757,Z2757⟩,⟨Z3778,(R Z7757 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u93 Z1064 93),Z5030,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2071,(R Z5803 u107 107),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6988,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4151 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1109,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1109,Z1109⟩,⟨(R u98 Z2164 98),Z5833,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3092 u64 64),Z7068,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4575,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1377 91),Z5273,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2431,Z6295,Z2431,Z2431⟩,⟨Z3385,Z7263,Z3385,Z3385⟩⟩,⟨⟨Z621,(R (R Z4768 u76 76) u90 90),Z621,Z621⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5399 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2620,(R Z6762 u4 4),Z2620,Z2620⟩,⟨Z3642,Z7571,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z843 65),Z4932,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1923,(R (R Z5751 u56 56) u120 120),Z1923,Z1923⟩,⟨(R u126 Z2816 126),(R Z6880 u4 4),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3830,Z7838,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4219 u107 107),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u7 Z1135 7),(R Z5146 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2249,(R (R Z5854 u56 56) u120 120),Z2249,Z2249⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7130 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4624,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5299,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2465,Z6638,Z2465,Z2465⟩,⟨Z3446,(R Z7326 u77 77),Z3446,Z3446⟩⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R (R Z4850 u76 76) u107 107),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R u100 (R u98 Z1753 98) 100),(R Z5608 u107 107),(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,⟨Z2662,(R Z6788 u4 4),Z2662,Z2662⟩,⟨Z3691,Z7639,Z3691,Z3691⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4990,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z5768,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2869,Z6899,Z2869,Z2869⟩,Z3877⟩⟩,⟨⟨⟨Z194,(R (R Z4279 u90 90) u107 107),Z194,Z194⟩,⟨(R u71 Z1174 71),(R Z5181 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2316,(R Z5958 u4 4),Z2316,Z2316⟩,⟨(R Z3232 u64 64),(R (R Z7178 u28 28) u77 77),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4682 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5351 u90 90),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R Z2502 u110 110),(R Z6719 u4 4),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3505,(R Z7448 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 (R u98 Z1847 98) 100),Z5709,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z2719,(R (R Z6808 u4 4) u28 28),Z2719,Z2719⟩,⟨Z3735,Z7719,Z3735,Z3735⟩⟩,⟨⟨(R (R Z994 u4 4) u28 28),Z5017,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u71 Z2022 71),(R Z5789 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R Z6930 u77 77),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨Z289,Z4467,Z289,Z289⟩,⟨(R (R Z1231 u84 84) u120 120),Z5236,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2364 62),Z6029,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3303 126),(R Z7238 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4734 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1639,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1639,Z1639⟩,⟨Z2556,(R Z6744 u4 4),Z2556,Z2556⟩,⟨Z3550,(R Z7491 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z788,(R (R (R Z4902 u56 56) u76 76) u120 120),Z788,Z788⟩,⟨Z1871,Z5728,Z1871,Z1871⟩,⟨(R Z2766 u125 125),(R Z6835 u4 4),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3789,(R Z7761 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z1077,(R (R Z5039 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7020,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4098,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1092,Z5047,Z1092,Z1092⟩,⟨(R u121 Z2119 121),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z7042,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z296,Z4524,Z296,Z296⟩,⟨(R u57 Z1245 57),(R Z5259 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2402,Z6111,Z2402,Z2402⟩,⟨Z3322,Z7245,Z3322,Z3322⟩⟩,⟨⟨(R Z517 u27 27),(R Z4747 u76 76),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1646,(R (R Z5384 u90 90) u107 107),Z1646,Z1646⟩,⟨(R Z2584 u34 34),(R Z6749 u4 4),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3569,Z7517,Z3569,Z3569⟩⟩,⟨⟨Z804,(R Z4911 u84 84),Z804,Z804⟩,⟨Z1898,Z5734,Z1898,Z1898⟩,⟨Z2772,(R (R Z6843 u4 4) u28 28),Z2772,Z2772⟩,⟨Z3803,(R Z7768 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4172 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1118,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1118,Z1118⟩,⟨Z2196,(R (R Z5840 u56 56) u120 120),Z2196,Z2196⟩,⟨Z3104,Z7075,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z329 71),Z4587,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5281 u107 107),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R Z2448 u107 107),Z6338,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3415,Z7283,Z3415,Z3415⟩⟩,⟨⟨Z657,(R (R Z4788 u76 76) u90 90),Z657,Z657⟩,⟨(R u65 Z1701 65),(R Z5406 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2644,(R (R Z6768 u4 4) u77 77),Z2644,Z2644⟩,⟨Z3651,(R Z7591 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z859 u89 89),(R Z4942 u90 90),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u98 Z1951 98),(R Z5756 u107 107),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2839,Z6887,Z2839,Z2839⟩,Z3860⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4232,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u7 Z1145 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2261,(R (R Z5861 u56 56) u120 120),Z2261,Z2261⟩,⟨(R u62 Z3191 62),Z7152,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4640 u56 56) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 Z1546 126),(R (R Z5304 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2479 u64 64),Z6682,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3454,Z7400,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4859 u76 76) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1763 98),(R (R Z5629 u56 56) u120 120),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2668,(R Z6793 u4 4),Z2668,Z2668⟩,⟨Z3708,(R Z7688 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z940,Z5006,Z940,Z940⟩,⟨(R u7 Z1995 7),(R (R Z5776 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2876 u120 120),Z6912,(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1193,Z1193⟩,⟨Z2332,(R Z5982 u4 4),Z2332,Z2332⟩,⟨Z3254,Z7191,Z3254,Z3254⟩⟩,⟨⟨Z452,(R (R Z4711 u56 56) u120 120),Z452,Z452⟩,⟨(R u91 Z1597 91),(R Z5368 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2509 57),(R Z6731 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7468,Z3524,Z3524⟩⟩,⟨⟨Z771,(R (R (R Z4880 u56 56) u76 76) u120 120),Z771,Z771⟩,⟨(R u100 Z1854 100),Z5715,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2743,(R Z6815 u4 4),Z2743,Z2743⟩,⟨Z3757,(R Z7734 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R Z1047 u29 29),(R Z5022 u107 107),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5795 u107 107),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u121 Z2951 121),Z6941,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4119,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1100 u30 30),(R (R Z5054 u56 56) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2136,(R (R Z5820 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u121 Z3045 121),Z7050,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4544 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1312 u28 28),Z5264,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2411,Z6154,Z2411,Z2411⟩,⟨Z3372,(R Z7254 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z547,(R (R Z4751 u76 76) u84 84),Z547,Z547⟩,⟨Z1654,(R (R Z5389 u90 90) u107 107),Z1654,Z1654⟩,⟨(R u98 Z2592 98),(R Z6753 u4 4),(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3613,(R Z7524 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z808,(R (R (R Z4918 u56 56) u84 84) u120 120),Z808,Z808⟩,⟨Z1905,Z5739,Z1905,Z1905⟩,⟨(R u62 Z2789 62),(R (R Z6847 u4 4) u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3809,Z7791,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,(R (R Z5087 u84 84) u90 90),Z1124,Z1124⟩,⟨Z2212,(R (R Z5844 u56 56) u120 120),Z2212,Z2212⟩,⟨Z3116,Z7079,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z333 71),(R Z4602 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5288,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2452 u107 107),Z6386,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3428,(R (R Z7297 u28 28) u77 77),Z3428,Z3428⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u100 (R u98 Z1740 98) 100),(R Z5413 u90 90),(R u100 (R u98 Z1740 98) 100),(R u100 (R u98 Z1740 98) 100)⟩,⟨Z2655,(R (R Z6775 u4 4) u77 77),Z2655,Z2655⟩,⟨Z3666,(R Z7595 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z879,(R Z4946 u90 90),Z879,Z879⟩,⟨(R u98 Z1962 98),(R Z5760 u107 107),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R Z2850 u56 56),(R Z6891 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4243 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5161 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2279 100),Z5868,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3203 126),Z7157,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4650,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1574 u27 27) u29 29),(R (R Z5310 u56 56) u120 120),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨Z2488,Z6702,Z2488,Z2488⟩,⟨Z3470,(R Z7434 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1790 u36 36),(R (R Z5640 u56 56) u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2689 u36 36) u56 56),(R Z6799 u4 4),(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩,⟨Z3715,(R Z7693 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u91 Z958 91),Z5010,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2010 71),(R (R Z5780 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2938 57),(R Z6920 u77 77),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3886⟩⟩,⟨⟨⟨Z267,(R Z4310 u90 90),Z267,Z267⟩,⟨(R Z1205 u56 56),(R (R Z5199 u90 90) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),(R Z6002 u4 4),(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,⟨(R Z3259 u125 125),Z7196,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z459,(R (R Z4723 u56 56) u120 120),Z459,Z459⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5372 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z6735 u4 4),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,Z7473,Z3531,Z3531⟩⟩,⟨⟨Z777,(R Z4888 u76 76),Z777,Z777⟩,⟨(R u100 (R u98 Z1858 98) 100),(R Z5720 u107 107),(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨Z2749,(R Z6822 u4 4),Z2749,Z2749⟩,⟨Z3763,(R Z7752 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z1056,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1056,Z1056⟩,⟨(R u100 Z2061 100),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2961 121),Z6964,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4128 u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,(R (R Z5064 u84 84) u107 107),Z1105,Z1105⟩,⟨(R Z2160 u34 34),Z5827,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7061 u77 77),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4562,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1374 91),(R Z5268 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2425,Z6218,Z2425,Z2425⟩,⟨Z3378,Z7260,Z3378,Z3378⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4760 u76 76) u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1659,(R Z5395 u90 90),Z1659,Z1659⟩,⟨Z2608,(R Z6759 u4 4),Z2608,Z2608⟩,⟨Z3618,Z7561,Z3618,Z3618⟩⟩,⟨⟨(R u1 Z814 1),Z4929,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1920,(R (R Z5747 u56 56) u120 120),Z1920,Z1920⟩,⟨(R u126 Z2806 126),(R Z6874 u4 4),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3823,Z7827,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4211,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,(R Z5138 u84 84),Z1128,Z1128⟩,⟨Z2245,(R (R Z5850 u56 56) u120 120),Z2245,Z2245⟩,⟨Z3120,Z7121,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z338 7),(R Z4614 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u93 (R Z1497 u77 77) 93) u125 125),Z5294,(R (R u93 (R Z1497 u77 77) 93) u125 125),(R (R u93 (R Z1497 u77 77) 93) u125 125)⟩,⟨Z2459,(R Z6554 u28 28),Z2459,Z2459⟩,⟨Z3437,(R Z7303 u77 77),Z3437,Z3437⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R (R (R Z4835 u56 56) u76 76) u120 120),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R u100 (R u98 Z1750 98) 100),(R Z5417 u90 90),(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,⟨Z2659,(R Z6782 u4 4),Z2659,Z2659⟩,⟨Z3677,Z7617,Z3677,Z3677⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4951 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1977,(R (R Z5765 u56 56) u120 120),Z1977,Z1977⟩,⟨Z2865,Z6896,Z2865,Z2865⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4275 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5172 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5872 u56 56) u120 120),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7168,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4664 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1581 93),(R Z5344 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2499,(R Z6716 u4 4),Z2499,Z2499⟩,⟨Z3500,Z7443,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4869 u76 76) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1817 u107 107),(R (R Z5651 u56 56) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u100 Z2700 100),(R Z6803 u4 4),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3727,Z7713,Z3727,Z3727⟩⟩,⟨⟨Z974,Z5014,Z974,Z974⟩,⟨(R u71 Z2018 71),(R (R Z5786 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2942 57),(R Z6926 u77 77),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨⟨Z271,(R (R Z4459 u56 56) u120 120),Z271,Z271⟩,⟨Z1222,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1222,Z1222⟩,⟨(R u62 Z2358 62),(R Z6018 u4 4),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3293 126),Z7204,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4728 u56 56) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1633,(R Z5376 u90 90),Z1633,Z1633⟩,⟨(R u121 Z2548 121),(R Z6739 u4 4),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3546,Z7483,Z3546,Z3546⟩⟩,⟨⟨Z783,(R (R (R Z4898 u56 56) u76 76) u120 120),Z783,Z783⟩,⟨(R u100 Z1863 100),(R Z5724 u107 107),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2758,(R Z6832 u4 4),Z2758,Z2758⟩,⟨Z3780,(R Z7758 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u93 Z1067 93),Z5032,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u100 Z2074 100),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6999 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4154 u84 84) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1112,(R Z5071 u84 84),Z1112,Z1112⟩,⟨(R u98 Z2171 98),Z5834,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7069,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4579 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1384 91),(R (R Z5274 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,(R Z6310 u28 28),Z2435,Z2435⟩,⟨Z3386,Z7275,Z3386,Z3386⟩⟩,⟨⟨(R Z625 u29 29),(R Z4771 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2623,(R Z6763 u4 4),Z2623,Z2623⟩,⟨Z3644,Z7577,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z847 65),Z4933,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z5752,Z1924,Z1924⟩,⟨(R u126 Z2818 126),(R Z6882 u4 4),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3835,Z7844,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4220 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R (R Z5148 u84 84) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2252,(R (R Z5857 u56 56) u120 120),Z2252,Z2252⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7132 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4627,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5300 u56 56) u120 120),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2467,Z6646,Z2467,Z2467⟩,⟨Z3447,(R Z7337 u77 77),Z3447,Z3447⟩⟩,⟨⟨(R Z704 u110 110),(R Z4852 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u100 (R u98 Z1754 98) 100),Z5613,(R u100 (R u98 Z1754 98) 100),(R u100 (R u98 Z1754 98) 100)⟩,⟨Z2663,(R Z6789 u4 4),Z2663,Z2663⟩,⟨Z3692,(R Z7649 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R Z915 u90 90),Z5002,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1987 7),Z5769,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2872 u120 120),Z6900,(R Z2872 u120 120),(R Z2872 u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4286 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5182 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2318,(R Z5962 u4 4),Z2318,Z2318⟩,⟨(R Z3233 u64 64),(R Z7179 u77 77),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4683 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5363 u90 90),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2503 u110 110),(R Z6720 u4 4),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3509,(R Z7450 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4875 u76 76) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 (R u98 Z1848 98) 100),Z5710,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2731,(R Z6811 u4 4),Z2731,Z2731⟩,⟨Z3738,Z7721,Z3738,Z3738⟩⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R (R Z5018 u56 56) u120 120),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u71 Z2023 71),(R Z5790 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),(R Z6931 u77 77),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨Z290,Z4515,Z290,Z290⟩,⟨(R Z1232 u120 120),Z5241,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 Z2365 62),Z6030,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3306 126),Z7241,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4741 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1640,(R Z5380 u90 90),Z1640,Z1640⟩,⟨Z2560,(R Z6745 u4 4),Z2560,Z2560⟩,⟨Z3551,Z7508,Z3551,Z3551⟩⟩,⟨⟨Z794,(R Z4903 u76 76),Z794,Z794⟩,⟨Z1879,(R (R Z5729 u56 56) u120 120),Z1879,Z1879⟩,⟨(R Z2767 u125 125),(R Z6836 u4 4),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3793,(R Z7763 u28 28),Z3793,Z3793⟩⟩,⟨⟨Z1079,Z5040,Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5810 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7021,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4111 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1095,(R (R Z5048 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u121 Z2126 121),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),(R Z7043 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z298,Z4528,Z298,Z298⟩,⟨Z1296,Z5260,Z1296,Z1296⟩,⟨Z2404,Z6114,Z2404,Z2404⟩,⟨Z3326,Z7246,Z3326,Z3326⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1649,(R (R Z5385 u90 90) u107 107),Z1649,Z1649⟩,⟨(R Z2585 u34 34),(R Z6750 u4 4),(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3570,Z7518,Z3570,Z3570⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4912 u84 84) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1899,(R (R Z5735 u56 56) u120 120),Z1899,Z1899⟩,⟨(R u62 Z2777 62),(R (R Z6844 u4 4) u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3805,Z7777,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,(R (R Z5081 u84 84) u90 90),Z1119,Z1119⟩,⟨Z2198,Z5841,Z2198,Z2198⟩,⟨Z3105,Z7076,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z330 71),(R Z4590 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R Z2449 u107 107),Z6342,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3422,Z7285,Z3422,Z3422⟩⟩,⟨⟨Z663,(R (R (R Z4790 u76 76) u90 90) u107 107),Z663,Z663⟩,⟨(R u65 Z1703 65),(R Z5407 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R (R (R Z6769 u4 4) u28 28) u77 77),Z2646,Z2646⟩,⟨Z3661,(R Z7592 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z864,(R (R Z4943 u90 90) u107 107),Z864,Z864⟩,⟨(R u98 Z1956 98),(R Z5757 u107 107),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2842,Z6888,Z2842,Z2842⟩,Z3861⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4236,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u7 Z1148 7),(R Z5155 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2263 u36 36),(R (R Z5863 u56 56) u120 120),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7153,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4644,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1553,(R (R Z5307 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2485,Z6690,Z2485,Z2485⟩,⟨Z3455,(R Z7401 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z714 7),(R Z4860 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,Z5632,Z1765,Z1765⟩,⟨Z2670,(R Z6794 u4 4),Z2670,Z2670⟩,⟨Z3710,(R Z7690 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z942 u27 27),Z5007,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1996 7),Z5777,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2877,Z6913,Z2877,Z2877⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1196,(R Z5195 u90 90),Z1196,Z1196⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5986 u4 4),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3256,(R Z7192 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z453,(R (R Z4712 u56 56) u120 120),Z453,Z453⟩,⟨(R u91 Z1598 91),(R Z5369 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2512 57),(R (R Z6732 u4 4) u77 77),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,Z7469,Z3527,Z3527⟩⟩,⟨⟨Z772,(R Z4882 u76 76),Z772,Z772⟩,⟨(R u100 (R u98 Z1855 98) 100),Z5716,(R u100 (R u98 Z1855 98) 100),(R u100 (R u98 Z1855 98) 100)⟩,⟨Z2744,(R Z6816 u4 4),Z2744,Z2744⟩,⟨Z3759,(R Z7738 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R Z1049 u29 29),(R Z5023 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5796 u107 107),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u121 Z2952 121),Z6942,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4038 u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4123 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1101 u30 30),(R (R Z5055 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2149,Z5821,Z2149,Z2149⟩,⟨(R u121 Z3046 121),Z7051,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4548,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5265 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2413,Z6162,Z2413,Z2413⟩,⟨Z3373,(R Z7256 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z550,(R (R (R Z4752 u76 76) u84 84) u90 90),Z550,Z550⟩,⟨Z1655,(R Z5391 u90 90),Z1655,Z1655⟩,⟨(R u98 Z2596 98),(R (R Z6754 u4 4) u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3614,(R Z7526 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z809 u76 76),(R Z4921 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1911,(R (R Z5740 u56 56) u120 120),Z1911,Z1911⟩,⟨(R u62 Z2790 62),(R Z6866 u4 4),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3818,Z7819,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4187 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R Z5117 u84 84),Z1125,Z1125⟩,⟨Z2213,(R (R Z5847 u56 56) u120 120),Z2213,Z2213⟩,⟨Z3117,Z7080,Z3117,Z3117⟩⟩,⟨⟨Z334,(R Z4607 u107 107),Z334,Z334⟩,⟨(R u93 Z1475 93),(R (R Z5289 u56 56) u120 120),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2453 u107 107),Z6394,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3430,(R Z7298 u77 77),Z3430,Z3430⟩⟩,⟨⟨Z689,(R (R Z4797 u76 76) u90 90),Z689,Z689⟩,⟨(R u100 (R u98 Z1741 98) 100),(R Z5414 u90 90),(R u100 (R u98 Z1741 98) 100),(R u100 (R u98 Z1741 98) 100)⟩,⟨Z2656,(R (R Z6778 u4 4) u77 77),Z2656,Z2656⟩,⟨Z3668,(R Z7596 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z882,(R Z4947 u90 90),Z882,Z882⟩,⟨(R u98 Z1963 98),Z5761,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2851,Z6892,Z2851,Z2851⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4244 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2280,(R (R Z5869 u56 56) u120 120),Z2280,Z2280⟩,⟨(R u126 Z3204 126),Z7163,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4661 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1578 u27 27),(R (R Z5311 u56 56) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2489,Z6710,Z2489,Z2489⟩,⟨Z3471,Z7437,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),(R Z4866 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R (R Z5644 u56 56) u120 120),Z1791,Z1791⟩,⟨(R (R Z2691 u36 36) u56 56),(R Z6800 u4 4),(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,⟨Z3716,(R Z7694 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u91 Z961 91),Z5011,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2012 71),(R (R Z5783 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),(R (R Z6922 u28 28) u77 77),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z268,Z4430,Z268,Z268⟩,⟨(R Z1206 u56 56),(R Z5200 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2351 62),(R Z6006 u4 4),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3260 u125 125),Z7197,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z462,(R (R Z4724 u56 56) u120 120),Z462,Z462⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5373 u90 90) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6736 u4 4),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3533,Z7474,Z3533,Z3533⟩⟩,⟨⟨Z779,(R (R (R Z4891 u56 56) u76 76) u120 120),Z779,Z779⟩,⟨(R u100 (R u98 Z1859 98) 100),(R Z5721 u107 107),(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨Z2751,(R Z6825 u4 4),Z2751,Z2751⟩,⟨Z3775,(R Z7753 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u93 Z1058 93),(R Z5027 u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u100 Z2067 100),(R Z5800 u107 107),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),Z6978,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4138 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1106,(R Z5065 u84 84),Z1106,Z1106⟩,⟨(R Z2161 u34 34),(R (R Z5829 u56 56) u120 120),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7063 u77 77),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4567,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1375 91),Z5269,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2429,Z6226,Z2429,Z2429⟩,⟨Z3382,Z7261,Z3382,Z3382⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u1 Z1672 1),(R Z5396 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6760 u4 4),Z2613,Z2613⟩,⟨Z3619,Z7562,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z823 1),Z4930,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1921,Z5748,Z1921,Z1921⟩,⟨(R u126 Z2807 126),(R Z6878 u4 4),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3824,Z7828,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4215,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R Z5141 u84 84),Z1129,Z1129⟩,⟨Z2246,(R (R Z5851 u56 56) u120 120),Z2246,Z2246⟩,⟨Z3121,Z7124,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z342 7),(R Z4618 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u93 (R (R Z1498 u77 77) u89 89) 93) u125 125),(R (R Z5295 u56 56) u120 120),(R (R u93 (R (R Z1498 u77 77) u89 89) 93) u125 125),(R (R u93 (R (R Z1498 u77 77) u89 89) 93) u125 125)⟩,⟨Z2461,(R Z6562 u28 28),Z2461,Z2461⟩,⟨Z3443,(R Z7304 u77 77),Z3443,Z3443⟩⟩,⟨⟨(R (R Z701 u77 77) u110 110),(R Z4837 u76 76),(R (R Z701 u77 77) u110 110),(R (R Z701 u77 77) u110 110)⟩,⟨(R u100 (R u98 Z1751 98) 100),(R (R Z5605 u56 56) u120 120),(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,⟨Z2660,(R (R Z6783 u4 4) u28 28),Z2660,Z2660⟩,⟨Z3689,Z7622,Z3689,Z3689⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4985,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z5766,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2866,Z6897,Z2866,Z2866⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4276 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,Z5939,Z2295,Z2295⟩,⟨Z3211,(R Z7173 u77 77),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),Z4670,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1583 93),(R Z5346 u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2500,(R Z6717 u4 4),Z2500,Z2500⟩,⟨Z3501,(R Z7446 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4870 u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 (R u98 Z1845 98) 100),Z5652,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨(R u100 Z2706 100),(R Z6804 u4 4),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3729,Z7714,Z3729,Z3729⟩⟩,⟨⟨Z977,Z5015,Z977,Z977⟩,⟨(R u71 Z2019 71),(R (R Z5787 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2943 57),(R Z6927 u77 77),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨Z287,Z4462,Z287,Z287⟩,⟨(R Z1229 u84 84),(R Z5206 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2360 62),(R Z6022 u4 4),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3294 126),(R Z7217 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4730,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1637,(R Z5377 u90 90),Z1637,Z1637⟩,⟨(R u121 Z2550 121),(R Z6741 u4 4),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3547,Z7484,Z3547,Z3547⟩⟩,⟨⟨Z784,(R Z4900 u76 76),Z784,Z784⟩,⟨(R u100 Z1864 100),Z5725,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2761,(R Z6833 u4 4),Z2761,Z2761⟩,⟨Z3782,(R Z7759 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z1072,(R (R Z5033 u56 56) u120 120),Z1072,Z1072⟩,⟨(R Z2080 u120 120),(R Z5805 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7007,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4162 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1113,(R Z5072 u84 84),Z1113,Z1113⟩,⟨(R u98 Z2177 98),(R (R Z5835 u56 56) u120 120),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7071,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4580 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1387 91),Z5275,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2437,Z6330,Z2437,Z2437⟩,⟨Z3388,Z7276,Z3388,Z3388⟩⟩,⟨⟨Z652,(R Z4774 u76 76),Z652,Z652⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5401 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2632,(R (R Z6765 u4 4) u77 77),Z2632,Z2632⟩,⟨Z3645,(R Z7578 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4934 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1926,(R Z5753 u107 107),Z1926,Z1926⟩,⟨(R Z2821 u120 120),Z6884,(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨Z3854,Z7849,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4223,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R Z5149 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,Z5858,Z2254,Z2254⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4635,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5301,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2472,Z6669,Z2472,Z2472⟩,⟨Z3449,(R Z7349 u77 77),Z3449,Z3449⟩⟩,⟨⟨Z705,(R Z4855 u76 76),Z705,Z705⟩,⟨(R u98 Z1755 98),(R (R Z5614 u56 56) u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2664,(R Z6790 u4 4),Z2664,Z2664⟩,⟨Z3694,(R Z7650 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5003 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R Z5771 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2873 u120 120),Z6906,(R Z2873 u120 120),(R Z2873 u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4292 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1182,Z1182⟩,⟨Z2319,(R Z5970 u4 4),Z2319,Z2319⟩,⟨(R Z3234 u64 64),(R Z7183 u77 77),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4699 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R Z5364 u90 90) u107 107),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R Z2504 u110 110),(R Z6724 u4 4),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3512,Z7456,Z3512,Z3512⟩⟩,⟨⟨Z758,(R Z4876 u76 76),Z758,Z758⟩,⟨(R u100 Z1850 100),Z5712,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2735,(R Z6812 u4 4),Z2735,Z2735⟩,⟨Z3739,Z7723,Z3739,Z3739⟩⟩,⟨⟨Z1023,Z5019,Z1023,Z1023⟩,⟨Z2024,(R Z5792 u107 107),Z2024,Z2024⟩,⟨(R u57 Z2947 57),(R Z6936 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨Z293,(R Z4518 u107 107),Z293,Z293⟩,⟨(R (R Z1233 u84 84) u120 120),Z5243,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2367 62),Z6031,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3315 u120 120),Z7242,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z493,(R (R Z4742 u76 76) u107 107),Z493,Z493⟩,⟨Z1642,(R Z5381 u90 90),Z1642,Z1642⟩,⟨Z2573,(R Z6746 u4 4),Z2573,Z2573⟩,⟨Z3564,(R Z7512 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z798,(R Z4904 u84 84),Z798,Z798⟩,⟨Z1893,Z5730,Z1893,Z1893⟩,⟨(R Z2769 u125 125),(R Z6837 u4 4),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3795,(R Z7764 u28 28),Z3795,Z3795⟩⟩,⟨⟨Z1082,Z5041,Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z7029,Z3018,Z3018⟩,Z4082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28448 ok28448)
