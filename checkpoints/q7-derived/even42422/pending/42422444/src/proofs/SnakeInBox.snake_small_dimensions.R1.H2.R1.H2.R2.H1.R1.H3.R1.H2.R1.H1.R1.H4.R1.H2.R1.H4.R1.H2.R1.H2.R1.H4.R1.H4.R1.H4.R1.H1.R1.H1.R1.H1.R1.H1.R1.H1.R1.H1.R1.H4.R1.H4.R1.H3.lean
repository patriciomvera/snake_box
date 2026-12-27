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
private def s41143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 828752501456273430) (lf 57349)) (node (lf 125905692565667) (lf 125351037157400) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 1053967664244621364) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962027) (lf 1103478677137915946) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000834017453136398098442) (lf 3539327) (lf 7305703376888051138596) (lf 81000834017453136398098442)) (node (lf 130303739125901) (lf 8043699236229295472668) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107619411) (lf 9371999943915899535436) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 7305586267904576503816) (lf 1859795) (lf 1859795))) (node (node (lf 1237139) (lf 116557292929076) (lf 909831590682116158) (lf 1237139)) (node (lf 16577405079) (lf 954875276826345512) (lf 16577405079) (lf 16577405079)) (node (lf 6241820749) (lf 8634103167064992415834) (lf 6241820749) (lf 6241820749)) (node (lf 1153061708849987774) (lf 5534689831825006821388) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1302559) (lf 15301640203) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 981879282807259180) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 134702523580428) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260711) (lf 7674521155976508391444) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3539297) (lf 936849887629803542) (lf 1204359)) (node (lf 15503515811) (lf 1144037459110920216) (lf 15503515811) (lf 15503515811)) (node (lf 59928820162573) (lf 9371900858127027437632) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726093) (lf 134705745166440) (lf 15906726093) (lf 15906726093))) (node (node (lf 253969) (lf 1105944) (lf 8560181053094384680996) (lf 253969)) (node (lf 7449485359) (lf 9371900838335818137628) (lf 7449485359) (lf 7449485359)) (node (lf 14295916693) (lf 119860995244116) (lf 14295916693) (lf 14295916693)) (node (lf 17114800375) (lf 6272631650169745866760) (lf 17114800375) (lf 17114800375))) (node (node (lf 954848892909928580) (lf 1116998269764829248) (lf 1044953873154637912) (lf 954848892909928580)) (node (lf 1548445) (lf 128649974693928) (lf 1548445) (lf 1548445)) (node (lf 140202833862875) (lf 8634112177562782056544) (lf 140202833862875) (lf 140202833862875)) (node (lf 3350935) (lf 6124994649384040972300) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 1053928081825431576) (lf 14966841503) (lf 14966841503)) (node (lf 15369674947) (lf 9371972904725949218860) (lf 15369674947) (lf 15369674947)) (node (lf 61029942616103) (lf 1103496267847827476) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178801) (lf 828752501322055700) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122437) (lf 3506539) (lf 6494001599448057430048) (lf 1122437)) (node (lf 1400875) (lf 1008892084880736284) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 8486457149184428113996) (lf 6375989323) (lf 6375989323)) (node (lf 13503584176538181550126) (lf 1103509466014089296) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433759) (lf 1026906483658555403) (lf 909828290939273254) (lf 1433759)) (node (lf 16040583343) (lf 8634103132980131954716) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882073) (lf 139652204838996) (lf 66526426882073) (lf 66526426882073)) (node (lf 136904835801273) (lf 7969741112153366380552) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 48929945346057) (lf 14227767307) (lf 8560289168072744091736) (lf 48929945346057)) (node (lf 140200686117039) (lf 1117021358502264872) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332287299617) (lf 136354877866086) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244303) (lf 8781397853597086302220) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454623) (lf 94561490010136) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736550504854511622) (lf 1008918473160097844) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407143297191) (lf 134702523744288) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408193) (lf 909828289731313684) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3506553) (lf 8191246169420499304480) (lf 1122313)) (node (lf 26941055131661) (lf 954848888547082268) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 8634058123372137234508) (lf 1712209) (lf 1712209)) (node (lf 1007735) (lf 5903624711100845686792) (lf 1007735) (lf 1007735))) (node (node (lf 10805715085) (lf 1105960) (lf 855785096081817648) (lf 10805715085)) (node (lf 97318457409680) (lf 1008900880973791272) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765696389844770185298) (lf 1144039658134208598) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2007277) (lf 972878683709308936) (lf 2007277) (lf 2007277))) (node (node (lf 1286173) (lf 1008926169741606923) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 8633941012189639344172) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214564843680) (lf 1103478674856214536) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375389) (lf 7453376395475658784780) (lf 3375389) (lf 3375389))) (node (node (lf 6644097059) (lf 12885426200) (lf 6644097059) (lf 6644097059)) (node (lf 1908945) (lf 123151745466420) (lf 1908945) (lf 1908945)) (node (lf 15638257893) (lf 1103496268921569316) (lf 15638257893) (lf 15638257893)) (node (lf 3178833) (lf 8560262109091584475156) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548869) (lf 3473755) (lf 6494001593950499291158) (lf 548869)) (node (lf 1026915284114751620) (lf 136347495612440) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206509461699) (lf 15435874356) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071986469458690218) (lf 1103486374122078256) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 112710479126669) (lf 139647037456395) (lf 8191147092427720228900) (lf 112710479126669)) (node (lf 103915728511117) (lf 8633995046589074866204) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 981901273039814740) (lf 14698569923) (lf 14698569923)) (node (lf 958549) (lf 8781325793804024987656) (lf 958549) (lf 958549))) (node (node (lf 29139004465171) (lf 119852807651339) (lf 909835988728627270) (lf 29139004465171)) (node (lf 104465954029718) (lf 13690830888) (lf 104465954029718) (lf 104465954029718)) (node (lf 53332690034775) (lf 8634112174264247173210) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249067233) (lf 6272559594774731063308) (lf 17249067233) (lf 17249067233))) (node (node (lf 4228112407) (lf 15704342535) (lf 4228112407) (lf 4228112407)) (node (lf 1728707) (lf 1116987273641639980) (lf 1728707) (lf 1728707)) (node (lf 107598678076773038304280612) (lf 1103509461450686476) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457321) (lf 6051252713483388846100) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597587) (lf 3457381) (lf 7969849206241004863510) (lf 1597587)) (node (lf 22542605918217) (lf 15435874328) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906480331) (lf 8412724209487914467392) (lf 15906480331) (lf 15906480331)) (node (lf 15906480301) (lf 1103509464806129726) (lf 15906480301) (lf 15906480301))) (node (node (lf 647179) (lf 139646432641035) (lf 8560262117887677497380) (lf 647179)) (node (lf 4228243495) (lf 1053928081825906716) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 8486511196778003169364) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089207) (lf 7305649318299359805448) (lf 2089207) (lf 2089207))) (node (node (lf 47830836387863) (lf 112159246434380) (lf 1071984267011932264) (lf 47830836387863)) (node (lf 1564735) (lf 1035947767908483112) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479630) (lf 136354475212896) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211529) (lf 8559964867118130970636) (lf 3211529) (lf 3211529))) (node (node (lf 53328528777241) (lf 94560953106456) (lf 53328528777241) (lf 53328528777241)) (node (lf 1876181) (lf 9150638997438796218412) (lf 1876181) (lf 1876181)) (node (lf 131407277777123) (lf 1103509461987557396) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309873) (lf 828753600833699860) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 8191102054232423186464) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 1116978477548240924) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449862223) (lf 9371900864724097204300) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485263) (lf 1103509466953613406) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187857) (lf 1144000076319801372) (lf 1044936279760633894) (lf 1187857)) (node (lf 35737416622121) (lf 8634112140179386712092) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769369) (lf 1035947767908483158) (lf 66526963769369) (lf 66526963769369)) (node (lf 9187586568371679461560) (lf 7969759126551875895304) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 48930482233353) (lf 119855827861590) (lf 48930482233353) (lf 48930482233353)) (node (lf 2089151) (lf 864785690750517292) (lf 2089151) (lf 2089151)) (node (lf 12986944727638820388896) (lf 139653681234026) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195157) (lf 7453250294686092181516) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454609) (lf 1026915279751708696) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177349128326) (lf 13690830900) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8781695141208057757862) (lf 1103500666699710496) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 1044936278552674324) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 3375485) (lf 8781623044573571514400) (lf 9740061023700435124228)) (node (lf 59926403915789) (lf 1026906483658752028) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513262256791060496) (lf 8412724216084984234060) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1007715) (lf 828743704423596040) (lf 1007715) (lf 1007715))) (node (node (lf 11879456905) (lf 94561490010123) (lf 972878686393663536) (lf 11879456905)) (node (lf 3557187619) (lf 1144008871808172072) (lf 3557187619) (lf 3557187619)) (node (lf 122610245066955) (lf 15704342614) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 8560145008904202862600) (lf 2089087) (lf 2089087))) (node (node (lf 1279072873855819796) (lf 14630469643) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 141300197744817) (lf 8043699245025388494892) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181475939) (lf 1103492968507588616) (lf 7181475939) (lf 7181475939)) (node (lf 3490077) (lf 8191264172823892541452) (lf 3490077) (lf 3490077))) (node (node (lf 11476983971) (lf 1053954470104891416) (lf 11476983971) (lf 11476983971)) (node (lf 1908873) (lf 704564) (lf 1908873) (lf 1908873)) (node (lf 1925227) (lf 1044925281758674980) (lf 1925227) (lf 1925227)) (node (lf 3293521) (lf 6125039690877872898070) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 6494019608349008805910) (lf 286739)) (node (lf 1368103) (lf 1053962166686400536) (lf 1368103) (lf 1368103)) (node (lf 1053955576194228418) (lf 16643981364) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1941613) (lf 1103500667773452336) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 116557292929048) (lf 936849888569327652) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 954848888681562140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51133264076821) (lf 1053958868151484500) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007253) (lf 828750301493461000) (lf 2007253) (lf 2007253))) (node (node (lf 29139004465157) (lf 1105972) (lf 1071965575314260038) (lf 29139004465157)) (node (lf 135252682260630) (lf 1008922871206674472) (lf 135252682260630) (lf 135252682260630)) (node (lf 69825498701903) (lf 9371999951612480929882) (lf 69825498701903) (lf 69825498701903)) (node (lf 17248821441) (lf 7305577262904345001996) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805829783) (lf 17046757502) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 119858310889516) (lf 15235342531) (lf 15235342531)) (node (lf 15638241507) (lf 1103472078591655956) (lf 15638241507) (lf 15638241507)) (node (lf 3244331) (lf 7674566191972782178324) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3178857) (lf 8560262110191096102934) (lf 872488965)) (node (lf 57727112241161) (lf 17046683672) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906480269) (lf 126456722931776) (lf 15906480269) (lf 15906480269)) (node (lf 61030076833839) (lf 1103509465343000646) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81605370723245044590002182) (lf 918820094950866972) (lf 828755801064947750) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8265123215508996046876) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151174) (lf 125358553464916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693419988264583272) (lf 8191093033839028895752) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256777031044749778950) (lf 13690830859) (lf 8781560015069509140550) (lf 10256777031044749778950)) (node (lf 1432213955031851054) (lf 1053965465221333032) (lf 1432213955031851054) (lf 1432213955031851054)) (node (lf 1144037465621381278) (lf 128658162139236) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326217) (lf 6272631652368769122316) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293657) (lf 116553870016536) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295867525) (lf 9372062976718496792620) (lf 14295867525) (lf 14295867525)) (node (lf 131407277777063) (lf 1103473178237517846) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473717) (lf 828755799856988180) (lf 3473717) (lf 3473717)))) (node (node (node (lf 73735) (lf 3359091) (lf 828759099197227040) (lf 73735)) (node (lf 129204227498147) (lf 8043555121041219354652) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 1035940071327055948) (lf 16040730831) (lf 16040730831)) (node (lf 1144045712696983758) (lf 6051162634893771505672) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5435957261) (lf 105562176487464) (lf 8560262118987189125158) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 9371999917527620468764) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900407449987481624) (lf 1144034160575987798) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 1007707) (lf 7453277314084833198088) (lf 1007707) (lf 1007707))) (node (node (lf 1302685) (lf 125351037157387) (lf 1302685) (lf 1302685)) (node (lf 1581121) (lf 1008900880973856812) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 1103458883646619656) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227927) (lf 7453277316283856453644) (lf 3227927) (lf 3227927))) (node (node (lf 8265006124671624773776) (lf 5771788312) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630345) (lf 981901273039798324) (lf 1630345) (lf 1630345)) (node (lf 1908841) (lf 1103473179177041956) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 7969885233938512265236) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106507) (lf 3473789) (lf 7305658340891777351716) (lf 106507)) (node (lf 11068532857727317475340) (lf 1144000075715215388) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101206733) (lf 8634103159368411021388) (lf 15101206733) (lf 15101206733)) (node (lf 811059) (lf 8559955857719852957704) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 981879282806915083) (lf 8191210149419573297200) (lf 14027202705)) (node (lf 1387172460461703188) (lf 123151745187880) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122060489244874) (lf 17046683734) (lf 122060489244874) (lf 122060489244874)) (node (lf 14093884496544902398014) (lf 7969903241739952013320) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805813397) (lf 1026943867054456843) (lf 10805813397) (lf 10805813397)) (node (lf 106115288670369) (lf 112161729380396) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772459235) (lf 1103509461182251016) (lf 15772459235) (lf 15772459235)) (node (lf 3244321) (lf 8781650055176219508748) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 981901273039798296) (lf 1351717) (lf 1351717)) (node (lf 15638143113) (lf 1053962166686400564) (lf 15638143113) (lf 15638143113)) (node (lf 109412288176133265261609002) (lf 134702523793446) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424597) (lf 7305631311597431685142) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 7305703369191469744150) (lf 1106053)) (node (lf 10847144904496058220550) (lf 1026943867054456856) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 8633995066380284166208) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 134703463465030) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891648401540) (lf 123154362794008) (lf 1071957877390688292) (lf 918828891648401540)) (node (lf 1433647) (lf 8486457122796149047324) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 8265123246295321624660) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147479) (lf 8191075019440519381000) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 954868683179196480) (lf 972891881070067792) (lf 117108525670533)) (node (lf 1564843) (lf 1117009263874179112) (lf 1564843) (lf 1564843)) (node (lf 69825364418591) (lf 8486529217773582450784) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195139) (lf 8191020978444014092300) (lf 3195139) (lf 3195139))) (node (node (lf 1564831) (lf 774704900767711256) (lf 1564831) (lf 1564831)) (node (lf 1745091) (lf 123156845821996) (lf 1745091) (lf 1745091)) (node (lf 15906676901) (lf 134702523645972) (lf 15906676901) (lf 15906676901)) (node (lf 3440941) (lf 8781370836397368541204) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483134469) (lf 3359083) (lf 6493992592248802672672) (lf 2483134469)) (node (lf 57727649128457) (lf 864776894657396764) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465223) (lf 954875276960628812) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538450182222) (lf 1103509465611436106) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1695889) (lf 85770967367708) (lf 7969786164642314584102) (lf 1695889)) (node (lf 12819226795) (lf 8412724189696705167388) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 128657088397396) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456473) (lf 6494001586253917896712) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13745439023113) (lf 1008922873824018516) (lf 8191291228506517274698) (lf 13745439023113)) (node (lf 12953575599) (lf 1117018059967332392) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018337) (lf 139653278580836) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260685) (lf 828753600296828940) (lf 3260685) (lf 3260685))) (node (node (lf 87046201075363972919787536) (lf 125351036780568) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 1144019866924613684) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 1103500666028621846) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277119) (lf 8191147083631627206676) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122439) (lf 3408249) (lf 909828290536620064) (lf 1122439)) (node (lf 15771984035) (lf 8633850931400998748188) (lf 15771984035) (lf 15771984035)) (node (lf 14966972615) (lf 1144026463994560588) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712428351662) (lf 7453115184498247565320) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288604689) (lf 123154362794024) (lf 936849888971980842) (lf 3288604689)) (node (lf 106114751783085) (lf 918828887084204072) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950553) (lf 1144037459110920278) (lf 16711950553) (lf 16711950553)) (node (lf 1711434936395595868) (lf 8560081958509419560968) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1794205) (lf 704523) (lf 1794205) (lf 1794205)) (node (lf 1441187619047604256) (lf 1144008871808237612) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345375905) (lf 720650715424620552) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408153) (lf 909828289194442764) (lf 3408153) (lf 3408153))) (node (node (lf 2617548835) (lf 136347495333912) (lf 2617548835) (lf 2617548835)) (node (lf 15638143175) (lf 14227767348) (lf 15638143175) (lf 15638143175)) (node (lf 66527500738601) (lf 134702523777060) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244363) (lf 8560199058696801173524) (lf 3244363) (lf 3244363)))) (node (node (node (lf 42334217805837) (lf 3383707) (lf 828755800930730020) (lf 42334217805837)) (node (lf 130304007577771) (lf 8633941003393546321948) (lf 130304007577771) (lf 130304007577771)) (node (lf 1008921229322190992) (lf 126457528238156) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007267) (lf 6272568599774962565128) (lf 2007267) (lf 2007267))) (node (node (lf 3422724115) (lf 11543830572) (lf 8560262124484747264048) (lf 3422724115)) (node (lf 12819308695) (lf 1008911876090232872) (lf 12819308695) (lf 12819308695)) (node (lf 6241869853) (lf 8634085152666482901082) (lf 6241869853) (lf 6241869853)) (node (lf 140204310388927) (lf 8781623031379431981064) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88521223348365) (lf 1144037459715145824) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933595545776) (lf 8412670155297269645356) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007363) (lf 666609718919331852) (lf 15504007363) (lf 15504007363)) (node (lf 3309861) (lf 6124994653782087483412) (lf 3309861) (lf 3309861))) (node (node (lf 55528894308389) (lf 1117009263874179096) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 1026943867054456884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407546245323) (lf 1103496269055787046) (lf 131407546245323) (lf 131407546245323)) (node (lf 3424599) (lf 8781370837496880168982) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 7969732112650693017622) (lf 90117)) (node (lf 125905692565637) (lf 126450683002904) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509478091) (lf 15301640244) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 1103490771766001706) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 86321394720901) (lf 85770966892555) (lf 7453277329477995986980) (lf 86321394720901)) (node (lf 103915728511141) (lf 8265060165114212745244) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698586323) (lf 136353133035596) (lf 14698586323) (lf 14698586323)) (node (lf 135256306630866) (lf 7969669054559328321544) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 14161207443) (lf 116553870114827) (lf 936853188446388286) (lf 14161207443)) (node (lf 12819161239) (lf 981896874993221672) (lf 12819161239) (lf 12819161239)) (node (lf 6241820701) (lf 125358956118106) (lf 6241820701) (lf 6241820701)) (node (lf 1153061708313116862) (lf 5903624713299868942348) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 2214846487) (lf 1144039658134208523) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1026915279752052780) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1103490769752735756) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 7969669061156398088212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3375461) (lf 972878684648833046) (lf 1335431)) (node (lf 15503581351) (lf 15301640216) (lf 15503581351) (lf 15503581351)) (node (lf 12249124504285601153036) (lf 12885606464) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726061) (lf 130854232694894) (lf 15906726061) (lf 15906726061))) (node (node (lf 647185) (lf 196619) (lf 8191264186018032074788) (lf 647185)) (node (lf 3154468903) (lf 981870486714236956) (lf 3154468903) (lf 3154468903)) (node (lf 14564368533) (lf 9150566961834990714964) (lf 14564368533) (lf 14564368533)) (node (lf 16712130791) (lf 6493992579054663139336) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558702747780) (lf 1144019867529101376) (lf 1071975470918910040) (lf 116558702747780)) (node (lf 12953559213) (lf 704552) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195679) (lf 126458870415456) (lf 123710025195679) (lf 123710025195679)) (node (lf 3514795) (lf 6272568601973985820684) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 10469212184) (lf 1318945) (lf 1318945)) (node (lf 1745101) (lf 8634112148975479734316) (lf 1745101) (lf 1745101)) (node (lf 57731273252903) (lf 1103500665894404116) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 7969732111551181389844) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3539307) (lf 828753601639006240) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 1026906483658653724) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 8634031101774372962380) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485287) (lf 1103503968992739416) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695903) (lf 10470088732) (lf 936849888703545382) (lf 1695903)) (node (lf 1450033) (lf 125354795368476) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 9372062998708729348180) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854497302812360920) (lf 8560036922513145774088) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 18143619751945) (lf 1117009264881107028) (lf 8781695132953935151192) (lf 18143619751945)) (node (lf 140200686117023) (lf 16643981352) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 139653412798566) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260687) (lf 6494019602851450667020) (lf 3260687) (lf 3260687))) (node (node (lf 106113677893777) (lf 864785690750451736) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217821735768159698950) (lf 1026932871938015284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 1103490771094913056) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440961) (lf 936849887495585812) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541666164741) (lf 3539321) (lf 8560226086891635212320) (lf 22541666164741)) (node (lf 24741897609229) (lf 85767678754844) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 119860458373196) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974947) (lf 6051198663690790535176) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 327691) (lf 891813893100847152) (lf 11879456909)) (node (lf 864788446912544912) (lf 1026915279751708712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696389844770185290) (lf 1053968763756265558) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 2007229) (lf 999900281473581064) (lf 2007229) (lf 2007229))) (node (node (lf 18143888187405) (lf 1026940568519524363) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 105564659515436) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214162190496) (lf 134702523547656) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3391773) (lf 8560181039900245147660) (lf 3391773) (lf 3391773))) (node (node (lf 11208532131) (lf 954875276826345496) (lf 11208532131) (lf 11208532131)) (node (lf 1712265) (lf 125351037157428) (lf 1712265) (lf 1712265)) (node (lf 16712016103) (lf 1103500666968145956) (lf 16712016103) (lf 16712016103)) (node (lf 3211601) (lf 8781623037976501747732) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 828753600967917590) (lf 155659)) (node (lf 125355399856260) (lf 139646433148952) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314800843) (lf 1117019159478976564) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458493610) (lf 1103490772168654896) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112711552868493) (lf 85770966892568) (lf 8560081973902582349860) (lf 112711552868493)) (node (lf 130304007577741) (lf 112160655638556) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 1008922871206690900) (lf 14698569875) (lf 14698569875)) (node (lf 958517) (lf 6051252706886319079432) (lf 958517) (lf 958517))) (node (node (lf 29139004497941) (lf 123154362794036) (lf 972886383511928902) (lf 29139004497941)) (node (lf 135252682408102) (lf 1117004865827602472) (lf 135252682408102) (lf 135252682408102)) (node (lf 69825498701915) (lf 126458467762266) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249067201) (lf 6493920523659648335884) (lf 17249067201) (lf 17249067201))) (node (node (lf 6375596055) (lf 15704342539) (lf 6375596055) (lf 6375596055)) (node (lf 1859779) (lf 8412697176895033917484) (lf 1859779) (lf 1859779)) (node (lf 13134604255219359170596) (lf 1103464382010146836) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3522857) (lf 6125039689778361270292) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597603) (lf 3506533) (lf 7969930271034297679894) (lf 1597603)) (node (lf 57727112241189) (lf 15704342552) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980237) (lf 8634085138372831739968) (lf 13758980237) (lf 13758980237)) (node (lf 1067481769849749676) (lf 1103492972668338246) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 385055) (lf 774704906874748956) (lf 8781623046772594769956) (lf 385055)) (node (lf 7449468967) (lf 10469687324) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 123159530176596) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023655) (lf 7453223270889304653832) (lf 2023655) (lf 2023655))) (node (node (lf 10256524826167014998022) (lf 981896874993221643) (lf 8560262132181328658494) (lf 10256524826167014998022)) (node (lf 69823350956079) (lf 14630469672) (lf 69823350956079) (lf 69823350956079)) (node (lf 1008928926708908190) (lf 139653010145376) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227913) (lf 6272613637970259607564) (lf 3227913) (lf 3227913))) (node (node (lf 35736342732817) (lf 3489988632) (lf 35736342732817) (lf 35736342732817)) (node (lf 1745029) (lf 9371999926323713490988) (lf 1745029) (lf 1745029)) (node (lf 128108608643239) (lf 1103512760522489876) (lf 128108608643239) (lf 128108608643239)) (node (lf 3326257) (lf 7969741118750436147220) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1220741) (lf 3309935) (lf 8560036935707285307424) (lf 1220741)) (node (lf 11745468587) (lf 774704901304713244) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 981896874993303628) (lf 14027448523) (lf 14027448523)) (node (lf 140203773485231) (lf 1103512766159634536) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140957193) (lf 1144000075715018763) (lf 1071957877524906022) (lf 1140957193)) (node (lf 35737416605737) (lf 126454307012636) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691900407449987498068) (lf 1053962166686400598) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 9445854496202495295672) (lf 828759097586614280) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10330573015638421454868) (lf 123154362794070) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 17114325167) (lf 918828887084269612) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179345) (lf 9372063010803357253738) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227925) (lf 7969759128750899150860) (lf 3227925) (lf 3227925))) (node (node (lf 864779649745649808) (lf 11543085080) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1712327) (lf 1117004865827602484) (lf 1712327) (lf 1712327)) (node (lf 9076843046387410583718) (lf 972865488697360416) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211591) (lf 1071957876316946452) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061028098481635332) (lf 3391869) (lf 8560289137286418513952) (lf 9740061028098481635332)) (node (lf 11068262641749675245580) (lf 1035913683047710748) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448525) (lf 8634085144969901506636) (lf 14027448525) (lf 14027448525)) (node (lf 1007699) (lf 7674512142180183867400) (lf 1007699) (lf 1007699))) (node (node (lf 14026940553) (lf 918828887084204043) (lf 999900284157935664) (lf 14026940553)) (node (lf 3557187603) (lf 105557411659816) (lf 3557187603) (lf 3557187603)) (node (lf 14967070931) (lf 1117021358502264918) (lf 14967070931) (lf 14967070931)) (node (lf 69826438225983) (lf 7969885227341442498568) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279072873855819788) (lf 1144034161180262490) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 106115557171377) (lf 8265060173910305767468) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778806339) (lf 1103496267042521096) (lf 6778806339) (lf 6778806339)) (node (lf 3522845) (lf 8560199054298754662412) (lf 3522845) (lf 3522845))) (node (node (lf 15235080355) (lf 13690830872) (lf 15235080355) (lf 15235080355)) (node (lf 15638143185) (lf 136347495612468) (lf 15638143185) (lf 15638143185)) (node (lf 61030076801099) (lf 1103512761596231716) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342673) (lf 6493974572352735019030) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 7969759134248457289750) (lf 548883)) (node (lf 56627600613411) (lf 14630469656) (lf 56627600613411) (lf 56627600613411)) (node (lf 1053962173398221003) (lf 17046683700) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7315742821) (lf 1103503966308384816) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552966797) (lf 116553869885451) (lf 972878685588357156) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 8043735265026314502172) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308438262711230546) (lf 14227783764) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023543) (lf 7305631303900850290696) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 425995) (lf 972888582535184458) (lf 46732801187861)) (node (lf 16711688377) (lf 1026937269984591912) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 136354072559706) (lf 69825498701855) (lf 69825498701855)) (node (lf 1157564758855778496) (lf 7453151215494289850380) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12819112095) (lf 17046683659) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 9150566939844758159404) (lf 14161633475) (lf 14161633475)) (node (lf 15906676963) (lf 1103473178103300116) (lf 15906676963) (lf 15906676963)) (node (lf 3309867) (lf 7969714097152671875092) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3228009) (lf 8781623039076013375510) (lf 1409359877)) (node (lf 26940786647049) (lf 1144050653250650136) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062963875027697804) (lf 128655746220096) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826438324303) (lf 1103512763877933126) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187975) (lf 918820090991050763) (lf 828759099599880230) (lf 1187975)) (node (lf 12819243183) (lf 8412697168098940895260) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151126) (lf 9150611997831264501844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264583256) (lf 8560027915313891016712) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256777031044682629126) (lf 1144026463994478603) (lf 8191291226307494019142) (lf 10256777031044682629126)) (node (lf 11732696719620923834398) (lf 15033172008) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1144036915530023070) (lf 9150639028225121796196) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178765) (lf 7453223273088327909388) (lf 3178765) (lf 3178765))) (node (node (lf 87045020344130017658339344) (lf 5771690008) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369609349) (lf 918839882200645684) (lf 15369609349) (lf 15369609349)) (node (lf 135805324288167) (lf 1103478675795738646) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506485) (lf 7453250299084138692628) (lf 3506485) (lf 3506485)))) (node (node (node (lf 188423) (lf 3391859) (lf 7969786161343779700768) (lf 188423)) (node (lf 15772000427) (lf 8264916049926136627228) (lf 15772000427) (lf 15772000427)) (node (lf 13893198023) (lf 1053954470104973388) (lf 13893198023) (lf 13893198023)) (node (lf 1144045712696983726) (lf 6124949611188743929864) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2214731785) (lf 116557292929064) (lf 8560289140584953397286) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 136349911810076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101272277) (lf 1035951066443415638) (lf 15101272277) (lf 15101272277)) (node (lf 1007725) (lf 7674638242969750470664) (lf 1007725) (lf 1007725))) (node (node (lf 14698143901) (lf 126452897726550) (lf 14698143901) (lf 14698143901)) (node (lf 35738356162593) (lf 1053936877918650412) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490593) (lf 1103463281693196296) (lf 141302345490593) (lf 141302345490593)) (node (lf 3277079) (lf 8191147079233580695564) (lf 3277079) (lf 3277079))) (node (node (lf 1008911880453079184) (lf 119852807651352) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14564335815) (lf 1008922871206674484) (lf 14564335815) (lf 14564335815)) (node (lf 66527500755045) (lf 1103475378200330276) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342663) (lf 8191246162823429537812) (lf 3342663) (lf 3342663)))) (node (node (node (lf 352267) (lf 3506557) (lf 7453232293481722200100) (lf 352267)) (node (lf 11068532859376786243596) (lf 7527136358968959959068) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027432081) (lf 125358016593996) (lf 14027432081) (lf 14027432081)) (node (lf 679987) (lf 5903633718300100444168) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252833928) (lf 1008900880973791243) (lf 8560145030894435418160) (lf 7674638256168252833928)) (node (lf 11363716796102272647188) (lf 426024) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321755) (lf 1144050653250650198) (lf 6510321755) (lf 6510321755)) (node (lf 115457101795695841518534718) (lf 7969930263337716285448) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805813389) (lf 15033171975) (lf 10805813389) (lf 10805813389)) (node (lf 141300197695665) (lf 9150503889449974857772) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789635) (lf 1103512759717183496) (lf 15369789635) (lf 15369789635)) (node (lf 3277089) (lf 8781695091172493295628) (lf 3277089) (lf 3277089))) (node (node (lf 55528894275619) (lf 1026937269984591896) (lf 55528894275619) (lf 55528894275619)) (node (lf 1044953874766020744) (lf 14630469684) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 109412288176133265261412394) (lf 101166210834470) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490133) (lf 7969714098252183502870) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 7969786155846221561878) (lf 1204357)) (node (lf 10847144907794660253702) (lf 1053965465221333016) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51132727140427) (lf 112163071557696) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315693613) (lf 134704134553680) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828892453732493) (lf 125353386082328) (lf 7969849213937586257956) (lf 918828892453732493)) (node (lf 3288719403) (lf 8634031075386093895708) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262711230484) (lf 8412697198885266473044) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8523800679) (lf 8560009900915381501960) (lf 8523800679) (lf 8523800679))) (node (node (lf 85771907383428) (lf 105562176667712) (lf 999913478834339920) (lf 85771907383428)) (node (lf 12752224426) (lf 1144030862041055272) (lf 12752224426) (lf 12752224426)) (node (lf 105784551419033653416149022) (lf 125359358771296) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227907) (lf 8559955859918876213260) (lf 3227907) (lf 3227907))) (node (node (lf 1826975) (lf 954848888546885656) (lf 1826975) (lf 1826975)) (node (lf 1876163) (lf 8634103141776224976940) (lf 1876163) (lf 1876163)) (node (lf 9003074085041039229092) (lf 1103486372243030036) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457325) (lf 6125057704176870785044) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 7969732118148251156512) (lf 9463472261)) (node (lf 10920940892388331929636) (lf 918820090991149084) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6376005711) (lf 8043735291414593568844) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538450182190) (lf 1103512764146368586) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1302663) (lf 981870486713761803) (lf 8560081975002093977638) (lf 1302663)) (node (lf 16040452267) (lf 8634085118581622439964) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603545) (lf 9150639019429028773972) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905775456441) (lf 828753600028393480) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 48929945346069) (lf 1026937269984591883) (lf 8781650089261079969866) (lf 48929945346069)) (node (lf 12953575583) (lf 1144039658134208552) (lf 12953575583) (lf 12953575583)) (node (lf 53332689952801) (lf 9372063007504822370404) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326221) (lf 7305658327697637818380) (lf 3326221) (lf 3326221))) (node (node (lf 87046201075363972785569808) (lf 327704) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 56630687883331) (lf 954875276826345524) (lf 56630687883331) (lf 56630687883331)) (node (lf 127008828350631) (lf 1103509462121775126) (lf 127008828350631) (lf 127008828350631)) (node (lf 3309887) (lf 8560081965106489327636) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1237127) (lf 3424633) (lf 936849888300892192) (lf 1237127)) (node (lf 1053937981860438178) (lf 94568469331996) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16040714439) (lf 8265123241897275113548) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 8190984947447971807240) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5436088337) (lf 123151745089547) (lf 972878685991010346) (lf 5436088337)) (node (lf 106114751766673) (lf 954857684640038952) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007636) (lf 1053967664244621398) (lf 136354476007636) (lf 136354476007636)) (node (lf 2105589) (lf 8781442887394336833544) (lf 2105589) (lf 2105589))) (node (node (lf 1794207) (lf 136348502523990) (lf 1794207) (lf 1794207)) (node (lf 1441187619047604256) (lf 7527136367765052981292) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214564909264) (lf 1103472077786349576) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3424537) (lf 936849886958714892) (lf 3424537) (lf 3424537))) (node (node (lf 2885984291) (lf 139646432870424) (lf 2885984291) (lf 2885984291)) (node (lf 14564253833) (lf 1117009263874179124) (lf 14564253833) (lf 14564253833)) (node (lf 1621353597059760168) (lf 1103486373316771876) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3342667) (lf 7969930269934786052116) (lf 3342667) (lf 3342667)))) (node (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 8560054952304818077732) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 105563585773596) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 9150621000632472748108) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 6493929528659879837704) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 11543085067) (lf 8560289146082511536176) (lf 10134659219)) (node (lf 16577454265) (lf 1026926274868150312) (lf 16577454265) (lf 16577454265)) (node (lf 6510321749) (lf 123159932829786) (lf 6510321749) (lf 6510321749)) (node (lf 140203773386943) (lf 8560289124092278980616) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 103914654638229) (lf 1144037459110920203) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602264933595545760) (lf 8634031084182186917932) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504007331) (lf 1103472078054785036) (lf 15504007331) (lf 15504007331)) (node (lf 3162407) (lf 6493929535256949604372) (lf 3162407) (lf 3162407))) (node (node (lf 55528894341157) (lf 1144030862041055256) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 1053965465221333044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407546245291) (lf 1103500667102363686) (lf 131407546245291) (lf 131407546245291)) (node (lf 3490135) (lf 6125057705276382412822) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 8191093041535610290198) (lf 155653)) (node (lf 94569074278532) (lf 128649974693912) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206375243971) (lf 1117018059967332404) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 1103509463463952426) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 95117487743109) (lf 9060024331) (lf 7674638258362913259556) (lf 95117487743109)) (node (lf 97318390243469) (lf 8412634117704157593628) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 139651667968076) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 8191029983444245594120) (lf 991349) (lf 991349))) (node (node (lf 1728659) (lf 9060401204) (lf 972881985465417790) (lf 1728659)) (node (lf 16577454231) (lf 1008918473160097832) (lf 16577454231) (lf 16577454231)) (node (lf 6241755165) (lf 9150612001129799385178) (lf 6241755165) (lf 6241755165)) (node (lf 1148553160883421374) (lf 6051198665889813790732) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4228128799) (lf 15435874315) (lf 4228128799) (lf 4228128799)) (node (lf 1630403) (lf 1053936877918928940) (lf 1630403) (lf 1630403)) (node (lf 59930430971941) (lf 1103492968776024076) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326247) (lf 8191029990041315360788) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3391845) (lf 999900282413105174) (lf 1597575)) (node (lf 1035923583015338118) (lf 1117018059967332376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027432139) (lf 1116998268757917760) (lf 14027432139) (lf 14027432139)) (node (lf 15906676941) (lf 134706147819630) (lf 15906676941) (lf 15906676941))) (node (node (lf 253963) (lf 136348502523928) (lf 8560199067492894195748) (lf 253963)) (node (lf 4228243499) (lf 1026906483659030556) (lf 4228243499) (lf 4228243499)) (node (lf 1098997070630109332) (lf 9371927890719907987540) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2040055) (lf 828752500516749320) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 1144019866924613643) (lf 1044957171689521246) (lf 1237015)) (node (lf 12953559197) (lf 136347495612456) (lf 12953559197) (lf 12953559197)) (node (lf 140202833862863) (lf 128657893703776) (lf 140202833862863) (lf 140202833862863)) (node (lf 3383707) (lf 6493929530858903093260) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293663) (lf 1116978477548142616) (lf 53330676293663) (lf 53330676293663)) (node (lf 1876173) (lf 126455380754476) (lf 1876173) (lf 1876173)) (node (lf 61029808136231) (lf 972858891627593748) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244337) (lf 8560027921910960783380) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 7674593220167616217120) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 1053928081825529884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 116561923440716) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994831) (lf 1103509466550960216) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695919) (lf 10469212171) (lf 972878685722574886) (lf 1695919)) (node (lf 26941189365801) (lf 9150611967044938924060) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332287332377) (lf 1008926169741606998) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445854497302812360888) (lf 6494019600652427411464) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 48930482233365) (lf 1144030862645379156) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564847) (lf 17046683688) (lf 1564847) (lf 1564847)) (node (lf 12986944728738600517664) (lf 9372063008604333998182) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293455) (lf 828755799320117260) (lf 3293455) (lf 3293455))) (node (node (lf 123705863938193) (lf 954857684640038936) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503777987) (lf 1035940071326974004) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394310) (lf 1103492970118201376) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522881) (lf 972878684514615316) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 8191327234213792120864) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 981870486713958428) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513254010252525584) (lf 9150566957436944203852) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 974931) (lf 6124985639985762959368) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 136348502523944) (lf 909828291610361904) (lf 14026940557)) (node (lf 105564995960976) (lf 11543085096) (lf 105564995960976) (lf 105564995960976)) (node (lf 12765696388745191374922) (lf 15435874390) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1941693) (lf 1044936277747367944) (lf 1941693) (lf 1941693))) (node (node (lf 51129505521677) (lf 1053962166686400523) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691389089) (lf 7822338316140471222316) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 1103486371437723656) (lf 1859683) (lf 1859683)) (node (lf 3440925) (lf 8781541968785162420236) (lf 3440925) (lf 3440925))) (node (node (lf 11476967587) (lf 112155958018072) (lf 11476967587) (lf 11476967587)) (node (lf 1908953) (lf 126450683002932) (lf 1908953) (lf 1908953)) (node (lf 16712016101) (lf 1103503965503078436) (lf 16712016101) (lf 16712016101)) (node (lf 3244369) (lf 8781650059574266019860) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3162463) (lf 7969741119849947774998) (lf 286731)) (node (lf 1026915284114751620) (lf 1008926169741606936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314768067) (lf 15704342580) (lf 129207314768067) (lf 129207314768067)) (node (lf 1062978719843958954) (lf 1103492971191943216) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 95118293049477) (lf 9060024344) (lf 8781442902787499622436) (lf 95118293049477)) (node (lf 103915460010125) (lf 9150503880653881835548) (lf 103915460010125) (lf 103915460010125)) (node (lf 981901281160872082) (lf 1026937269984608340) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2040053) (lf 6125039683181291503624) (lf 2040053) (lf 2040053))) (node (node (lf 46731190542357) (lf 125351036878859) (lf 999907981276201030) (lf 46731190542357)) (node (lf 135252682408086) (lf 116554004594728) (lf 135252682408086) (lf 135252682408086)) (node (lf 69825498701911) (lf 128657491050586) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249018081) (lf 828743704692031500) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375858207) (lf 16644104312) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 8486484153190006341676) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426148) (lf 1103469879568367636) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162411) (lf 6493974571253223391252) (lf 3162411) (lf 3162411)))) (node (node (node (lf 873787397950718084) (lf 3539301) (lf 8191291199919214952470) (lf 873787397950718084)) (node (lf 26940786663433) (lf 1144042956669141016) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906513101) (lf 123158187999296) (lf 15906513101) (lf 15906513101)) (node (lf 1957999) (lf 1103500669249847366) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 774704900767711243) (lf 8560289139485441769508) (lf 647199)) (node (lf 7449600047) (lf 1116978477548617756) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 9150593983432754987092) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 7674584199774221926408) (lf 2039929) (lf 2039929))) (node (node (lf 84023517438318590189256710) (lf 1008918473160097803) (lf 7674755370644922777670) (lf 84023517438318590189256710)) (node (lf 69823350956063) (lf 1026943867054456872) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144037465621479582) (lf 9372063005305799114848) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260681) (lf 7453205258689818394636) (lf 3260681) (lf 3260681))) (node (node (lf 53330676293661) (lf 105557411561496) (lf 53330676293661) (lf 53330676293661)) (node (lf 1876101) (lf 136350985551916) (lf 1876101) (lf 1876101)) (node (lf 135805726957799) (lf 1103469879702585366) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391797) (lf 8560036929110215540756) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1351813) (lf 3342703) (lf 828755800662294560) (lf 1351813)) (node (lf 129204361732267) (lf 7527046286976412385308) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 1008918473160179788) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452495) (lf 5460866824533992112136) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731789) (lf 9060122664) (lf 8191246172719034187814) (lf 2214731789)) (node (lf 35737416605713) (lf 128653330300956) (lf 35737416605713) (lf 35737416605713)) (node (lf 12691792317210438565912) (lf 14630469718) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1040507) (lf 7010555456314998652936) (lf 1040507) (lf 1040507))) (node (node (lf 10330573015638421454856) (lf 123151745466379) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 17114325167) (lf 954857684640104492) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179297) (lf 139654620758136) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162391) (lf 8191120057635816423436) (lf 3162391) (lf 3162391))) (node (node (lf 1008894837821505680) (lf 1116987273641295896) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1777863) (lf 1144026463994478644) (lf 1777863) (lf 1777863)) (node (lf 9076870068535266164902) (lf 1103503965234642976) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227975) (lf 7969849205141493235732) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740061028098951421958) (lf 3416479) (lf 6494001601647080685604) (lf 9740061028098951421958)) (node (lf 11068532859376786292772) (lf 10469408796) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085573325) (lf 123158993305676) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007667) (lf 7969660047360073564168) (lf 1007667) (lf 1007667))) (node (node (lf 11879587985) (lf 954857684640038923) (lf 1044936280431722544) (lf 11879587985)) (node (lf 29140480991253) (lf 112155286732840) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967070923) (lf 1144042956669141078) (lf 14967070923) (lf 14967070923)) (node (lf 14093884496544902529118) (lf 8191246156226359771144) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1279072873654419468) (lf 1144034160575987723) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115557171361) (lf 8412634126500250615852) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181492323) (lf 1103500665089097736) (lf 7181492323) (lf 7181492323)) (node (lf 3178785) (lf 8781559983183671934988) (lf 3178785) (lf 3178785))) (node (node (lf 15235113123) (lf 1144026463994478616) (lf 15235113123) (lf 15235113123)) (node (lf 14564335753) (lf 139646433148980) (lf 14564335753) (lf 14564335753)) (node (lf 61030076604459) (lf 1103478676869480486) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375445) (lf 828750302432985110) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 828759098526138390) (lf 548899)) (node (lf 10846892702916925472774) (lf 1117012562409111576) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1053962173263995074) (lf 1144050653250650164) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7315742797) (lf 1103509463866605616) (lf 7315742797) (lf 7315742797))) (node (node (lf 774704907479523460) (lf 9060401176) (lf 999900283352629284) (lf 774704907479523460)) (node (lf 8707709974640019669132) (lf 8265096193911231774748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632852) (lf 1117009263874195540) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523817079) (lf 7674566185375712411656) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980732527781374738436) (lf 136348502523956) (lf 999910180299456586) (lf 83418980732527781374738436)) (node (lf 16644571321) (lf 1053958868151468072) (lf 16644571321) (lf 16644571321)) (node (lf 69825364451415) (lf 139652607492186) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 7674512144379207122956) (lf 3162371) (lf 3162371))) (node (node (lf 14966595743) (lf 1144050653854679160) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 8412724198492798189612) (lf 15235375299) (lf 15235375299)) (node (lf 15369789605) (lf 1103478675661520916) (lf 15369789605) (lf 15369789605)) (node (lf 3375405) (lf 8191075026037589147668) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 8781650060673777647638) (lf 2483101701)) (node (lf 57727649128485) (lf 774704900767809564) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 136352327729216) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 1103496271471706186) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302673) (lf 954848891969896476) (lf 7305703377987562766374) (lf 1302673)) (node (lf 16040468655) (lf 8634058096983858167836) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 9371972926716181774420) (lf 1777753) (lf 1777753)) (node (lf 1693419988130267224) (lf 8781388844198808289288) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 86871553228934) (lf 116557292945492) (lf 8191327255104513048646) (lf 86871553228934)) (node (lf 1432213954964602910) (lf 1117015860944044072) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1843297) (lf 9371999957110039068772) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 8560027917512914272268) (lf 3195149) (lf 3195149))) (node (node (lf 87046200935750735069642768) (lf 119852807553048) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15369674885) (lf 1026926274868150324) (lf 15369674885) (lf 15369674885)) (node (lf 128108608413863) (lf 134702523662358) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522869) (lf 828759098391920660) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 3252619) (lf 8781442900588476366880) (lf 319495)) (node (lf 11745452195) (lf 8412490002516081475612) (lf 11745452195) (lf 11745452195)) (node (lf 14966972619) (lf 13690912844) (lf 14966972619) (lf 14966972619)) (node (lf 1076488969238724782) (lf 6272523563778688778248) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288473609) (lf 116553870016523) (lf 8560081977201117233194) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 139648446742556) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136904298930389) (lf 15033172054) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007709) (lf 7969786148149640167432) (lf 1007709) (lf 1007709))) (node (node (lf 1286291) (lf 128649974693899) (lf 1286291) (lf 1286291)) (node (lf 175926223028272) (lf 11543150636) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709622460577) (lf 1103464381204840456) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293463) (lf 8560081960708442816524) (lf 3293463) (lf 3293463))) (node (node (lf 1008911880453062800) (lf 125351036878872) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15638077639) (lf 1026937269984591924) (lf 15638077639) (lf 15638077639)) (node (lf 57731273498665) (lf 1103478676735262756) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162443) (lf 8560181044298291658772) (lf 3162443) (lf 3162443)))) (node (node (node (lf 614411) (lf 3539325) (lf 7969741127546529169444) (lf 614411)) (node (lf 97318390292645) (lf 7822284264148849655836) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556881) (lf 9150611993433217990732) (lf 123709085556881) (lf 123709085556881)) (node (lf 111830139851395718072385586) (lf 6051207670890045292552) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 1026915282100977708) (lf 8191246178216592326704) (lf 1204243)) (node (lf 1387172460461588500) (lf 136347495333928) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869909) (lf 8412724223781565628506) (lf 6241869909) (lf 6241869909)) (node (lf 141304358953199) (lf 8191327221019652587528) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10537312397) (lf 15033491552) (lf 10537312397) (lf 10537312397)) (node (lf 141300197695649) (lf 9371864818334892130348) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789603) (lf 666609718516678668) (lf 15369789603) (lf 15369789603)) (node (lf 3293473) (lf 5903633724897170210836) (lf 3293473) (lf 3293473))) (node (node (lf 29140078370853) (lf 1053958868151468056) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 1117012562409111604) (lf 1663051) (lf 1663051)) (node (lf 109412288167125515646877738) (lf 1103490771497566246) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539285) (lf 8191075027137100775446) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 8191147084731138834454) (lf 1335429)) (node (lf 10847144907794593103878) (lf 15033171992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 9371864829330008408128) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 134704671424600) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828892453707908) (lf 126452897726488) (lf 8560145024297365651492) (lf 918828892453707908)) (node (lf 3288719399) (lf 116558702215196) (lf 3288719399) (lf 3288719399)) (node (lf 14564368595) (lf 8486484175180238897236) (lf 14564368595) (lf 14564368595)) (node (lf 8523800663) (lf 8781370829800298774536) (lf 8523800663) (lf 8523800663))) (node (node (lf 116558702747794) (lf 12886007872) (lf 1044949475108126800) (lf 116558702747794)) (node (lf 1581245) (lf 119852807929896) (lf 1581245) (lf 1581245)) (node (lf 105785658228184424664121374) (lf 9150612004428334268512) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3252619) (lf 8781316788803793485836) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 85767678558232) (lf 12819095703) (lf 12819095703)) (node (lf 14295867587) (lf 125355869110316) (lf 14295867587) (lf 14295867587)) (node (lf 1892455) (lf 1103490770289606676) (lf 1892455) (lf 1892455)) (node (lf 3506477) (lf 6272631656766815633428) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 8191093047033168429088) (lf 10000343173)) (node (lf 10920940888539839889416) (lf 954848888546983964) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449747535) (lf 8265096220299510841420) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 1103500669920936016) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433735) (lf 1008892084880637963) (lf 855785095410728998) (lf 1433735)) (node (lf 12819226791) (lf 123155772080156) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 9371999948313946046548) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185273) (lf 7305658325498614562824) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143619768329) (lf 1035944471588290644) (lf 8191327260602071187536) (lf 18143619768329)) (node (lf 17114341567) (lf 15435874344) (lf 17114341567) (lf 17114341567)) (node (lf 53332555800657) (lf 128658296356966) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162383) (lf 7453232280287582666764) (lf 3162383) (lf 3162383))) (node (node (lf 106113677910173) (lf 136347495235608) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027664488512300269574) (lf 112155958018100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805726941383) (lf 1103472079396962336) (lf 135805726941383) (lf 135805726941383)) (node (lf 3350935) (lf 855785094202769428) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3449251) (lf 972878685319921696) (lf 1368199)) (node (lf 1417261) (lf 9150359765465805717532) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 8412697194487219961932) (lf 16040845519) (lf 16040845519)) (node (lf 958563) (lf 8559919828922833928200) (lf 958563) (lf 958563))) (node (node (lf 5436219409) (lf 126452897726504) (lf 999900283755282474) (lf 5436219409)) (node (lf 864788446912544912) (lf 94563771711528) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 15301640278) (lf 1794139) (lf 1794139)) (node (lf 2105581) (lf 891813890416492552) (lf 2105581) (lf 2105581))) (node (node (lf 1794195) (lf 139647037456470) (lf 1794195) (lf 1794195)) (node (lf 175926222913568) (lf 8043645201829859950636) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976446263456) (lf 1103473177297993736) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490073) (lf 999900281742016524) (lf 3490073) (lf 3490073))) (node (node (lf 2886000675) (lf 1026926274868150296) (lf 2886000675) (lf 2886000675)) (node (lf 15637995657) (lf 1144030862041055284) (lf 15637995657) (lf 15637995657)) (node (lf 1621361843598311464) (lf 1103490771363348516) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3391821) (lf 8560226080294565445652) (lf 3391821) (lf 3391821)))) (node (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 828759099465662500) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 7822338307344378200092) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 128656551526476) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 828744803935240200) (lf 2023651) (lf 2023651))) (node (node (lf 1220755) (lf 105562176487476) (lf 8781695110963702595632) (lf 1220755)) (node (lf 12416508055) (lf 1053947873035026472) (lf 12416508055) (lf 12416508055)) (node (lf 6510321741) (lf 9150593986731289870426) (lf 6510321741) (lf 6510321741)) (node (lf 1153061708850118878) (lf 8781650052977196253192) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 103914654638221) (lf 15301640199) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595480224) (lf 116559775957036) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15772442819) (lf 1103478675124649996) (lf 15772442819) (lf 15772442819)) (node (lf 3211559) (lf 828744804740546580) (lf 3211559) (lf 3211559))) (node (node (lf 55528894275589) (lf 119852807929880) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 15033172020) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307900137643) (lf 1103509463195516966) (lf 130307900137643) (lf 130307900137643)) (node (lf 3178841) (lf 6272631657866327261206) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 8560027923010472411158) (lf 286725)) (node (lf 125355869642914) (lf 704536) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314784459) (lf 1144039658134208564) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071986469458690250) (lf 134702523875376) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 95118293082253) (lf 1105931) (lf 7969786163542802956324) (lf 95118293082253)) (node (lf 130304007577765) (lf 8486421093999130017820) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 9372062994310682837068) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 8559964864919107715080) (lf 958565) (lf 958565))) (node (node (lf 1220629) (lf 5771788299) (lf 999903583229689918) (lf 1220629)) (node (lf 16577257623) (lf 1026932871938015272) (lf 16577257623) (lf 16577257623)) (node (lf 1826911) (lf 9371972930014716657754) (lf 1826911) (lf 1826911)) (node (lf 17249067257) (lf 6124985642184786214924) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375612447) (lf 1144040758250029158) (lf 6375612447) (lf 6375612447)) (node (lf 1663171) (lf 11543429164) (lf 1663171) (lf 1663171)) (node (lf 13134604257418583777378) (lf 1103500665357533196) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3408169) (lf 8559964871516177481748) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335443) (lf 3424613) (lf 1071957876451164182) (lf 1335443)) (node (lf 26940786663461) (lf 1144039658134208536) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082829) (lf 119859653066816) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 1103490773108179006) (lf 15906676909) (lf 15906676909))) (node (node (lf 385035) (lf 139647037456408) (lf 8191327236412815376420) (lf 385035)) (node (lf 7449468971) (lf 1035913683047989276) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 8412724220483030745172) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 7010501413119470108680) (lf 17114783975) (lf 17114783975))) (node (node (lf 47830433718291) (lf 954875276826345483) (lf 1071978769453793374) (lf 47830433718291)) (node (lf 12684992669) (lf 1008926169741606952) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862815) (lf 9150639026026098540640) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178761) (lf 7453160222693544607756) (lf 3178761) (lf 3178761))) (node (node (lf 35736342732825) (lf 1144000075715018776) (lf 35736342732825) (lf 35736342732825)) (node (lf 1679493) (lf 128654404042796) (lf 1679493) (lf 1679493)) (node (lf 108203214782563847118798918) (lf 1103503964429336596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260721) (lf 6494001592850987663380) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1155205) (lf 3244399) (lf 7969741125347505913888) (lf 1155205)) (node (lf 10994736874783114616842) (lf 10469310492) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7449731143) (lf 9150539935839179931724) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994799) (lf 1103512765085892696) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 927837191354318982) (lf 1116978478555529244) (lf 999900283486847014) (lf 927837191354318982)) (node (lf 35737416622125) (lf 9371972895929856196636) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426865689) (lf 1026940568519524438) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445854497302812229816) (lf 7453250292487068925960) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48929945329673) (lf 1144030862041055243) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564831) (lf 1144050653250650152) (lf 1564831) (lf 1564831)) (node (lf 12986944728738332016672) (lf 136355146301546) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326223) (lf 7305676342096147333132) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454621) (lf 94563771711512) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503843527) (lf 1053954470104891444) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266394278) (lf 1103496268653133856) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 999900282278887444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 8560262115688654241824) (lf 9739988966106397196292)) (node (lf 59926672416805) (lf 1008892084880834588) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513262256791076880) (lf 9371927886321861476428) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 974899) (lf 6493920521460625080328) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 139647037456424) (lf 936849889374634032) (lf 10805715081)) (node (lf 105564995944592) (lf 1116987273641295912) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765696389844703002698) (lf 1144040757645852758) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140753864851644) (lf 1071957875511640072) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1279039888305586188) (lf 14630838362) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691323553) (lf 918828887755554860) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 1103490769484300296) (lf 6913040483) (lf 6913040483)) (node (lf 3473693) (lf 7969903243938975268876) (lf 3473693) (lf 3473693))) (node (node (lf 15235063971) (lf 1008918473160097816) (lf 15235063971) (lf 15235063971)) (node (lf 1777801) (lf 128649974693940) (lf 1777801) (lf 1777801)) (node (lf 136355080093924) (lf 1103509463061299236) (lf 136355080093924) (lf 136355080093924)) (node (lf 3260753) (lf 6051252714582900473878) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548875) (lf 3244383) (lf 8191102048734865047574) (lf 548875)) (node (lf 125355869642884) (lf 1026940568519524376) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982156300482) (lf 1117021358502264884) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1071985919098699946) (lf 1103496269726875696) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112710479093893) (lf 9060122648) (lf 891813892295540772) (lf 112710479093893)) (node (lf 130303739076749) (lf 9371864809538799108124) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1035944469373567060) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 6493974564656153624584) (lf 2007269) (lf 2007269))) (node (node (lf 46732801155093) (lf 126452897726516) (lf 1044943977549987910) (lf 46732801155093)) (node (lf 135252279607446) (lf 981901273039798312) (lf 135252279607446) (lf 135252279607446)) (node (lf 53332690001951) (lf 9150639022727563657306) (lf 53332690001951) (lf 53332690001951)) (node (lf 17249018049) (lf 7010429357724455305228) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319071) (lf 16643981323) (lf 1319071) (lf 1319071)) (node (lf 14161600707) (lf 8634058105779951190060) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418583777316) (lf 720657312494387220) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3195179) (lf 828750302298767380) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3457383) (lf 8191327228716233981974) (lf 1089541)) (node (lf 57727649128487) (lf 16643981336) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027432077) (lf 125357211287616) (lf 14027432077) (lf 14027432077)) (node (lf 69826438324327) (lf 1103503967784779846) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647215) (lf 85770967089180) (lf 8781695104366632828964) (lf 647215)) (node (lf 11879702699) (lf 1144000075715493916) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 9371954912317672259668) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164312) (lf 7969732104954111623176) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10256777027746147745798) (lf 1026932871938015243) (lf 8191264204709729747014) (lf 10256777027746147745798)) (node (lf 1432179870104141854) (lf 1035951066443415592) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 9371954918371161129118) (lf 126459138850916) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293449) (lf 6125057699778824273932) (lf 3293449) (lf 3293449))) (node (node (lf 53328528744465) (lf 112155286634520) (lf 53328528744465) (lf 53328528744465)) (node (lf 15369674957) (lf 139649520484396) (lf 15369674957) (lf 15369674957)) (node (lf 131407277777095) (lf 1103472078725873686) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424565) (lf 6494019607249497178132) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3482023) (lf 7453250305681208459296) (lf 1105927)) (node (lf 11611234467) (lf 7822194192156302082076) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 1026932871938097228) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452463) (lf 5534653800828964536328) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473613) (lf 3489988619) (lf 8191327237512327004198) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 9150638988642703196188) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12691900407449987498008) (lf 1117012562409111638) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1007723) (lf 7305703361494888349704) (lf 1007723) (lf 1007723))) (node (node (lf 10330573015638421438472) (lf 125353386082390) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 17114325151) (lf 94563771777068) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490641) (lf 134704670924888) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211543) (lf 8560054939110678544396) (lf 3211543) (lf 3211543))) (node (node (lf 1008911880453079196) (lf 112155286732824) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1908935) (lf 116554004594740) (lf 1908935) (lf 1908935)) (node (lf 9076870067985174806694) (lf 1103509462792863776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 8560145015501272629268) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79174032212100) (lf 3441021) (lf 828753601907441700) (lf 79174032212100)) (node (lf 11068532859376786292748) (lf 1116978477548339228) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15101206735) (lf 9150593979034708475980) (lf 15101206735) (lf 15101206735)) (node (lf 811091) (lf 8191020976244990836744) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 94563771711499) (lf 1071957878195994672) (lf 14027071633)) (node (lf 1387172460461703204) (lf 5771788328) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569931) (lf 16643981398) (lf 14698569931) (lf 14698569931)) (node (lf 14093884496544902529086) (lf 8560181037701221892104) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478164982626875768844) (lf 1026943869403299936) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115557105825) (lf 8633995055385167888428) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504023779) (lf 1103503963624030216) (lf 15504023779) (lf 15504023779)) (node (lf 3211553) (lf 8560262104693537964044) (lf 3211553) (lf 3211553))) (node (node (lf 1017906985415508131) (lf 116554004594712) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 15638077577) (lf 1026940568519524404) (lf 15638077577) (lf 15638077577)) (node (lf 109412288176133265261609034) (lf 101166210785318) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391829) (lf 7010483406417541988374) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 7010555464011580047382) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1144034160575987736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 7822338327135587500096) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742765) (lf 1103512762401538096) (lf 7315742765) (lf 7315742765))) (node (node (lf 918820095555379332) (lf 119855827861528) (lf 1044936279626416164) (lf 918820095555379332)) (node (lf 8707709976289488437388) (lf 8412670146501176623132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308436063486623764) (lf 1144030862041071700) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147495) (lf 7969714090555602108424) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670547) (lf 139647037456436) (lf 1071967774337515594) (lf 117108525670547)) (node (lf 1564861) (lf 14227767336) (lf 1564861) (lf 1564861)) (node (lf 69825364451407) (lf 9372063002007264231514) (lf 69825364451407) (lf 69825364451407)) (node (lf 3187075) (lf 7969660049559096819724) (lf 3187075) (lf 3187075))) (node (node (lf 1302679) (lf 85764591550488) (lf 1302679) (lf 1302679)) (node (lf 1679555) (lf 8634085127377715462188) (lf 1679555) (lf 1679555)) (node (lf 15638241445) (lf 792714906532446228) (lf 15638241445) (lf 15638241445)) (node (lf 3391789) (lf 8560009907512451268628) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 6125057710773940551712) (lf 1409392645)) (node (lf 57727112224777) (lf 85765396955164) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465227) (lf 139650862661696) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291503) (lf 1103500669518282826) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433745) (lf 954848888546885643) (lf 7453277330577507614758) (lf 1433745)) (node (lf 11745452199) (lf 119857237147676) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 126458065109076) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956299961) (lf 6272640657369000624136) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 18143619768341) (lf 981901273039798283) (lf 8781650087062056714310) (lf 18143619768341)) (node (lf 1581247) (lf 15301640232) (lf 1581247) (lf 1581247)) (node (lf 53332690018385) (lf 136354743648356) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244301) (lf 6272640659568023879692) (lf 3244301) (lf 3244301))) (node (node (lf 87046201075363972919820304) (lf 123151745089560) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276964814980) (lf 12885426228) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 131407143526599) (lf 1103490770423824406) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244351) (lf 7969786154746709934100) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 3375481) (lf 891813892027105312) (lf 581639)) (node (lf 15772016811) (lf 8486276978811053899804) (lf 15772016811) (lf 15772016811)) (node (lf 16040714443) (lf 1117004865827684428) (lf 16040714443) (lf 16040714443)) (node (lf 1144045712696787118) (lf 6493884492663606050824) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5435957257) (lf 9060401192) (lf 909828291207708714) (lf 5435957257)) (node (lf 11215908654132547092496) (lf 864785690750451752) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 16711885013) (lf 1117015860944044118) (lf 16711885013) (lf 16711885013)) (node (lf 893021) (lf 8191147077034557440008) (lf 893021) (lf 893021))) (node (node (lf 14698127507) (lf 1106006) (lf 14698127507) (lf 14698127507)) (node (lf 175926223028256) (lf 1116987273641361452) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345441441) (lf 1103469878763061256) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326231) (lf 891813890684928012) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 426008) (lf 1335331) (lf 1335331)) (node (lf 14027382921) (lf 1053958868151468084) (lf 14027382921) (lf 14027382921)) (node (lf 66527500754985) (lf 792723702625468452) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195211) (lf 7969903248337021779988) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155085) (lf 3359103) (lf 8560036937906308562980) (lf 1155085)) (node (lf 97318390292621) (lf 8412580074508629049372) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 9371972922318135263308) (lf 15101206673) (lf 15101206673)) (node (lf 2023669) (lf 6124994647185017716744) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 8191327243009885143088) (lf 1543675923)) (node (lf 12819308711) (lf 139646432870440) (lf 12819308711) (lf 12819308711)) (node (lf 6241869901) (lf 8486511200076538052698) (lf 6241869901) (lf 6241869901)) (node (lf 140204310388959) (lf 8560262102494514708488) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12684861581) (lf 15033171979) (lf 12684861581) (lf 12684861581)) (node (lf 141300197630113) (lf 954857684774584364) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772475619) (lf 1103463281961631756) (lf 15772475619) (lf 15772475619)) (node (lf 3326241) (lf 6051207677487115059220) (lf 3326241) (lf 3326241))) (node (node (lf 55528357437477) (lf 14227767320) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 1144034160575987764) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176132714901618730) (lf 1103492970520854566) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359063) (lf 8560009908611962896406) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 8560081966206000955414) (lf 1597573)) (node (lf 11745419427) (lf 1117015860944044056) (lf 11745419427) (lf 11745419427)) (node (lf 51132727140365) (lf 116561118134336) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726117) (lf 118759604838488) (lf 15906726117) (lf 15906726117))) (node (node (lf 139275) (lf 196615) (lf 8191246171619522560036) (lf 139275)) (node (lf 4228259887) (lf 9150539909450900865052) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 8634058127770183745620) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 6125057697579801018376) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558232961156) (lf 12885426187) (lf 999917876880851032) (lf 116558232961156)) (node (lf 1548461) (lf 123151745466408) (lf 1548461) (lf 1548461)) (node (lf 123710025195727) (lf 9371972933313251541088) (lf 123710025195727) (lf 123710025195727)) (node (lf 3318163) (lf 6051207673089068548108) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 1026906483658555416) (lf 14966579351) (lf 14966579351)) (node (lf 15369609411) (lf 9150611975841031946284) (lf 15369609411) (lf 15369609411)) (node (lf 61029942616135) (lf 1103492969312894996) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522861) (lf 6493992585651732906004) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074084997) (lf 3457387) (lf 8560027928508030550048) (lf 11074084997)) (node (lf 10920940892388331913224) (lf 85767678656540) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5302214727) (lf 8412670172889455689804) (lf 5302214727) (lf 5302214727)) (node (lf 13503584176538449985582) (lf 1103503968455868496) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1695879) (lf 1026906486007955484) (lf 891813892429758502) (lf 1695879)) (node (lf 16040452263) (lf 9150593952646429409308) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 136353669906516) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956054201) (lf 7453232278088559411208) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48930482233367) (lf 1053958868151468043) (lf 8781650092559614853200) (lf 48930482233367)) (node (lf 17114341567) (lf 15704342568) (lf 17114341567) (lf 17114341567)) (node (lf 53332555800609) (lf 9371999958209550696550) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211535) (lf 8560036924712169029644) (lf 3211535) (lf 3211535))) (node (node (lf 123705863954589) (lf 139646432772120) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106338197510) (lf 981896874993221684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941351) (lf 1103478676466827296) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375425) (lf 891813891221798932) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1630343) (lf 3473785) (lf 999900283084193824) (lf 1630343)) (node (lf 26941055131685) (lf 918820090991247388) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 8486484170782192386124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958547) (lf 5534689829625983565832) (lf 958547) (lf 958547))) (node (node (lf 9731940489) (lf 327687) (lf 7969903260431649685546) (lf 9731940489)) (node (lf 105564995961004) (lf 981879282806915112) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608357357961290) (lf 1117018059967332438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105533) (lf 936849886690279432) (lf 2105533) (lf 2105533))) (node (node (lf 119857371906194) (lf 139646433148939) (lf 119857371906194) (lf 119857371906194)) (node (lf 106115691421881) (lf 8412580083304722071596) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564909216) (lf 1103475376321282056) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522841) (lf 7453340366678639755276) (lf 3522841) (lf 3522841))) (node (node (lf 3422871587) (lf 1053947873035026456) (lf 3422871587) (lf 3422871587)) (node (lf 1777873) (lf 119852807929908) (lf 1777873) (lf 1777873)) (node (lf 136904835916005) (lf 1103492970386636836) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490125) (lf 8191327227616722354196) (lf 3490125) (lf 3490125)))) (node (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 7010555471708161441828) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 918820091662532636) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107603027) (lf 9150639015030982262860) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 7010438362724686807048) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 112155286732811) (lf 891817192172601406) (lf 14161191059)) (node (lf 16577405095) (lf 12885426216) (lf 16577405095) (lf 16577405095)) (node (lf 6510321693) (lf 8486529214475047567450) (lf 6510321693) (lf 6510321693)) (node (lf 1153061708850118846) (lf 8781695088973470040072) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 846764701413179532) (lf 15301927012) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602263833815416992) (lf 9150539918246993887276) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15772442787) (lf 792710508485935116) (lf 15772442787) (lf 15772442787)) (node (lf 3227943) (lf 7305586274501646270484) (lf 3227943) (lf 3227943))) (node (node (lf 88255274378863047984037892) (lf 123151745466392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813212455107) (lf 1117015860944044084) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411962059) (lf 1103512761730449446) (lf 131407411962059) (lf 131407411962059)) (node (lf 3227993) (lf 6493992586751244533782) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p41143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b8611c924d80a249323dcc0b10e8621243dc832ea5bf12bc92d5293827a4a4a96ec73d01614b6e1078216a5b3030432b485390da214c33a52d786520c4296ac051045200d403252d38e561e92968c13d01a608b414e8782a59f0d4c16a52cd8a76119a90dc181016a0304375833306a20b923c1c051247e204c3c182150022001c90d523f80a21cbc3aa923ea5971bac19952c990921ee2963c0c105c94b1612e82dca5870acc1855221802e02c491087188f27204c3c952c180b604d40ce830aa57f03ec95c52bd8a7610ec8bd52bb8fc2119a95cc05b033e04d295bc36506294ac602d80fb25614ad60f28292a567016c958c19102691f4e3de87d2a55f0d8c17252ad808a09ec955c1e504091cfe39f80b0a5530dc418a517b8162119c8bd873ca54f49fc1ae52a581c60b72951c36306214a8617b837ca5370144065929aa53f1ab418a529d809a081294dc07b00ce4a663958736a52f13cc240850909c14a3e060928e848701cc121423b84761e2442f526f8d0a49ba94ac2cb06b94a4e02880d3030606cc09592918ea21dc2947c0b505c947fe02c803d23fd4a362cb820aa37b016401e91bca4f3038c93c528b8d820c52944c0ed05c94a1e3f587bd0e754a16071828505b94a0e076928185620b92928c0e3050a494293fc85b0f8549f602c8041237949ee93d810b021e2a6a93dc9f50226268293cc28505c149de35892758db22164436886a8f13213c3c45273816a02ec03746b38d0a11fc26384f50d651c8e39187f2a4e3206c2a2526f8d2a1ac2936c87b100b21b4402485b90ba216a935c74501611fbe43687ee8de31a7428686f0a4130384904487790f221dc8f9526988a2031a933c45d0a5d1c8606f8720a4cb02e432b478d90ca1e32931c387082d49860ee85a504391dfe42a877ea4bf1dc4395c8550e554976029812aa4b7014c058923302651e8e077855503a51cd63d187348f1f1e3c3d1c7a305a149664338734a4af483416852558e4a1bc2929c6850e4a47ca928c04501291c7605887410e3a1dfc10d524790ce1e3a917c055248d1dee067826505a11c8601d80948e3f1f4c05887210e8d1c5e3bd87830e2e1c7c39387d1245d493e3a080b0a49b02c439e87410e2e1c7439387cd245f48bc034524b90aa1f32924c78310261f42923c1dd042d49160bc81caa4870e0c25783c2a48328a4518862f145548fe0328005025548f603d82cf24771cd43d1c8670f4501be01e806ea473112c0635237a46602c291ad23101611d4642a8750a4671d4442a8740a4631d0c8d4812a8f531c7c3d4522f80120efa904c17924111d36432874ca45b07e45aa522b80a600d4069813d24530194905c0b124161c9a913c055244b02c43a0871d0efe085290bd2170ef5488e432877a8f9321943e4522190ce1cfa90fc76d0369487606f806e8ea71d4c4248780a43704ac03292198e9a485e43287268e93219c3a452158e3e1e0a41dc86d1075484e07182e0841f1e0c058871f0e89081e103801d041d48460ee8214a41f0b3c906c0b10f42482e432873ca413010c04a520780ba0af40f18224a40b45543575203803e00ac10252018dde1c9643b872510d321a436c51ff81ce01ba8fec4590a65455e34a9156a3f707ac34151f98d1a135c2f186c28d6712543f986b30e471c8c43051f78d221b9a8fac4ff035215128f9c69523b947c642c87ad90da1eb28f7c2c306a947b638b91eb8fc211928f4c0c50a61479e352868d0e1e0c4c36351e5a33e00b28f1c1b106ad47862a191df8fde21b440c51dd8d9a1bc28d0c2f10f5f1b648d087aea3b71a1435947f190ba1fc2401c80310f21d828ecc6a10dfd475e077837e8ebb1c8c3ae51d58fda474e43c8802a3a3071c2b151cf89621fb43fbc8790fed47368e48682a39721743d751c9804e00a42c051c783da0aec12d51c5856e096a8e1c5431037216c42e881aa3831c1c36251bf80b246f6074806ea2ef0e348bb51bb88a60e3420b46cb8e1a1b2a8dcc11b004e082a8dbc2d1236b1dec43287a0a36702d405c852aa3631c2c8d7c3230dcd46b605c80c3039946ae3e791a990921d4a8d3c0bf00594696343858f23471b6441391a190ba21ba8cfc1e70d05467622a8416a337039c0c881caa3331174063519781fe12328cac44f23253f4e7ef8f8509563f4a8c9c1950a55464635186c8a31f039c0c881cca31b039c8c5c05900dd2036432880c83ab02cc05d81d0839f075405a81cea313136436551878d1a1b2a8c2c68d0d421b1a8c1c0ed05c54606076917f86e20b928bec439001200042538537077a118c3e4917b90ca1f828bcc2b50cb145de229840e8ab31564373454f8a9e1b9a8bac7110dcd14b61c391748a5314b40618528a2eb1094225840ea2e71b641aa886b10da1f028b8c3270dcd45be19286e6a2db13dc36883f70c2a137c8b5c6d9100621e443445f38da218541fb85f2a2d31a14358858922cf2164412c86d1049459613691638db21e6c4278870a2c319ec31486e68a2f1b4428b84e708861bb28afc6d109ee0fdc272515d89e613828adc46f08ee031a8acc6850d2a1b342e585cf0ba218b48abc6b10dde455642b915390f221da8a8c6850d321304359514f820a057a8a6d149229732ac25c8cd4a29312f42618c92a28f1214243802ca28b13cc36885090902137a357c6850d5d) (q (ReplayFast.packedGroup 6 0x195c2bb860ca75b150423153ab8c460a529aec19d00b64d729d4c1b500fa49643b753a7842e4e9600a83bea72f11749cb53a388b20f229d0c29d0b4218f28ccc2c123314e7e2b8860ca73b1d2c39b539b833a4b429ccd25f03694e5e37d9386a72b3d842d18f6aa72715040da53918b5e0f229c7c75304390a36147828d0dcd4e3640f87470e4e1f4c034938b80120ef2948c539095206d4948812ca36f0a742d091b7042d4e262578132a43f207c90f5387858219629c2c8130c7d4e0e1c283c8a703008c102537f8a0a4c329bec59d07914dee3958068a5d3035497452cf807e462a3c8d2cf0f214de61a881d2a6ef188c14853758f8a1b629b9c2c126e3116c063536f8fc2118a9b6c6fb0a614dae31086e6a6d3468c2c653678b460f029b2c02704194d8e2cb8206a6c303942178098a6a71e4c12253218c460a4a97bd2f700d14c3636c92fb8f8a0d5a97ac38b07121a0a978c045051e10c404c52e9887a11928c2c70723091e3e14d825f03b61e3c12252e5807a462a970c86f103a150a96ec29d044e4b6a939c0fb24e604d296dc0cf0072099491e52d181f604d239ac73500f54b3e3bf9210a59b010c0bc9352a49349241df523d80e248f294dc05525b51c7602a871ca4ab1b3492a526181ba1192929c07525c11c7e21f871ea4870a7497a471780ae1c5a915c183245546e621d92cca3130a7c967515d80ea4b928abc075261921e602b926090eb110492148738d9a494a438c071253521b6366915690d701248dc412b830604aa433c05f264121960c192e890bb060c968485588724bc2427c07125f52136024820490971a348c4406980a201a2032c05100c901ae028806a80cf0144033406d80a201b22fbc6cf0bed17d636785f48be31b3c2f845ef8d9e17ba273c6d109cd138e36884e289bf1b4426f458b8d0e162a2c6c6870b19085602a821480ff01c403f424580e609121dfc057077d01ee038807a87f701d41fd43bd80ae0ef21e1c05707850f0602b83c08433015410c421d80aa087210bc055042d086e02a821a8267014c099412d80a604b2097c053025d04c6029813087f301d41fc407d80e201f2040c07101010bce34582f285e31a2c17842f58d160bd224bc689092d126e344849a89331a2424c44958d121252177c68b05dd0926039824887fb01d41fe46b18d0a1ac2376c6cd0dd9139636884e489c31b4427048498da2457235ac6850d69124e34484928ddf1b3437746f38d9a1bca123c073048d163e343858e8b0f1a1c2c345898d0e1622037c05b00dd1fe642e87f88eb721743ad482790ba209a422c86d10d51f7643687dc8f2f21b43cb476390da1d8a00bc855002d20ce42a88328fff21543ff474b90aa1d2a40fc86525b91c5643287148fab219442247c790ca1f523e2c7c70f891ed63e387b48f3f1f1c3cf478b8f8e1e2a3b5c7c70ed51d7e3e3875e903b207c40e480b903e202a3fdc81f0ff51fce40f87f28fbf207c3ef4769903e1da241fc84f107d20be427882e9053213c414467590f219d241cc87910711ef63de884c906f1ef441b48158f7a20523f5c7bd0fd5204e409884a906b204c41a477990261de2408c8491021200642488008ee721243b9471990ce1c6236cc8750db121be43986d890d721ac36c485190e21b6238dc86f0db119d64288674802f1c6c00b47198e32005a38ac715002d484602a9210a52f1b4494b46f18d9a1bc28fcc6a323f1470634691c08d971a3436551918d1a46422cdc68f0b35089602e82248d871a3436144a58d22129209ac05b02691b1634686c48d931a3436446c78d1a1b1a9afc7090dcd4d761609268a6b718943735359829206d29abc57d00594d563d8879b909e1e6a9a9c0e1012e02540e593530c520c8c148535381c2025c04a81cd039618a41469174a6a30a7c06c8353059d4d3e11382d0a32b15448ca534d832a15340e643c980be0f229a5c7510f6d4d262a69347832a14c29a2d1ad0a614d0e91f87bb90261eea5c0c50d17011f6e3de87daa68301c40678265007201ea095c0f7026e04aa99fc295267b038c172533b80520eda99cc19b26354cde07e802ca66b07e48b4533381da0ac417053318322031a997c02b076d4cb60f1820aa657078c1045329816a02e42995327807e46fa96cc2bb0cb51d0e06192d881631d0c05853258076463290ec03b00b24872991c03f23194c86078931f889a031a98ec48122d94c6e0789319889e031a98bc2b505c948c602880b100a248c298ac25d05a14c4e1a981b2a3db01cc92d473d816247b439e52df81ea4b7a988c7c90e4d1c7e02880750e3e4bca97ac05125e91d1605887451026212c3758640a61f4a440dc530d87064b92908c2a324214c2e3e587d790ce1f5a984c2af018d48ce02880b10e7a21943938069000e4b6a3e6c0b1246604b23a0c0b10e7a1d0443288550e4e1f34033800907794c1e0719302a60b2cf459f862f16894c0e02e82b1018d4c0605c80c505c14bfe22e82bf0cad4bf629a8466804b009420b52fb806201fa97cc0b905c94bde3958790a5c3035421f92e0a5eb08b416a91b524214bce21b805107060efa978c051077d4bae97580b0804b009406352ef8582195a976c2bb0cad4bae3a0872b00d11d1e3a380b0a5d3014409e812ca5cf02d406082e0a5cb17b41fe52e38e561f9219ac6eb0669) (ReplayFast.packedGroup 6 0x1bfaab1c3210dcd0cd60c682ad06695586029818b24d5557e1ca8682aabb13b48bb555b85460872aacc1890265555e93f86b4aaab072423a8560aaa7115c2ff83950821552638486990d265524666852106921c02aa4c3490d321994349869719ca1c2433086850e021bfc28385270a4a18b4327864319d2552418f8321170e2aac30b84f92aa321a4aa7d1d309c1552667484dd12ae0c6c120954918aa457c2f9954d907e2022aa4c0c708ea552412d808b0c52552e9318432aa93009c110947d826a0c424eac31d28f9240648089d5133e043c54b49d58216044c4f9490193aa29a40868bd49117222c4488113111d22d648088af021e22d2480c10d02162402aa3c05d018d200e42c88250b0d05ae401816aaa8b0c7437355438d4e1bf2aa0c6970d5d46be38891aeaa7f19c4179553d8ad2161aa9dc6650cce53f2a9cc6a929ef0cfca7b55378d2a1abaa37c4fb28dd54d68e5882728aa0bc2a99c4f30a16137aa98c3270c52024c149552f87360eb4016533b80364ceaa96c61b03ee0b2c139552b808e0272a94d0b1218217b486555278e1e1b121bbc37700d154963f695238fee12caa90c503021a5402a8fc1f70b1d48861c19220a94352842a2551d88e2158aa8dc107093154663f98492aa2f1404a0b551587ee4512a89c52b0e05544631686eeaa1f0bc43da886323b554362c4950b90521ec2a84c5690b11541e1fb84deaa0b1314a81c47f0929540623e84bb092953fe1fb85f4a9fb1254a7dc2f129f31ed43fa54f78e161c02a7ac5a90d0553ce42888290b0d53c641f85f0a7fb10fc9fe54efa84a17c2a76c50b09c153ae01880672532213aa74c723092950eea1d871aa9cf517c24954e5856e07a411254e3a4324972a70c2b129a9537e0238098a9bb1b6ca6dc1ed0d05536640288190a89535e039829b24d553560f18224a9a714c4a68c0b508f1533e21f838307864c2c1fe54cd81e211e238ac05503b21c52a65c443070616941e154c98b4a0f02a63c0750882207aa62c2392191530e154818d249d53060a08130a97f1a6c37754bd8326031a214c4290dcd52ee07694b9832a031aa5bc2af05c152d643b8856a96713d423f84e0a963459c35854af8ad216329f3d3e7077952b678b81411e0149b693684e0a957183c310840ea95303bc0708f14a7f310e49fc83c08f1f17b43c754a78062107403e54a58092047a971d2e308c9528e94c807aa9432074437549f8572031aa4ec6210c11526e2968f12a9331f041ab47cd80a61f32a4bc26103ba090aa4ac04d2519524e026802c83b7076c1318242a9231c2437e548f8af252363558682a9170a6c0ed825f04895226223859f077d48de0c192370261521e40c87ef093552162f894838652090418d548185160b9e071809885bf0b9c05b82dea8ff472c3e1547d866e0c6aa3dc09302fd51e66088af30bb2300aa3bc37f2762158aa3ac5670b1151ce23e84b7092951be23e946ea8e3151440e887ea8df12dc37884950fe221f2091c70f0dcd0476091801b023951b626a9458a8d7117432c546981ca11e2a33c82710795196338858ca8c71a2c428546181ca0262a2fc7f310dd5176285945b89e61512a2cc4830949515e3099410a8ab19c42c354538fde20942c3866f092551462808422a89f1454273544d8a1a12f42a2544b8e22156aa24c851107e17d23cac8390f2950f625c943d0929511e2b88606a88b071c1bd5443880e13c2a20c76910dd50fe28584e2a87b1fcc43091daa8771fc424a54398d2a476a9adc68f26b550d6a1a82f0a86f15d42b9802ca82b13fca0a54358cce476aa19c48309e150c618f86e6a81f13d4a07542fa3b649fe93f8356a85b07140df80c6a857044c0b654298f3e09c2a13c4b9282d509641f8850a8470ca41ab542184a61822a0fc6d90cc2476aa0ed2750d5d506e129831aa833079412d541180ea01cca085417a4ea476aa0ac071282706b40b54807a52e201c42d91daa82315a42fa540f88fe1392a06c0550fa2492c90a924f001a085aa05c0750886207aa04c0e1018d501e00d8204a80b011c04b54038092082aa00d2590f95405e0c6818b202d43c6878818920394ffe11c93fd87064fee1df93f9a62201a29fbc459031e4f8c27581c50a554fd60ca80ef263121d602984af10ea46ac099412b806e014c06693f302561d3439953f382c601ea9f8c29f06a60cba9f7c68f04154fb62bb8606a7d70a7c9f4c3530f714f9e9888066a7cb00ec04b53e389d6453a9f0c59f0c794f7e0c4925ca7bb165c1db83e509494e7e30f939ea48b1c9c034521781da485c9224791854607743c853db828e3d9a9ecc3670326074a9ebc0f105c14f5601a8068a6af15fc9ab53d389ba14aa89cc44f0a6144b689c843b088a44b289cd139087244ba963c5b70b7a1a0a90bd20902f2010c14581230d220dba1c8d2c703950e3e1c8838f0d050dde90b821686df0ddc1b786e6a7a346340c8801b02691e463c88248a5ab076496a93cfa42e08529e6c0f105c94f2e21d881ea793016c0ce80c6a78f15440e9484d909a009c08d53c586d61b9a9e1d29900f94f063f58466a77f18843065227854607740399226a77b0ad416e53bb856a0b82998c05b26614ee606081caa76f0d9c9dac2b325114ece1b182b305c90cee19d80c6a7630acc0d0931aa33306848cc53af8cb2))) (q (ReplayFast.packedGroup 6 0x56c634c91daab5f07641138214a3e31ac48f882f0ab5b077494d55aba1a240c442e90f8ab53186c0fd82f52a16163a917c2a3245d4b5611492d4ab4f52d493755a58d421b0aad1c02100321a4408f48cd8d522332a81c4f52a0519d633382f083c313b4ab441df83c2077c33a5599827e12ac44a558f8f9e492c8d4924f001604b2a93c6e90a61521e2b486130b113b662b7859a9d873b647615401a42a08529fdc7d70ef94e762b38586a50b0aa43c145cd8f5a0bd22e4c5cd0cfa1722866c1831e011ae60b186b8a01f1d3492e4ff18d2a1bb27f7c4070c0d3fa633f83109d270e0c1fc494b90b223663d682ee91a7209445ac1fb0c36163a446c0bb0166074ca0046b980fa4e7408a4283911a0a0c35c86c105bb017402d830e8507223426b82dd114222d41418139027a02ec86680b303a6223425a80210032236449e811f1232234a49ec47d092e1fbc40c890e91b3008400c811f12322362487c4fb0a8922d614188a105ba04e409e888d096a252c26b893509f6521c2a24821802a001c9fd42dd90420a0c06b80bb219a02cc45081d3111a02fc02f805d00b60b747fa8ff71fe23fa429882310872168c38b821b05560aa47fc86fb1fdd0b7602e805b004200640a184d7023e3e1c7bc82312b1d0a0e05d90cd016622840e9888d017a017402d8059004200644878e871cee39cc26b811f2b1e397c117822b116a39ec73a82dd05064a140bf490f8176433405988a103a6223405f80592b323a64807853100b23a6c02f8e9300ba3a342d1805b2a4e008400c88dd09ae24f408f890f021e2462accd0cd0166228444680bd00ba01640108019026e135c08f8e711cca563c11782e51ccd549e2e686fb0621470635091c0aa3f186ca8f540180b60164acc5133866e0c22866c05b111a25bc36086b900ba0c3a85ad40100f93b4e31391b092df1a9418995269123082c447c6270dcd22368f3888d111e2084230805f00b223841f988a1017602cc0e980190046411c1148ed30bca082a446c88f017a02ec059805d00b200640118ef51d82403c44887070d86479c0e98e970bca0b9476a820b1d5e089cac7888c9217043c736489988fa124a447c8e123ce208423080bb0166017c02e80590032008c0e9888f07e643340fc85e5041642d481b896f0a822262447c88f121612fc48250cd88c2017c02c83f30bca25fa85ac1f9016602f4172805b00b242d47518fff0282228285ac05f00b601641168e752b4a3aa27fdc4ab1ff541c6838823321693bb611382291da93ab6a8582ee91a34b4c168482190422282448c0bf017614c2410ceed1122208480780bf01761794ad186c29043433405d80b303a63bb48078891017a016400c8023041625bc7568ed310423bcc74b958f044e4f3476a482180ba016c11488d911a2563c2a388210f8a4b5c1ab4ed380b601648018eaf027a40ea756c0bb0166074c4b780190046082c05e805b00b200848998ed31d5a047c172959f2b43398c09d8e74ab3f08b40a38f9e9d5b02fc05e80b300b20e8c1728479210a08b4756513391b212fc46b4ed3817a02cc02d80590042006411482271da6047c172902d9cf604ec7334ed3817e02f4059805907460b9423c8ed292df0064011820b208e40b489984bf11b2242c0fc896ea08f017402d80591d82403409e9046a27b017402d8059227a39dc0a38f78a27b017402c814102763992816c05d00b6016481651338032008c105805d00b6016444a88d7120a253c0fc902d9d3e05047fd500f817e02ecacf4eedab420c4c4488eed00b640bc89e89571d0a02ec05981d320ca04f402e90cf017a223411693cd21ed3bb6448895700b63bb481690cd1d0a016c02e900f017a02ec05981d31fea0524446822d279a4072866c3132b413bb6ad0831300be255c255913311223a14470805d00be433405e822d279a43d2742c05f00b6016477a8e8509563bb2ad0c8912b42447c02f910d00b64094ad2c4ab12ad568605f80bb2b42568e3838530ab4302fc05d86c72b3f1a84298559d9dc204fc73e5599ab2e5664734805b00b2566e09b8e7cab33016cacb80591d21565eacb813d02863df2acbcf8f02723fb2acac21d0ea604caac9c31303a556460e98325039939be02d80591d0a3a6409b8e6eab1f23640d888d0912322448f0547ba21a169489351e180ba016c352830ea0c70d54822c7c511013b661138ed89f230c9ca3d4f818f5a0bc2448c6c1096a135c1ef88909d2b02f405982e49cd70cf449cc31d06f9222e45a888a91eb07d40fc88f49233017402c8f971f1608c473048fd9f76399c1188fa6919b017402d83490621224605d80b30042006418981d3023e233474a88fd112224e40d8891891fb016c02c88fd121639ac44c48fd89f623f444a847d23c2124a47ec05b00b206c447e8e6b821e3e0409e8e6a9d2b017402c8e95208a08c483148cd8042006408f80bb0166074c44688d911a6234446681b1021e3e42ac6c22d045241f2ac5c56f0b95562611690e2ab0f0064011820aab0b017402d833f0611560e0879472ab031cb43e783bd0012019a9f8c18527e155fe14e929aaafb1c5c10b557b8d0207baabcc197026955de0ec95758556085a9bdc46326f61f92ab9c5b529a955c606180b903a555be322956d8aee1712ab5c2b704f20b82ab4c42b2acf0e1c20755658d52) (q (ReplayFast.packedGroup 6 0x5b6630c8802adaf0d243548700adab589c24c56d38d16505a49ec50d1279517ea2f849aad435a8468e56d18a1a5282b67c38d08a61042b66c04107e55b2e97d8880ad930d1c18d56c7863606640af56c58d9e15a430996c3a3461622b1fc9132c7e2602b60c1ad034e2862b5fccf9097a332ab5ec5090da25282b5dd67d23b5137e28a84dead731a7428a9254ad6f0e1c01649dd93ba29dab5ac66523b95ace0d689a0a66f12941c39336ad63143466356af8646048ab56c0fd02355aae342868718095aa63839636ad4f26444ba850d12ad587634c961cad4b11cc06356a38d1a1c3437352a7a54e476a359c10f0d655a8625b8cdead3f0c546ec569d872a105ab4dc3490d521c12a12c7f31055197ea12865d0cbe17d4b4cd54d09c95096434944923a65092b4bc6a70b9d07b60f681e50b355966b2c887cad2b0c34b49c1970202057ab48d1db2c5321643d687ef2c515a3e33984949297252c35a563b867a58eab29c6cd2ca55a3619486eead1721643584675908a1c6c42c91cb0cea1ac2b44c1ad02dd5a1e08982f4ad0b517c24c56838c5e348ab40c62f196d269e089810f134d59fe3178c08acfb173442c567b88fe503c8ea8492acf3145466956778c5e4812b3ac1f9168159ce026820aace3037439e53358bb24cd2a1ec47d2879205e8e98816acdf007c105566d831e0df2b35c2db052d58ee385963a82471a3409156698182074a40dc81b0d69599ea5a91daaccb15b431785f6acc7178c2e35661817a00b2b2fc47109b2156aa1ec1130d3250f2b2ec7b505e1596e7de8fcb0dd63f1ab2cc85b24dd36ae5698113197d369e8e582f09b37369c6cd86eb1b55595e342868917b559560c780c6aca7211442c926ea46f014c91b56518b464812b27c4b719d551263679448ac9b1b3442288592a6d592e15782e4ac93216435749dd83522772b23cfc31f1e14ec7e356458226590e24d9641a9f20bd2b12c6872c4958fe3459624ac7b06b40b4563b8e061c0435395f0ac73044c0d68f92ac6f1a84380563581fa0482b19c1ad186958beb178acc83a3063c0e8563183ca082ab17c6131585587e3098d1a9b9b587c29b85411b9958b63098cb0ac4b1b3c3099624ac5730243178c12ac531254b13c67305e158962b49448ac471b3434a9416a4eb49d435a5621898612dc5f5561f9b9214ec721561d897a505ab0dcc030c2630329bdc0d726f54ffe21f93fea7bb01349ee5291830e4a4291ec0cf2479586606b95e69007174c40155c381b2570a966c0cd2599560606b9580ac2f037416a54c380aa530a9acc0d326b1534e22794d2a7f3035c9fc4875831621d29f0c44727c146de11791b6ac0b10f4930471f81ae1c7a921c0d52485578631195e0ab7b00e4ade558389f6560aa82c4f52a095326309953ca89f111ca6453f3806e4fcaa1fc481289d43c6279943ea02f405c87851b981b646e28c4c0d923114576221915ca2af10fc8ab4879854e21e2438c03110e121b6342886cabcb0134af24a37833628daad2c19b2b9d4ea601b93a8aaf30ad48c054af8c2652baa39c1012af1511e27d9472909f032c427484b8e1a212a9f1c70b2c09476630f9446a38f1c1cad2484383364f8a300c601238d1f7e38391d88f3b13cc27e892a8f371e6c30f89811226210c03880750c2201cc31188fb03f609c43ce84238fbe108ab0ac3870821584e2d2957ca84b19bc2725411816e02e412d802b08211e6e4c5879b12253b4622e82bb018d3aae7688eab045a420a768c22704523b423cdc68b28221b3c30888fb10a201c4039879b04e207d447154118d9e18443138981284a5042b08c1fb04e1583e3919150ac1b041c17a5429838e1582421c8430c4a24c2421c9810c2201c4039960d126218844c588fb282207eca148842ac1b18a4498560b821e5402b04c4d50d8d581e19e86feac0b0cfcab256038baa07dc30d9474ac0317540fb861b2bff08f4a3a88250f0d57f6013801b04151d063a08003001e4f9a10cc821043157ee2b8861f0b3552aea558608abf304f494255f781aa55f2afac0e5013557ce12f9350abe3115c15d86030ca955f6410957caab70774aad55ef8e121c02540c4f5150135166a28d310c3231f26a2c6150c2631ca540c5030a022a0234fc69f0d321a746a255ed81e203b42ae531d8a2a4c72af5c6ab0ade1712af4c0e905c9528e01894a2abcf150423353e581be4f92af2c2750b2e578e0f28208ab7f15ec01652058d2a481437651c583d24712a51c0cb29460192838d071045a56fa51bc45509da14ba51ac6210afa101430346538ca628d452581f914a928d60fa81f714d1194e51a8a4303f628da328c651018a194aaf0c253052145ee14f80dd22f5577e0238094abbb12ec25f84c11959576e0e691af0395576630c858690071a5c2b388030d61575e30c9168aaeb1694aba55c382c6570aaeac173012d574e27a847f09254556376915523b54b3601b92ccaba34f1418a55cf89da057aae6c18301b21f32ae5c48d0d05572614188a491cb08b447255c7a24e44542f690dcab8b062c257812cab87099403d55c182fa1b9aadfc22921014e0600c9380a753058c066807ca59b058c9d446b9806e033435c5217a42e482414092ccab7b099403f55bb8a3620543ab55b99d2a4f161b993c4ab6f076410a55b58e461ad2ad9c7b505e9) (ReplayFast.packedGroup 6 0x593c6935417995a0ea461e979d2e5532b61d48c3d2f5a1a2cbce886f101632b465d8c4707ee5d0a64cc3a52e820ea461e979919325f9426197990d160ea461e8d0d0d9e5f64a0b57e783ca5eaabf2c3a91941326667c83a919321a2ca138cc4afbb131cb935741874a5d04bee97e389860ea461e977d2e555f766928b6b08fe1b4434583a9187a21bc405915f18d9509e34c9426afb7141c3805741afc65d0462d83a92fba1b443458c3d06425e14120886f10164a5cbed8c90ae835f8c62d83a92fba1b443458c3d2fca0fdcba0868b2f195f96368868b10de202c94b8c90afc70ea462257e183620d7262dc3a9195530f662d8c3ca387470c8ed57ddafba187430a8b7aafbb310c30b8b64978f05440aa97dc97372e6c5e38b52af9f31bcbe78cfd22be349abefc47f22bd5f764ea91c50d5251f267cc6d10d9e33e2bedc3f70cbd30f661e84fd09e630ea61ecc3d09ee3262becc66529cd5f5e347856f291934463678d10a83f507c3da82ef0cda199ca0b54ed8a0e5cb25cbc47f29d92dae5cb86150c2e2daa5cbcc6b0c3a2e5abeac66d05dd32be65784c913f55f4e27a8cfaab6b56d424b57d185960d52be7ccfd08fe32b2be6c47d29cd5f0ebe197b6af9714342858cccaf9304d418457c78d420cf4a7b87df08ba066c2954bf18da21b3c5f857c58a122faa5fbd7c517ee14245f657c58a1a142c5ef551597d22f245f9951518195e8ebbe8bc917e63034bd18c12af8702f412d57c197fa5efe26484bd13a15ef6bde8af2a4270c6c1be82af24255ef62eb8c08af771a1493a4bc78c3a2f1abdcc45d23255ede0aa802caf4f055419097a702a204d2bdacb93252e2e22bd9d30106f9468634591a0af6312f42648a06af5f457c94b8c56af5b1b443678d0ea83f218ca0f57ab855e096abd4c2bb0dfd5e9e1a486a92eba0c42300c31b0c021a0abd2c86923a6457abd1c3f72f195e860838da6aefb5df430a861716e1589eb1384e0a90b15b43179485297d5e7e686861717215e76bce86150c2e2dcabcecba90c3a31fabcdd78f0de15e66bbe861518c55e5e0e1837ca0c7418c377547d866e51f2bcac1f505dd5e4e30b8b98af231a3c3129562af1f0ca4bc5578d89e61b3c43491d321e1481628684bd2409137e24084deaf171a94bb2c3212ec909be19087990f860d541ae832903460c6c0bf824100ee09babc4c51519a9344636686d11a215e1e120978586920c6ab95c6d12e555e0e42297818f820d720b7c1ad2ed605ba7ccc1cf1f3124f625b893caecb0c6c0a881552ec9327e27d84f3193d05b6bb5816cadfb275419b96fcaeff14348fa577d98fa18745d3577b83525282b8dc38708295be638396f8ac770c74b1d971aaef334c430d8ba6aeef12f42648a04aa1f1a64b694da79b4e1984336950eaeeb49bcbb9d16910b219c446c4ead8cce3ab2bb8c80b0c3221babb7d67d0d695db60d48168ac1b5834a2c576b8d161d943b591cb0db219b4178563d89fe58f2b58c50b2d615da627e84f318b95d9e0fd81f915c15d968e2947caec71aac2bd8682aec307ec0fc8ae6aebf14542858cd6aebb471418d4da78d0a369a67ac685282d31a663484f719e9334634a869919a15076342941caeb7030c0af5759904e1632babd1670d5d369eb69871b0cce369abaad1db03e259f2596c1f516595d4eb8794aeaea307dc578574faa1a0bd2ba6c34506352afeba68a8d09fa2afaba6c50509fe31ba5e0cbc109fa13fc542574b8a0a29025e0cc690a0a2ae2533d74b17821414533574b89fa13fc52f4a69978614145344c9d993a13dc6205749994a13dc62457478d1a1a9434157458d16211254ad74509e613e454a5745993213fc5495743a28a3252ba0c86f1016451464b54b18c2652c4a9e573f89023252b9ed145179d59ee30d8844aa3313d4b3d482baa3220aa56bc1fb03f22b5a558c50315615cee27a850118b95ce68d1953cae6f13d4b865735821e1252b99c10f2d752ac627a84fb1561319e27a850118cd5cc641387c2ae5f185c437572d8c5e1a6c376572b88fe539ab94c1f722d10bb617694ae98b713d428084fb18b5336625c8cd8ae4f043cb48409581c20252b92c10d13b55c8e33b86790b895c8678884af1e315c7e0fa8b12ae3b216408585ccae370cf418d56e1adc220aab8cc9d5066e1a9418996fcae2f07e457457158a1a1bb2b89d1c513a95c4619491eeae1f542c17a570d8d9a1a54b69570b8d560c3ab84c7c525295c1e2778682a9cf1a24a7356fb8d125bec437570586524952b81d1db10b25c0641294aeadff51fc17a56fda38a0c2ab7dc7f32c1553eea7d960a8ebf1fd43af814eadf31a8437e56f7808a0272aafc3932abd56cead986d8adeb214441f96f0ade707ec17a4b6d8c262db2b78c56d0c5e17ba5cdc6170c2a2d2a5b7cb9b0c3618645b74b9b973618746384b6d8c2e18545b64423884621bab77c1132d215bb6b7596ed14fa13f454a56ed89fe141461e56eb8a0213ec2818a82add3011404b4c17953e14146234a75982e141453a530d835a4c32b72c82b105a1ed43f996e505e55b9e2619690aa83174caa05691aa765a42557c6950d322aba1acc76b0f8a06b418f831b0652504c1ac807705860a4ab72c67309315b8eaec91672a6d5b863f9849aadbf07e4a3a56dd80ee0a5ab6dc7b30f6a1fcc36c866b0931)))) (q (q (ReplayFast.packedGroup 6 0x472c40582ef0ce613825a9cb9b13b6132425e82cd04de13cc36889c70c262c7634381fb2e5d2b7e2408ade93b7276c166826f17362dac58e4b298c365d6258ec4f30da22c745c296b12a1d2c76343861b2fed2b7e4fe91da93b70b341378b9b0c2613cc4ed84f30d0e600c56e81f9283d276e30986872fed0b365cd97bf04de2e6c16689da93fb216440284e093b72f9c34c91db17ce21644029296900f216442b88610fde1fdc40e9792859b09bc5cd82cd100e2d3a166cb9b059a1a544ed8af2859b0b341378b9b178e600c5f649db8c2607dcbf946338ad2184cb9442cd97365efc13784f30da21a1c1668b530c3621bc405929717cd151e34a9666859b09bc5cd97a70c261a1c16684dd17ee184c27986d10d0e2ee4a5081b113b50b36279962284df09bc5cd815516d60564b588bf330021a5416684bd2d7e15a499a8b1c859b27548e2815128fa1aac1668b8f1a1207ec2b385d32a82459c2c442cd8d2a15a499a82cd2a1207ec5c0967717190b362e98b2884df2e6cbda98010d2a05641378b8f0c2615a456f426f82b22e6c4fe980709fa5ed40fd861b300205645cd8695184e476cb5d885910ae218442d81070f5a20ec8a987f7103a09bc17782c7059a19cc6869457199a1a5428686f109623fc4196835300ae18cc39e8546b00f5ed430d815930022e6c4fe970c95bf4cd456f580182b25e9c68a5523aa46215abdac15917e55d6634381fb28cb1c6c607c827239651941774b9bb00213cc36884dd0ff25fec3438b9b0e3621a48e98c0f0a165ed442481fb0cde5d62607d8010ff213cc36897fb0d0e21a48e992972f4e33ca5cdc4f30d0e303c5ab8beb1736202c94b580182b26002c02c3490d525a3ac01c4bd100d27f625e84c913f960063fc8d12ae531764b9457ff8d5651f2bfed6e1295d5fee30d861317515fe65b58d1aafeb1fe469b45f184822e6c434880b10721384bfa85f0afef07eca0f57f58a0e18b438257518c262bc4ba897f38bb25422bf8c2410c5a17c2ba9d70309225d4abf7c7f91a5109b6120826caa131abc8b39508aa1b5e5c063487faa1a471a3fcc87f16d61fe468d575d865249b2408c0b11022146aba8c1fb2ea15a3ebae830a8ff35c643fc526d8d3a120428a926d23b91fe643f974102b25e2c1948c2d19f634ac5fe8b9903f6335434e84810a2a477443d887d11021eb43fc87c5143a0d5c17a968f026e12cabf6ccfb09ea32aa593cb0509ee2c9ab1bc7072c6e5f64295579b811e05fab41d6831a555c5e0fd971690ff5c6443f578f8a1233c2bbcd47123b94d960249364ae2f5c5c5ac570589e65f7ab47c14505e921fe5b596b110fd1fc6262810f0e3646843f8968ead9704e480d56b1aef2185c3098b9c90ff5d040ac8d1116d65b2cb8296b11a06337434e9297101621fcb9cd78f23b95c166708d07252e13cc405886f0d16301ab65d7390d0e5d040ac979b2e0a13cc5098ccd03625e2c19496cb0de15c16688886923a65f2cbf688490cca5c14bc557ed94263334bf5c1b1097e5282bcdcc23184e4a5c405887f2f355ce6343974102b25ce4688886923a6345494b8cf09703142c5c057e98a1614344fe573989e63452a82c6cf2e711e7e3cf882ca9f713eca7d51d5a3aa54124d5c1f713555f9636886cf1a195f8e36886cf1a0153c6428856929e15f7e8b59296afb31c1c3ef845d2c6d5f4e22a852aad4b11acb52537180be4dc2be7c499284a54f2a86c2ef0ba25432a8cc3f72a312dbe31586e696db2db45b757c7871e0f22b62c6872d895e26ae994250b1d5cbe8d194aeac87010c08f5525821e590aa8ac47d2a492dae0ac8b6a97e317948e34b9b8d9e5cba5b5d78916d65e443838b9a900f1a644034b6b87522dac5fe8c3d17b21a245f8977d10d2474ca8a57c5818a0aeca8957af88ba14aaa89c70b2a255e8e35386feaf3b03bc0e980c308f15e663e09294af27540425981370a895e363429622af135e245b58bfcaf130e94bc4570983625c2436c578996d60ea45ec86892f455e1e22a841299f3112c2094cad87ea503a5b5ccad2e822daa64fc50706525aa25b5c15919f2327c5b5868b074a3444bbe83a9187a21a441c886f1016211443d83212f0e3454a428d0aaf0f5e1cbc6850b172e0fdcb968c40af0f4a5c62c97df192d327e64f8b6a99f332b42b783a92e8e055467c5743a38a5cf617b831a993f0ea464f8d110d160e94bbe886f101632e46868b971a9153ee2798ca098b7009c015848c96d732b462d8b6b02b25f1a5ebc10f29f52dae62d8cad0e0e5e445b5868b07520c8469286cf17ae1b643cf973cae830d24bc5573d985a2e6459981f505965e1c1364bd7af222f5ab2bc651211933e61cd848c98b7595c62d8d250d16056467c979310de202c67d8d2b08fe5e24270565782b25f4c62d564f817214c2a0bc84510f61bb2656c1591735326636686cf1a952f7e22a841097af32ac2808c6c97370e941d48c3d1932595c5cd8bd717ea0ea45e88bf1284e2f7a5ebc3a919322f5c5ed83a517962ffcb2b847f181e5f148b64bd7874a32641d49657195a2fc41d48c3d17ae5f8c5cd8bbb07ee21bc405973c97af0ea4bf18bd6995b0ea461e8bd317362fc4a138be099330e9464c8d132f5a5e7434583a9187a21bc4058cad08fe505cb2797af075230f4bd6868b2f3a21bc40597ceac9f) (q (ReplayFast.packedGroup 6 0x54c42028295056a080417280b32f6d2e16b2c8ff096ef1e343b64b1d84a60c9cbc2948f270e0c6a19dc25313a90ce619c833a940b188c8d747f998ce5d22319cb8919fd0bb617684b50c661fe46514633874618ca4e3c5d91375214e0fd974e8c675ac417684b502b22ddc3438633140a214c4fa89c6940b34445bd8bab171e341c5c249c79a223422319c2ed096a05645bb8a05138e18cc25c8b8909ea2c745f44b8989723332319d2fb0c662c5a5aec45907e5281617696b1096a2ddc0ac8d110d0e28145ae8d1317622dfc6838b8896bb12d40ac826f0e1a1a94bc586c3065217445be8b6b2cbe068c283953d104620b48e987c529660d5c5ae4a05ad620bb44298b9293eb27d425c84c714092e4e25a8b770d9e32fc0ac8d1309ea2e4c6a64cff93e21304644485385da12d45bb826f02b21a34352870d0d861744bc583292d6205545b5965f0346141c1cb848d0d0615942c38823105a454c3e2885306ae308c25d89e090a733fc4294cdb87ea10ca1ffc3ff086532f665f8a2f097633ba5bbc32104de1c24bc283492aca054415d8cbc87ff498c1ff919c938f2ddc25c84c7138d2dde5bb84c113892e6e6108b9a93eb324426089f497372e6c6494c218972131c5034b9b898227da5c9c68717352dbe23f84f52aa1214e610929516351fe6137869106421c4437381c7085a158a2f8c3f32d9a462a176cb930be248045b78cdb2d621a1c90981591a224c7425292fb08f60bb463e8ce91a1a1fe46a442ed9a2215a434391db2946216441282ed10a54c76083931d0d2a528e6d396bb03f62e4427b8b70a63b5e8464284f71a294bee34a8ead8d3233c266dd2010be22dbc60683a302b21a1c6098bf317d24c745e44b6f8d2209bc1908709119a2dbc13781511d5a0d2c66d4d4b83f65dd263fc26529452e4e6a596b12f4e1a1c909815918fe484c0ac97a71a963264b58868718222e4ca57882910a2344c27b8c82a4270e8c2f84d4b8be209bc19096a3074618aa687c135062a0c2263fcc991a1e352c67587f918fd2e4e3438a1503f62e245c987f9176148062f884d304dd459e18a830e9d5b09bc1908151063632f412a83b1073a5f0a65eccbd19b71c2423a8b738ab6158c292942c942b28545b945ef8ad217ba62bc3f718ad32f6011825a994705541378711038e0c844ea833706fa0abc12d92131803007408f817e97cf13d42808c608be317c4b5881592f4e34445f38c01194630346a497371a1930065d786951801328e3438ca303f6507c27a8cd12ea5328e3438c1317e6341c5f44be7998232e45be8be717b130065aa8b9109ea5b4a5f0c6ab0b8d2db636686cf19792d4e65084f7188928560fb8b0a8be317c45a98b6d17c2326465f8159142a30045c58c990d0e328ca8c8cda9947321c6838c568ff313dc3fc4b538be22d4c6514d09997633ac6a58d0f1a0f13d43fc479f8f3e09ca651cd4d19325fec3438cbf02b2344c27a8b9b8ff233ba5a9d71916a6328c27a8cb909ea33045be8c930a2a33fc5cd81f7162d33fe649869d2e71328e0ac8d0d194609bc0ac870d184e2e4466689670d3a5e2c1a28347065211d468385610a0e477467f8b9a9a0f068c67f94af25f620b267fc1fb17e5328e0ac8d1498cb1a8c6514b53ad622d4cb958c6499471c3426c8c7b8bc61b0a632c6d10d0e33043fc8c9296d71c3426c951c96a75ac45a981591a222daa5d4c69d24012daebe68ccc96a705646504a15942a13d427b8c46942b328c2808c648be317c4ba08a1509ea32fa50ac1591a2517c65a98b6d02b217c43508b6b17162ea40ac86a12f5a1a9c3438cdb142a546463d88511052580c5854a159772311a2f8cb53142a2f842f88ba996fe2ea4a8c8b728be328545a98be117161b445b686870642336c2b49785069217c266dd4e719753006be68cce97c30c84137862b2d452d4e3548be1142a1b44ba097fb16a62dfc5c496fb13992d4e36897fb0d0e21a48e9885110522e2c0ac826f0e1205540fd84e109ca141c1fa8b530dc211c42b0817308652d4e5a986830aca163250acbe102b25d04bfd97ad1946333cb7d8a1497c35ed4b58972b17b12e2e23f973e96d71a846894b538cfe4bd42464adf86965ea418d447588ea11b406347f98a2a2d4a137c26f2ff209bc3fc8b6b15be34cc5f08b8b09e605646804be1897a336a5c5cb6b04de2b7c66d8b6b0ff209bc56f8d330d3230040ac97e32d625b4a5c0c4bd1d59201e403915095bf5e9c5f0826f16d60c8456f86d709e605646838cc70d2a12f48ed885910ae20ec8a994850de233fc19486ab2ec92b7ebd38be104de2dac0ac8d090c2e2e845c18b8b17021a5425e8ade9a132f84367826f16d63422756c4c91401342666e8bfb8d0a58725f0cb6b04de5fd2166c5ef2a9a138a137c26f059a34925dcc6cf09ee5e92570cead0b110b365dc82cd04de184c2b48be10d2a4cd45708613177215a41668be10d2a4cd41378b1f059a09bc5f38bf7898228725f3c1fb0d2a5c0a5f0c26f2f4e34aa2bcc5792b7d2ee613797ee97375c0443d4b538902554258ec6130d9e2c724edc51513f90b364ed97c10599276e1378bfb059a09bc5a88be10d325d42166c26f0ff22ffa137cb9b04de13cc16689db097a2d4c5f3850b170a1b44343861b17712f9e5a98b9b13b612f4bd38cec977307ec5c6c71b10de) (ReplayFast.packedGroup 6 0x43c4a244ad80ba016c189830e83bf049c4ba80210032047c0ef84d71329077e141898c83ab1c3c4ba4127817e02ec298804f12ea016c02c812703aa077c25686f10e1f2294bd682828de312fca9b44ad92b62254363870f1119077e02d805903be2254264953683bf016c02c84bd2a6e5eb488f41d5824e02fc05d853112ea017c02e805b13221b3438a86850d2a201ca1c885722a6075428686f11d0a44d4867902f1fa60aa4256965101ee062409c925d03be4e3a0eac7151322201c09380bf017614c4059805b00b2220c4a488951fe607340b081d49107017c02e805b00b244d4867902f1dea3f7c8aa85472ca2111c1e080f7031204e43e791a90259201e458871592ea264438a89570a1a12fcae447159322049c05f80bb0a62016c02c871512b622547f980bb0166564a38ac97500be016c28682831d0a40bc7e981391149049e4c8804f12ea049c4a482830e2a256c02e805b25ae5efc2a34715824e252405f80bb0a621c5405f80bb0a623a1414189750166017402d8807114a12fc867902f027a41940e9837111ca43da403c05f00b6409488f84ab22191c560108019023625d425e805b205e3a1438a813d3006225a38ac975097a05c48324127804200640ac811a809f1a9402788b1009e256c4ba84bf1149013e3548807009e1c5405f80bb0a620a0c0938975016622940e981b1062a417a38ac6a5009e25d43548994824f25d449082830d42248c286891a809f201c027891b100e013c09389750a1a1aa4491404f824e013c35489488a93136c7f9404f92ea049c02781ad12ea15240ea404f824e25d44888807009e13fc0ea8975024e152628686a9113907560ac88b8809f1a4c4ba91db10c61f141ae8861103a152406e804f06ae0a7c0c6843b10b21d8c38a881f0e4e016439e815903aa230ca09963d021600dc21080671ab25b4a38ad4151105049e09380bb100e1ab402e80210a8e0ca46874127824e1aa44ae4127900e02cc05d81d312ea1a4c05f805f00ba016c02c86ab0d52261c4918531122e222445381b11fea41248308e99254e049c2d183bb027208b406a87152edd201e40389752f52255cc01896691930fd430348b1af8225d2403c9752f525f0435496a712ea5ea4403895d114e4544430881d23ea22760ac88c8910f180c2084807900e5a9c4ba97a906a21a4c02791db22aa151c43082ad103a05641d188b10a86151406d843d030a0cbc96488870161201e05f80bb0d5214c4b5389752f52201c35586ad00be017402d80590042006408f84db219e40bc77a91351fbe04e4b28889c900f1a4c4ae894508fa13ec40388a6916313fc27e88b0ad4f1aa4b53563b8cfe58ec278488382b2220a4a7d6d9129d5f0625e97bf89922252b28c5a52ca125ae06981b324be019a4a4c97512d614342858948af5b229c2868894af531a944c64995932a14344ad51a3a3465762bd3c50309355e9609c81371d355e8602e805b0cfa0c3a922cebb0b4a3b7238ac0350e2a4912a74d4e90d5d5e4e42c87ef11315e2e02e805b2d731aac188541b863e506aa10c62328415aae35585ceac2f1704a5755c3806e570a90bc6e1242d50a615096168bdf184c2f74ab18e2250a254acab11529578618f95e0ab7b033cade53f3819a4fcaacfc6272d71563e34596aaa4370ab490d523580a648d29f5c18527d55606029958ea7cf08a4acf52498b4a4924aba4865827a56048d48865002600149f35775807e4792b3dc6872cf5517e344945eaecb0b6c16c80c6aeb313dc38d57398e125ce2ba9c4d30abd5d46353864f0dfd5d3e2938560ae9303bc9345741a4fe1ac2b9fc2b529750d0e1a18341018d5ce62908560ae6f06b427f8544ae5f351c30a8c82aa6f3f147708139204552d6a5a9536ae57275419b827506f959ae043966aa4cb02dc9325729a80e0b82b8cc0df01315c0e0a181371cf55c0633e830cad9b16fc341564d864a071c0bf50ab8d56172a84dd09b2c9a42aab5fc4fd17f55ae62ba82010b3559de05b9668accf05fc5d5c0fd29491a7e34f8baaa1a342a477b822921a1566e28692e086030c043415597ab2e3a44acd8e689833187430b8c18acb31b7c0bf564d8dd6429aa03c2af056a18228a1c5710b3601348a14ccf804e501a62bcccf18ae33aab11c6852c993fce7f98f931cda04f47c1561d81ee04b27f9ce971d06050c7f94e97826e04e474b55bf8bda0912ad5c393081d4b06960830e99fb5d7c667850d19f9563677090e9045a4312aa6c2bd0449196e160865aaa83419cad58ef6a20b441488f86eb224554f6019806692f325e4752958d20dd545e165826aaa1f0c3c9b0c1030d05450e2b8860d2556166a683c04726c125e64bc8d06a257450c89586eb228152ce07b8874a95f0afc11251558d2a4552a51d1350b4a433aa47d0c5212608a477049798466089c75d496b92f225ac284895ca1db3b94876822d21914c768a3802d022e1292931c5071709484e0498432a4034414874835320b93b2ebf48a0d0a2a27fa50bca171a1314245054d07a1665634765474180ae1d0267fc04b023d339e07f86829947043c49e4b93972642cc1188eca98cf13dcb5c4bab8d2e339a5c9c22f04723aea5c4c6850972545a58ec1590d1e15c431182530c12183422b8b89081e0e4c58e4b89867615c431182530c1a182419380930766))) (q (ReplayFast.packedGroup 6 0x352e34a861b1a953fc62858ff0a1f7058c01b80cd00f618749d4502980765c6280dc5e7059e43ea809c27905bd3c8634a94b09de3226423e91ce9ddf1204a834eeb85765d2275bc67f06153a0e22396129cff032c0344e79830a036c3a349c78ca2195422e870090d71c2c1a18700909b156c077855e8eeb1a2428188448edf1c3426a86c28853111c92442cf88520b3c5a1473996722bd40fd8ae6885b07d40fb8c04885310a459b85d3167910a62eb85d91a5d0b3e69b85d51a81076e01a97be837708e403641b7806a019a000c1a30e220d4429a8691019a51a4b5395930946157cbf781bb1d92076c19286e70852000438782cf06c6227c9a092dd1dde1ce41198773036e060c17b8e76859f0334a34959309465fbc0dd96a703b6068c3488711064a1b9c2af842900021c3c01c8563085a012c1a8853506fa0e641d483e10ede0b3c12e807b0e721dcc0db8185030639fa167c0f10c560b3c170476f827a3baa167c0bd056a0abc98e857f0c1d00060d18711064a1664000837d050e081a000cec903461c442b1855f089e03341a8853506c60bdc19e889f059e0974311827d000206dc055818325de1dbc0188149247a08b4806476f9cf239dc0ee8e89236e3bc2000c27d04ba227c066876f24b2000403d829b053a00c475b42cf8b3210b4790802303ce079423b862b2332183a000c7750f521dbc92c876d113e0334038825d00f60b3c000806307c20f2c741813f1cee08bc74341dba8d2564c25197ef03765a9c1a885350d22213412e91af0c4e076c435870e8f4f06dc3b987a683b7033401c807b0e661ce43c68773036e02ac0c2818303b6271c0a49013063240a24e3ce7f063239e2426d4692b26128cbf781bb138e21343874ec9ab3a052409e9022938f1c440d195930946158c1f0853506a20334a3496a72b26128c0d187110ac6157cbf781bb138e00e480d826301e25fdc09e813f296e3b22bfbceeb296e39e2775c351029240c4811823706c601a4814872d030a3baa80dc0cd115601ec9d887390ee606dc0c281831cfe052481449c783765fbc0d187112b26128c2b196a728d20d4429a889f138e21343878eef046608d4778c3e11d0d2136ac9804b1099271e06694692b26128cbf781bb00965a9c1a88535030606dc3b7925926822134387489f913e052409e901a913f271c73d470f913e05243874eef819a4d0496d873901563bae3b981b6938f04fc76a489f9d5e04fc73a47ff844a0bfc8fd44d1806201ea0ddd7f706a214d4b5380cd03761dc439597ef03461c44ac984a30ac651a403883a907c20f2cb81848f0a6a0d440dd87710ffe3bbc0d1876d0e22157c2b1819b1142227c511915b05323a0c4e384d09d073a0c7758ef1030610fc40f4eef9d0e3bdcbd48eeeafef1c440d195930946157c2b197f589da14b2bf9d19f28055fbe38881a32b26128c95f855e885310a4be0c45509da559aac9c1a30e225f04ac957e988aa559abe0c71100ee59340d1975303461c442a597c092d7060c09e896aafb713740af57cd81fa5f1e025811aaf87098414d82cea5a74b4c16757c18abe210c25257bf84660192bd6c2310b4655f2b53d6a700960584b5657a989561332bb9c383087e0efab81c03100cd5a9eb5396d389a61292b53c1a302c21c4424e88430abd594626a91e6ac2b112cb0a55f78e225512ae4d30913a9220e44197031ccd564e2698562a9f31654790520d85424834a1447919e0e1e44784530f83064c3c92e520f80e60a6c12f920ea8d3068c3889468a9e30a6c16a546987c60f9c2b1545b864e188cb51541381ce06440e953938e1a158a9c7c0db27254e262b785df0b354bae05b918aa5af03a4940403d807a047a93ac0e703a544d6229838d0791443ea0683bf20c3003c00a929aa0930ad497c9178a05f185c31e4ff5870e2f7a2a1c449087a150a38ac61f0e292b867fa866315c13fd6bb986b09fa7044c7c2c5032d21234606a88d100d13dee284945a841b0134997820c9e5310dc2324f21809a083274cc22104093a1627f94a08ebf0f1c2e2449b8ebe126a737c455081d393e20684f09ab31a1428292749a1f0134b5b4995884e51a24c8c70d09b21b0a4c3c68729e125d625c97932871259e2d285a1221d257614e95f692af2cfc4a4c615161124d612b824b04dd248e0c780ef2471248631482de923705d40af491980a24baa48bc2ff2f8d239e0c584a92c392396075805903424c6246bc2b7018d230e21f8383077922e629c818726b122c608095a4913b062c9c448978c064bb2444c0e50896109c04b801f081d220e0a1813d1ef5201e7948e4f04623c8238ac5710c111c3e09e90028de353e4a2344ad86525f6a16ec0d500d10a0e0fc858e824f2334027c04f024e0b7435680bb00ba0084a3e831483bf0084a3e41d58aee5082093c12703aa256c0ef80210032135c08f41df83aa22540ea895b120a049c0ef810f09ae24d20efc1d512b6049c0278975017602cc16e86c10626235c48d81d3036224620eac97503aa245448b850d050507560ef81d5024e02fc05d8531009e25d425689950de21c3c02e805b05ba0d94188470f80b639bc3878f95027a3e12387c13902863fd2378c975017602cc02d81d3124239bc0d88f9502723fd2256c0bb12ea02cc141850d095a074c491888d03621b04473891909ae) (q (ReplayFast.packedGroup 6 0x1cc2f491c51e1106960d28239045e08d47268f0d1e0e3c1499182f71e060d4c78741a58f56167c15080dd0872015c6ba8d7905a206941df87d1249620d440987e50bb617749f08641205e498423384fd2cf621a443d883928ae493c196851323e5069615080dd0f560b442cf843900ae003c0d283c10fa2492c41a88130fca493c2ee8641205e4984233832d0a2613f443941a5801e0a8406e87ab05a2167c21c80571aea06943f28847249e49842338641205e13f4287869d065a49520d2c0150012003c15080dd0f560b4412e859f0872015c6ba8d790e561dfc4198069042e176c2ee8e4d1e0e160c30d804126563c1412f8f09238a17a49f087bd0faa1d1c3f0926108ce13f40d2850f097a52823d5c59f0542037421c87a50f421eac92587d50fd652241e093e10c8249842338381070614342f484191e262f7c78c505da5ea00b23d3d35106a606143d345ad8b5a53d2826c327010e05fa7f6d7d128fe5e527bac53b20993c9630d861916e9329e26384c9194d3a4682e8e9102823fb278fc141028e05247ba4b4d9cda3e8c1198fb694970c7cb6449fb93f6098c12f8f2493f73c7c1308ffe938b26b44fd499993322714527810f14952716085810d169926664e2899902262702c2ac13d0261614622d9850b0a71a3c9965851ac2e170401583c8b09f060c2558130abcf10e4af3584d81ee48d2c25c4db1c3960fe346869109b5602e7258e310b4a37f2bb3c04d076d53ae06594eaad3f1a34b4f532f808e1a3c348932eae4b012c090532f870e602a7d6c68f0d2200749974ecb855608c49194d1d8d1a0c546cc4bf981ae2fe25e9c68d0d2234745e984b7097a2f6a5e9cd1d0d1a3eb45e94d1d8d1e1a347658bd3097234740fc8b349d971a3c3468691096e12f4bb34db79b6e38b46ce8ecb13a143b622d83c89bff37fc2d085a31c6537fe6ff859f1be93eb625c8bfe9dcb4a1c2324ec5a9ca538414a4ec38d1a0c546b14eb98f9a5604752c01307792be657c9097219208a47724af995f208c41158ea495f341bc11b8eba94732e4c87649ad934e5c945384997935a265a4dbc9b7206e08c474549b7846e08ac74649ad935a06c40d48a38935b2be40d38a40932f26dc4d681ad132d23f647e8eb91ce208b47d64eb9b07e08bc7324afb9d863ae4762984b1d863ae47628ea295d72bac56b8afa9d733b0c11a823704563ae2c25c22f1d3d612630e82709883140c2828c40977318545dc4b898d322e22c23c47d09721252c22c1a710de1da40b44da78216369ac21c315061961062e382ceb07f08c411c8fa6b07b1234ba353af84c609847cf51718c5245c2986c4ff261948869d7860aa0db069c0858f8c9d8b08c411c823720d93a8621f92209caf3a847628e5104be395a762c26104c63a8a750ce551d420994762583b8bb207e4b3e926eb0731b3c30a850510895976a6494b1105a199cb2e5757aeae5322c1bc2b30332031ac1ac6d728d31764a34550d864e5432c19c31f3062093c18d583182ba00b2c17c5710052094ca10939f08ae0574207582d84a60c7caf0982b852a038c04b410985d60424178582989fe2112bfcc68f2ff1609e1e78e0ab04b1b5c2495823a64e0dfac10c457270d5cfe346869118225cfc65f581f83c659cac0ec82511b32364338858ab03313b48c958178c322b82c0ac0d701aa383ac09d3030b8d04be07b812eaecf32cc0fc8b18a783115422e860697f3019c5cad3c10e612d465788bf903ee2d42596d767165a2e52bfcc285040d5efe33882ee955b1f243fe49d1af7e12d437186db0d1a281c09d8145028e2ab426384c913a237046d68dcf1aae0c5417c837d264e36f45e983ef0ac52746bfb89d097a71a3c3488ca7162207e45e957f781ce606a4e8ca072f7e2ab426384c9028e0514083868d0d22358c18a89d1302e322a556c147028a04ec083868f0d1a1a4455697f72ff22c645ed8cb303f26064c0a81c330260dc4c0d8d5b040e0134105802b03ca54c41db581b8082462ac0ac6e3302a05fac0cc68d062a36d46e094131ac55fde0839818955b2ab4bfb58198d1a605c18a9812b02f071cb269815a43a355ac09ce2107d2358aa86d7652a19604698888c2aa0f186ca83580f838e157a556c68d098e043c0868a6e93a31a444e88aad098e2a440858bceb01b076414e82169c7f4c440354dc7896a37346e385390a8238fac05c42b076d27be1f989ef301310bca0250b581a2230c20e90b4958b1a3c3468c0502262b12c03c56729e560060768296955b1a3455657fb83ca343aa82c6132a092ab65f5868d0d2232540898aacaff31a34262810f17fd28964ec81fb14495fde346869117b627e40858a9eafdf2a7c0878a6eaf7f2c8c3468cef0d1e176466e5749898e2802b9fc10f145d5a66071817e93df039406f83f293a31a444e8899d022627ba765c4ab095238ba50bcecb142e2882906c0dd241917ce16683f70be619bcb4c42cd8c2a0fdc27b82ccae3315dc304460190861802b53c69122e1584e1c984e9082d5676185830f033a543c09a5593867a0de2a83c1fb15c153c6a299648a8d307e457052dd8c864f8a96dc6270b3542ee22e973ea0ef117422a93ec9d8741dc7618eb2a0ef41dc1168229211541de83b823321753a06028805300ae3a02924c0d5047253c291ec353053e4b6a8e7c3210635) (ReplayFast.packedGroup 6 0x3c2c03981dd26e603542db957eb1170aac118843508b2113422986411e323c5478980d70b7a144c2334e3f8b3e38fc1e0561381ae2462a55c4e92956584ac37d18b1c9948ae0f48f0903c63c140158023054e3c7491591991e3212bc78885c121d948ae1538f1d05363c2c915986eb1136214c43d4291e1d621614f82ad1e163c7407884512605086611885a30431620e22a8f18b103579c3f58756b0ff5384c318f04b0fb03b4998587b80164972c3cc3e31e294dce2d185a11e224dcc78e40118312014caca924f24b61dfc008821cab2b002c0069594a36b037414c82bd05723c1c7848d7526563c1491791b5269d61760c19878a45701cc2e08f1100ae16c478d80c9017202d405b922b1c9a03ac073986d1e2a3c0c78584390536097c11a985d24ad48ae2d88f1b019200d411b80690e4e1cbc91587a91e1661d614d825f05a148ae0788f15245610e421e8f110b823c72915c0ed1e0603c478a80c90e9a1f242ce807330ea3c4442a8013245602ac1528f0f06063c0409e925ca4570144915881f30f33c040c2987786063c3ac3ac0ed1e0603c478a803529ea1cc43f5961930e70f3478b586f81e23c54c3980c901d239340768f0330de3c1c05b98771e2261d4112587781da3c0c0748e4d027a060c039805101e23c540648865095e06dc78c87270e56207cc3382a71e1e4e5c78e5875805602e41e45873886e10e478991351e2161be09e82a325a916be1618461034603cc2d780e91e160f74c378f1b045e61c6a148f06b0df039c78183db1e2e04fc4dd586d80b203a4063586b84ea0b7ac34c185053e207ac33c073054a493a234c0a3015a10e421b843b087a3c447898f191e3a44d485d84691e15619622886fb0a9614c2c31c2291e1a0bf47835493a5ea524a82ec05d1aee076c0328f05005e078c82e586185fa3c02c2fc101026961760c1985aa7a3089c0ec829d0872037422e84571e323c4c03a93d11e06061cabf85a328030fa478d53d1887250041c193d1077e168c78d58579e160374119803500d21c9c91198571e0e0a74adb58579e160374119803500d21cc43f5872f0f521c9c3e498570b3a616478e845d08ae3c6478988c3095e616ea398f00b0b33c2c11980dd05425394168825f1e11615e21a80dd25e63c4c22b8f1d0a1f143c2335615806a53d2ad6c3631e195006a0087d0aabb0dc478653d191860fc478b84ab27a23c02a7ac0d700d1535e06e8466a69f097c9a754a19aea3c1c06e87d50fc2211c9258813088e015c233850f0b3a5394a6a8f09057a535c787947f83121eae78085db85fa3c32287c44710aa4bcc1e085db1e26143c3d58f18a8530bdc78653e180e656b29d0d1f31e254cae1178227045a3c6c7828e4d1aea0fbc78a4d758b4a111c06e81a51e3648cc72683f126463c5c78195e70fca492c1df83c10706176c2538f131aea3c62919c0dd055608b474151f3884a5852472c0d9030e45ea41bc3191e1248bc3c287bd0c7a17a42f68f130c7713b48dd45b781421684117922f0f0a1ef431d85e90bda3c4c2db91ba8c770ca42d0822f053a4e8431d8447087a11247888f151e32017c41b81dd1e120ae49fa88e51e063934919821a906f1684117829d042e20dc1eb8e4c906f1e1441b85dd23e622043e2877f0f4a0b541ab92338f0a488c41b87270bba06ec0a48546a2f71684117917b23fb01cc765517b853a4a6c0ee8ecb86323c223c8c5a106ee3b2a2dbc181015a16dc230879129523c0c0c3917a8f23114c02f85a1045e0a74a4f8f09245e1e143de863d0bd21094b6745b7815a3c540d28f110f2247f42db8f0ea3fb06348bdc4ed1e311e461c6845322ee105c20c85e908ca4e8440987e88c9f45345a145b789da3c640c585af9e020be47864377800600341bb44698b3a065422c805f0b8216bc7838f1b053a08bc23493f5018e3c540738e4d0b7a16dc78945bd80ea10dc91945b7832a35dc2de85b7026a040ca4644698b5e3c6c2e08f07045e0a742ce82bb0c9e191c784807303ba48bc94d87850fd6065422c85310a6a154478a843708d23c4c20c96ce8b7b0e142e08f070b5e3c6c02f90bb1e1608bc78085bd17be17a430187908b7b1704783805f21763c2c14e85b70b7a35dc2128f1501ba47f4787818922f547f60ca86fb0d0613a48fe517b80be42ec78585af1e361704783822f079a0e1c0ca84551aee13b4aae841722f6191c81780c701ce3932930c3d11c9945ee2db83870746523408184e9091940be78094ad0f0535d60d181831e0221ce458832102fd1eae21c87ab0faa1f8493084192f811eae15080dd087218f432085e90dd21eac1df924b0fca119c29a8a368f570e04276919c8e7b3c3c1818f008bb70e0c7898009001e0e040d28f1b0542037421c80570e8e49ac39e87eb0f7a1e4c20c84670bb618f431f859d0b4a3c1c3d58f192fd213a49ee8f05291620cea728f088f57037423382a10a6e1bac78b8f0f07ce0af472694d5123208cc78245db89fa0e0c6ba8d790c2a108a0d2c2a101ba10e402b87ab034a50a411c822f046a39347868f071e0a4c8c17b8f031e1e06142ed94890702003c1c1874722f61cf478987bd0a7610649f08f190bd22f7a2edc7ab034a50a411a8f050472393478693231e0608bc78382f71e1e061406e82a105a6097421c80570fa2492c409924f27c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c578f07079e07a478482a703c63c1478c89b31e360f447268237006a48a439ec18b031a1cf2c57c07508b23c644d981d700aa0aac1e78f1b31163934bfb8f03257b061c95e588b8b420aac11882170f0a1fac3de988ab15b179c1678f1ab15710f42238f1510ce3c42c48c2b5018e0b9422e9538a6871ba4781818301923c2c15f813100c204f40798f0d05ee3c3cc42835326860ccc78d87b70b621caca6a9890b153062439580531366619c78487270f92002c009881f05520a7c7838f0b24fa3934a72859d0b82215478848338312014c4d9813d314e62a4393872b0f921d3492e800b0026629478e98511e2210e442a98670b3a20cac54c9b300cd629e0c480531366000c0048005006a497478287570ea253843e9859d10aa3c442e08f1d314b10f4156924eb1473c3cc50c18930b5627e0988134b13716941df5899845a0b72180c103060161fe22d8131056a61b2934c2b524d1618e17e94aca76b034c0a48066a74317b49d040b1816206340c38f0f1e0656b49da40b19366111c02b82a700e602c440f874723521c9c3e998633132169478394e11e0a00d4034987f1e0212bc752889cb13301cc153844730c6015c4d9926b242a1d1c3e9924d311e3c04c3f88791e0d618e02b89b30e8e1f4c098859d249a623c78081350206618cbeb95fd1e09625e15882e104ba0b9422a987b1e264bcc3e59247312e3c2415385ed048d625e22a8f1325e61f4c39889b304ea3c1401a833700d23c3cc3182ad1e02062438f55bf854e56fac3dc59d30f63c1c15882e505c20c8c76286270bce0c4c786587b87d239342ce84391366015c09885a51e3a117415a9179272e1ba478780c72af30aa402d8f0103123c34abc8e951e060d4409e83330f6e4b243a8987b01616256039825f24ad624eac083bcb10304c414c82a130da3c2ac27d2152ab553061189495879e3c6a9b9c13f1e2d04c6a4a8f15136604c2930c7eb237145fe1e78f109367035c06d89b2826345fc7889261298204c49b98f06a98345fc78881311e0e613c1e78f1b04625302c27d17f2aff0f34788517fa2fe6254abf55f987ce3932abfd4951e2a063c781843901b62194726957f2be70f9c78b557fb12e525478a80db310204fcc275495a92a0f8c7265495a92a538e1f08f1aa92b52540699896a92b52540988f07046206041e58f110b46443c9b9c2a926e553060988f070302065c817479184620aac3c8549582623c1c11880a329823c642228f11292a1c9c03683d3313d53060988f070302067c0d081951e02538c7875495a44602bc0988f07292a167410d5495814604c4783818129823c3ca4a8f19033e065478094e3abf23c0aa60c1a11e32525622091351e254eae06c80d513673c0cbfb8e4c8263176cc5081308e8316d4112413193663c74780813103023934c4d989701a61d0478b9893298246a4396806c93673c0409880b5275626ccc0d98991c994eae05a801d2316625c7268f01027a4eaa914c43b12311d06726813101a604f49148f1d1366078c0f48f051e1200d4032872f0f52066478787412be6628a914ce4d027a627491480351e0a0d1ca4a5229827a04c406981812452019400594e2a453626c02881310302034cabf9228b1273c5c254989282631eacc528e4d313204c2c52c0b507d23c6c93e8f0b046a4b3c7824917888e3c72098c0c11c9a04c4a6a8f0530c63c0478682f7122e625a098c13122ff065c7804131a2fe3c6c2d88f1d0b6a3c4422381311e3206840ca89171e0504c678884af0b3a06040985617855a621a8bfce4d016a030411c8f0d1e160bf417b8f010e8245fc78149b3818208942d88f1b2c2e3c442ce818113660f9cc528f19088a176c78084af0263623c8d58130b14b067c0d081951e021d0478149b3818208942d88f1b1e2e02d4c5289b31e32067c0ca8f011e06606c3a049b3ac2e3c4425389b2b14b3c5c0ce81a11e023c6425489b2a7574dccc4b81e91e120a941948e4d03c662940398f05006a01440c080d300ca48a439787a92be63c2cc5393ab1e323c6c0cf87411e01629e22298511e21629678282370466628e78d93ab1e15628605a981ab137626cc4fcf17295a05240c88f02b137626c1f28f1ab137627c7818191295a626c786589f82923c3478b989bb13a626c783989930c16276223843d1e220f4c78a589b84620aac0c098991e02064478180d30f21626609e9897831e3c0ac47c4af0781245e3a08f1b1c9a034c78780c31aee525478282331e163c349d58f1d311e3c442da8916a757030c05a80c10b624eec172865529ca0c8c9d5588f83020ab4223988f312b12bcc49588fab0248dc0399855801e3c241e1859d29c952563a08f1b2437078ca4a47419c9a3c3c90d8f1d30aa08dc3a08f04b0ab39340698181311e3c1401a80650e4e066c3a68f1930aa12bc25498731e21623e90d8f1d1c9a3c3c3a0d88f1e221d04c49c19b1e31486e7268f0f030255fc0cd8f190dd6486c9a18f0ab123076c782521b9c9a066c78c8f0f017635dc90d82371e0a3c340f1874129c20bfc78885bb0d060414a49521b9e1e3c640698181247e1eec90d534381a60d4c11c93430665623e06085c129a91d060698181016a030425784450e820a7c1528f0b1e12623613a82e0aaff0ab49b9c3471e1d16de02f80c7293e0af41598f091e0e) (q (ReplayFast.packedGroup 6 0x14ac78e8f090b4a556c9fd915680c716dc78881011e0212ac78b83331e0e170c78c802100c6060c0c48f031e1e5fdc2a698191c9a3c7412193f51e2a48cc78594bb06ce55c2121c54d016e03149a491930682055c0e8421b8486097416f40638b6e3c440808f0109563c5c1998f0700a6585c07a821b1e3a4d2c927873f246a1cac3bf88750b460eec78d806304274f7c3ed406386663c1c0808f0100a603d4109871900c657e243ac1011e02585c029924f0efe492c1998f070b6e4e9478847db87e2393210dc21b06663c1c2db8f1102023c0402996170b4a62fc2db8f1106663c1c2d2862d0b863c640148021026201cc03a89851e123c4c22a84ed082e031c99486052d2d086e1998f070b863c642db8f11005204c4062821b00e601d47848f13057613b420b8f1d0a6618142d296971309086e3ed8f0b016e0ccc78381011e02014cb0b801b249e1dfc10d8f1d057661bc784421b8b6e3c44b0b85a52656086a3edc3331e0e16dc78881011e02014cb0b82b5055e3c7478485a500e6083e107955a8667170c78c8875056e3c2415f8f1d00e6585c1588f0b275604047808053057a3c3c0c487470fb6455c93587bb018a04c48308f0306a6062429986e90665455e2db8f1109ba13b48ab8f12a0c321d415b8f0900e6585c1588f0b275604047808053057a3c3c0c487470fb60afc78e80c50b863c642db8f1120c212ac78b854d2b2a464c78984dd22ad418643a82b11e164eac0808f01057a3c3c0c482b71e1201ccb0b906090eb21d42db8f1102023c0407a98b30b3a0f043e791a92ab2621a43ac8750b863c642db8f1102023c04b0b802709563c5c8fe8129316e3c749188e4d027a3c0c2a695951e264b7c38f51fd90ea170c78c875302023c04b0b80f523fa3934bfb8f03030648c478e934b246948c608285b71e22009c6bb8225291a16ac78d927d034a3c2a8fec1011e0221d42e18f190ea6585c07a91fd24620624c43581988ba1bec9a4559588aa60628fec5c31e3200a4098807500063c4c033845509da103c398852b08321fac29a846290eb170c78c87530b6e3c440808f012c2e03d401081311e2a4fd42278f03018e060c0758e4d027a21d42558f170a9614ac2768f1300ea48c243ac5c31e320404780961701ea1f3403a97f51e251d4e0108131019226cc063844f1e29170e2e18f070ea60af40808f01031616dc78884af2c2e03d443a91fd24b521d601388748ea7170c78380270ea64eac78582b110eb21d496fc59d04491d4e78787530b6e3c4407a81011e02062c257961724b64d2c78e830d0d521d5e375895e8ea716dc78880f502023c0444e87570fa61d442e18f07031612bc02996170ea6496cc3398548ea704146bb93ab1e160ac43ff859d10e9170e96f8f0b0b6e3c442e18f1d0b4a1d4c0808f01031612bcb0b80f510ea565492d47538b6e3c440808f0101ea0abc7848753113950360088f0f1e1a0d8c94445c3a5be3c2c0808f01031616dc78884af2c2e03d415a85c324b64d2e014940ca5bf0404780818b0b6e3c44257961701ea4eac96f8e4d2fee3c0c9a587cd318f04fcaf9534b80e63c242db8f1102023c0407a83191e1e22749a593f0a5bf4eac0808f01031616dc78884af2c2e00a411683c30b4a3c7496f940d80e601d47848f1308ae180c0ae8416a5bf04047809617031616dc96f8f10a0c303d492d43c3a81a41841e158c5a72e3c62c5fd26b0e8e48543e993a5a74a087243ac5b71e22040478080f5004204c406489b3018e3c54227844b1e3221d478955278df64ca2a60c44d1e294fde08285baa6fb04f478145b782023c04b0b80f50b6e10d422c8453089a3c647898f15031601d44d9925b095261ca2dbc1010b6e46a439683d11c9a4fdc783937d1e16630c9d581bb29294df6013813126fa0ac4c5f53f787a239342db91a90e5a1d5490a961726e64fdc78580a326f94fdeb0b94c127bf1ef40345373845a62643dec007042916de0808f01005204c46bb98c51e1e4dcc05080ad0316060c9be8f191e063c2cbfb81051c9a4f7c783822d07921ef49638f1529523c741ea85b71e351ef6b0b8029026235dc1e4859d258e086c78e87850fd61ef423386410a6a549a9efc2bd27ed4dcec628f0f02023c04b0b80f50052008492e9373079239342ce94ad027a0f4c1ec8f031e1a3c5478d89b308d24f7c17b8f06b18b040478080f5031249749b98e4d31870f34a5658c191c624629efc23106ee1c729b9d7f707b64dcc781537d82023c04029961701ea00a4c6082b505620acc1578f1d1e0e3c3c784818900e64df492789b31e2a0f4c1ea8f1b0b42556c90a83d70eaa3934a5693de8ea71d4caad58c182023c04b0b80f5004204c4063986d019203b47268f03027a060c92e92352352000c3968066a7ef008409880c702023c040138d770316060c78c8f0327ee16ec11258bfb1563c742e08224a6fb1dfc9be955ab0df4844116986eb17b0f2c78858bb826208bc1188f0b30da3932c5cd2c72269170e0108131019226cc06384511e2916ee2dd85c30d0562ce0138224ac2f62ccc5c96171e3946ae09991ab118562e614c98b3316f009c6bb8105044a5b362dc96ccb16b3b2c78758b39e0e62c61518f0905520c6478758af831a0be4787585b8316616a914c1351e010a9e01583c9226a43b422c8f131e3a) (ReplayFast.packedGroup 6 0xfa478d97f71e06016409880c705320afc15d82c11e0e3c24787822f03ba20dc2ce82170efe1e948c44837afee3c0c10d8f1d05823c3c0c282bb1e1201ccc3f8f0b07d23c6c15f8f07045e015414c93ab07ae3c548c487a1103e10dc789838d21d9086e1f48f1b0436167c1e88f108437086cc3c47819e163c142aec2af31190876170825d2b7d086eaf9821d130a086c78889b3088e015cbfb8f032bce1f943f5924b077e0f041c184a709563c4c78c8f0110e61154c408746843b086c78883e91e36069478580e91366111c31697f71e0604c42e4930307ce3c5caf387e524960efc1e08383094e620c789421b84360f1c10d844d1e2a5fdc78184591e3214ec69183db0ab9086e1f48f1b00b2004410d821d1e1608bc11a8f071e0a00fc0f1877d870a00b210ed8812fee3c0c02c813101d24c24c3693031e120acc783807303ba3c3c02a818507ae3c5410e89b30efe629210dc13104363c1c3be8f0b01d24c0a3bec21b1e0e5fdc78194291e1e06141a983d71e2a10f478a88e311be483210dd8812fee3c0c10d8f19030e20dc78787811e164eac3be91888f03086c78c97f71e06061c224988100b204c407493091e124f844d98780906f11241f48f1b2fee3c0c09888e51e160accc36421bb1025fdc781821b015a061441b8f0e84370fa478d98812fee3c0c10d8f0b27561df48c48f0f22f610f43c0c3d71e291df602a805900221e943d0877f2816085cabb8f1303ae3c141c6803f0059086ec408059026203a4984986d1e120acc787922f0f024b241978351245e1df492381dd0435225614e84390b46535c3f2924b0efe4e9a419c439030604fc2558833001e3ae2419c13f106521ce781818710e63c6243ad7f71e06004429d92b91e3120ce0c184ab3125084e7888f0704263c144198f1d24660694a008e4c84270a7402b89b3086a35d478e845708ba3c4c78c80750706616c887926b103e493c2d192150e4e492c78d83bd094e084c78b483385864f44c2b8e4c8fb73c7422e8f1900ae26cc21a81e303d23c14784829b0e7a62523c7cf0b2756116c2298f1d1e2608940f181e91e0a3c2411a878e8e831f3478c843b136653847828035054e3c6c11b80690e621fac233853730e50a9e15387408f9b11649c1475582621d5498147199e1a1f6c78582b1054a01cc3e680d300ba04c417e87191e023c5441992372672219cb90483381e204c421a93028fb70a94039985d01a60174028801105860c1c11c82331e363c149f481e3009a5adc1e78f13087e3c42183cf0b28523c3c3e6985d275600449f887b70f761cac91f905d060e3c023e6c13d0f551d560768f0301e21d4e78a874f9e1a1c6617e82f71e0220cc78745c3853a16de395877f26e5105e7808189205d0f0e257922887773c3c1a892ca86670ccc78093ab1e1626cc78a813100c201ac4338f1101a63c0c06483bb278e074c78c84af112a456a1ddd3ab1e16034caae8f028667034c78193ab1e1626cc78a8131295a55743d142b987be52b2035ce4d00d6090e008989e80d7034c78193ab1e1626cc78a81311e023c341b8806b0f4652b2035d3ab1e160ac47838231056a3c742d082af1e1248bc91187270f0246a4050925d000a01aa099c623052d03d60c394c6814703c493440639e06393409e80f500c63c2c05180af00ba3c1c78680bd016635dc96a8f0505c20a1cadc40f5826203d415a931a80c7017403140f59e06393478580f5027a028c05684350262031c42e8f0702663c3c1a99343048614d42a5930f03723c5c00287710e564ed2121c435026214c2099cf031c9a10d409880f50df614c4098915a81eb0afc031c85d1e0d00466bb80290b6e3c440828011086a111c222843f08723c7478c8f131e2a13b420b840f0bfe1a0c37b8471146d00460808f012c2e03d401081310b863c64031801102663c749a5845d018e090c78a94a9267203ac7818f0b1c9a04f4ae642438572090c78142b98b6e3c441998f07004204cc78e85c31e3242ec78582b92fee39344ae859d02023c04b0b805300c600443a9934b271a06249cb8f0e857304cc78e83331e0e170c78c802104863c0cbfb90bb1c9a08b47854243802204cc78e934b0b863c643a980630b6e3c440808f012c2e03d40c188650f9a631c72641338b863c64008875300c616dc78881011e02006c01081331e164ce478a82431e0621948df8e4c848700442e18f1902663c2c03181011e020ccc78387532c2e16dc78885a5281904ce2db8f1106663c1c2d285c31e3200443a9806302023c04b0b802126560f0c0c18f032fee4fd472692331e29004603183331e0e16dc78881011e02585c121813307763c742d280111e1e0acc15c8f0b1e124cac8da922f1e2a1e143e994cb293504ce03183331e0e16dc78881011e0203d405093ab1e160ad415781331e3a3c243aa85a5309d0eee03181011e02585c07a82c105763c3c784818923d9090e03185c31e320404780961701ea13b4789807504860eec78e82c11e1e062492d43bb8486170c78c84ed1e26137403183331e0e16dc78881011e02585c2d28011299e3c3c2f682b91e11090e03185c31e32040478080f501424eac78582b5055e04cc78e8f090e9e1f5c8ab406386663c1c2e18f190b6e3c440808f01026212ac78b806313664eac3a98f151e1603142a582b5055e))) (q (ReplayFast.packedGroup 6 0x3c0210ec07324d61e4c10e4333842e393419982290f010cce10d8f1513663c2c058805f043204c478683c326120ccc21a845908a6116c7828f191e263c740ec80752aee0aac90a855d25350f0e786821b1e2a26cc78580b100be086410b8e4d00a204c47848073054648bc3bf92150786031c21a845924d63c642aed8af2ac23c021e1cf0900e626cc10b8e4d00a20ad41598f1d1e1e628cc5243338aba3c2a10dc3331e1502c603594e301623c4410c81311e2a0f0c78985bd1e124c249818f070b7e016c78082171c9a086c38f82a90b5d086e0c18189043516f62de824113a916f61e18f131e223c542de92811e0d16f610c82171c9a4bcc3e5924703ba0a8c38f93171e3a628cadf82b325890f0e7888f150872085c72689b30162014409893031e0e0f0c2df8f0905ca4c5c1598f1d1e1e628c2de45bf82623a5498443c3816204c49818f071e2210e44d98219042e393402883c31e3a0ad406385bf1e12225c374833d2af23c3a2dfc439042e39344d980511e1a0d8c78798a330ce1dfcaad43c38872085c72689b300a20aac1e182291e0a3c341b883631e063c3c0c2855d1e1216f6c33877f10f116bead68f0e8787085c72689b31d050eee3a78f028163031405882e1018a085c72683bb05ca09e41438f091e0a08a47838f0d23020d8c78187191e1d0eee06282e51aee0f0a058c2191e22085c7268d7706663c5405893bb262e115c78992f30fa61cc4a7a80351e0a0a1c1e140b1886a3c4410b8e4d04320ccc78a89b30e2e20840628d771e3a55d478383bb1e26115478c80b11e1255ac17283c3a78a3c321ddc4351e22086410b8e4d06663c544d988210e2e3c74aba8f0700d63c6c1fa989708bd0cce03594e28437086c787421986664c5c78e82191e0e16941dd8f1086670864783806b1e360ccc9dd8f1d0b4a45fa199c06b1e360ccc8bf43bb80d65252199c06b04323c1ca718f15136609742ce8f1b042e393400881310b4a10e4c3d8f1d1e320cccc5683bb1e1257c413a8f131e0a08a401a80690e4e1f241e188c287773c644d982171c9a014403982a303ba56b478796a9031a194493585e926a50cce78a825d00d63c6c10b8e4d0b0607fc2cb8f0483ff08a40ec803529ea07fc3bc872e843316740358f1b05625384a7282191e2a4f341708323052a189cc5683eb23cd08662ce806b1e365394784813104323c74158954706663c4410b8e4d016261ec78c4219856201749dd989105ca0c8c76286230ca101ae10b8e4d00d616742df82191e0e1d54a7085db1e0a00d41998f110b3e3c74034845708ba1c9c7898f190f92230c78684af30c10cce15882171c9a1d04a60421980d604c42d085a31e3a3c4415a937080d7085c726806b00ba3c1c11888dd1e1a01acbc580bd255d01ae10b8e4d002235dc0358231046e3c1c7828f0d03c60bfca49406b84323c7410b8e4d02620ccc0358f06866716bc10c8f1d02624c0c21a83c71e2216f478a844b089e62247898f19042e39341c194890f9e4b2403a82b10e7a493406983331e060c0c1dd92888b7b00446bb89b30b7a3c140f186ab292516be10b8e4d026216bc78387550562538478285db0b7a3c4443387411e29176e10b8e4d0bb60cca3bed1fb044916f610b8e4d006a10d49fe80691e261c9c22a87c91e32623c3d545af84323c7410b8e4d026201ae15585af2612031c784806b245e488c39385bd1e22111cabe45bd842e39340368243318516be15582171c9a04c406284350b5e55f4788886708b2114c78a8f191e2616f4c45818d03ba62d22d7c2171c9a090c1994219842e393409880a3056a3c5406389b3086a116c22b8f111e264bcc3e892150b5e16fc9fe80351e0a538410c8f068b7f085c7268231046e3c1ca708f048b5f04c40518f15042e393422b8f1308b63c4497987d30e621f4490a843513660ad410c8f070b7e16bc2ed80671e023c348c0937c8b5f085c72680111aee00d441b4219842e0864726421b86ce3c0a10bd81b0b5e086c78e83e91e3601640088d7701d23c2c3be8f070b7e085c11a88379e0a20c60f19492842f1df478380e91e1603ac78a82171e2210e4bfb8f0310623c0443a94d70fd21ea48c4987690631df478380e91e1603ac78a82171e2210e406485af0b3a015cbfb8f0300b200440c1883129ae1f943f487e124961ea41df83c12312003c1c18f0f103e3c4c020922b2d6d20c62d7821b1e3a03ac78a80e91e16032405c859d042e3c441f48f1b2fee3c0c0988d790a6a14ec78c8831053e4db47874831830610e402b88310f92207c00783be9063060c21c87a10fc220c416a82d108ca17740d8861d2d7e56041e0477d842e3c441f48f1b01d63c5421c80e91e16032405c80b70b5e1674bfb8f0331760a743be88948b5f085c78883e91e365fdc78185af1e0e168cc0d80b70172032407480eb31763c2c78a8895053a10e43bec875219a443a2d7c21b1e3a5fdc78182bf29ca52bca6a985d1e120074782918b00e6085c788805707d23c6c06480e901d63c2c78a829b04be08d421c9256842f085c10d8f1d070a43b210bc3e91e36086c78e987f1e160164008859d0b823c1c14e822f0b5e1e943bf821703ae0764782803f0ef916be10d8f1d30fe3c2c1f48f1b0b823c1c117883701d63c54bfb8f03231216bc787483784363c74c3f8f0b08b6) (q (ReplayFast.packedGroup 6 0x4a403980751e125fec7894129842e393401282431e0204f478194a9295a0324028924f02520f34788938b29e9001e002802504863c0410b8e4d016204f478194a9034a1c9c10a82171c9a001ca7a41a580d600140d240b1800a01ac0588727034b488c9088eca81630094064821700da3932002c2431e02009406480b9016e085c7268051045a62ec1148f0b1e363c140768f03027a060c058881f0e4e06940029234834b0094064821700ce3932035c2431e023c3c0c48025019202cc10b8e4d002201ac78381dd00e601d40058f091e2607a46878f05034a3c54a5480f11e063c2c09e81da834b00440398f0903d201d478980250166343c782800b0006090c78081890192085c7268461034a3c2c07981db295a083c393874d079a3c4444e8f1904271534aca420f842e39341198209804a032403441dba4ba48640ed41dd83ba009406482171c9a014478a94a901e23c0c9f58f0a83bb090c7808189042e393401280c9016600446bb81a51e163c3417f88311e0a00d41198918834b009410b8e4d01da0eea035c2431e023c3c0c480250192085c726805100d64a1496a8231045a3c1478d8f0b0162207c91a8727000a019a058c0732bca3c22035c2431e023c3c0c480250192085c726813d1e0603b4785822d03ba000c00693cf313100960588f11034a009422c985b1e3100960d280b11e22017c0128f0700d6085c726813104863c040c4818b03063c3c78c8f03293e3c2410494ad248615349bc420981623c4410b8e4d00d60094783822d034a090c78081891e1e04c402f949f1e120a749d582090e4e1cbc91187a9245e0b449a7859d04ba3c1490183c88413085c726806b004a3c1c11693ab00d906961078f09034a02c4788805f00d60094783829d042e393411693ab00a204c4104924f00ea3c4c22980c705763c74109859d06ed084e0588f11004a3c1c1e789850b423c6a107c1a500d6009478382171c9a08b49d592268413085c726806b004a170c78341a5834a083c78a41a584123c6403580251e0e0a749d582171c9a08b412181a5082e3c3c0588f1100be10f48cc8f1c841f02c4c5e420980d60094783829d2756085c726822d0486069420b8f0f01623c4402f8131087611242208f151e3a3c4c1609238834b55fc058c011026202c405681a4825300440988129245102c60128f0701623c5410482171c9a01ac116829d275655f20d2c135034908262d194e2834b02c478a806b004a3c1c14e82171c9a08b49d58f01034a16741048f1d29c655f492984451e263c6403180b104363c52104c2171c9a01ac0128f07053a08b49d58e82834b01ac0128f07053a085c726822d2756069478e85a5088e261438e41a581623c5403580251e0e0a7410b8e4d045a4eaca7185a324a63c4caf88f09245e488c39382b900d902c61dc806b004a3c1c14e82171c9a08b49d581312466084c21c8f1d2afa16740588f090576031c02d8f01034a22140eec051249e24643bf87bc834b06240ee8f0e8163009478382171c9a01ac116829d08724eacabe859d24663c741dc821301623c3c16081a503ba4f2478041dd831663120d2c0251e0e07740398439042e3934035829d045a4eac02892248163009478381dd00e610e410b8e4d00d60a7411693ab00a262849124025804a0afc78e806b04123c5415b8f0900e60af478782992756085c72682191e0a069421e93ab042e393405881e300ba0044017802d0736082a0d2c2171c9a01ac11c81a51e350826012806b042e3934104820e84371544aca420f85320afc78e82b71e120af4787820f018a4eac10b8e4d0262086c10e87270f4201b48c482d51e1a3c0c1a887a330c5087603993ab042e393402881310f1a1f1c3ea881f30d218fc0c68f030dd23c642a8852f049228dc26e801522ba3c4a10dc2bf1e3a111cc5e4219806a08cc034872f0f5261d2107c5e92741069610b8e4d0466486c78240b1a8fe2462012c05d0262009478a92391e2606940588f10841308e4a7141a5804a3c5402e8131263d02c60128f1500ba04c405893191e3102c60128f1500ba538c03582171c9a04c406384511e3a167c150985b24a5009602e806b0586085c7268131004a3c6c11c80c701621e3c78881a51e3a117422b8f191e261cf43d584af2356230c00287d30e6253d2058cf1b01620f1c78840b18b3a10d410b8e4d00d608e49d58131034a3c7422e84570c8a3c6478992f30fa2492c3d487e529ae46e429a8f0303a60d4492482d71e1209748e2402580d6085c72681311aee02c47888439041e16742d885b30b563c741508219041208cc7828f0d29420bdc17e86410c7a3c3c78085e90dd61a0c0c48f190e3e3c4c22a84e9004908269d582171c9a53d40178009006a215478287d10b2e078c3d493150411086621c82171c9a4eac39387310f921fac287420f81623c4403582c3042e393409894d51e0a00d411994f50e5e1ea4c2c82250fb6551a058c5b5054d01ae10b8e4d1e1601ac78d80b104363c541078f07056216d43a0420f84363c5478580b100be04c410e820f087a3c7415a80c6841f0f0c1998f09054601cc10b8e4d04363c544d98f0b0432014410743c39e1a3c2c9d998a2843b0ccc78481dd0546085c7268f0d04363c544d98f0b01620144062843508b2114c22d8f191e263c7410e98af0316) (ReplayFast.packedGroup 6 0x492619297969ddf13dc77741bb81aa06ea921c3252cd50bb62c182ec868303041a0523f8a0650aa91bc22d29893a4e21f8e92a46b1c44c0752338a6a1d02918c1e729f148be06597029cff00c473f49958896265244bc457112d239e09d88e691af017446b469f8d5a1a7a915c70d2cbd1936384864c90e705e4439487582e221d2914c0e53011489e02c9774a44b1a24a13465f8da2197a90dc68b283d486634496daa42b1a8cb315213832a04d2908c0d927d54836191972aa3fb1864bc451ed8a025ff28f2c61b2c210d061a097c4a36b03549ff4e9782763a5a34fc6950d3d2e5e27a8b96a3571c44aaa517fab7658728bdc6850d162fd28b4c0e12ba9143e276850ea2c701248f244d184c213428aec199293d0d861b083690dcd455e15d86032831443e09f92908e6b033c39a50d58cfe0c3a3a2c18d0e89433626a870d0ab529e608c81170af1277e4ef81a9036229e24efd6b313bd41ee27e84c329e1206e264881b23e941868b8826ea0bb19fc27594f6a08349c4ad85037a7060fca81ac195268940bea72831aa023580cb989294a01f15bcac592ff0b893ff611081ee9fdf13542524fe5904a15942c34f8389aa04d407d810309493dfe388832528ee0f0a7aad5230d5d3c7635483492d293c6e31496a69e331404a29474f8d121d3a78bc10d29d13c5634296529e2718a4a18488f8d1e223a0eec45103b93c46281810d2c1e611a787c50112e93c3608997a69e17044c28181689e1335043178d469e0f061c0c294b49e0b01e4282916304e5325e0fa81f71805282e64b84c714153c0e306860713f70aec32c491b923627ec7914f01817202dcb6686589d9703b40e94ec984b207ba762c4ff2ef53a86b8794749d230c3418782bd0ef93a36821900b027a3aea365c4d50d953936344943a9af31884ab14d778d0a49da6bac33d06f30de4a7b4cf78a825e02668c1f919293326385831d2b25325634588510db220a43da97bf0b11322e2b286632a2218220a6c05300a20532440c88123b91fc627d868b0fe12dbe25e9508955b083c2e349db897a56c24d9c1a10df611744c3c1590a65219621c886492bb060c0da464d8d4e149432686fc86f31c2c1bd837921761bfa42ecfb71f0639b47c9885d1f55246e03b89fb1ffa09948084917816e4ee204dc0e101352396281964491c7111429c84a7077a2ab426648df8186534246ec0751d41227638d86690b0d225618f8253305e2c74b63465ba5b2196c18d48858c465aba43cc0fd02bd21d607e818f02bd21ce07088678086025a41bc4f30a16536427048318c1a0a5422b9568904333f469647db8c423fba3aac1f90eaa0bd23e8c57f04ed1f363e687d11d1e08a482047d18466089c74647cda0723a2c11690368f3f1e7c2c447bd8c46094c18f82948f570e5420a47a1904a1eb4a9f85888f1f184c4c3478593aa0cdc08094e506211e0e33491688f03069c9bf4779834e555a3aad50b0b15052e35a814b0eba21823a0c74119a11d3e281874e8ea74714b5c474f821a50ea3a0d54919f51cf639e810d021e29b239eca9d02162f6238ec71d1526042c5e8471d821a043c53245dbabba176c26384c919151c66225842708251c5e22a94b8825304a47aa8f3504be3d3a31fcad30216304231ec05300ae3dfa2edd5dd19ae57742628c948b87318c30c8d028b7f142c66a45bd9992143467b45af99f65f2c68a455d9a46142c6a1450f83365f4a234d53708d23df40a38e7c88d3050409d8e6888b319fc1864435a95e182220bd0351dfa04e47f243c38e220c94a2243bb8d4a0ddea39830c8667017441843079d923a4217fc26b26aa0bba16bc48113b50b56bae831a85a30964a9742b9834214c2153c62304a6183213bc407277d092605980ef1a1e10ca121c6210c5209ba10ec32123ed085e368868916dd08563149212841f19f418542098876063440f41dd858252f20ecc0fd123506960b1923c82630c941be412982524354131908a82530994130907a8163036c9e540af808e5ada056c6510cb2115c306406b800a018e0718277296d009604797b68023100c003c62127d90016003806b1e0e621c01280f11e2a01ac783806304863c0410b8e4d00223c0c09e8005015e02ac06482ad314e3c7403287273152403a035d8b10009018e00282171c9a018c783829d05520a8c1148f0b1e1e3c247828f0d06c661aa031c0111e06001410b8e4d026250a4787829f310a1d4c7854011804a03b4003cf0b000a0a7c787829d30e1001600280111e2202b41218f01004a032405c80b7042e39340038f0700c610f421b8f1d1e260e3403580ed1e0604f43c198bb27223c6a035c005000e3c1c0318461004a02cc10b846901e5018e1218f01004a085c7268f15295203c4781885d1e15001e01282171c9a001c78280631e2a52a40788f031e1608cc183406380223c4421d843d1e323c742e087cc800f009405b80111e22001c0f18243042e393411285c11e3a6274a5689ba8023090c7808025042e10e422384451e2a52a478e80631e31001e0f18025016e085c7268225000e3c2c11c8f1b2ae616c448b8f10800f009405b813101e262ac78a8f1d087217047884005800a3c1ca14806a800b00140038f0503b24f3c0038f05042e393401a80050411001e00280250166004405881a50e4e001c3c2877f0fa6)))) (q (q (ReplayFast.packedGroup 6 0x2fc02f831527fe1a941f98991125149fe21c83bca3c3137420751a38c4e5a9a83dc05b00b23c7c739813b1cc13f1e02e80590466089c7604fbf8bce2bea7bec6d12eb1256e25e904092a7159c3aa494f864e024c3148296928b0c9c31396a292530e9423c491d8142019a482c7092f45233630c907a911b140c9f847a38c32159c8d1404f809e2282183c6191aed01560c381b4809f478448e80bb00be016c02c80210032013c247811f08d2565c44687a30a9a015448a895b021e3df47df84af1f8d015602d805900320084247811f08d2565c2a684b500ba0c1c08796911f52140402a430780b2016c00c8021091e047cacb81a300ba24141849151065249fa027c8cd23c2263448e805b00b22514494830709a6013a494c05b03460174184832907465c2c1d4869f281613044a9894f1251502ea17891c928b017402d80590042006408f894508d2565c34a84b50346476c43187c528460c22a00c4a319fd4fde9fb908ea7ff136409353fb841625e29fbc5a521314fc625c8898a7d708cc76053e9898250e29f0c483229d4f7e080819728f935d618e8d74a7b30d0c1bc53d1a0fa1b048435219a4320bc433686732d094f3e0a7823705e94f2e3488ce70942458a9e4c57503c6166a9e3c41d109d17bea6494670bdd2d465968b50825704ac82d53bd8a2a3bba9ddc4ab1d733ae40079892a77313a422a95aaa76712e46604baf975e0b2c61b53af888e0f02320c43d054219029d5c31f06354e9e1658baca50f10dc20e8463250e01fa9d2c07300e201d47a450f5895612a487a532da65a14aa95ec0db25792dbe34c8b6ea7431c24ba853918d064e36245848900594e2e1e293f7005945f61f4917ca6cf0414341521180ea4842996c5330e121bfa546ca7d151a29fc5409224a5d712e42618b1ea3772b3430a8a8aa2fb00fc0f1820b22fa078c01f985300b252bc2dc91baa2fb00fc0f1917d25d54bc621e8466a5d74bac11251bbaa5e0414a46517da2fa46ea94dc03f041546ee01f932ca2fb0f44af550698ac606542ad41dd8e1257bc2af81dd0ab53f2e37286dd0c220d24bc297f10dfd3f16153845728413f06022820a9f7b13f4ba54fb5a29a34a467784b7197d3ec668d8cdd0a1a34e27d0c4a3023939a6311857f04a21822443c14120d11e4618f8253264116de3458503022656ca232d6831a490da694d8a8b09fe31b2151c457110d01561518fc71f861e441e883cd08ca3ed40768e6901ae10ec02a8d991f8a14dc23188130fca1f847d0872b0b6e3ec49bd8e7f0006001440f92f1050a494415482ab2b823ef47e5836927793ec67348231079e3f222dbc1810316617c7be44659cd2035c14e84650b6e1f92232c43b08c91e467e1843b1f7e1e4473480d71f823ec47da829d2f5a45f27d8c0d7087603b49c584630a6a4d9c8dd924b1f62530c9ec8fbc9f6301cc038806b1f614e2e3f2924b23764d9e2578f7d2567040495951bb8782168c8bec3e51f913f0673480d708763f14253853722fa118c9bd87e5045a492c3958fb5289e230c0338fcb1f8211a415a845730f91e467df8fc308761e4492587e507ce3f1429b846301a248740024791887646ea151c2a30f2146ee1f383e91f8a3f242539366902700d4114937a85470aa47de82a306323ec23c8cfc32c8e3f1c21d8f8f01b6118c3f087e910261f94395924b030e01549c5881f1f8201cc0388003001e3ec400291bb1f96626c7df805f08a64e347e487910b4239a432080df22ba596a9c6c3dd07b239a49da8fc4a37701cc7d8800f1f8e3f0c21d8d9923763efc1df859d2be146ee30191bb09de62e29c5c43701b603d49b7537f867a4df618e831a96b34ae41884af7ae2e2bdc0fb81f916b144a602083b692cf44a44b390c8982f305c281850115194de639e89a326e7044c4eb5371887a59c29b6d3af00094d5666184c51a5942ee37f90bb0e014d4e01980d3028601929a7c2df21cd4d2e039829b249d3c267848d4c9e8f01cc0388f46a6173a4c98588c2a68b1c2c19e8130a68758f427f94408f3f186c16581f70f3d4ce628096e12bb14caeaef8432a63f186c30c8b70a54f1b7c321975108ea4a9c06353198d0e5412953c08b0dca552a91dc1a725091deeade923b0ef519d634286749f030d7495387c10cce3e0298ac5072e6d4c3e32193eca5ff19c42d352df8d2e175c35852d98bc23b62965ccb90c2a3112256c8190f8206c425691e2a593424c8748227218912b62568544a58b115c2074e5f9e3e05145eec13f1cbd271630a8bc8935b26b44e28aa102162f72957c1e70415302e014801f024127c6acf952e93a751d4605471d8e3a27c408989d29e1713e40b487650ec2472c8e9962693f30d5c3e087c30f5a216ca1a49d98a06044cbb58f0a934b2694bf7810d02162f6a4d2c9f9134a044c4ec463f8c7e28ba94dc4fd0a0a2af23a7c10b0a061d3c33991a0a523454ca5f52859f2e398411c8f8c9d0b3e5cbd28ff6985706b47424abb985e184c6194a1b9446184c51542a585520a9485849df93be30ac55d81a714354a0650e89e1035a268a93ecd292c662b4a93bd55309e149c65618c0319625bbc69b44b189021454258526999fa345a78cc6191e31077607781dca0c335e4830525d853a525a92dc1a130c920ce06d8832a4af036caf352538d3a5c52926c0cf2f85) (q (ReplayFast.packedGroup 6 0x8cad346478c8a191c063542f8c8a55bc22993eca85b0a4c8cf8fc0a8575a4c18854298d0e53caa13c61b2e11508e19e831d0d5254e430093e2a83f1a448b748e1897a23820b5c16b09c935d635083131ae950364e386fea81718448fb41dd83ba1bf2a04c6a70c861c129ffc0b90186072a9a2c6a913b542ee0e381bd02e2129433f89da9fcf4d140a890d09f9705648c94e8b8d523f2a387c70f1d1640ec0a08fe69d171c3c74550018e160d9c85d4e7da02a40041198e7ca7f70ad41be53f58e025ee437f53d9869205440ac9636a79711d446653b18d1645aa9c8c34928e6610a9c6c34d27414e2e35081dd2df122ae19388aaa67f4cfc148538183be1aa4a9c87850a4e057a4edc33d0e1653dcbd786fe8e47560c39189daa6c307242b141df8a42077a9abc6991aed000600093ca9da3000476853378002595298ec00127b14c6e0009390a61300049c54d75800235d20eec00103b9458e0009162a177000485d52a780024a9a4f8c00113e129e60008a78a2bb00048ae4f7f80023dfa1bcc00106f10b4600082d08e2f000438b4579800215e2012c001004948e60009238815f000405752a38002524a687c0011a1d028e00080a2a5170004c1b5199800254328adc001306545660009830a28f0004a1b513380025722775c0011dd543460009764868700041a149238002248a85bc0012f6d0ce60008338a0f7000498e4475800211d2839c0012d49412e0009336a08f0004b5b5041800254ba7e3c00126113e9e00094ba9eef0004a4f4f1980025022733c0012859393e00093f49b6300048cc4d5580024ec25f0c0012635031e00080c696e700048ad402d800200b24c6c001228d250eaa78822922b5904b054911834e0d7247cc3492f0a17ec3ef48f591165082470c50920812336000870916e5231e7898d7905d922fe31491b08ccb539c3328cf490d70004353864d10d520ae28088cd0cc6199441595d8915f3c64b2448ab8c52024c14a45ef87ee17ba453c3190c42101c13b860b0aee4e5a452d4430d020c6413b48a180024e34727802c9137222c34148918a421c24b6b488b80024d5a403c0010a4207741a547cd8c8607521a5c52129210a1e1a5864b0dfd077eb1d94f683b7188c3734127831e502a05ec3a3023902ce06a81da80bf03b4b25405d84422f82027d36102690006000804f062623e202dc47d1c99016688590c50b4a448a000c00111c1008e28392348043089c6ae40198c461822000c1271142017402c80230032226c0008205017a02cc1708afb0042016c48a88c7021e0a1c4a1405b8042017402c80230032081405e80b305c22bec2e8805b115622bc4459507075222fa02dc0bd01660b84027871103bd008602e80590046006410280bd01660b8457d802100b60a1c08f805f12210a1e02781c70e22134c05fc3e10ac5017e02e8059009e071c3e6871101660064b268e67100e026447a86252a89016e0118019040a0084455811b115e07d47334001809e02fc388805f00ba016c02c8287000246bc33b86790d1e568c188832906ca0d8c19f87cd15f6179c40388a522b2229a403c05d00b6016444180bb1b6208b46aa40bb827a04dc6a94001809e1c4405f82871136017c02e805b00b2008400c86110c4e02ec1b8836305162244b26811f09a6158c1f0978b20960b3c00090d1100e56647b14891918e22fca3488ae8177013c38882870175077e0e38337026102ee313805d00b22bec2f386ab009e02ec0ef4287809e0c8c00c802327de224205fc04f0e22017402c801900460a1c4c683230dce189c05f93fa931b02f4059805d00b2006401182e1040a25e2143c05d00b619dc18740bfaf42013cac280bf017a017c02e80590c460a1c32b8af92d56179a44dc8a1113623e4027898d1f4e006401081610236016c02c90471f8e399c7bb8e6306e204f47c45047821624427e3c019009e00840b0811b0166017402c8fc7012e18a48d78d530452364a7e3c04f00ba016c02c8fc713aa0cdc13c96b91f7d3f1e027832300ba016c8d782970cee4a8a7d3c04f12ff1a3c4bf498d9136008c00c93ef009e082c4bfc627235d23e602e804f00b644ca44dd3811136263402e8059017a02cc1708afb0ba223e44bf95071221226e44d804f1d7f1c4434795449d571b446bb489b8c2202f405982e102c2008400c80231222081408d8eab1cce042c44588a5075251a444d4eab922207d447c4e6780ba01647cd8e63045a3e7a513cf15144d397e7d38e6704523e7a494ceab20e642dc1198ebe809f013c494928b20f6397a74ad6cb1f6d397e72f88e100b2411c7578fc71d2a3b52823d04711c208b474a93fea08f397c45088e1017a0174823907525123f1c85c513d9cee089c73a4e5f9cbe02ec83d913d0166502e0b881caa27b228447080bd00b6016489e940d2512502c11395a0a81b051c0a082291eed502e02d8059205941ee0118019041624a4a05804e9cbf24a4450804f00b60164011941f281a397c83d541f9d2a2284470805d00b601643e6889f029204fc38782271ced5036a01940b8bca0c52829ce8f1fd6050482953ff9142238402e93ff0282421c11490b8a7ff017402d8fff201308a480453f18ede135433f84a4a097017402c89b7936e40fc74d8229209524a647080bd0166017402c82e515f6561c02780590166) (ReplayFast.packedGroup 6 0x3c3c4f549af97b2304c5f483a51e1e2f2243bcc4519724b2c7be98391942056454e4743aeaa166a1b2c36529961a7c43b81f1162e2bcc25883a523b621643d687ef05de19ccc12874290ef12c42e895fb074a2cfc4a48743a99653121b2d4cb06c913a62b786ab0d1e562c2e383c70e850d9625883650c220e94a62436586ca12c434785d116221ab443b83150e2246bc1cd804d0ade1aac3478ccf040a4f2402e8ca92b160f2c1e692c70e8612348a184e90ab521de25883650ba21aaca60856f0d1e403c8208877096a5234673810308d226c425c8a0690ef1aac1b284b1009a1a3c2b7900f2636410410285d1298212c443b83a50ade1aac588868f0ba25234673950f0206088c186819316e6511423483f3137e26c44d789b5140e0ee434a85010a2a3bc2a22c557286121de258856f0d561a3ca468ce702060c34acb8329137e26c44da8a072ba6145443b87eca01f15bc355868f0ba24f24ace4365896215bc3558b110d1e1ab42e895fb25b6511418a8f0106ca070402797132d713c0680783df1e0103fe07f8cfea88b12c42e8856f2bf61a3ca469445299b04148204f019db21b74afd85631e021582a65cb1709722c8a51ecb010a0a28f2a63c50114755316a628af2a01f3b6436e95fb0ac6157c1e5900ea88b1aac110805d288a0b0418554c596122d1458b85012e192c4625883a916221c8e586876516662bcc4dd8723162d530ec178cce8e471c8c5915361844a0ac414852eba5d6175c65b84fb1a451d962eb8a29181232dc3b28d22a5d72ccc27d8b16a4cb02dc0628478962312c41d486ab096217441d68b1123160f44a6080b7017257acafd8656962312c4347856f16221ab426d85d107e60f1c93286ab0b8e1d0ca4692eb25df04144f852eb896215bc34786ad09b60e6c2e8861f07e60f1ca4683a5228613bc20747438d561d0c977804f2d714996258868f075a2c4435684db0ba20fcc1109308a3af4bac9b04f01879a403a74cc56f076a514a669c2230cad32a62b786ab2792017422d958a962312c4355868f0ba232a458883a513e20f2c23c95eb2b1604147804b118ba212c465483a51622187c23c9265079657aa58fc47901de53349508b1e9953113422895ea963f53348eb847896231aac2e88ed907960eb474c958a886b539421a4b0d963e2c3425e8b10963f130c25c8cd30bae2c7a588cca90bae2c42586cc8f0bae2c32a60c3d122fa562aa5ed6e90525513e3549785238a51fa1a7c6a9069e149c3804c8da89e5d246464a878a022a1aa5dc61507ee5bd250cca19098627caa5cc39920f522363f7888ca96b141461f54ad88b21df2a54c98d0d05528634084f0a92f4714a4b549f89ee2a4aa4dc0b52c9d525e0ad947c8ea72754b498752a92b1a442418682a8a71a444c6948ca7670f1424685baa6c32c3425e8b10a46b0d340634347868a0d1c063504b9f0a412a53cc68114f212928e1d021027a3b7a7e0c2911f820a4a7c2c04b09493c1634a84f30a16470a505d3b31415369e28197dc97ef068406344b18d5a0b3c2588f050bb22c8c6d389bb09823e1458b84d326c22d14a1c8bf71656514c91a53618e2219349c695390a4e4a9e5b99361018d3e1625885d916461ab44dd947909823e126d3c4b10d5a3c14a3c85d9164626ec26094910d5a3e1418a8b17254e291c91a8da709f22caa953c4d3164626ec8a89453165652541118bf7168a19349534bf785ae13dc5fb54958d56524ea39830ea923552497d53e98c9a4e34953ce6729253e1623e810f2b6221643f784969e2354e422e93e291c313cc4704f05896217643568f0513fa2ccc59189bb09fe1a64a3c8da78216369c2c296ba9e0b12c42ec8b33148e2c8c2ec815930062caa5fbc3a3161127f6bd88bf719a912c635684b1059d1d6e30e8f0489631d6c3558f110e2212c469c864d271a0cfca9c93e30a4e190c06381c926fe0c74a3f91c521a20df2258ccdd09621d6c51184c115863e1468184f9090214544fe93e89f0b288c5618c03246a042c7c28cb09e23337451184c10d561a642588ac30eb61a1461791511e22069c4318cb10f8a1a441ab832929221c2432695ef0dfe141c29385210c86340cbf18d3109f212048b68cf518e61844b5892a726bd52462588cdd0eb62b0c5118d391e2232c426092351a0613e416b9438a89f130425c89f2a87b140ca1e45478d56151a91ac4d3155b5f34a2c454785660ad455644b18d5a12c416741dd8e120772258c75b09624e343268e6719ba1a6435594932922288c2698d0319621acc60144b199ba1a64355875b0ba234e42a38711038e288c60184c122a2513c42c8857196220143fb84d3246a158c283847122aa31cc31694531a0612c477783b92ada34c22a3c6ad1a721a643558a230982454442b87f702b2340c24085150a8e12cc19481253085524e38488cd0abe149c5b954918a425ce4af7834f16e51d6e3ad8d1aa8ff0d24a3bd4730621519e11090aaa79f11748cc475b8eb64f3c66e54538d22120cbb183ab0732055c016544f8d66056468153cf82b2600c681476589f65c9a3adcd1b166e2b0c27f8c031446132408581a902d21d948e5875b279d34d636686cf1a69511635585c721560f1c32b54418a1a12f48aa543b86720c6a78bc4c71e2d50de38881c7026150d62808f149eff071c7bf92348047))) (q (q (ReplayFast.packedGroup 6 0x45e68bc85a10b4644428bcd0bf0b3e432a85cc0ad0c1141d68189179015a15f48d3503191161822806d0671dee04f48184eeda01a3bb4757822d210d403685c93eb20e93a56806822d1d2940367d58139201955fe8378f3904c642c2abec899170d55ee05b80c103992c6eb118b1a84eb09d4bf35579806600c40025575889e157a69dccdf1a0a145469d45afaaea16baabbc6292bb516be66a8d2b0a2a16baabad7cb2f1e16baab9c0ef08f155b63c3823e96a7328427c8a9c900f1aa440344e989d22d4aab5cc4b09f229faaaeca4f0a0a2d92a9fc56d0c5e5cb425385a6a9e354fc28294f0aab3556428284f714a1556652684f916d12f465e88a6509ea29825e8c50309f22f42541c4f909ee2a0aaabc5792919507634c84bd2839515630c8f1496f7041ca2a91f094b329640898b7aaaab1ac442c885b104a2272337c66f0931553ebbe8d768dab1b5c36a554b876600b2aa3c501190954dea9b8858aa7f297c27b8a64aa6f1a145369839179154be4bb94151189548e0d389dcaa230b2c5c348ab9f22253c02f88aaaa1b411c10a4b498d9e5eea56bcad715d607dc5a4550b8c2a2d6a9bcd3790e7a27daa84c61513d5541648b8f1898532634127957a93bb29ec0d88abc933f267cb6089dd185153be34598388a8f0ac42a3482b898620aa47cc6e511f14bc606e92f089a3032c26847838cc21e0a9d6c4552759450e06d914290cb034c43251d18e22474207fc4a101fd01762bd805c869f1c241a7460186321802418c6cf29dd0eee418860886270c4c1dd489d8d0e2272124c08904910d6627f835891bb015c46e54f98c325f3a71fc4471c7d4dc615093708f1f1b3c3c747838da61e0aa55c0d930d102c60c380b0a75b0e4ca5547a781b21e9a741c623305917ce27b85f285570aac741514388724eb253bc61f228515ae2b58586933f29dc4cf81b1157153c627c8bbe98d35da463454e99f6a4482a54c04b076d3c5e353857929512db609c9030945b19ac3678b6d15a23c5c5164c89952213e464454e7896a158c7da4ced8d9e2db425c8ceca9c7136c89054d9a9b22ad427b8a88a9b313e42828c60a9a308bc87454cfa646608a638cfc70635313e5528505189d2b06560850518e1531e63b8505158d278e4f184c11871531636e86df052113a627a84e8a987335427e8c54a97b262ca2b898098bb58ac60642e7850a0b9a1a1c343020a5ce42464c41ac5a32e261dc8430d051d0e62e85050e852a8612781ee9503226451f46d595021b5428284f918752a1e5508c41150d527ea4f8a610a02297aa4fc5030a0a2eea54dd49f15361404544549f8a06141462146d58daa2a04a4f8a8c9487290c2828b06a7431414561486b97d213044eb434388de11dc1a1886b0a4e4e845b954b5aeee34925c0cb811a355116a228a9d09fe32aaa22c4fb0a062af2a1dcbfd09862f627decc550c2a33a266cd3112ee530866108c450a0a2a72657c3990059329e65784c319b1326e1f983c5076d174e2e98a0098935cec61f84f719352c16a1d8b048b7b16f42859678960b52d454b4aa198822a6250ccca7143129d653a8aa10a022a3a53ac5030a0a3122539ca750a0614045394a3b9f7a2c1427f8a3aa877140c2808a848e8b11243a253c9809200b29b0c31d287514ae1e3852a947b28f428194c6a5d720e4a4252c7a97a0a421a5c67d06954a8e31491f6a4ef056459551dba2de2a2c27b8ab6a2df141427c8c62a1db306c2828a7aa01f4ca42b04f0f863a1c44353833d29ee180437f4c5d956613dc542474389f23172377c6950ddd19963a186649de34744683964c9843140c2808a8a8e8719ac2494521838e09ba107c743041d0d2e340852124ee0d2a58fc327111d1c8e87693a30df912c638a939f0c92103a1b2d4e526c10c0661092ca841f0d941a4820f06ca1aa4258868f0d5a1744180804d0e461c24af785210dfe2c44313959f295e0c2c8d883149623333c9018205091a467a391c3010e451e163548b592a710c0610783650d5212c434786ad0ade0c04384864d271a0d3caf78521018e013c3c29843138b43440e4832306f91e166679203091a5232180c4b1041e0d94354868f0d5a174402683a506020c543c2959f2fae4a8c081830c8f0b0814110830a860317442b786a90d1e1c2c788953927c61e14acf832306f24104180931b2d72614458f4785999e08141108b588ecb27146064593808a01240bf420f86ca0d2477885d1096257ec1b286a90d1e083c36e8593281a2c34060804e841f3bc4bde83650d5212c435685d10b3615d43c283150eca083c3848b108f0b12c477885d106ca0eb42cd91470d521e12778c365069212c4347856f06ca17441cd948d1db21b74354870109d632a6082848c963f136c2958b1f016a17c2586c6a9281a1bfc15f83108ecb4bac5868765162e5c9c4dd4b11a95e1bfa392c4fd0e4a494a4dfc61d18d926d6388916e935f28ac30b89ca90ef1b343678d4886cb0d943a1c3a90961175e056871489d31404631436586ca175c2748cb71a861a542eb8c091452131c3598fd31a16056456544e989621d0c30f84b10ade1a3c2e8948d09d20884a664743896226bc25885d11db215bc588868f0d5a1a141d2874313ee324c8a8885910b657dc18a900f2082530c43b4743a5f6174461089b5021e1d0a4daca071462) (ReplayFast.packedGroup 6 0x1a144228f1519d91c16332977d041e28b2332c2bb0d1e1ab430f95fb0ae254ac54081cf0cca1aa449c83e105be0c54079868306921aa41868705032e2c9a558d3b90c0d1c1630393b90e092a0654083490cc92a0635682bb062a15c434786650d520d3c446c04f061919965cd82bb041e175c3324343a0e23af475442bb95020aec446856f0bc24b6c1a1826e87371a3c9b3904086870e6c1d486ab0bc215bc34781c71e020d0ca4649878e1646c2446c88d0576275412796be911b0cdc540888d263e223415d8a8104de4b9c9809133130e11dc558488d857650dcaa347658d023a4215dc3a9111a453454082bb0ade178496d8b0285772a043b293e31e22195415d89d48ecb2234540820f145a5bb496587651fa65c9c4d14a2d945a19848ba493987d2166a446c3a917360ea44bf8ed3023a24e4540820f0d1e3c3c35493e32a723c441a782b50a9a19542b785e1009e0f9c4464f0f9da624e4540820f1e1e178435583cd1e024cccac54ed392722754157871126024b9c953493992fe3b4c3888f6f067e54e42a689389edf2a041078b031e1f1a7cbbe8a2c9da71a3c7b78ed30d1e3c3c9c04f6f8e223dbc7f0c323111d3dbe107811d2b421784a9590f921523f847b782651331568634f8a812efa083c516cc2122ea588c5165547950209ba4c3c151130d523eaa38cc0a7bf4b2c3b2953b2fba268a8e2c33713aa47149f5531f8e160cfc35493e3056a271a8d8c6a9281945d661097ba9e1b1c448074e659f4a3eec1198e7096071aac19b89d5238a4f7cb5c4a81875245d48a68b03163a2c0c19183ad2bf60fa430f92d907ca45d4107868f2b4253948d8869f15023bb49e2948e95031abc42c87ef2dda2bcc58b8f0d15012c0e1d6839b0c3e4b648ba85711606501c98082e12ce239948d9953896070c7458195fb07d2187c1f291750d1e5a9c373870b263d5a9e1d6839b2ce3275412c915896070c748ba96dd0c3e4b64afd8571041e1a3cb3886e7004e1c2c21a86b52d4e2c0ab6ec15d063a59c210fc21f217159c630f92d90ae259acb38569799fe05fa98fc20f2d2e2c0c35a49e393c64c7c25c89e4adb71c4419f93e31e220d3c4e28b26a2eb0c7430f868f22e95b2e3548378817f0f9405f56c38e16507ab60c4fd1e295afe1d696bb873642da4abd6b712ae35dab5bcb3309fa2c22b59c259216d2c0e581963310b21fbc42d868519495abe1f083e50ab55aae30a8d48ad4f39941f283e926023bb2b14cb550c3a2f22a9dc1132a7658a435756a5822619d2b50c6270d1e46c2b4bd0931dc208cc87456958e160cf41be91ad2afb063c78c4899913255f2b48c407054d0eee18f825307755a1674180470f792c6e0cd80c68ccb1ad442c87ef2c6628f43328b1aaafb55f462a5681880e1f6c78195ad08a24caaabed64f0c3a55f2b3cd4e5043e4cfab38cec9208159aea72973c8baf15c4afd861f07ca0fa416f8eed29ca10d410f85d6acc75eac1b1831a95c7131c4574ad98d2a1b349378d7710b22b8cb3d861915b1597e25f977ea74f311c03c8b7e95c72b8c30e8b06a2ff062c8bf4eefa74e2d0a699cb35137a131458c4d0599be34146998eef18e93d5634c8f54ac3f587c6925585ab0a2cfa0f7c1ef0d05596e23a96111e32158a0f7c1ef1319595690e932705254f3693293cc8be3136c2f8565384f250da446ce850d6a216450389a3111a27da767ca49161601e45734ebda0e23af41138ecea74f4e9c61a55438806031a593c64b0c92031a173c04505cd2c0e5818b268a571a9caa186ff0b8a0684295564f988a18745be563bac762cdab25cc790c3234bab24c1f72b0d2dce5b98562ac8f5a8465956458c323112b1dc619161158ce572861d161158b6980986cac5740fc803813d1d652c0e27984fd1605585e5918b2b228a2cca7f5cfeb1759584e4e5861d13d556feadf8d1aac2311d4219560f9a8e184c69b55f985865b725aecb5d206d480615c9200a6d31a1c9b455f387ee197aaf7c6a9061a4ae438044b189620e1c9cf4a9f96fe311c03c8a9eab97064c38045499f6a15227f5c61d19053a3e0ba87bc9107220c7c68e8f02723faaa74cd1b0c3231b27ced36d1f393c9697a95ca993b136ca744c779e4a31da62fcc9d09ea140462f55e78cc6561aaefc45d1e052d4e5a9850309ea2adaaeec62126bd53eea7d97eca2ab069c0b4454396c6186c61745118a8614448aa55d58c321b6263bcc770c3a2e8268bc6cd0da2345a652c71b0cca3292ae6c687300d5726445949484b7030412d96c8ab8314046394e578806117a65ecb9b1979246e48d81391cad5606048802c99fb33f45d64e859d0a560473855bf8c362e62addc4f50a062a8aadcccc12d0232e2ad1d5a31a6d56b605b80b90cb1505e3669416994b1b343688ca4987f30fc30c861b16c9568e30c8c82ab4360ac1484c3f96f2187461f55998e1a1b1aac9c9eb0c32288aac3c6872d854efe63684c318894d560618f02a63f131c4f14405880a4efa934c4550c1528ce9aa8a329f0f4c7c5ce861d18e53bde77b89ca99fb186c69b482199fa2084934850919e5313626084c918993bde30d8a2296db3f845b68ef69d0b3a140a1813d1f0d3996ab38f029cc7398c1138e64ab0b184c59b5581af4a3a1a155c22905554faea398308a34f43140a0900a9233584c48c80cb1eb5)) (q (ReplayFast.packedGroup 6 0xde419f86a9064a06f6b3594768263008c10781af067e1c2ca9c81311e2250dc8c993e3067e1c2c9248f11026206f406382bf02ae1e120d7c023035e18043dccf112a724f8c354833f06461c2c19d89d50336092c42190d12d2a271c14b86e10f435b34a3b4601804654e49f18f11067e06bc385834f13aa271476843398c322f220d7c1ff067206bc7c3860128d21d4ea838ae48c03299c5798f8716aa14460fb8a428673008c0ff81af2a724f8c35486ad063a275430086911432047448084db1b4506be01181af11220cfc3a99380835f008c19e938101f3190c4824023841e06bc01180f9050651a45a242838c3232120d7c02303fe34e2011c7a1145a03e401181ff067235140d786950d9a0a0c2b4933512ad0a0e9378859104a0a0c59f41af86a231cc9378861103a346c4c0897d14463ec427e84c92b4e2e142888545055a3c1c0d787b88673188c3de9243011a506c19c8a059f8a055444547a1945a008c5538a2d24de216441280f9004607fc5028d45150a2a6c58481f9290e1e844f4810f18852a6e07c8a2d004628140ac8a8503fe3514937885b10b21b3456c868528d23df45874a8583fe008c5168a051a8a2a12502ca050cf22a6a56cc50115e128b656c802303fe2b8c5818a2c960b0a9c7e2840e945b3c545168a3a96070cec6a24ae9adda18649df8a8b2a763112571c6950d9a07fc5e08d7703fe5a146a24ad981f2008c0ff8ae30d2228146a28ad915d251a45844ae9a8d23c542828a4695b331cc3488a0527422b62571c0f903fe2ba4571937930752bc630c974495d307fc58286950d9a35dcac997dd19612b8eb1d8aa895b31a543668d451aed2aa6a348a3d1e292a9e388821d15430cdcb2989d49537188c92195e11f8a4a2ca0d40f981f2304a53fc691140920ae0cd853081f307fc356947901f220ac49ccf21181920ae5e48023127203e453f81ff10562a6c348862306c2506a54dc6230c320c8c148829704a20234b6086ad15e22a6c2bb945295374874a728fbe9273008c07c926f10b220945e489390d222814a648c0c92731a5449c4a918c46094ca108a4b0c8e42e253fca7f1792299ca2a4a8188c23c12415cbfd10562f6253fca7f0d222814606953724dd29fea4f9455179124e65ec8ae313ad03e60ff8c02804707fc01180f9127231dc107950728d22ba2521c7832bce35da49cc0f918251d0ea838b7481f3008c0ff80f91f0e083c6a58ae524de2164412828281f3008c5798b55041e49bc42c88252a3d008e0ff8d39041e07fc366869501f21d0c7c38d77148607fc49c820f0e22071c269975300464744194844f08ee50dc97391329273083c5484743973a1aac10786950d9a24e47c38d770e8652544ea815d0aee525a49cca8114fd03e610786950d9a07fc5ce89391f0e2a6c0ff926f10b21eb435685e701f12a6e6bb8a4382b231a207ccc03166e071c0b0835103ea5e5417a903f01f2041cb26902928e63acc9499006927307fc5ce8a9b041e49bc42c87ad0d2a1b343428f87127235dc2698a4314d21d0c0fa960c9537083c0ff8a7f15022a467c38a859e2a05646244a81a4de21643d686950d9a2c146bb8c3f0c3a2f0c54281f52d0d29fe5838b130a022b6252cd835293d28b678a946914cd24e65e088448e0b54ec60344e992022664b3d88588927379c6fe82291ae10e6e31392d883ff0ea40ff42bb8d1e120cbb18e9883ff07fc15d820f17361ab418a85e10d5615bc89083cd215608841cd430186425e120ffc3a9145a1ab415d84e9041e0c04249832703fe0c54a7144b183ea41f2249c3a9060213a413784e9229a1c14354868f0ae21a0c23d82bb05be57ec1f2861f127213a410786b510b21fbc52c84b1187a53942498eed162d29660ac83008e0b13a4180870504dd28b6274914c8e0b187c15d86ad09d21c4c180868f2ac5175e8d98ed089d313a438485d70e0913a61d48b9b09d107fe313825d0b060f941f483e1062a424c770911903fe43141b2d67906c913a618085d70576083c2748321145a009cb5f4a2d8c4e0eb482091472cf22a82274c15909d1201e068928689d33444bbe84e92f75175e18082bb0d5a175c35485712bf61a3c1f283e1062a201c466959d056e12c22ebc3a90bad2266aba85628baf2e6c1808b1d05761ab410786b510b21fbcafd8535113228b41f283e107d20f3c18a85d72216424c88c8ee1087200d49bd8501162d232631688c8945b1ad442c87ef10b61a140ac8ca491332c7436b88992c9d1c161a4947316191b5630e8c628ccb3064a858b6086030ea410786ad0602199455486d525962a9c3678cb88dab1a7cb764665860219941078aa90d520c7c1a4978504965034384914d0d5a1b543828a2d14b21b3c9124a59981a54ec5664a2d9692296236ad6eb0d3f224436a4301841e1a1434f86b110b2217c42b882f22a628b41808aa925962a445408a9b150e54fc53a4301945a1a7c10786b110b2199425c968506022a04280850314fd28b61078aa90e0a28b2554d6850cc92a465488c393072324252ccc0d2a762aa2382c6d727bd1996332820f0e0a5bb4bbe8aa70cc219b436786b1181a21648f887ad14b25e545908a47287a2c52382c7050cca083c448977d0d5a1b54bf28aa79aee1a6434b8be5154e5a9464747058cca083cbbe87050d3e1ac442c8c211503) (ReplayFast.packedGroup 6 0x111c8864e83acb2063c93a4de988a21962512c98d07ce12924e6ca251399344685f8445218d33b6107886c95531a1c5544cbb8bbe1b12652cb3705962e72648c4b51efe3ed2647c24f15e131de22a852e98d31aa4389405f852a017c14b4c5ba9ca553418d4c498bca25ba61fc3b51319306660c945c9873063c7654c19a3be540a5ffc12506192f9689a943297471a945d14bcd8ae242e25e2c69b2ef12f0e8fa8ad29783078c21a4bbd844a316c3be4bbb8d121a2c5ec4bb38d121a2c5ea4bb1a80e41d24dec9bd166a2d1c524965f16492b3e56781131975205e94b88171ef52dfe5bf811314b920de23f883697471c34b044b7583f25b125b7cc2328de30da5b4d44723be597a5b3c2cb16a92d965b2922d15c92d960fb81fb15e52d6e960920729aa0c3406081349697186c5724b218d4a1a34a568308938300149b682651f5d26ae36696d0935326ac4d481f913812c4e01395ee9603013c8e4813486270cdc1894aed8dba1b941bf47a38d0e14043d14ae99f0a52e2568c61b15a12b5e366959a95a307ecac34ac9955e0c7c56f834928192af65ff962117b5297e3548a5e955f0d24a0d4aa9a6324694c038c0d03f62e8a549c6cd1bd230540fd8bb0951b1884a21840714a526ae0fd89aa911b1a4419b89d504de05440aa97c929ca1aac2bb888c94eb160c56b4a6bacfe3032171c2e323065a62533c24f239d297e1a4830a94af0cdc185458f8b06162c2c785672c950046323801094a7577c3034a4da53239fa450c1571141290e08c979a947b263444d4a3b8e160c9419e815115be53dc9e786fe946b03f467f4a2791a6275a500cd6d10e2361a4e7c6dd06f9271e51a949d04b200b249cc6470c42527430389352a852326015966e8fb714345f446438c8642da3aec61b2c911d0e536850317b11c7679f85a51ec51a7e0f88a508c87096418d452b8c8615dc29546618c362d522b5c24b018d14467f888c92a650d2e38e941a83fb07f427984f9157907f667d84ff156d07ce3ed94430c5a498a0d7d4752522208a084cb611485005e0ff801718e607fc00b81af1782083c0848c03158619d40858a22835f07fc00b93a103fe005c10781091e2a06bc0f986991aee1b440fe86750216289c4488d0283fb301c4488bee83e7083c5f18675021628020d7c20f1e2a2a9456386991aee1b444488ab283331ab46469270829b1c241a786a9164e1bf4ab285252469005e00b8109029a51a451d8b6e829b28f45e4410983fe14446a2401783321a4451e820f004607fc084814d1a8a06bca8380170d520d3c384834b069255943309559063e50ac56f89c7229e5b3200bc20f183a2a3c62c89ed0d32454426081f310b2218417588250ec61d7400b41af841e30345e686cf035d05360848199147a083c2889685029907ce8f8810b13d906be354834b177a53c49ab414d9792541c3a186a906962d9c34c8b688213066451e820f004607fc0d78d451e2a2a2c876869f1e2a042455691da821349bc42c87ad021221843ae8763104a12d44f5801795c207cc0fe9507034e042c0a6814f02ce01c442787370ad6005a34fc20f127106be1078695033228f40118511035e5a1434f89cf09a62c4a4e7c20f169649bc43187c5139e069c94a8aec8d3f2ecca838b5a835f083cb4281ae8a2307fcb428f8683330664b76820f0cc2066410781ff15d22d820ccc6ad0a22066434f8a74833314440cc8a3d041e1ab45268a53151e2a2444886cf0c262a32529ca5328d219d40898b0094a7184c621943d18a529365dd8c0d0d9e184c5294511833228f410785110dae2aa4a4f4511a4de21643f787ad1e2a184c6068c4314822a220ccc20f0a22527ca8381991641144651e820f03fe06647c381af0a22541c33a811316c914462888aec835f293452f41998f7a3a0ca0d95e1035e006c0cc815f1f8a147c20594a094a748945de4a51a8365c44af04a4182265b5251eca51147a18645ba84fd0a0a294c52b8a6728d2290252bc4f709fa1aa4107834b155d294e354820f2d0a295c533950714a5295e1a591da94a328f45ba850509ee1404b768891152528f630c820f16ea13f428284f7147a29aca83880314a2295c557d4d90e8252c252bc803041e2abc1078ad1159249bc35588591fca5252528d68514a2295c538c6ab0aee5252535c5050c32083c53894f124de216441288030b0e29ac2b28a598d56525251eca5914792abe55794b086971a44241834b0d052dee2bb948c96eb18645b7c20f0cc12d2630c86608a2317645a58b490a21198634295550cc61984a794b69aa0e55647558b68949b541c5264b618672300a589d26f10b220945898b7b28b129ae5e2850514d52d2630d861916952c86aae85010a06293233ac6750cc219b48f84b1583f601e479a4b13a4de3c5442c955911a653c248ac10f12292c1e384974e960715fc7644af18af63ff2571c69126d52a0e2798a8295371a049d644058afa1012542c6cf297528b622e8fca92fb1a4478b416b89f205aa3a2c2ad0e89255e3098b6e920b0fa4a604785867e1e12453c7111de12296354947e8e3b229c452460182c21c721bcc50129f1086606a8218835f038c9454131a9924e7469f4023804604c410781af06f218049f18643178d18069f182b50e160cfc7889539033646621bcc023067e083c0d786a9064a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x427a01ec06301e210ca012c33b0d5615dc003801113aa09643418105007a081c01183a7004900f619d86ab066e476453b85b128ed001e2bb86ab000e1b6c34180ff007901ae08c898c807b1aac00380110dba4fb418992dd00d60cec19b803d2d260c442d88a770c7900f62bb86ab0db61a0c08280110dba4fb44ea8259063a054432381c302fe020c012d2f50059001e03585770d56275412b825906760cdc18e909d000e174401e86832a8a04148a785fb2ffe171498493b3078e0464012403d86260cec00880070ba229dca3c809b040e0c7419b909d00d627541a886e10d2237649f68647085a03f408e803d10ea047cbff81611ab636f401782fd12d636ba216c6911b22269492481c300c605fa04dd761173d001e18e833706764274008806b0aee1aac4ea82590626001cb49815f10f2453c188801b0d06514c37089a527da16c46d44007866e0cec03592dd13aa095c0038089a86e071c17080f1201d001e18e833706764274008857701361884003893924920224051843281374b74189831d067601ac4ea809b0bf61b9ca0f868f0859026e96e8313002201ac2bb86ab13aa096419d91d927da10b4370868307562632012c0c70386020c0bf401180d64b7435589d504ae0cec19b831d062617f444b802505c21254373909d06fa1a4434780c710ea1c5c1038011285e008c2e8809b286e10b224ac06b0aee1aac36d8683020a13a40af80c32b56275412c955f005a4b7438883f5062612546a68c110c7e2b4c5178d131a5206a42858f0a892b11ec10783b103fa4de48a686b510b21fbc402849509ca328231ec71103fa345c5a18c110c7e33f42078ebc89d315dc35586db0d0604144ea82592abe00b4388833b00d61234446811906ea011cb2c442d9a2e3fac61e842d1a6613a455e442d9a2e3fac61e8b43081e10b4274ccd11a6d10b65e58bdb17ea47f4602440f973e10b4bb08b56804b275496e85fd00d615dc355825906760cdc18e80b50172103c36d86832abe56ac8a780250c86070c0bf8a43232d103e4ea8897066e0c7418986e70d2213a4994840e89d30c740aa92490386018cb4b440f8d1e081c34880b9016a057c43c8029081e46ac54a809b041e13a46f58de51bb6364437589ac89d3026c34786910ca60dcc366926f09d2366a1b9caf714661c1465a409b8d1e081c34889a5013501ae96e85770d56275419d833706260564a4a815d00d6101c44b95a509de5f5c3418207002e269408e809b9b22366c57b8b9e80d71aac0ae815b142a51f44ea8159108619ec23d8577292a095c19d8337063a0c4c08e804f06ee01ac36e871106e60dd49f684db1f6a17049bc8fdf1fae3e4c7e68fb70c7a3f44222921080d715dc027811d0dce4dac308861f0bf6081c00b89a500d6460404d80051d9e2d3446b81cd2d5e1d7a5a6c0e70392136c7da8b4c80d7305c1be82e1260261b4078806b0ac2539c26d8da51c9a39cc9d3899a942b056c3558577292a05644ea825706760cdc18e831309e25f5c34186e10db6081c9f690770c8e047484f837d00c62f842198017134a36446cf8da1000a2e7c20e8a14a13f047437080ed1dd63c640738433002e26946c88d951aa600141198ecea13b4b9cb364b9f967210b45cf45f7848217da849c39f216d139e31686eb23b20fd42734a4b8ae21a3c18f834b04a65084153831b3042292c8a78b7a99771a8c65d43bb8c4e15c458e8253077609dcb424ca38362328a83fc68d0e1a50c2822c357208a52fa256c4fb021e131425690198f5a1fbc80c50758fde1eb4520c503148141c63178613035d40fe18e81bca0330bc43399734a0130ca4a0d4d4b841e352a7fec10b2dfe24427fdd48322c93fce1078f14994b32946174faf8bc63eba7f2c9a914453f2e5c882cb16553ebe242848709061a0433f86910ede55c40e7849d0d86471c36e86df02a2074c76580b71f5e0e8c207860d07565aca7dfd0ad213e3ac485191b521113ebe32b826f242a0ccc14b464d8c9a0d3c9c680c69eff5fa4296855a9ef71854b784f79a406333cbad840e9edf080c100802c9ec71a9418a4f21aaf2019a519cca714653c7e069806c9e2f0afcb6687fe9e1f0a74ad74bb58b4208bc59e4aeb82fe03f401e4a7594ea2bac5da81f516bd2f5632981a916a127764ee81a92a4630b22efc5df25b52de65bc971f17a93a6e09f81411d353c1e10786951aed3c1631096912d012a1627b8a849de31a2c0fa95b29d931c449ad4ebd8d1656ca288c85910ae20148a98510886b033c9a5421fa9ca087c21a4ea5823a3e3a73dc74d0f9212bc2228ea52b8939de73b90f693873b2477889c29cef43d480e84a7203139d673d8f051cea089c75e84ab1ced39d675484ab1ce93c168388233045a3fea780d5712b5a59a432c4e97828e4f9c0a08f789ce73fcc78f8bdd1d2e05147394bdd9e3e2f747304ef18596272a774cb7d0596307a764c2cb13c11c8e1c787229cf73b242558fff201239ea770c4bf16453b36b5487df0a4e2c9a753cea7213a43cc1198ee89d4f3a9c766823720fd3b565918ec1aa22308a753c23504723a9a74ac0c525f12db661c817e91fb23f45b68e950276051c73d822f1ced3a5674a8ec1045e3b525b6cb6d0276051c7434ed3aabe103a12dc25b02bd3b2675e90809d671a94acc4eab80a2015c76e4e998892) (q (ReplayFast.packedGroup 6 0x430c21d80c915ce42cc076904315263ea40a18163273248ba573c38d05420a6c50a90cb21621f94151872b083239fc162884e952706cc861843b01922e54546c061016a2b9c9174a438366430c21d80b5151a1f943f1872b24b22a4c85980e301da03a479c90431d7610749d48a43245d2b9e9688e8c95270a7c85e8a931e720f3c54a8abf87a23aea54ad2371cfd2a4e16180df01c23aec82183cf219228e40dd93531d1a4e6c7d44a8d8366430c0648463083a3ce407194d7216520560d990c3218e10ec40a8f3901be038c07090b3142a3aec82181b321860324519ca3328e63a32519c0510fca1f8439580b10006019a50ac1b329ae430a40ac1b32186431c21d80c900e251cc80580530316207c3a387e1102a118c20c841d218245dc26e851b0952265e1e690c48a971cc43f594d684133aec0188051216601c40d990c30876032420e880708c609843f090b104120c6485e44479f520f4e4cb90c08367032407280eb1e723aec0188a3300ce03bc8218a15088e432c07580f1216603240d983d30a95265e0b080fd2b9d152e3958ebb00a247cc296860321624d2c2768d1088e7455c85843d3871a1cbc3d4872924b2111c86580eb1d7603bc82180e51e7203c485983d508ee11cc51c82a321621344926816106a2265a0d9d0c103660b1e1e590be836706cc86287270f92111c86580eb1d7601440728f3900e203bc82180f1216610fc46197732956129c2ce90bd272e431a0d9c0ef2086111c8658a8d0192118407890b301ca3ce40758ebb146612d40d98fa907a6152a0d9c72d0ee61ca492c872700a237bc6f981632b864fcc9d490fb036a06cc268906f04ba13f416390b122ae4b8407a90c0951b061c0c290c724b642f22a5d0bf1466111c86580eb1d760144077904301ca3ce407890b3016a2a3421f8d112182152c2874a8d8e4e01c4a5590bd24b6431c73d8a57a5a2402a519c0eb1d7603bc82180b51465294e7468143257e3ea2525d22f14673a340a18a32888f03c485982a101d63aec02880e51e7200c403880ef208603241e590bf088e0f7c86293b50e4e285440f4a439d1a28ce9688fa8942b060c4e9d473201527363f09618938f36a437349c183e257ea35cc68d0d7126f6333906293735cc4b0149a98d522d64b5446b98e0e4182139c2cb03ea1b5c42c88630f2e1eb435c82729273083cad3491ba9f60564a22445b8b8e172c22d92ec911b067c89c485d82864b523c5c20705be422a35cd79505ea0bac16587c50f165f4494a823f0286061435c84fb2599209e9ff8917266d205e4ee92808f6f3ddc768932c8ebf52ac9b74739849e00b2382cb1d149519be0d687c50ed60d74afc96888cb3501c96346458dba0c9c0439801209918f634492188bfb41cc1d3950c8bf741cc10a42f385e65b943d9858d09d31fcc33744958c3a1a2c38d44938d161b3c4188671234110ce25f8816885b1eb44029626881f034c90f43759cea3bb21b9c4f52f2656c219dc4ed1cdd0cc62278bf6865f1a1c5d9411f923627047ce409b89ba14a2047c00704dd020e051845d0ac100465bf8b56800f004418e89d504b2001c19d80830d1e15c430f86e70e16023c33f809b151a4a74011409d94a613c204dc083074a275412c80070022020c2b8831d0c3e1a3c373870b18b60cec0118ccf0136057c7bc935481370cdc18e809b06ea4faa047c31d18b60cdc81f8a5681070044107831d000e0cec19b83130bce081c01186210106379c84b936b2bee1c2c0de820f0cfe19f454685290b5e42b2041c0110676081c01186210626001c2f3820f063a275412c8c5b04ae0cdc041936b2bee1c2ca39830906223fa49e283750cfa1a4c54686b10a522164402808f0036055407e8653013a2bec74289a9137102765a884ff0bce462c51295ad2292136c04e408f951a2d4431082070bce023c0af80c31e0619641fa89c72c2e010457d409da2560dca047c5e7013a0ec4047914909b62bacaa0409d872e00b2041c0110046083c18e89d504b2001c62d825706760cdc36d86771c5237f484e83110552020c3db877f2b6e3c3c249962d1c29020e10783371c5219e433d862113aa095c1a8832f066206340c286e903e639246e7969314a6070c38b4011800e0cec18980110d1e0b3c2f3803d840e379c012c40f0e71004618e89d504b2001c62d833b066e0c4c008903f28e619f4354803d0dce57dc9e28375004a056429488212d7e020a04dc593040902261d9909281070b3c2f382072036434c85682270e71009604482cf0bce081c04196810a5220848358025215902260448205009200fc1da84db1f6a269442e4089875257ec26d8fb5134a04741f4885c81072afc7f582cf0bce081cac78d3715261c6c4228827103226f42078cd113a500f619b8007063a275412c8c5b002240fc354867f28e6095c19d83130dba187c2fe8621213a020c044803d09e240d4bd985308113081c2f382cf213a026c278851f018e07241be806330da0224517840f2c55026e10385e7059e057c43c801b013a02242078fa52da64de2044c20714922ce45738af5162a2c2a041c33706260564044803d840e179c1678d370a5220845b290ac804b2f544e64011866e4faa003c9d504ae0cec19b831d0626004400380250dc21a4436d868f27da427410386450c8e008c01e837d2492) (ReplayFast.packedGroup 6 0x9ec0b08f39002a606c75d8031216609fc837897926824a64a7a427f84f6058479c801530363aec01890b301a201341f28a950e524964268807b21620974955427b802a606c75d827b21920f9486291a7028e3ea407d97c684f70054c0d90b31e7201c423081b32086005475d8b93006253d413d8731269a0f343f58d1129ae14d40e681810326246414f90bc84f73aec0d99043041343148d3814725623ea20ddc0d11dca01f20a7c759029d06ce00a81b31d7606ec805813725ca3ea20ddc1b31d7606ec7d4814507ce43120ddc1b31d76005403741b380c2068c0a490c502863ea474680e381f6500206fc4ab10c9005613f90c501be3aec1048f3901c2410c0a481b32186150407190b300a2005405a8df1037642fc21c827b21960a84978883317f21f848058003006600d4a558fa920de42f407d830525ea458c27581d884f706cc86181bb217e10e41048f3904fe431406f8ebb01c2410c0a480e3216600546f882a3276a3c7c0019237071a09ec85e438d80a252ac4e642a38366430c0dd90bf0872082479c827f218a0384821854101c6152c859427b81721beca93938709d616b20ddc27f218a037c75d82091e720384821814901c642cc00a8385274616741e790c9147206ec397883504f508261c680b9002a02dc15190431f4e42cc06f8ebb0366430c1e9922f29d61cc412e826504c21fac83790b125d20134af194192196165c3018209083f10dc860438d802a06cc1c690c287a7037c75d827f218a469c0a38fa9016a4b42151c0df1d7600c413f90c5002a06cc8618541276a1ca439892590fd60e340d990c3019202d49d4807d08c63ea421b83d281bf037c14dc3d1217d037e06f8f39002a06cc861838d0366430c21c80e72086037c79c827f218a005405a91430fca1f8c92587d724b24ea47d4829b00120ef42558a568537037c79c80e720864ea47d480c9016a01f414d816109ba21e213fc3e704fe3ce41e690bf002a3aec151841f208606cc861843901923b9405c80b71f4e153401880c900fa05840e78cc92691107e05c8015016e0f3485f827f0546410c7d390b31d763ce420f872b07ca2a5220fc01504fe3ce40d990c3083e02e405b83cd217e0a8c8218fa72166141c3f2842126920f9451c91c11646256c5a144218366430c1e690bf0872535a151cf391d7600c40d990c30872032440a87370fb21f941518463071b106420e82c5af824302151c1b3218614d48d984dd0536107427690c08537032405a93a900fa3a4c223427f802a037c07180e11d7642cc13f829b03760f94864429b8366430c00a83cd217e037c070904301c642cc21c80c901721c9c39787310faa1ea43f584670a6a0f948648a39231242f415c86e90df6432c8bc864084ff410c5298eba84f7083c2ee42098366430c06492e3152900561048015217e06cc86190c70a6e265a00ac0b5016e02e40d990c3218e14ec8218f191e72039c75d803101da42cc29b90c504f6430413f8419002a432c1c395670542104414d88d107ca48da14dd0b304ba0994130807920de42c402681e52bc622842cb8a39148d09fe13d90c1016a02dc05c81b3218614ec8218f191e7201c40738ebb00a203b4859843b04fe0974132826120de42c48ab9419219617a415093712c0a144c9c287e884ff02d405b80b90366430c29d90431e323ce40738ebb08760324772884e84f706cc861853b208603b485980b5016e02e478c8f3901ce3aec21d8383083a09ec9e387370e66492c3e388c30a120fe213dc1b32186107406480b704ba0994130906f216250642f483fb0f8e47aa104c1b32186431c21d838d217e09ec79c84212086039c0768ebb216600c413f90c1083a082440382c526f509fe0738ebb006203b4859827f0366430c21d80c9002a118c9bd87e312f24964427825d04c211ca00ac0ed2166039c75d80710366430c21d80c9017202d420c82a321620e1cab3829b082217a400a87932ac2617c805401584c20a6c1c38057048a522c0eb801520de343c245851d086a062c080900a8a3b492c39583bd152a12bc9ee92b12015108603880570366430c95e84211d7603a4859829f053642f418c90b0854710641c382a28843061c13f862d0366430c21d80c9017237bc6f988150fca203c2318419083a107c21090c1070e559c15184dd054a14745d4851a902b01840d180b5102909fe865827f216603a475d80ed208606cc86180b523721f9440ac72b1495196e26e956684ff01c402b81b3218610ec06482a125e21f8440f818b13a509ee1c690bf218e09fc86390c100ea038482180e32166015c0d990c304f642c414d92bc84f7011c07180df0366430c05b865b0df209eca0c95e30b2e29da37ccebb12f25854837465b8366430c21d80c9172909fe07190b30366430c21d94d701c2410c06f8ebb0366430c06487e5249628cc07190b301be3aec0d990c3017237c414f82a1053642f486590b10c0610ac20894110702557c13f88550df2167432d438da18e205452190c1071a285479c80e321660a8414d90cb216210ac1514a15a18e06cc861843b15261cdc39d872b0fd6285485980ed01d2410c75d922f151a050c7d44a93a18e205452190c1071a2a4c75d80e901ce42cc82182a10536432c85882a3083256f49d4906f1f5203f40f293c89527290c86080ab0366))) (q (ReplayFast.packedGroup 6 0x6349ae90bc80db0f8451c8af907960b9c85f806d1e710156132823505421cd2020c0131f5203dc0098fa9006e025402a80411d7610d4917887108321ca412e8749022a123c03e80d9041a165c1f9407d80263ea401b809500fa010475d922f0e521d2408a848f10e2097421a84192d9e0364026820d0b2a04b48598261255642c2096c61f002a5ca206cc25d00ee005409694b72afd01061e890c3217e010402a90c500fa0e1c0c8918d208501f602a90c301a2004c7d48037012a430420e807d0e6e1d2c08a809500263ea401b90c3218a430420e84351d76034403e873b0fd610dc23184b7216a0a6a02ad0c300263ea401b809507ce3aec02a90c1083a10d202ac3e71d76430c068801300ee02541e690bf1e421c9c3a680552086084c86395c513a5015686180d900aa431c29a850e81ef03dc4e941918872004c7d4803703761074860841901a202542a092570fce1dcc0da8187071904b675d906f012a42cc4bc8c7e81b3004c7d481630a760152067c16102c648a479c40ab812a0ad416090b3217a0364989406d889614d400a80ab208615540c79337053201b40c68347217901b686280710896004c00a806d0196033c75d90b301463f1c1c3852d23e61094a2c8715225101b6253844500ae01b440840ab80e2111402b80131f52025400a8187019a058c90f81b505321dc491c8751032e402c257961c80db13742964013888e4314009809500da42fc05590c324523ce409690c105163aec18281b2825b02ac86183e31d76004c9148f3900da42fc0258095245e1cb4400812d091e58d2096c447218a004c0c88535012a5ea4266900b094e03ecad290c6815701b485f8013012a005405587e50e5606dc860812d1e7248bc146412d8856219a055c06d217e02ac1c28447218a10e4230804b0026064429a809505163aec06b8473025a118c79c90c1083248bc1db872d07e620042cb8017099e129c1c643858026302a096c1910a6a035c239812d08c506de22390c524960c1446140ab802600541c28029070e0e7486094051e7210740db80ab1d750e1624790bf0026025400a80ab1d760e143f2872b245e3ce41d18866870b035c22390c50872064429a847308c63ce420c83d28157123c85f8447218a10e40c88535012a0c1426683e910960ea43fe90c90f9202ac1e0406d957e01b4162c3cb218501b60368f39006203f41c281910a6a02540db8419083a430422991772d9e2fe400a843b087a431c86585230c8e0f220dbc095245e1cc43f580cb0026064429a8463087610dc86395a5218101b600980952452430c1e88ebb01ae11cc3f2872b036e01b48379251058911ce00992292186005443381910a6a035c0bc42098856430421b809507a20f3c75d90c901ae05e43f287e10e56207c036829904122e4a223c4a3023a004e00981751e71107e1f18eba858b0f3c51c4179883210ac20f8462802706440b0853500263aec0b8904302f2430c02ac0cb012a48bc162872d218e1dcc02a417982e2410c0098ebb032205e41ef90c482f3032c0b08535012a005491787290e5a49643b981b51172061486390bd089e45746aa90b109a242ca037c72b245d004e0bc83e321860644223801507ce43140b08535012a0f4485f8439002601bc80540138306257425580130ed9111e06880a0886b48bc06593c2884350ec55e412d883a3ce2009c7c90e9a0ef4009812c858b036c04a8031245e1ca492c807d294e10641624009a1920ee475d809524961cac917806700da3ce40048a3915f221548bc82b524f106460c88a34841349e457c41918322128c86282092186123c04a83a307320fa41e78ebb217e0f4c79c88732086150418289fe87a7025491787310fd60f4c25384ab218e402c95890432286107419d90c087a70254917872d100206cc26690c10a6e0e3619d90c684ff10ec29b8bf88323128c86282092186025400a83a9071a0f4413f8191078e0f4c2a085372086431c0ca81d32b224d1c353931c87a727f450f4191a192431404a903716ba064406190c725a212a4805427fa30a464413f8b5d17c90e3625190c5012a42fc5038305894e12ac86392bf20150a369728eba85170054972427f812a14a450b90c684130e8c00a8209089611e2104c3e31d760e8c00a83cb217e128c862848f21820824863827b889e11e2104c383012a129c47181b3208621cc79c41cd895606cec08922e8323280c055c5d3141102560d9904301563aec104809507be430a0bcd1ff208502ae04a80a187c6430a04ac30504f606cc82180151be207340c8838d1d76025400a83050366410c0e68191039605e405080ab0e220d446f8827b071a0974aed828d051642cc4bc92d30df1064613d921d0366410c0c8900b060a3aec8d381391f52134c08e4179839a0c1413d81b3208600546f881c1071a3aec0bc8095a41202547d4801b027204d480541799be200540d9904304f60c140e681c1071a3aec06b871106a205e485f843900ae0a34aed906f05020a2c13f438da7ca55dc39041cd8366410c00a8305031e0732182c27b036605cc821427fa16625e490790b082f309ec90e8ebb04f606cc82180151be205e47d48147132d05e64398179241210c4aed81911f42469a13dd47304fe09ea151d24b275d09fe0d99043276e0c2213dc1b320860054c0d8ebb0412) (q (ReplayFast.packedGroup 6 0x2545b2820705be02845db8b6700810286032807d2a0d02563a98af280fb083c032406f85be32942588b3680cb0b7c7778207004a010618a907c807719b443f40378e16581a00ac015006e3bfc11990ae806f08e411a8eb4802b43f476d82372119004e05b82b53025002601d90c10012410c00a83cb2186004c20c8036802702540208ebb00263ea401980150796430c06b80670e621fac01d8f29218101061e88015a8e642fc0049043002a402c032806f095e12ac86390c5269a058490e8f3907da0102037d00b0076430485f88c300263ea404a87cf235204ba032d00b217e00ec86080131f52025475d803300ca01f446140659d76019480590bf095e12ac86390c500263ea4019803b218242fc21f809500de430c06b92e300cd01be85f8009208600ec8608095232a028426e842f1d263ce403787d881430024821854d002a09ea03ec7cf0fa646a4398891d2c3901968058065218642fc03e8f39083e00ec860809507be0734862407d80ca430c004904302e648a2032c419007643040049043006f107479c804722d1002600490bf00ca01f479c8037218614ec0c3803b218201d40098fa9002a0f341e890c51d76014404c820901410026032807d1e7200dc861853b01b6061c01d90c1012a00541c18009218a129c93f87cf24961dcc3f280ab271d0026032807d1e7200dc861853b01b6061c04a801507ce0f9400487710fca02ac0da40a182c25012032c0650142065c20f803b218200dc220818700263ea404a801500a200cc06980670e4e1cb43e487c701ea1dcc14c81b5018e114422690cb217e0e0c46197730a1218c41fe40a1806e004c7d4809520160f8c75d803301a6019c3938e7b058d0266019806da76a497c9ac40658026033c7d440378076430401b843f086e0b1485f4037806e432c04c90bd030a01b486290c70076430403a80131f5200540508ebb0066034c03280d08143431c01b90cb002a026485e80a1019a02bc032c0650549033602b829a8143036c05040afa18e00dc865845d013242f40c2806d218a00ec8608075012a005440f876d0336031c15a90b306a606e42a080a0806f026485e818500da431401d90c100ea004c7d482ad015e3ce401b80cd00fa107c068c05101a102be04c90bd055a061403690c50076430403a80131f5202bc75d80510066034c068d20b276902be04c90bd055a01b486283d1217e015c05081850076430403a8095002a036c2a08e79243e1fac055c16102f2501204cc099083e034c0098fa90066431c0d080150132113c7bb90b100da43149da872924b202ac79c816300f6134412e90b305664f5a055c7270f1a068400a844f1eee42c401d8d071b620cc412e95290532091a04cc06d218a004c7d480952186150404c8ebb00662fe204cc06d218a430c00a90c71b62432c1e890bf007643041c1809907d2432204cd48924961f9492b406d80da431a03ec0131f52058c020406d807643041e690bf070610fc02b80131f52025400a83df07ce0f948618ebb2192036c019806700121c9c3e483bf22f236c485e818530ce42c4032c19b1da100ee01d80131f5202540328f39079a42fc03690c3008203440b1904307ce3aec79087272566402c73d8213218d01b61ef803a80cb0e1c01d80131f52025400a842b008e025c0b080651d7600cc1ef90c301ae019c394874900fa0edc247806c80fb00ec1f280150856537cacf80af013201f401d83e507be430c03283cd217e3aec06b8009108e10e48648047002a10ac04b845508ae431c0ab90cb22f21724b8d85bd0bd218e204cc03b07ca005421594df2b3e02bc023809702ae55a203ec03b07ca0f7c8618065079a42fc75d80d700121f9421c92fc80db03dc08a406587ce00ee0368f390076431c22a81e0807700ec861806d1e72431404a8537013201940b99043030e036c0da92610eed01960368f3907ea00ec861807d00c902660368f3907ea00ec861806502c201f621593e480cb3aec06b8064807701b479c83f5002a37c4225842700fa431c01d816127ca025cafa8ebb00ca007c06a80d3082242cc821862306de0a242ac81d0807702640368f390076054c914403b802a01b479c9239245202646f8801500da3ce403e90c7084e112c1fa817302ae410c0c38387082200ec75d80d300c900ee2f48299007640a4016825d049a075c73490b1048a2ddc055409980da3ce4225956880fb109c276819b06761c64444801f0afa05dc04c86232842153c593926680db004c7d4806d2086058c03e80412fea431a036c0d907ea01b486384ed232a0fd406c806d218e13b475d90c5025a42fc22a80cb218601040b088b123260644805412d87ea036403690c7002a1c5c22a863b043601040b0825726c2209a06cc3d107c642fc862809521860104068816101b2402c0c89595218e14dc0964191895610e404a80151be214d409690c709da1c5c2a995a5053200a475c8e6f233a06249b58317217904b621c8e7b25750366458919b2896463a03ec3f500da004c7d4816307c60102036cebb0196019686290c100263ea475d8033012a019413f90c280cb00542258065084a11e2032c425218a004c7d48ebb0066025403680650e4e1d3440688e7201614d48628ebb0a5a137428380131f5200cc04a801507c243241e590bf1a22129c71f851b2196) (ReplayFast.packedGroup 6 0x2bccaa4889116561acc4dd4453937607140d1870905e2077c57f8b23088e2d0c8a888630f8a0d5c19486a916261934ab294af0615111e26c918486e7399c5b942f1888e0bc42298b430e1a0dcc1769791166d0dce386868d1af10bc657982f1162e111c4dd8b090a0258cc1b98b2288a7077c94f4447888e0bc458b868d0e1a516c4dd8af3064a561422991711611114e08785010c790c96313943085e3111c35282f1064a111ca2d8b3f0d9e1a943b785d115e62cdcac2856908a62c242308483165613dca144461a8b62cfc59b85692b0a1a943b785d109aa1c3419386911fde3e1408381172a6a20f443e94312aae3a2c59e94851689114e3868f1a888f077c18a432583be2b9457983150d4a1dbc2e88325166e2d945a58447161256a4083946d16561b4427b8c94888f1c3434888c6864b1a94178c5e50edd077e0f98af303be2c5c12ac1c702b20cdc4ea8007154e50dcbd58255178e4f5c78682e083e726ec189816683bf0b9c24794cb03be3f4c52341dfa9222c8c17881df0e220c940f98b3f041e2e24584935b29622cda0f9c71106262d0c0f98b370d1e187caa241f385e2083c22396db03e62d14a1a8b08888f083c3a941f3841e1c4419182a52db6458433c8b4503e63c5427a8b2a85e31b5c1788b372b0a2d2c4428a7f16862c5c21ed7dd13750bc63088ebe85cf0c4c5a141df8d9a1b445a281df165505be0b38a47034e05bc1788b17087a0b9c5238b2b168a2c8c28a8f0a887b1354448938b1656141c78542f1948e069c59185032a421fd43b5816882df291c0d3835102ce2ccc0e7816f162e04742628f8f2c723d8c35f84ad168a099e49e8b2282df291c59981a702de0bd43d987692c7905be0b7835d0f821d8cb1e416f83e20b0c0b78ae50d16578459f86cf268656141d7894882df13fc132826702dd059e5238b4315e6042c107843d15fe069c0b38b3309fe132435a86752ede3e04431861104ce07c4572831f0cdd059e5a1816710b249bc35895491689059e57f8a4715e62d0c3b187ad05ea0bc40f88667002e1ac4ba0841910c61f141ae829f0ef6059a220c3af008110f65a18a4715e611045a2841f10b21d8c21e810b09fe5db2220cb43148e083ca9c8507103610f65998a4716862c8c26094910e22083c3578af310b2042c3d687ef05ea548418e81f1162e008c951935b16ca2cda084c1091129107e107926e82bf57f40af4411868e506a206c61529fd0f4e38386a115910b8e36f82e287835d0ca3b43bb82120eea1d9cbaf16890e364e189ba870b0d1c638437397ae19b4b7d43319f861b047ed431783f20b2c469956c860b32ac48d891485cf5f34a3642c78e3a3dca162d641092d0b0656d811f13610aee2348a2e856b05cca82429989ae0a6468942b38d524e4214cc2b3096a135c14c8cef09e65af214cc1a30532134c26b82b303620ad415d8c35268a030c7f342bb83522b4a15ac299056606c40d484d715a6135c269808f0da25c1461242b389a6135c69442a58646076a14cc29909ae28ba14cc2990752288a14dc3af03fd0a6625a8a070d32083c3578859104a0a6400394c914550a664f084b5140e1a6410786af10c61f142c189d705320e8cac94299aa0e272c34c8ae103e22944a588a2a851b001c18a8a5e85175d1c1a48fe9020626a2144c70b1cd509fe19096a304dd09eea03933c84af0c7ca4242458ade3b641068b108437044c31e4213842611042249130842744bc2219136841b01342cd42098456394a0fbcf351e7e08a472e41e18d36418a0ebc50503a3187438d41cd84aa5d320ddd17912cd06e611493f6836f2bdc59d8ba103ea301a0dac025212d06ce281953a81230c7c14b94c501221ce20c8c24b0bf905e632381d482ef1a2c7624163aa2a582a06dc69d0a1a11f425b86cd0d125b4402d8ad710de505c92a818501b61fec21e82ad309a12ca0a9c4ef229d04be8038233203d04b610786b0822b0e940ff41098ae20a9c1008203305e103401640f7866e0ecc1cf915a813b02740ac80f6813b2fa404e8bd9097256c442c87ef14da54844eb40f797d202745ec84b906e62fca04ec3a3179202745fe84fd01ee005c0f8820f0752042460140f781ee0ea460140f787462f2404e8bfd09fa1a4419c80f7064a2fa425e81152f1a304a08ac20f0b061c2c011820703b607c44ab8c0c81ef2fa45db809d17fa275c0d888e12f6903d660680df841e52c204ec86b01be2fcc07a82bb01ee304ca1c885722a6216441d86cd041e0e8c07a81ff01be2fcc5e48c09022a194404e82012c5205646ac8a6c813b037c5f980f701ea187c2418571013a10341d181ff009a456208ac11523b250cca768c0c822b01341fa8f7b181a103438a81e522b103de06f889117e503d660180df17e603d44488c1281eb083c06f8bf307462f24b7185650ace296460440df8746037c6098bc909ee50e416b8be881bf0e8c5e484f70da21a44384954919ea1844a18962881b32d9c5794043808603f40ba811a81a3126c99c823723d9033e06a948b006a4bda066c08d052502be773822d21dd02ae9228ee6814307c49c44095865251da03ed475105a1ed4177866d192901be57781f7169d0196842908101be3ffa020c20700822e74601831500dd010603e806516ca01045aa8095303a216204ac6b10d322e1a020c06500fa)))) (q (q (ReplayFast.packedGroup 6 0x2dac1b684710dca136491585250e121b8c16083a31122072c48b80e1177a596c1ff83490fbe0c442ff804e81e711c438480b70dc61c8c37282c1074614d416785e7029a4de47ee8fd51f92015c21c83152ba20d7c1b693e31f763f3c7cb811f0486158c59383e701e5090e20c921d085639c47ec80d700ea1d7a0a6c6e30dca0c9c4da8040823f11c405b86e305820e8c580870911222c340a6833f177a459a05bc47105821c2408f80b726be57743148b0100820cfc58640b7823e11c438480b70a4a0b3c2f387010ac24adc71040b788e2047c12182c1077a02dc3708709059e179c4e38e21062a0cfc0e482f11b9e0df4103986d1bce35c40a18fe4877b1c2406382cf0bce388418a9539067e4f8c2a693fa85831c2429395cb160d090e23887090ac6156c29297f70bce40da08fc3a308e21c2444885350d1a264426c8b6b24565a8c39195dd20d214943148b0105821a0cb4e83e925ea10c41d3852303d6536c121811f029a4f2a121c207114e090a160c68d0746224434081051e49090e800814b26f2133a08fc3e90c52081c356841912420ef408f8999099e090c56e84bb05810ef6103814b071a3f941de908286873bb41a1837509961ff43e488c31251090e1218fab1f463f5c7368437102515f62678e970afa04ec89e44cf9cbe398c119822d1f350ef61a18eed06ea10fc1c183bd1d821f3c40084cf0afb3a5c816457b95fa29140d68b308acb2bec0a545598bca47022aac2cb1731154e9ba89108a9f2e641658c2c8a973a744438ff88a771ed4bdf40198ae200645e695ad0cb114b6b418d208a471a342f296a30d060edc3108580856b0ad40b993fe8a3b159c568451b8d4631ea289c4d90e1a17943618f63230d13a619381da89a3199c09640f78bd203dc4eb8a1b0d2a288c2b48325a66a052a07bc6ad0a6a1ba407b871309d213443478325139503de4eb84e909a220144e580f714264a5c50340f782b203dc4d194ef13d513a634a820f2d15134636786850c2e211427e85351236134451183af13d513461078a26899b26e4be844c78a06044c0fc82f50eaa13a43d94493885a275a21ecaaf0e0910b60fc814a8717184c78343738c3213f46684331904a07e446c42e792f2052a121cef3205604e419841f389aa1a840ee85271f0614943868373029b02dc1a6814d161905be26c8bf082cf02840b3414b824602840f9412382de0286050814b0e0e1a3419081df02465adc133810715e60d240ac83010fbe10f4120862d0dce124c47c8b3e8297077c09196b704ce041c5798b43041e056421e86748143048c5a280a102962d0cb1d81df2d6e3fca0a5cb4503be2ccc18982e715fd02865a286cd03be048cb5b8267020e2bcc34580a12c6609bc422871b10b2472c20f82f5168607c42f295fa8143048c58e8b3f1292189c5a286cd03be0c84b5b8267020e2bcc3458f0710a221a438d8b43107e454c8e5948505ea028459e412384ce041c57981df16660c84121812320c247dc3468b1712365b9c5a1412383be048c0a58b430d722d1457f8b3305cf26ec77081df166626ec0d88267020e2bcc0ef8b3302b22cac279850b28ba10b440c414b95e62bfc133810703be2ccc356871313760c5426481b113f20ca410786a917fe052a091c1df04860c84091870b16862d141738b1723ae50e442c87ef098d0b9e0ef82430642048c5a182671666045c08c89bb099205644ea808f1656093c540950c84cf134413384cd0a26146cb1d8b2316120c84579868b05ce013410581e506020c6c0ac8b450652319c59542e789a20e2c01182e68717134413384cd0a26146cb1d8b2303be5adc190869115e61a2c5998aff0716076c59f86cf17f62d0c9ec8159137616bcbf5438b86421a44322851d00be011c85b898d07164bd4ba38c6880bf1b7402f96588a3b093c0e682e52989146e1908b1f07420ed485b824f04020734a6289d50c8a0b92289cb2303be2ccc26684d12c665adc579868b24ee1b44bef44d18746099a266c167062605be57f89bb148e05bc579443dac762524b198895167d099e57982671686077c58b891b0879131e0ac95d31655099e18981df098e2d1458b8af316662bfc2668a47035a044c13344cd95e62bfc2638b45162e077c59989bb021e13140d88c1924ed131e58b8af303be2ccc350870706262bfc25689ba82cf059c4dd42b5831e0ad2067c233019d10d60188434819b0c9c06644b3800e4712258c50109310c2633e830889371a448d742f18e220bc224bc0072df911ce2bd946688c715bc2ef4461813a30421b5c36b2cc51166366872488a7071c51643098cf21d92178c0b51389077e4dd8af305e2291c0ef8aff02df042c0b742f185e2114c5a28309162e118c5a18eb3164612d434e847d08c21fb48a987f702b22cac28a91dd09660ca409284592e025d1a230c46316860bc41848b1713763acc591847d096a118424b446393760c2458b8461041e131c591847d2b6911860878af2861311845a1869109a60c245958483074651641d583a92c76045c59b88032aae2cf2230c2f117450c265918453168a120428a82f108a62d144dd84c1041e24e47aa8329024a0c3418483210d5640ba229c2f10e1222445958453088e2c8c5a184810d0a118458b975309a6141c2b1847708e22c248b6814d167d118617884471686) (q (ReplayFast.packedGroup 6 0x1d403888751e5a04d42948f271ed2285c09e92e51cb101b60ac800d024e01b43de8b1d081201240f3412788261ef42e98b1d280502a628a894c8133118c4c2400d82b2003404681550132029e44582a6813325dc04989310f3a01d4039898b12d2185432f400d812600340ac806d8f5610541c99746801b00343838087011a05440aa817911ea6084a0d400f810e0234049815902a2055412995e102f2174c4458bb0801b05cc0ba8093064e1a3427486e7001a135c036400d85020034007806d92361e6a007d4592e35003603a8073209e437c3cd891b0a7e516449684f712c1000e0b080a500ea01cc29a870d00060c9cb51800d050201b40ba81731f66413c00790df0ac602641f18ec6801f0c9c386800e80db516c346870d22e25c6ca2d868d0e1a45c47fa870d064e5a8c03681bf242e51b4322406d8e1a13642af400d8d1a1c34a2d917100e201cc00693a52d9e3d1c03684ed1e9a51cc79184af12b101b6b8d93a4801b0c9c386800d001f1354322400d80da01d403883272d4609e47a8870d04ba3d9c0078f690abe156c426938b037e3bac7b6800d1ec2129c18c87571ebd003604f800d00ea01c422683d511ae3dac8db8f3c801f01c403a806d064e5a8c13e8f3304f23d4412e870d06323d7c0078f61029601d40388233046a39641ee8f6a801f066c03880751ece14d40b0800f1e7a05540538f2d1132158c3d388d7046603ac72c40a7813e02a405280a700ea01c40b89213000a3c9c09d93ba801f14d40b0807500e2089c00787a71e59003e0cd800f001a01d403881c51da210a47b6406d864e516c346870d22e20564bc38cf9219a1912001c5a109b21894326879b00064e4c0e2812709b24e4c0e2870d20d2156c26c807500e201cca6f97c1000a3d9c7a4849100da224c09d985f1e4d01b637283a907560e6418c86430c55000e32686250e1a11dc0018551024e01b4b5793f080db19343cd86251262140437285a280071364386853502c2157c32c817507c6000c19d839527725d1a001c003014a01d40388f671e5a01b472c465989b21b940bf902928c2006c386855f033604d473988a28c8f1bac4c946258e1a1a3432686250c8d1936386868d2ac5191e46389808b475a8c489879b0e1a23b42d1892709ee056449b46458d1a5a8c8b8879b1282140449845a38c424d6c49f85a31275180e18e8ec88b4701c403994570f2a47922d0c313131d0b1e4c2807100e60b1c2d08f371e7657c42cf8f40858f2614322807100e63d3caf882c68b4301c42d085a31eca180c7a3464580ea01c49ca8f3c8c8313fc27e88b28c7716c4a57463983ea236a242c6810906121458246338b061ab402046318c4601022ffc6ad041e541c23045df97b612ec5f545dda85a0a422ebd2b5052d174e01586230afe174a0f3c6230416079c2e9c2510b5916f61a486fe8b5b1824962860c8b372d945ce4599934a3e3a1ded00d1d360ef22cbd0e321fe0d4c82b45958d2e1ac442c885f0f5a20bc97f82ee8a47299c13744cb8ace17543ae44c9ac1e0e94b97437fa5420dfa25ecd990dcd12e651485d514450826464976683ef07dc1048e5104623cba104c2370411111e0e589d6886312ec25f8caa8857047490e91ff15d50ffe0fa81f917390ef674381491fed0e2e0fc85d51d410d7e2ea95fe85e7166410340e18a0207e430c82f280df03840378be281c307e407042c1a43a4b3c14b4243abfa52920e5c1f9144503ce7b1876e81c307d45c140df97360ea406f8a230982337206fc0f317360e8c07082430da2037c10781cb09821a6418389e8839703cc5cd83a301be083c5a48c5281e703cc4fe411f8d520c7c1a497852dae066c2eb86fe81e7184c36780df041e52446bb40e181e61ab47da88911416047c07089e30c2a037c7f940f3896a03ca0a6c1592f8d047e25a89f501e7056455640e181c20e8c3568fb51122282c0a686cf01be0e2a070c3a313e9037e06f815901e5037e08f82c1039613dc25a80e101e61b5c1af84c118a6200c06f8c510d2a4fa462c435f841e27a44f286992961047e1d1811e8583047c1d1811f0752072c27b8c728397072c070923301be090e66584c11421072e08f83a9198e1304507411f8c6613dc27a811f188905f6745935e823f05344fa80e1041e047c27a92332961047e649869901bd03ce08f80f302fa130434c81cb01be26820e5c4f90982284a0bec0f302fa13e4666417d823e298cc1a8a3e823f03cc08f817d03962a8c55284f7075e55aa0e5c17d0a0a13e462583af198d05f6add8c88823f03cc25c811f09f2328427c91db075e340a08fca9d23b60ebc56140f381c2224425a80f30d32047c348945909060e8c08383990752005c0ae91630cfa05f40e580df14d2005c0f8967d083d072e00b81f1041e303456086d715c105f636b94c701be29644018d3e823f047c610814d874a323208fc6d7299651a404e40f3896a03cc5558503192503ce348945909060e8c02583990752005c0ae802d22c6079c3498c4f0dae037c52c880319c5038648d84b5041e03840799459020e2ff4a5a83a92cba2e02079c91b01c203cc2608cc509ee0e8c62640f39236283427b83a313cd038626484fd097a0e8c4f240b78d5211c405b82c101e613645b5922b01c21b9444893cb02fa07141a68ecd07fd03860798447016e) (ReplayFast.packedGroup 6 0x5ac0f88179021201ac91f82f504a60c7c45d81072e9a024ca988f9123023d120dfc20f0b1505e603a8805281e1d8c038892b11fe48fc0ac88b282d70014528800c82130d2c002409f824e027c0f8816b021205d60f88797001a000c356807100e609ac165816682d71e5c006807100e623b413582cb11a9049e3cb800d00e2260409388ed2a5a2352093c9810f2e0034038807302124794a9688ce821323a403a8805281e23c43b1807102d5026600184190132049c084817503fe26020bac075100a503c3cb876300e207c405988f111d205ae91f81591159042603a8805024e503c20c8109000607fc00b815912c5042620c816b000a0424486416b824e01d4402940f08321d8c038923f02d6258c0ac88c082d70424002412788321e5c0028003127607fc0f880b3021223b2059c07100e6612204cc7dd01320014001820f0166240c4a39507155e23b2059c003041e1f7404c861901663c542828159116d02ce001861910b61a147be893680db13dc272400580da000c107898b000a515a036c98b0006083c0368005907a216c002406d80da000c107807500e6260449881ff0c2a07c42fa867101be252c489406d874a2602006c003001a083c35a891f000e037a006c91f10b220ec006806c813301d4038861928a101b600394bc801b216441d88050f5a1e5c3b1868f00ea001c489898b013223ec313809f03e2003446283a5136a05640a889770f3a25a49a2806d09c5003603a807100e648fc17789410ce217d41d7800c813f0454001409980061ab403880730c2e09c40fa816680d701d4035401984a610f400c406b9206503c484400581be1ad2001c5a1123e001400188fa800b001448981f502950016489800500170b2c0a54005813201c4039826b0f32472c17a810b1145000e4c7800b0e0e1a84002868d00063c74b6b88a510863c5c2de400b8016000c46585a1124a00144b6807500e2257c240816b034e22a2005c00b12ee01ac4c7870d0d1a0c7c0ed406b931e1c3404c800500ea01cc04f8841101602cc035812709f258fa093c005131e1a3403a807312c658942828f13125502ce03a8965287e255204fd4bd00d7189c83f898e801702642d0800500ea01c4005896d124a06b40b5848112bd002e03a800b282a1d848e990f112d200160028993131e1a3400186a10e0e0c7cbc28349155e5b5c0ae8c3b049616f44d485b9281900162d0891f00d60014366809909fe50543b5809f126202a41dd898081531a1caea409f8696001204cc003118901ae00286230d9a263c001831f06960eecb51892d12e2186445e85050d0e01d40388422800b002c002898b063e01ac498898f0132000c03a8073118a1414b12888f13010266386897680d7000c32086cd001a231403a8073282a1d9c3b5883f037d003630a89308017168448f40058b42247c0ae898f063e18a4b51800b12360e74002400b80ea01cc4c580052c4a0e7c4c04005931e000c03a8073118a25dc4c5952f09fe1d9cb12883f130259947b780988007263c2d0800302b20034137868d0d4a002c0548155000a557c059400580160c640a880a912361e6c035891f001a0c84346807500e2049c0028f591ebe027c79692750dce396435f93db1145027e03a8071013d049e00583190152246c3cd806b126a247c00683210d1a01d40b986e705c6049c880905906a64392093c0710d7e1af4956921d114639cc17e81e704cd02ce302983c81530034137800b04b21a9434680a9216e00a451e40a980161a94006826f0642011c05483192e8e0ddc2bb81bc815301ac9ec81590a52002c190807102fe3ebc18c80a50b5e3d72052c6a5037901ae006800b02b201ac48f807500e205d418c88751ebe3cb404fc35305be3d42035c00d04de002c12c86a502b21a34aaf86052e8e339c035848c80171a940ac800d04de0c843468161013e002c038807306025b2418d80a905ee0be405281d910ea4e947918f2b146e3d348878f4b0d7e1b048308ed322ee55bc16340a5801a056413780a52406081c30f8571074a16b2052c321063600340ac80a905ee0554352826f0d1a2c0c052888b005a07bcaaf891b0f361832052c321063600340ac80a905f25b24352826f0d1a002c052807100e6011c0028f231e62049c76592751e86395409c80b2824f4e94038800500e65e6c7958ed3026e115c38a8fe481530c0403a807100e6435c7a28a3702e64374054804700e641e403a90d700e23d14093817911e618e45fe40a980e601d486b80711e8a0114093817912f602a44b041f7821e32aa0f3cafb03ee0abc95241bf8bea197436c41799eea4362093c42728c101b64c9850d12b100360ac800d00da1ae4093815118ee01b43469061001a058404f800b00e201cc0bc83192a623d347a28ecb05f21afc7958f23221e3d2a0bcca6702aa003403683270d1a41840bc950d009a012c02f4179884a049e03a807100e63d2412581510bf501b6093806d02b21a340bc86a51da505e600683270275049e006807100da0564193807500e63d2418c81512c6e049c09dd57102fd049e006807100ea01cc7a483191ebe05441298159027501b60ac800d00ea01c4039806d1e920c6412981511ebe049cb1b813b80e201d40398f4925da14bc7b686471ed1049e006807500e205640398f49063205540a880b92fb2))) (q (ReplayFast.packedGroup 6 0x39e0e48d7501ce04a4167844d0e1638841528207036904a66ba81c90bcd039e6ba81c90bce4f8c32586492a72065478c836d06e207240738207119257f431185d7009a00b2073c64b0c9235d4a9c81951e320724167836d06e211340998025164e3cd407381c31d9e2eb457d94e502510b9e10382e683934f8cb5095390dee10220e0c1c9038211d4b0887172895113604f9539089a066c9a2445b841e2b0c04e81b31961113619e905d063a2244356870b0d525b2c37f820f000e27540de947f01be0f04127863b2d9a1a4426d8e448883246c75e44298bca2642213c83b108a317ca4287f888474a240bf441f8642190a0f9c1fb03e510568d086731c99103e2078c3e8813102424b440f8402323a1cac3a9079a0e542b7811503e207f42f083a5013a1aac09688590f5a5f5c2049203199e123420a815905de19b420744158d1e5c1c53b440f94e604b442c86850cca2112204c007066e0c741e043cd8bc20eee2b7868f25de52321cac351253e07f21c9c12d10b2083c34288451e2a1b4468a412d8726083c35a812d2a9227f21c9c20f24de3ab4096435983a2321206dc207002d000e00180da8697000c207434180061d1219fc003295502c600180b08677000c3a342ff80061cfa171c003103d0b1e001924e8577000c9354245ab2e28ba0fec5e12fae0b1c35581fd120a0914beb820f0bc215bc34783cd23220aec199959c83fb091410785e10ade1a3c35581fd25b24b6cafd86e5291a0b8c1e683d1057641041108af1300a116a163c4732999091617182ff0bc215bc34786ab078a1704a8782c70c3e57ec1d48f6f291a09142778a76858f0f342f082ff0d5615bc34785c12a1e27c42f083d105fe170416383a9078e44848c886ab0ade1a3ca87833b14722c9458c84bb145d0cee16f85470f0a195a17fc2c70bc21aacaf5805d079a0f442b785e10d1e4644a4690410577040c67382ba858f0b1c171c5e10ade11cc34794cd29190b1e163856f0d1e1aac2e0959c858f15bc2f083a50d5657ac02e82c7079a4482163c68f01be47641d6931b22ed0abe08785cc85371aac8558cd30b890a1eb3082248503227c82942718a4a1eda070c1f90c32038433886730b1a509425841fd99761b749c441f38c3632520b7cfcb184d03e668a803b81f2344c01d81fd19422fcc0b78d03165607e46328d0b14260e8c0f985c3156e01cc085970e83fb2fcc01d816f1a0631946858b2b03f2284c08781fd05ea1b5c3d8882900e507f601d8bf302de340c59581f914262454666403b8e0e1a845f98cfb0076340c1d48a13194212b46248c26807733ec5f9803b1a1a5f9413884d7238e1744595837316ea318c35c81fc84e300ec68686132fca33ec6508bf30fe2284a01dccfb17e60a0468585670e0e1a84346828704e2135c8e385d1165607e401d837318c62b8c6bc831f03fa132c5c8403b8da600ea140c7070bc614aa138c7070d421a341a496d7177a0c440cf9636817b02f405b40f984ce1aa404f80f884d72fcc5c895071a05099e35682b284c74dfc1a086a7067a1c2c32a87030336544a130c6a91475089e0a881550bf9079e04f808f2845076629190b6837f043c80c417982f2098c1328e0082f3374c1308dd482eb4d94a52416b841e2692093c96f064648740a58127299e4c9c8be803f0dba1c4400485d702d605d451284db1f6a534464e4175875210aa0b5d21d024e4c9c19194cf0dba175c94d4127a43a049c1918aed052d049e16d981a82131bc417a40f9a9ee066c4ed40b3889e2c6a04fc34f27c60cfca9c8f11063a27540038ed105e2513a03ac7112ea501ce2ea96de80db0c540364071820e3af2036c11d039e49f42cc406ba836094c1948359110100365e58a6f00f22d5a002c54b027e0524744400380061ab4230806d000601ac42c800d025a1a5c4c2800500ea1f040598355065203e404f820f0d6a199c038807305fe07c40fa829b11b6130c46a40b3801a002c03a409f80ea000c0358859025a1a6410789512a0e241a03ac00300d62164096869911de0014557806d800601ac42c807480d701b4035800500062abc03ac41f00ea04b2036c00300da02cc04f812702ea0452059c00303e20454093806d80da02cc47d891303f62602059c06d0f2e01c4039809f04e2186c4c0406d8f2e000c14d81f100d9027e03587ad000623a426882ee80eb1a644af406d801a01c403988fb2a2e052a035c91300ea01b4001806b10b61e5c002868500e201cc04f81ff1302479447586192db23df44c28a7111e1027e3cb81f101660ea404f40b380061eb41778671104a06fa04fc8f7016624ba03ac06d001a000c03583510d5a1102036c00d00d6218c3e287ad000a01b45288005063e0d2c006809f04a607c417a810728365b24194835703463e440af406d800a1eb40358003013e0c7c311885722a601b40ac91f7002e07c402682ef0ce2199ca0d815d0652572447a86f50c5a1bbc10789832bae24ca036c00d10c61f14002869f000a1eb4035809f100a0bbc339806d1262000c107981680db01d4497806d12c5027e1d7809987762252035c0050132027c03589270696042421e893a8213000c035820f013e218c3e28937120620143d6800300ea05ac0f882ef15c219cc36b84e480d7026404f88630f8a20143d68763000a01d40388073281e) (q (ReplayFast.packedGroup 6 0x10bc3948d8924b256f20c2cd71006a004c70a8233053e1a3c37186db0d221b846e78185055610fc71c932f070e10946c494a9034a271a155cd710026385406a98c0855337fcc054261802608c41178d6084771a3c25841cb8b3a0b3a0cec68d0d2232f209bcfc1040d049e02680130d1e1b8c34886e1040e23249f783b7085e175a078c239029503a6346816681c72864b2340838d1e1a3434884210c9e2f4c0fc8a1919bd004e37186db0d221b840418013023a02ec1b89379097902ee07683908027020c00980bb07d20584076868d062a3b0c98b8e2501d23604bfc969f01c638741ec83eb1c32386c06b82ab25060022071c68f0d1a1a440718a2f13ae052c0fc8c8c81d31a3418a85d10d1e1a441f28e1d01c628bc4eb814b086a21c464681f5302d038e37186db0dc205040a38db5256212f205dc68d0d220dc407140838dc61a44074808301474874575408381d2004c05185d1058619dc3468083062a0d8c0788d5b017608ec1089476817736f405d858c81e3004c074868d0ba2028c04183150d1e1a44078819d004a049c09b81cb04c2177a093c01301d21a340518083062a049c07842618d1a1a440fc8b19164a2c2c087847d06f2001c5a041cb8d1e1a343488cdf18ea32cc60285012c161fb48e9800704c2056469d8d04833b028c3468083062a03c40118127026f1b6c3468691096a54742ed412787ca37246b69473027a36e2078c1610d1e1a343488a2f13ae052c7f2802303f207d41f28093191a2802041c68f0106275c0a581cb1bb1028e37186912ff2599a041c0a3010503a600980e90d2204749bc86db0d1a1a446a983f107de539c6d140e98d22047400985d105861a3c34680e9042203c44eb814b024e24040fc823a824f052c4eb868d145e0844161868f0dc61b6c34886e11b1a12f468e82fd06a208ec6c581f9006a25ac64681b313e503c6348811d0dc61b6c37080f11b1a12f409e82fd1b1503c609c814308a63702074c0130db602fc348868d0cee136c7da8e1d062a0d8ca3b40a3832e130a041cdc10dc61b6c3708d630986050c96884bc80271a3404192a90146004a071c1c71922612a041c013014603a400980e30d1a19dc371831506c6083c6e780f106224c0c04181bc81e31a3418a83631c521a3c37186db0dc20bf409a92d11bfa006cafe89c7055246fc6f38d7101a62172074c69100261b8c36d86e1041e054408e9379138d028e1078e20802719dc05180c101864a3c009837106ce61f418640bb9b7a065c2954013814603a4947868d145e038c37186db002602ec093837b033a130a05dc691251e0d8c07880bb02a2047205dc68f0d1a1a4465f8a2f28f2043c6c68d8b303602ea078c67705fa51da074c68d145e373c09b81971b75028e34680e30d1e1b6c07480250562031c17280f11e22020c16784d10b0a028c724857b0ac22082041c0e30db61a3434883c72e46114404185f081e31a34517868f0cee1b8c36d86910dc20dc41b38e2128f232fc08784bd25620c32074c68d145e038c34786e30db61a4437080e905620b9407883711c423764a3c8cbf2bfa13ba078c0e301d20ac4063868d145e1b6c34880f1096a22642ed42b18d1a0ac416c831509c503c63468a2f01c61a3c3718691018e03c493c95fd259e5294b33813509da269429240f18d1e1b6c34686911bce378c16784db078e020cb9140e98026038e346868f0db61a4405a80b901d203b407894e708ee0b6c2a380e3145e00946de8d5b0b1b14ac0a192d11b21038e347858d1fca083c37186db0dc235c46e78e45028604f44e380e31b7516361078de688ef03b407480b50d1a0c547108477041e28ba23bc68d062a3704761814309864b4468e42e18b960b3a009c68f0cf219dc34692e726020b8401e8013059d028e06180b9018a19e437080a308ed161633c86e1278115ee33d840b09e115ae0fd8ac48a8f1a3c86882068a571a3c3488143027a362c1218dae8987130c6da423b945e052c11d812c826f1b8c36d86e1027a04dc6b891bd138d14966a9813d1b1913bea52810f097913b634686911b7605ac6c544e38cee4b0a01ec68f0d1a00f2268c68d0ca23c2472544c39ac604f46e044b18d1a0b3a24bc68d085a1182248cd310c5e34e223bd2390c0d118e0128d9088a70bf46d6424d849a501c990410d821a2da21e0ce9518720db64159064867b3ac481e813d2009006618f801885e307e47fe40f381e61b2a043c087011a506c50283468437140c10d42a5863e0c6c178856a85130b7c83e42678386099c6938cb9038630345678ceb2cea0422133cd751972099c0e18d4684cf099c2e891c7039e12d4606891b159a044c4ef811d1b1e10542c288e484cf099c2c181c32c1e099c60685832c5e2aec6929075035a1f0440c8357065233a4b5484b72629099e606891b04ce0a2414cc1f92faa3342144cc0d148a15ec4ec42678f62472c414889c84c7037c7e942098d5a118450d97dd18810726448803a8387113413341b5887a0262094c32126bd039e144809f1aea039c226870b036a070c13796c323461844ac7812883870cf4385957b235a039c0da81c320ba1aa434886ff0f4250320e1c33d0e16098c9fa41b5aa720cf418e80e70d524f8c1bb83c108a61ee4b50820881cf4b74073412982b204a485d41338da25542094c29909b5) (ReplayFast.packedGroup 6 0x3f0400e8293119257f43489815047208b46fc8dfd007a090c6c9814707ca37ea01ecdfd0b3a1a3c34883cf265e5d9c6fa8df701264bcc09087d3007a364a01ac0330dc2004c371868f002200841038fc1003a0a4c46495fd004a167400686911c1e35846f6981504c23854c1383e5265e5d9c7088e0d012600d497981210fa6365401ec7312a7900d6009868f0d22051c1218d94806700cc0f2804d27dd00ce008868d02ce008601980211ab608b46e8402184660082019c0131ac237541148dec804b0044009868f0d1a179c1678d711c2a37f411681668023004c34786e30d1a1b8400885e7059e53946b88e15004a00cc6f3829104662b92019c0130d1e1b8c37081e3026d0096347825d040e004c70a8de704be3812008c68f0d1a00cc02382070022356c23083ff029500460088033008e0094006868d0d1e0104103859d00d218b42d88e411c6200f46f384390386008c1198035036e10649fc944126f501a634782070cf219dc2e283e5029608cc0ce8de28067009400885b51ae2052c11980331bcd011e00880130d1e19e4371868d0dc2011c6b885b100660f946ad82971ada125c9978d370c0e037a023c025008e052c11980331bb9011e01280110b3a003400986e30dc2011c2d88e4100660a5c6f3932f006a033c0348e38808f00942ce800d00261b8c3708033052e4cbc0238de11c6a00d466c80ce808f011c6f58e3b006a033c034d31125e5011e150814b0466377c6ec871f05ee0bf46ed81891b5d0096008859d001a004c70a8e0f1ac216d42d88e0b1c2e00946be8e0705ee0bf47048db3055a062438f8046804b004c70a8e0f01ae00cc6ea80350d1e1b8c36d868d0d221b8403b8297008200940e18023036e10641f28e1100d209a40bc8f15056e246c0e0837e80d301fca75873709820a8a008c033002600446b0868d1baa08dc0b34047a65e3832008c011029608d46ad8033809a614a008c23901d100361ef8069024e0f2c04181a1001a00cc0088e368067004c7088de30dc61b849978425031a0a5c6c3801703b900461ef800d1ada004c70881271bc600d41e58e2d00d246d42ce80d4801b01a41e580830342004c0c2800d008e004406380d31b7e393c1b18e128023049c00880690ba20f2c1ef89ef02c203943478691008e4cec0068185010606843468033006a033c0c0872d0ee6032c0598e2f1b6e22e46e1933108de3ed2065c69119fd00ce1e586911bba06040198cff1b210046023800d030a049c03483cb0196031c0088ddd1af600c40c040118dc2004c37182970d1e1a4499d868d006a033c39492590302360c132934102c25c9400b80111b390606347868d039646d2063c12700d2004c347868d1c16375411b803503964ff2023c68d0d2211c47da400d830a049c009800d083210942178ddf1c1a0b646c2400d830a049c03483cb010606841ef85d100261a3c348800d01ca27bc997804702c238ac6ef8e0d076e00d406783810e4e1cb43e48773291238ec2288479018e14d4733818126b23712006c68f0d224cec0c2812700d20f2c04181a100261b8c34686e1052e0694b928017043237546be8d95153e00342b580108433049c00b86e100261b8c14b868f0d1a08640128d7a843301a411c8127002e1a3476741dd8d1a09945d641a58196004c0b0818d1bbe38346c2823527aa4a649a0418d8d1e1b8c3488387295206920c2c12700d20f2c04181a10d1e1b8c34881851ad20e1c9978425295206340d2c92302fd06862e886790cee0afc2e2823a830b061403480131ac2049c6ad823507be0f2c0d285d10db6077407289ef1a0e11e4063816104ba14d47338d570abe1e9c0d08d6483bb06141e58d67024e356c0098d6100d21a3c3468d51031a05849a087372496072cbb9418d9ab6004c6b08d5104ca1b8437182970d1e1a4499d868d2e4a005c0088d52830b0f2c6b38383087e0f7c0d281271ab6004c6b0808300d210642178d512b7a1cdc399924b0f8e5224bb983fb1ae616742f482bf0ca9035611d8068810701a42e8868f0cf219dc34682e080d30f7c09386790cee1b6c34686e10cf601a42258451089e11bc27886070dfa0dc406f882101063792034c371031a061409381dd07960f8403440cf84660b72034c0131c2a379c718823301aa00d403487270f925dcc71c91f30632033a0eec3cb0432049c6f3859d030a19dc04184711f5a55341549387272e077210cc59d055506966b38d6d0cf21a34370867b08961144227846b1ad2181c6b784f101be129c62b4185824e06141f08de6830b06140c6c3e11ae106161e581a50b3a004c34786e30db61a3401a81851c1638c4713823301aa0a7c03487270e5e488c3d4980d1bea16c4719821905b6380c71782b71c9e0df41588dc2830b00d40d283cb0b3a004c33c867707c2385471485cb2e4608cc06a829f030a0afc034818d01de1c9c72487c90e2e5dcc71c418d831a0d9a1b8c3e11c8906960d2812705563924714818d1ae2379c01a80131c2a08cc14f80d506ce0f2c71840cf819e38121b3c4453181033e2f480ce86c7004c06a80cb1c1621cc25389d11b290b6e0c6844931810b661198a4d2b79032e00980d5019635f2158d35104ba0102155c68f0d1a179a0d2c3cb07c2049c0098d711c2a379c7148e3101aa08cc01a81851c9e154493280690832))))) (q (q (q (ReplayFast.packedGroup 6 0xd40fd858304ba284c1a886a50ede1744103816f05be234c84387c106ba068c0a4939307de3a8a054c48f021e1102050c0870f7900d66668a13006a028407c8ca3004a135c6504035806a33ea050c03519f600ec216814b142600d407c86e90a520d4401297cb014206c466684bf20ca0f04b3b932321ee3bd411c822d2282433c2f194d48143429c25f8ccc806b2e4401284d91d66319401a832701420ca405240a1801a0094386803509d200ec07c80250d4a26442e88c651a1a077c68581f920e100ee01d8b91004a340c0508945006902866818cfb01f20ea45098ca11946333201dc0251a06179468180a10076345412e8351006a05bc0a5826f0c3e15c453b95fb041a0e1c955841f0e2a0ca431689bd1fd90286059802480d307d4165868b1ff645ca012c0251a1a02a40508d13006a01a41d28327025a215c8a988591076318c30a9485072a342a054cd1303863452050cd13004a04b442c8825041e3434a648d0280d32fcc012803504de2e4401a806903ea0282034c00d1a260094686979f025a215c8a9885910761eb401a82ef0ce20c840348d0b290a05f468a40699a26083c1ca826a804b02a46818035163a2e4403480410ae2187c0b78d13025a21643cb80c703fe07c490185ad004a09b2063c0c700d2309a063cd13006a01a4020816f025a218c3e2835506520c8418d8259011102a60548069024607e45f940a997e602a403485830082344c09688590b9a041c0348035064e188c6858577010e1e4412684228153344c0968859104a083c2b3858a80d3001c6898069000e340c0548063006902a601a8d13074a07fc10182012d7501fe30c86cd26d214ec0544063866e09bc1e194370a420c844ea836b00c6055412a8c0080a715c430f939f070e16b2023c1f30ace40440b2879e806b284c01a804700a60e8c00b81f107522acc5f7971d0259014e55b8bf3006a369c650404780a600d409688590ec601fc5328047074618045e89154808f01fc01a820f01f2011c29a87410d9a53c41838bbe80ff2adc01a80f9025a21643d68da702160bd4c1d81f1002e0e8c5874035806a309c689804717e601fc059c6a513221794681407f956e01fc023803503be05bc17840a38bca020e352899080ff344c55b8bf3006a011c2898d03008e1c3403f800d0b063c4c2e1407f80fe03e43668ca1199a2d4cb7d407f808e1c3407c86cd0d4a02043b7814b22de17446684053806a309a023c0471a2600ec5f98ab71426042c01a81cf184e33ec0d685af0a5233347ca84bf023a135c83240478076345401a8ab719f604b4430881d09fe309c0d6944d199900d601a8cfb00a61c445f980470626344c2268d15063a4d6c03f405380a617a402383131a26005c18e89d503ca333c12d405380a6001c02383131a26113468a86cd025a216c8bd8b8f156a075c630405397e6011c1898d13089a3454301800700a501fe5c88d4b1a05014e5c78d4b1a01011e0238711010201fc0294081801a3c4a03fc0470e22275400383230626344c096885722a621643d6844d1a2a1b348bd801703e2483413e82f5031e126c0af860124f60e548dd842680d3113468a8695041e343406f975680a70c4c04e8d12808f33ec01ac007008e00d468640478a6a0c4c689844d0b5d00d61898d13041e113468a80f710362ada019c1bf1031009636a8b908043184c12b40138afe009c12c82772d8d00462b98575076a42da006c691001a1a3465e400d80260084008800d0d1e19e433b868d07e20f742f385cf05fa3872009c013004a38447228033004a3914008800d0d1e19e433b868d22fa6102010c00d07d200843468e450d1e0b3c00880131c22391400686790cee171c8be80339bc608d40a5402180420044006868f0d1a00cc01a972307da60fc29a854d059e00440098e4b1b7638547208e311b9e014c0c182a125e2037421c803d8fd60cea01ac3f1001900ce1ed800c8043003401083ed006a00340108db91c860f5c72280111c8e38b4b918032806b00341f78021801a008401a83f100220034347868d07b638c4b9182ce806b008400683d11c59008600883b900425c8c0128e471b72390c7228033895e167c672402587ce0032010c00d07e2174402b801100261b6c33b86fd001a1a3c34686911c8e38446a78db90ab6390c71e82a10892246c0c584af01ba0bfc2308cdd19de4bec6498cd524b222bc0f981b31b9a02049928d868023003434786e30dc2004401f820727de0794b2a401180420044b9f4021801a1b8c348842b0dc2004c3718021052e0044347868d08c5004600697f70d22070c31680110a0e00cc1078b85004a26b2019c20f006a00940198da30022141c34881c30c5a003437186db0dc2271c5c283ef0ac6329a01ac00d0d220fc401a8025023900d636d86e10dc6083c4e3401180220096348800d0dc6028a010d21d00190046008800d006600841f783ed07ae009401a8e491c8a38c425389d0806b1a44346816a804b1a3c37186db0d1a1a443708da3138e038c2ec864e80430044346869109b600440108dc7004900ce348811c804b1a448a54021801a0fa41078e448023003436d856107da157a006c68d02ce00cc0128011001a008401a803d1ad635746af829d01ba1a3c103825d0b3a3b0c1a8955b0efe1e94169403d8dc2004c371868f040e) (q (ReplayFast.packedGroup 6 0x3df45b8414d804a5df4107926f10b61a5436686851aee3df4139806318350146028834a81b706640a681d301b506660e980df0046116a0a6c0231a62074c011814d04c2008c56185030331074e107802303a6077c9378859100a082413d8159004a346c5cb826084f7018c0e942098646018a0efc1c3004634e20e9c6ad00820564012802304c2123c19d84f5041103d624782608047008c30c809d28d2052a076c623052209ec14a402381da03d40118017041e04b40f88859104a521c60d800718f9008e07a802301da0d8460d8c55154e05646369803004903d63568351056603b4642869501da160c07a8d4518fa15a4192809c81eb083c076802306c2188c129941b065224e4436862d1cd250843058681209631544f584b50a2a1de401281591515008e10781d303be03d40e9802306c2188c096885722a621644028825041e03b4a0d8253065233b4645862d0c160fd4a07802502b2005c0f88589067241d4545402381ea070c1b086230046074c09688630f8a2164402820f01da0a0c15883430eea2a3c0ac80cd195a00921a1c3610d3e1e0a07ac1d3025a216441280ed0b06351410781c30b0e03d407685831a8a04b442c86690ad232043ba8a891e0e05645f340f5825a2164412820f2bb2198c33480f48047074c10781df01da0d84011834304fa27521a1c0ed0386083c0968859104a074c00385831a8a20140f88783290e32040d28c6b172e00940ac8a890b6e3032158c1c3186d03d6096885915b203d20efc5011691074e0768c4501da5914096885b0d0a074c0ac81de83a703b400b81f1041e1e0c096885901da1a1430c9817068504861ce82b081db0e8c1b0836701da055467f40ed864e0e8c049812d10c61f1442c88050c523e440ac8151004a0dbc076812106d60e140e9940f08da336a1b7c15102aa024c19386292a62175c0c8436b83460b0c090835d183d0d9e1d19379013a04b442c842d0b9907761d381dc84a309443e843638586175a1b0c5ff0c6604b442c8825041e2d94a438007174d0d6e2788024869b1c24ab24343a93e211219dc1c309ba13d41c940db8746036a109d12d087e084a199ccbf1a8e546464143238e222a840b243078c560622178c159010e00943c891ef0f821efc40291532d6a2122066c15504a6029c153860b019a15dc82442e18d1621a216ec5d7052e0134afe950c823f0d24354870707a61f7cb54811f09d60032158c3b1216d098615881571962053666e86cf07463514639814d0d56098469b820f025a216440282dd09a60b8469c82f1277a0092178c483292a3e140ae857885bb0b7466e4261874631cc66e831323f2319461787071a363ec460184fd14461a2cbf5414d874631cc6a28cdd1a5e0bc435283d3180634e4248868b150a11640128d1b090651b4130814c85e334bc6a28d37025a216442b883b22a60b8412b8d3885c3113415942dd8d9e346c27e941c82af0ac418f83a905e232ac1e68cb70ada055c65f820f025a070c34b885910be215c66095b9107620bc8a9886d240a52142d38ff10652185498585f72755055e1d483cd196e0bc46558313183e17941e98bbb19821944adc89f703620b741d2815705c10bc61d480a3197e0e541d48cb7063e32fc09681c310b2215c660883b22a652141d292ca85c33114542802485bb04749bc8f9885b30c7cba6933e856334c41d48cb88553103cbeb427182a202cc18f831b2836148c0c841df9efa009205ec5ab0b66039205bceb51d5216941af404f89b2471c1e791c7069e1a8405e87df03be4b447c18135009e006c01485910b5202dc1db41df83be02f43ef96a9230a09c4421826484e302f4350831083bf02f4b5486a103be0714138830083bf471c38680be817b077c8e383e127260ac48c291c723ce0b7c17c82f707d20b641ba8ec118460f842f2834d06522244012870d0d5a14d40d1835b0f821fbc46680bd1efe0d0c15484f508fe546a16dcb5502262df216cd1c705624d8a169ce7307190adea4394751a790ac638684d90a360f4a138c8910a4e09c2155c31f15bd0aa67768375068615f426793731339055e0ab89f085470564012429f863e076a006c00d0f4104a6006812883cf00340f34277801a1772136c00d187509ae00695d084d300342744265801a3c5a130c00d2399097e0068b0084b700343be4255801a2dea0edc00d03b50936006889a83df00340f7423b801a557a10cc00d1369013e006804e8403003446341f3801a22fa0eec00d2635075e0068d788397003483041c1801a3a420d9c00d06c1069600695f6834300342dd419d801a0cca0c6c00d2d99062e006948c831300349af4185801a5c1a0c0c00d2fe505f600687fe82f300348b8416f801a489a0b5c00d2a1d059e006976282cb0034a18415f801a46ba09bc00d23f5049e00694da824700341c74121801a0dba07cc00d25e903de006919e81d3003437340e5801a1a0a071c687284d02f663280bc81af2064b2f8ad281ab447c771814920bd034e5e18d28819f188ca0d8253082236c493440cb988a5ccc4f540c787423dba059c711010100d635286c4804b00d46138313004900ee26c8eb2806b2fcc01d8a13016606c401a814b03f6186c94a8c0f0f8502ce01d8035142600940fd8cfb0166328408782f50f6220a435289910ba222d2059c02509aa) (ReplayFast.packedGroup 6 0x1ef2133c481054d0736206826283970a8c0ee819106a2072c0e681d30d9a13cc3439770839b072c27981d321e207341fa82090c46001c06642238746098a0e5c15504c6072c389833704e107361fb90f109be0a420c8c2a308c21a2c58e82090d9e0e94050826307ee13dc437880b0322137c15341918322074a0e2c2cd04c506461518b1d041207141d283210c4e062412b846101420c840c48190838b0e94131419187ee1b3c9d8839c825318a409481d3074a024c19386290dd2052c0bc871308c20ac40c887c10f5a0bd408388ab1f2207142ab9323069e0c54b3984690bae073474a933083230e94049862904f6088c13381910586500c4a741918c52024c133832706aa0ca40aa815103220c6a133c327049e175cb8891ce8447024c19383a50c5222ac7c881a306ba0d8cb39415986ce1b4434383f722d60e72036c11528f20b3c1a78fb500da043c1338041062a05643e68a5f0602054411181e902aa0a8c2fe801682b3246c08a83510e26072c19c81590d9a517a133c007066e0c74047406d86a204547da834f28f20b3c11f806d06964b7413382ab0d9e1d3a1a5c00705a20aac3a7431d82aa0a8c138801684a31c447f0814d84a202cc167834d06a201d4195814c84a30d4419c814b069a01d41c58460841f038408a414d8ace0ec2096c12d034a18440e48075000e0b44151836704a2083c778814c825b04b40038208825b0694308831d00ea17a436784b32e860ee41e1812d08c207d404e412d82c20d9c096834b02d90f0e230816107830d9c75e43b982b605740d28611063a01d4764835107725ffc16743b98ad20ec604e885308c10dae36887ae838f159c1b5851c80eb071c03a9378838f0c8c0314075820e5b4c24384d32ca21c440e380750ac64ae41a783e31ce5071eb2881c705d10e760ee9145054d0e5e343946485630d440fc8460827b008c2524005800a152c819813d1df103ceb2880f2838706549e941ab856206ac28481c284af13cc27b8256872b1374299439389ba12321c8c4dd0a5d0e3e26e8412804b10040124385880e00921c0c40b0049056e0ad802486ff147c012415d82ba00921bdc48900490dd6245802481972abc0654063800e018a04fc68b3051015604f87b8807300e402a425b809e4f620c5c18b04b506f60de837682c712ec0b1400389f6000a1b8c6e926090dbe27b95f286d71b5c429436786d60e8c1b3436b84c6141411f4367822a140c11f43618f1e0d421accb5114ea4c343294333823a073c4cf89011f25077e3408ab083a303dcb3941998baa41c20acc1df03a205640708198802f005c1994351802e34da06bc01701ad034e00b80d280db005c0364245802e09121a7c017145d0d3600b8d408697005c7674343802e36aa19dc0171fd50ce600b95a28657005c67e4325802e3bba176c01724f90bae00b89a485d3005c31f42db802e3c2216bc01717150b4600b8c988563005cbaf42ab802e583a153c01719dd0a4600b8cd6851b005c5f5427b802e30d2139c017188d098e00b8c8284af005c6374251802e292211fc01715a5083e00b8a5c8413005c6a341ff802e2cd20efc017168d077600b8d2883a7005c6a641d1802e321a0e1c01719e506ae00b8d2c8333005c6614159802e30520a6c01714dd04b600b8af4822b005c65f4111802e5cba06dc01705da5e4469b40cb86920d341a7870911221aa4155942b229e0634a0640a1802e132204ec0171759014e2488d2e8047120c012401998e613f468d40178196005c55780cb002e113406d86ad0082187c2b881c2802f005c0658019022a2c740ac8ccf074a0b440294019802e0c8406d80cb0046006408840238d5a032c00386308033094c050974d02aa42e4026888a802f036c065801700462abc00c40238196008c5578016804706640118d390196005ca0d8329063e094c09688630f8a008c3118ced0c5a39a47e082c306aa30ba00cc6230031005e04e8017022305340654017802e052c0fa812d10b21eb417a82ef0cce19cc43187c510ae454c42f8789100a083c0cc80cb0ae2187c06d81d303a20ebc782873d004a2d4c0888ad514f6144416597d1252a08fc195832d0a2e0142088c14b03ea21643d682ef05d20bac33982f510c61f1440280db0196044c0888cb7183e3304be8929506560cb40d584e509ce23742ca41d1802e052c0fa812d10b21eb417a81d305de19b442d820f0d0a0ea461083591e2a0744b2781131515074e065861f0ae2036c0e1c11517821ab41464199800e032a00bc0db0296005c08a8ba514b60ebc0f892df05b659f200bc01703e2036c0a58ba514b64b7c42c87ad05ea042c4e54185974a0b2c61840db8196036c1ca814d8d5a001c02040db829a0e8c065814d0aee1aac072839701b632a20a6c0cb0aee1aac06fc0e51f8a0a9cad58185054d036e12881dc8197036c1d280db0386032c64296ab03fe07c406f8c1324360ea4a4740cb829a032c06d83a90d2a1b3410783a51842553a0a6c0db0196083c937885722a6216441d86cd00460e540ab814d0eea2b3412b8aca829b036c0118157013a032c36b826312ea2aaa065c14d01b60ea40cc81ff03e21a54107802301be02740e980cb286a055a0e9c20f24de1b5c7de82d7054505360a68199874a036a0a6c09d041e49bc42d814b0d0a5df40ac8025029a))) (q (ReplayFast.packedGroup 6 0x3c13181e7008a01540668063006e08240e4814b08c213dc367868b092a07d443791cb05de202c339915e80ab015416f809d08c2052c11f868b03ea1d6c03c96f71bad015616180e70649003e003800f06ce1184022805501965dac11f82ed02d1015600782e880930dd44f84045867204440da833a806f018c007826e8053111c0a540179f82078ca62400d801a013c08f400d800e0acc009400784ba0c4c0668337000e02143558089002e0124a7b80371086003200bc25d0626033404286ab00aa00a44ea804504f20cdc00b97db032e09ac186404584ba0c4c0668055063e00a400b97db032e055c044811d069e0cdc04b837d243a1c442a4401784ba0c4c0668007011202143558055063e00a408e82eb08c227541258337003604040828311061a5f5c05e83510556005c03b80b30089005e1a79181237e2f74742806d0166005a044c31304ba03340448055063e00a404286ab066e27541bb808b01fa010c0ab8091012f273c14b408b800e0cdc04286ab06ee0c7c189825d019a022402a802905520aac1a8846113aa022c9f080912da601de1048077052e18a404b4077869e0d9c03b823f021605b204bc15904c5022ea39846104ba033418f80b50336063c045809184f209aa045c34f05560824367837d0dba1c4416081ab1ce60cf425a823f056205dc0ff4089810a0aa44ea824f2ce50216042801b06260cdc4ea824b000e261c16d825d019a0824127824106ce41041b0408586260cdc4ea824b000e261c16d865104ba033410482410112094404281ab0be6088a042c2eb023a0212044c313066e27541258007130e0b6c328825d019a093c014815d04fa057c657811b05d602167da84db1fc5012600989d504fa093c00786ab05d60474024820b0ade5f5c13681a5020a3ed426d8fdf005a06ac1bd404983e2003c230820305560bac16883c08053056c009802912fe053403a80b308c20cdc647815d054a0dfc022802306b6411c2698f84808b0d44131820f029500a60098461001e0d9c18f81d30d9a00a4104823f03ba01141a8862700920444a31809f107e21eca4292d906990126313831f073e223c02481b326fa093c0ae954a809305740484045854e003c3668461047e0824309809f01ae0d3a014c31f0c46094ca0d81b326ed007e2b480d08027003c06380130f7a007c07e80490051007e06380130f22094c18f974d0f7a506cb648623003e003c02282fb1d2a48840a981d0808b031c009879104a60c7cba695e9008a4a241224045818e004c3de800f020201340144013818e094c18f974d2d92506c007801300360214bed8347019e2a441c0868106b5004e00780c70026094c18f974d0c4600a4082810104aa0c2485c402984a60c7cba696c90c46222c05390b902a60952009c0c704a60c7cba68623001e004c00d802902ba011404b80b902410116063862300260414a0d8253001e022c1a384030c1618b412a8329069a02241a7401384a6003c18f804500261014ac0404584a6506c17d862301be222c02282d8818f007c15582d106a21a1c00783670e3611842168c0e803f007c2304089847e09ec0e981a72089007e00f81150112003c10d823e811306d41d28110803f022418f8253087a60bc063801e82af063cbed4151804e0794b6497da823306541c840f58c2a30ca076c7c52fc101e603c82df064a35fc3ad40998b0602640ab40898412160c2f480f480c7046430f8010803f15c40764011801e018c13d801f0546004408a84f5019a074c2308089065249b4153413b8da21a2c5c6401180220ebc08c401180221a2c2304011854604641d083b502aa00440a8820904c6099c5dc4119823204ec007808e8277003c020818902520644003813a8323074c0078321031204a4183804125ba05320c4c2190231054601682592062183422b91e082770a8c131835104121b3434380cd09ee04ec24a81fb23960bbc3398bb882770a3410483f709ee0d442b4832109be202441f840d04820b52094c6dd001e188406d4121a3c24882044c2a309ea1b440448b2906a10226190831b054613d43688089014301a40a540898142187412c808904c504660078040819b003c04e401f801e0c840c4826f0692007c987850f2811007e19086a9069206f2007c00f0d520c04127801f011a03e485b401f83220d4400780cd0d520c8415183010482072c09080e9025218b4b4d8507038a093c0aa83490232007c4be81bc8243072c00782a30d520d240c88351019a15a436e81212dad0466190800f0602093c85b81cb04820a8c0a886a9147603340c88351031203a4094862d2d36141c0e2811902764f4a0e2c6130389072e0078301049e092c11341c5842e0dbc1394129801e1c240c88351019a184c2b486870546095c41841218dfe141c31681c4819b003c5578208801f0c840e583230546055409083190252082431180cd001e0d14043879125120b940bf8593111623d485c89b30d560954af6823b093e0e4a094c19106a2184c09083290546072c1918687054e074c0948c6704c504861518267042a0c8418d82a303220d441208253041215a409081cd1082202c8af82628243093c0904215a8364eac120824b03220d440e582a305560b5c10481510d0e2ee410a827189ea045210ac5690d0e51241fa826308ea0852007c623001e) (q (ReplayFast.packedGroup 6 0x1e0278006859f027416c4185813a061201ac035000d0b36214800681e703cc00342c18c9a001a13fc27f000d02960528006856b027476a42b3813a59da158c09d16d90aae28d800680bf027402f42a9813a0eca153c09d05690a9604e838c85170a2c0034291800e02747d7428d813a3d8a144c09d19490a1e04e979c84f7027461c4279813a4cf2139c09d0f1509c604e8e9484db0274780426b813a270a133c09d251d098e04e8e8284b702744554257813a2dba12acb21000d094604e8eca849f02749e64245813a150a120c09d13b908fe04e899e8477096c0034231a7e2001a115d3d1000d089e04e891684470274af44219813a412210bc09d20250856a2d8006841f027493a4209a30a001a101c991000d07fe5b5800683f75a8c00341f7ad52001a0f9c09d2511079e8e3800683c70274ab841dda3f2001a0ecc7df000d074e8c88006839f136400341cda30e001a0e5c6c3000d072635e8006838b1c1c00341b38e1a001a0d6c6bb000d06ae35b800683531a9400341a58d46001a0cdc09d1839066604e8c1e832f027460d4191813a29ea0c4c09d185d05be04e82e482db02740e74169813a27820afc09d1865057604e8c3082b7178c0034159813a0b7a0abc5e5000d054e360800682a31b24003414f8d8e001a0a6c09d16bd051604e8b62827f02746164133813a30da096c6bf000d04ae09b82868253027440b4121864e05e40bf80e9011a5202041c083000d046e08d811f8b7e33c208dc5150a1234aa05dc09d0175045600385d1132104460598a9c820b02cc54b41018166266a07dcb970545039e04e8c2281b7107c0ec4085813a0212036c09d30d501260598a608053001c0738049212201b42f2802880db44740a5809d0092424411a82370456439c76f92d700110126003809d009231942f1919103fa44740a580db28e6135cafe825d204252947e1806d07b63b7c11c90e7050a30e40958f5a80db07f4c0f80070bc607f446495fd0296447435180090b9608c4340816f1dbd012600380490ab201b2024c007009244742f2806d800e1a94afe8b5a8093001c07385d110961a940a580db28e612e403683090092039207bc1f918b903c604e8364807700ec00340db81ce036a036c0e700ee01b2073c007013a039c76f80f120b605240a191c322323f0c26c84d701f64e6ca52964301ee4b4488190911eb6058494790e7046648f2078d47301ce3b7c810814122320f94003809d01ce3b7c81081412232136461c90e701e2447207bc09d01ce3b7c0e7811d20b6050c7e140e781ce416c1f39119027e051481092731f85039e003803b013a001c8ff921d039e59dc93a94131d06064c01a85e31641037e759800681b702741c6934e81af02741d9828881a7135c00340438dba008c0e894dd00860a52068c09d1a5606c461b40cda52e0a8a065c09d040e06dc1d982df210d02d605a8c13013a001c0638707009e073c8fc800713ae135c1d183a916c2001c8e385d1009e2ff40d38be91812300c25f86870196372c64f8c2a81970d5c3e088252739031e04e8bb6817b02749ff8195072902d600384d7016a12947c296ac816b0ea41d1847b004613e45b08be90a2a300c3438132808f175436680468167052c003809d017a307c0638cab0e1a013c5ec89f71982069c36680a3196202d4059964501022df2051c0a3000d031e04e8c1f035a031c3e0881906ae0ca404e80070a6a073c08e8c1f035a1a94649937913ee023c21891f52cbe3e4c2838cc10d7e1c02063c09d183e1d8c9bc963c817b2f644fb80bd1842052c04e810b183e031c48887c10f5a0bd40fc8cb0818f001c48d870d0102027477440bd800e028c48d408f813a4de404740b583f24de475e40b3acf65e62053c69b0d3a3392050c50d1a45018e03182a2813f07dc5fe409d8626001a04bc30519a902460fc8914811f073c40b8ea48117043c0df814e8113349469581991a3501de03b8d09144101de28a8076810b05c40e740799a56019451840778a1627fa03ac00723ce0e3400391e71daa001c8f381cf0296205c00391e70a9e019625f850920c9004600391e705be39cc1698fe51d4640e403293d0800f00441d480068027008c0b3400f8c325732003c007002600441d1800e80ab00dc38b400780aa1aac003840880db026c88d405580aa0ea4008405b80460d6a02ac055001e07cc0f3405583a61b340a682cf08c20d4400881dd02960dcc111404182a2008c07b4037818247a2008c05b00da004402081dd1236045434480370d9a21bc3f982a705d6511a020c06d00aa180c020405580da1184020871100ea0454344803706a201541b38081013a04b41b596f280ab1c44059805480db052c0368007008101b6230811504c614043448037001e074c36686d90f6a010404e81f505ea0bac03a808e808311840368343022a0d9c01b863c8027004c020406d80da074c007801182520042036c46104f6045401b86cd019a0044190812904c614040504045923613d40e44037808a00dc1d2832b000e004a031c1050725016e0e9803788c20a9c08a805b09b6246c65e8037023a0d3cb0587ef103200dc08781dd01a608fc0d485071f2654e40e7405b839209c4007870900c60bac65e806d022a003c0e486d1074a0cac02d406d8e120204007406382f201560eb80da801f) (ReplayFast.packedGroup 6 0x1642e880df007e035400480b1041200f4018802900ae033c055c37100a60cc4535408983520354185406787ea100c01840558352054403383e100a9019e0d483e902a1015606f81a901aa0824044806700aa0ae41854067835205440ab8059029e1b7c36e80d504124e1c4fd8eb704ed015604481a902a2055c06a80551cd2052cb39897880ab022405581a902a2055c02c814f0dba1b7c06e80d701d6008c0a5805901be00fc06a8009041202bc02a806681d703540d4814f0dba1b7c02c815102ae0224055802901ba035c86a81030012037c1048393074600c40a580af00aa157402b40d7835209dc093858101c902ae02c80d501ae0f22044c0592706037c10481a9029e099c2988059043200a40a881570dba00fc06a8009029603aca3d80ab0a6e06e411495fd009a5794818830b06520222075c1a902a2055c02c8d2f058601640d481510ba2037c01f8c0902ba348c1988cf681bb035406bc14b147225e40ab88c881ab035406b826704e24c1a06bc0d70352053c36f86dd02a2055c00b40d78352035c0a840d58352053c0a886dd0dbe035406bc15b29c9035614a829302b65382060d58719a2159c60440b185d201641048d430412037c0ab85d101aa052c6098d391a5633c40fc84b719820e8c0588283018201f206ac0df007d01560048055015d02c6104814b0052093c93280591bd2035c06a80b100120ba41ea83ef015e350c02ac0ab0b4a562201ec059049e00f401885a507ea01542538ce481af055c17440d58412081c0db80d6818314f401f40ad82ae3e1c2e8820900120164221809b015a00f41c185a5077e1f2c3eb83fd07f217a436785eb083650a402940ad82ae0f74173406799ca14b425b95b8805731f4642862f18f1007602c8225003a00ac0f581a9031605440118157076d015e316843707ea016410490eb01ba0a840a580670012539402b95c721ba087c15e8d491312057c19682cb05fe491c123406782962ed4116912507d23b8a02ac0590412534c93290eb1bd2449c02b80550011015e89390eb0412539405894d52b8e087c154909514d60dc40fa8ba680ab2ed41f09124806300f402b8059007e08240dd81cd00aa534c93288df222a02b491c89951d320a8406480eb01de3d7406a8ee303ca00c403387270f1a0b8c19f8183220e409418c830321ba49740044055841200fc02c803d03760734014816f03a6002414e80c1015a526c16f911700aa11540f285311066067c81340ada24e445432885f92aa6225c05640c1841201640e980c1006e449c88a9553304206a40b597c883a708240e98037057e449a0e9c05929ca089400e8027005606a40a781510dba032c818911717be449a0b7c209007e016401e81bb039a052c0e9825500120af4058816f03090af601b82bd220d09562d28ce51a4612fc51441d380b200a40e981e502960ca40b7818504aa4faa0b7c0590052074c0f282090b3e1694004825502de0b1e8928157040e0a245b2909484ab016415980b083cb082482f9059006e1154050c2b9014214c20e9c14b0c5a0164104803f0a8204fc69184650aaa169473480092a9a506a0e6d0e521d61154a4d94d300aa0b7c15c85310052414487790e1033e0ab44199014837700f401f84a7030e43940dd8029089655cc828853919a9061e02c803d007e129c67282b5030e00a40ddc53719a9061e02c820924ca37a40588009037616941f780af029502c6a7294d5035253140a7403d80b200fc10490e3007a00a4a69926511be44346f491111d320a840589109132a48e47ab80c901d603bc7558edd20ae00c40c3814900ce1cac16340b180b20824a69910d007e02c429c828720ad02c61fa9265041237a488883e1039a054436e867d0c0e119201ec03f041200f42a0853703a6415a01ec14b21c603741048d2b19aa04fc4b982c90162415c0f2843b0a3200f423341e58412074e886816f83c64d1a058c14b21c604fc164855512e6037410481a30b2e02c4886949b1b6244440d480cf02a2056c23240b1887602c495d40f1894e0ad201fc03f00b3056c0e9403f8412016488f949b006e0b7c0b79123029600fc86d80f102660954889821f0bda3522078c20900b2447ca4d803702de0b7c891814b007e436c87480f10596095488982ed0bda2e9c17581a92242053ca6294d507d2563201fd0e929ca0024ac692c9176a00fc0f2928d22410bb68ec821f29ca5634964803f2c610956104949b08aa0154900421f8c16183c36e867d029d03c61048059223e526c01b816f05be448c0a5809b1c3e057409f80c705d618bc890815f01e2065c0ab8373031103c61c2862107d2182ca72958c8143067c12a40598412016467280a11a850166175912100b2052c10480cb2b5a0864ac692cf2591032e10494e50c760afc0d481eb015a1b740a740598a0e082489182ed2216016406591050c5e553418181eb0352408c0a784af0dba087c67440cb85d644840ab80cb0dba03c2065c209019603c60d4814e81971b7ca7280cb01e2538400b42ed85d60f3c89042eb8ba20ba60d4815085cb141c0d9855e85bf00dca354259804e007444582590c110126344868b00910b6e0e5828d039902d605a8a6c85b302cc54c42d78362019216ac1a10ac90b4e36f842a85a30a947f29084813b02741ac40f5813a0cca027c09d01e9)))) (q (q (ReplayFast.packedGroup 6 0x4f40f181c32d3605b40b08287034601dc20b80af19e210cc69540af8a2a16fa03bd69b00ee3bf489f8f71015e44ea053c039094a19fc09e80150366001c10196af017a029c04e94e5239d029e01c84a50cfe080c1d18015000e04f40d996af017a06541ca845d2772121c95c85070ba21a0423d83ab091e0c44194821d063207bc30781f105e6029c2c78260815f107421a40a7802a068c411882d22a6474c3e284e109ee0d5c0cd802b014e1bca052c399002a0f241e7823103c500260528008815b59ac00440ab82fa0022050c2fd0011027617b8008811b07240044085835a002203dc1ab0011017e0a9800880af0be4004404b825a002201cc04b02e25ab200ac15b002900be60693191805006e0598a4e802b006c1ef81a501f20052016c18f041d005600a805f02da069413782a7054615dc072815505220e4a013c199004e5e0a00ac05f010a002400d805f02da0a9c0068327025a05e40b081e30566069413480e90562195c0c7933702aa0a8c02e820f0192015c1c7808d002a048c01683930342052c0268afa802b0024006825d0b3a0a6c2e4857905ee0bf4017831b04fa052c7408213002a3a9c03d809d06823efc77d80391cb501ee156901705760b8c3dd8733066a01ec7a9409d847208cc732812f214a42b4a5990a0811b034c00d406797fa2d844d58be880bf06941014031aafa1e42012cef5047243da00dc01b034a072c0d9827b02da0acc0128031031e41ca012c1a5039606cc0b68067004a006c36f828707e60f141dd8c9b2ece52a4046805e80630e940184067803606940e581b302da29e40f182b303ce0e8c07283ab131a121432b805c803706940e581b3003605b453c806701fe0392047c8370545009e0cc800b80162df200dc1a5039606cc0b68025003611cc1f9828701f20e9c85b401b834a072c0d981e703c64d1c0b683c50036009c04e816680df10c42628c92803706940e581b3004a056436e806f040e0b540d281cb0dba01bc10383cb02b206cc0f380ff28e6006c0a5826b1fca0b448438fff21123e7c29b8077087612a48bf401b878a052c00480ff034a072c0d99473004a056447e82f7011e006c04ec3930545023e0d281cb0366036a037c3ad040a4b62033c4a502e60a42031ce6d1f6e08b47d5400d914a08ec004800d03ce0bdc0ec863b035204dc42181f6801b00240a9814b07ce0034031823b000e05b408e937900ce3e5c73082371f11018e004800d07ce052c0a98007038a1274251806315f6056413d812100dd003600681a92462333c0ce828a81133e5c9428f8d22fa08bc7c5406f825226da033c0070251018e00482f704ca076202bc1e30231012602480b30a060c7c02b9845000e06cc0ed887680b30a240d38c0300ae276202ac0b300aa01640d3835d0f821eb43f785032a0229045f4405980c6056202ac0b300aa0164031c9d700c6564c10d40638366020202cc055023a02cc02481a71b2e140c1ae87c50db2015e0d9861102c9015608e80b30a0600d41038f9f1fca069c1ae87c10fde54040378adc806b002408e828d04ba4de401a805502b2002c0a582cd040e00dc7cf405580aa00d49bc811d001609740ac816d04823e3202ac03502960b2c4eb81f526f2097408e8055040e05647cf40558012275c12e9379029607d417a87b30fe600d4165811d051a05646cb89a3016607d412e85030b6e26bc2b880e508f6126201ac03502d100ee08480e6806b052c9bc80c703ea0bd43d987f30332039ca908190802f35141348f86801300ec00480d3011e005c0d48376802f015400480d328e65c2c00b818d0712018a00bc05502b600d4a39970b03fa015c13d83190dbe1b74b8c801704dd015e02a800902b600d436f94732e1608841a286dd01a607f418c971904de3f0416782792ccd0156a39800901a601541c48063011d01560d481c0807f00740a5403d88660a8a018c3270c52024c16e4025a43a0b4c131401d8362560c48a808b0fea08cc076400981be0824018801d001200fc174815707aa0fbc103814b004a00dc84784ab094e39f44469094806f325c2cd403180120562014c1850295007602c801c804b0024103815900de0ad483e401d835205441e78009035205440ab85d101be0564014801d004a00c416390ea8063037c1048037014100960048207007e056429b8b51211e03c483e401d835205440ab85d101be00240ac80b1014e082402a96b1003a0fd401883a3004a00f402b401d80aa082432880b9018a007422f40578d9a0cbc48d94170e360dc40298a6b23960a6200ec20901be026c00481a902a2055cb58814f0dbe1b740ac80292d1e09fc194932b0062015c00e80ac80af002410380b10d9a388c04e909880ab00240ac805500ae06a40a880cb2925015e06281a9029e1b7412c822506160c6410f405581be019a004c2090352054402c815700aa09c400486511f8a57842bf9672801306a402a815101be02c410480570a0e002423583cf08be009401ec515023d002602b850700aa09c406f803f01aa00240448031030e0fd4877803d08bd02260d483cf02a1015e0d48151079e015406180b9035205440ab805901aa0c3c02b9127019e097a02bc1a90162016405380890652477443d820900aa02e40a881570ba2015c23580ab019e395a02bc1a900aa09c405c815102ae) (q (ReplayFast.packedGroup 6 0x144009814b0366012c28a806b027e12fc012804c80d701740d9804b00320b5c5fe405d838a275c0b480191461004e0a583a9011a01ec0258023027a016c0e88f8501fa0e1c8258afb002604aa028c14b075202340e281b300f6012c04d8023027a074495f8281077a08d438740018dbe01ec10592af00820004b2c402d8366078c016404d811a012c25f850d228100660d986e9009a014402e869d0752288c7d880191a361bb40d884bf28e101761d48cdc80a30134316802b075234bc66e80511f0e07546a240518d1606cc37486cd14463ec400c97eb1a3501360a5808d0366012c366858303f2029c026862d005601b40f18051012e27ac6368c79036212fc02e967320750146046807b0dba3514a17964a809b1b340a581f9014e160c03580511f0e35140248fc5009a4aba028c1b30d9a052c0fc80a700a231b49298c0f10f90146366814b03f206cc02840a783663154a618619072d01ae0a581f900d600b604681b300960054ab99383005a0fca036c6cd0c5a00ac0368619012d01b663c801500d9025e04681b300960e5c1b484fd09ee348c011805d15d101ae036861900d501b60d9804b0dd227ac63681b1097e14341b6406b83661b34028c39706d2011e27b82a2805700ac04b806b0ba218d431b86cd02ae052c03689d7139605a45118ef719a20c5c02384cd202214fc196805080db025c035814b02ae00dc103815900560234055806d028e05240538f87074602d47cf9039023a05ec07440b580d6055c04b802b00da029c122814702961744144895301b101b60a58157006e081c0ac85d101620a2405a821107d20f3c03640b5847a58041af878716aa3e1c2e6810f07462df2058c3e91d4502ae03583e90c22025c035814b02ae00dc10381590c5a029c7518289079e02da053c09700d6052c0ab8037040e056401585d1028e05240a080a71ffe3e7c9589038814f00dc1449475105a1ed417a80a596ce031a015c097005601ac02f859d0c5a055c0a58159040e00dc843826b07d23bb405286e5015902967768eaf013a5394050909b0c162a6c801870f015604e415982271f4605ec0fd4097805601ac03bc08d053d01263118253059d00ae035862f0d9a1744606814b02be1ba4515859d02ae014c03b8ba703f2023401585cd05ea1f043d88829056e1b5c6a283a302f232e456680a700921192015c06b0c5e1b342e88c0d0296057c3748a2b0b3a055c0298077174e00ac0858acd01030c9c0044077862e40440a181c680db3a7c2d28ea8805718bc035814b06523034345808d0ba2167437486cd02be28ac0ab8053099a2e9c18f806d19721e8c040802a80db01ac317815f011a1b341d1940b19d231f4633878105462b32035c06b0c5e18b403b809700da303203bc06b00ee1674374862d2b7201b638a861f0ae257ec0f692ad00da08343c88204812f01ac051859d0dd218b404b9241143a281c0018715074a094cb094097814a01dc48d806b0b3a1ba404b846519aa270418240a7814e00ca035c14b0162175403540b180ee029465881a91806080c511891b1a36025e0d884c5006606fc375949880d7020c0a5807700d62ff450e81f9012d01ae0a580a50d9a01dc48d84cb016201ac4eb8b5517b206c426287db20122f12035c14b014a1b3403b891b09961a6c31681f919a2184405a8ef72b26094c035860b0a160e12035d41b00d60ca417889a2816b02d40198b7d0222506c19482f0806706c42628033121d02d6375850d23c6324c15787c0816301dc0a580a50c5e16743748053197206a45358203145607e408784650b9a06c426287c11032243c053c6eb23c501de0a580a50c5e167437486cd0c5a03cc05383a9074602c4535805308ca01dc63e40b18352034c0e586dd075203cc0a5869b0dd239a405c80b10baa3ec468d806b158502c607983a9017205b409480b501a60e8c0a580af0162419c66e84bf1a3502e606983a3090a2ba2058c14b01e60ea41d180af01a61b3405894e919a20da41cc83ab216d02c60a581a903961b7c36e86cd03620dcc62a84bf04a65d3483381f31f8102be3668a2313ae28741b989ea814f029436680f302960ea41d180d31f0e029c6018a23173a346c00c868b2e11029e0a58037040e3e1c2ce85d5018209cc85494c304d612fc2aa40a5829618bc374862d0352080c0af80c702d204fc05281cb0dba029c1d483a301ce062428684bf0baa07e48a090a903be0742053c1a903961b7c101813f0b3a06640b4810f0352095c19481bc814b04fc0b480d301ce066448d960b021a1fb40c891d301f501de2ea83728073131404f400f807204f41d183ab07320ea400a80a5014e078c32d800f001a09b2007c16d001e064c06d400f894a04f40f181c32d3605b483d816105660e8c14384870da2005409a820f04a23c641f985d100ee046c00780b118da13cc05c8c852d361a0401580af090a183c25f802903d2528a05cc14b04d639a401540b19dae3ee480e8f53027210d2007c251041e12942438135027a078c0e1969b002a003c0588ed71f72407409c8a30816313dc23d82a9016239a430c89430261003e09e84f703c609442528487026a070cb4d816d0da200540578e770162003c0148e692eba148a058c053090a0a22007c13d09ee1b4400740af99ca18bc0a58cdd19d2132c2428b8680ef) (ReplayFast.packedGroup 6 0x9e01c8015004e00340878031134e00bc10089ec805f00540a581f90baa1404017403180720054013810f02961754366803104021e8c4f54039811a000a018c015004e044c08789a2805f186403e4027802a052c2ea8952803f00046588d39000e12b468d4015829600540098c02802b0004013801f002a19840ac8583040e031c06c8003011a017c2e880371826375c02282ab0181009e001808d00be0aac0008003018e00542c1803716aa1b34330808d0ba2302406090111236068c05f4015802a160c01380390002000c04685d1006205e43a1802e807300045ec80030ba22f24280931900623032013c0010006174401c8c0d2632009c3a1403980ee000a018c62d005607546044027800602341008bc90ba217bc151401f80022f6200cc15b0005004e0ab80028023017c001400987d2000e041800100260024006801113ae246c51886cd0006272c0a58035064201a41d29612800700040048011001a28c450e89f7003228ac1d295090006281a00cc1b50011004e008816880130004006801113ae28c44fb8a23092600244f5850100fd002600080111446275c0068a31092606a43668009054a3bdc139811512360e5a004c0010022288c4eb800d001228c424986cd0c520b0448d8013020e090c7478a1b1d79004e3148093064e3e4412d82b10566078cafe85d704924cda004c01113ae00240098113144641d43e08001002205a408e81a90296124c101816d02520d747c482c30111004e4d180118352080c00080110d9a0064009810f03321a2c48d809f0362052c00f8b7d004e038cb2783a51961007e000801326f20064087809f0022041c00f8cb1074a026200fc0010296246c0fc801f0546142c09d401f8002184cb228cb91f2209ec15981e3006100460008011003300040099379018e00340418bfd0026006400f8023836200f200fc00117da039c5e781b1011d0066000803908622f3a00ac00d1825004e00081a900262f640068c13002a080c5fe946f17d100560d4832928ee0004194801f0032506c9d5831f0026031c0a580a1015a005401182751756220c1a992848047000400a801f0032506c9d58013001a304c36681a917b2052c1cd8c032c36008c1618217007600941608bfc807700040638bbb14da1d0c2a940238002004c063800d18260064011811d247629b2011c001283630345ec82a3129e009423f8bc917fa04541bc401f8002004c00c941b181a4eac125831f0352031c5ec814b243a088ca3b80ad22fa00541cd829718062bac36e862914da30840e58bc9034e12d400f401980260064052814a8033000400c81590296008c7dd8175006e422a011c14b0032004c00680230002246c5aa8c13018e300c5fe86cd01c5008e0d4811480330004009800d01462ff46098bd9018e06c449e8be880270004009819901ce11f425d814b004600640a240238002052c00980230332039c25d847d0076062431381b302c900ee000819903f20b12012c2a323aa03ea011c00100260664011814b004a06240fc803a804b000400981990046131448d800f004a013c1d28196804b57ec0f89524804704fc009c083007e010c0208083007e009400986cd001a01241d28022809333540008611123612ec34e8305037e07c443d8049063e012c96c961e809706a40254041800206a4041891b007e009400986cd001a01045cc804329d2335425d869d060a06fc0f8887b00920e6c18f804b837a1194b4640438002246c31e4041937e052c0fa80a8807f00040128083195500b60008035003500960098025000214d448d81b10026131460c81bf01161f0403097e105860a8c0a5811d02da4a12012c001036214d40378025100a324c0668110804b000429a891b103215142868c928047000448d8b2d2b7e3af2009c001002300346608011001a020c009401983ea0b12009ccf10002246c25d803f1a5500460068132801f1054335866d29f900260008100800b0444000c00501a6000416d400580be0034002813d001e000405f83a300122a0c04d83e907c20eac1e786d1094a07741d485d1131a004c00c801100ea3e1c0ac80a116061944554823f00a6415200cc05f000a0eac252898d002600040ee831f015a30a2009c009010a010418f93628013017c0078001000a0eac25281dd043a0c840bf80ad00320a3c9b1400587565ab404283a90942060402f800f000202fc1f483ab074607742e88321022e0024126800d00ae1944009870f000a014c07b9304803326341d183a918522c0c31540138026052a007c05f001d004e0578a3080030e8c0e281b300f6012c1d4814b00ba009401680010586056413382710a62004c00c851500d6031c0c4813f03f212fc03290a70252074414280ff2cb100660d9800104ce0714138853102b20ea436f807b0096008c09e805b0086412a009c1c50366012c6428c131a7234ac099828309fa1a2c0d884bf1b965e0a000c025005a01740a583a9038a06cc0258013243a00646098d391a5604cc0fc81b1097e40ec46483ab00010066012802d0026487402e814b075206cc3668019018e062409f819703f212fc286861909fa05dc0c880712cb10066012805d075206cc00c8bfd18062f240d884bf0d0e13f40334025838a039c5f4801919e1004e02e8051002607140d9804b004a034403c402580ba))) (q (q (ReplayFast.packedGroup 4 0x6c00981a9001600540038005158600e41938215005a009c00f402d807205e2013c039002e009cae0802b800232c2013c00d1a6a1a2c42282e11a6221ec975401b802600aa005c00102c2000c02f80b3000a004c511800b1a36131407a400b8002001400a81610026288c059811300b20152003c001000e00d40098001000e006c00a800514aa044c0a6828902b204744e4805502da41b2003c005000e00340098d38800f052c009800b000e001400a82890056043c013402b800a288a013c00302b2081c00a803705ea08ac3d680b10f8205241ae400b8026002a010c10f02d1002e0028188800f052c00380390002066401586e9000a1674bc881d7040e2de40ac800b2cad001e00a800700420004b274021800206643668b7d0642011c034400780023112002c001002a009c002814b0baa07e4003802d00623112003c001004e001c0158015029607e42ea80050b3a00840598a7d03520c7c0568619012a06ba010c001004e0664003802b000a008430986191886506c043879106520b0c0f040218002009c0038015029607e42ea800500e600bc411821522a620e40188021188500c630c804700f9001601c802704020012003c039004e00141008015004e052c0008007198100be000891b00f9001e00081f90baa001c48d964500f9) (ReplayFast.packedGroup 3 0x82008c00514510036002800d1a8500060008005096a009451484b5004a001c25d8ce480030044009814b004a0054002802703f2001c7578a290002242a013c013004a34ba00bc039002d00060008242804b00e41554021800232aa00fc001123500760008a86803700040cc400b80020b62003c001196d000e00a8189000e052c0018001007206642e884c704020642003c0010312066400a8197029600840704005800a001c0098188800f000400a814b000a0034009801b000e246c005801f1962347c262801d19c1007e015810f004a346a005c001000e006c009800d001600540028ab9020a2b1c6518aa4800f)) (q (ReplayFast.packedGroup 2 0x73c0028fb700c600a4a72809d2755000600a810f0976000c0a581cf00025f3400580bb044e3edc031823329aa3e8a005d7cd002a003434e8003039e001417281ff1ce60074092816280070014006801f00223394005800300263464005801f002a024459740038026143400a80330005002e00d800b0046) (ReplayFast.packedGroup 1 0x12006400280071452001467280130006001425d8015021e000400581ff002e003c2808c78801705c40058159276e0202005c0030296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41143 : (runProg 6 (evenMask 217) (s41143,get4 s41143 0) p41143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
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
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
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
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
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
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h77 h84 h90 h91 h93 h98 h100 h107 h110 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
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
  have u13 := (R u77 Z599 77)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R Z7205 u28 28),(R u1 Z3 1)⟩,⟨Z897,(R (R Z4870 u76 76) u107 107),Z897,Z897⟩,⟨Z1899,(R Z5404 u90 90),Z1899,Z1899⟩,⟨Z2758,Z6450,Z2758,Z2758⟩⟩,⟨⟨Z271,Z3886,Z7515,Z271⟩,⟨Z1112,Z5004,Z1112,Z1112⟩,⟨(R u57 Z2095 57),Z5749,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z6757,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4274 u90 90),(R Z7735 u28 28),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u91 Z1377 91),(R Z5138 u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u62 Z2365 62),Z5824,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3260 u125 125),Z6884,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z705,(R (R Z4683 u56 56) u120 120),Z705,Z705⟩,⟨Z1659,(R Z5277 u107 107),Z1659,Z1659⟩,⟨Z2556,(R Z6062 u28 28),Z2556,Z2556⟩,⟨Z3503,Z7048,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3764,(R Z7252 u28 28),(R u65 Z25 65)⟩,⟨(R u91 Z958 91),(R Z4888 u76 76),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1940,Z5616,Z1940,Z1940⟩,⟨(R u126 Z2806 126),(R Z6562 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4038 u56 56) u76 76) u120 120),Z7550,(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5020,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u98 Z2171 98),(R (R Z5765 u56 56) u120 120),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u121 Z3045 121),Z6794,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4462,(R Z7764 u28 28),(R Z491 u90 90)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5161 u84 84) u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2430,Z5843,Z2430,Z2430⟩,⟨Z3328,Z6904,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z751 71),(R Z4747 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1746 98),Z5302,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2620,Z6150,Z2620,Z2620⟩,⟨Z3545,(R Z7085 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3808,Z7412,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1023,(R Z4914 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5712,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2850 u56 56),Z6682,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4099,(R Z7591 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z5043,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2252,(R (R Z5787 u56 56) u120 120),Z2252,Z2252⟩,⟨Z3117,Z6814,Z3117,Z3117⟩⟩,⟨⟨Z555,(R (R Z4579 u56 56) u120 120),Z7849,Z555⟩,⟨Z1588,(R Z5188 u84 84),Z1588,Z1588⟩,⟨Z2472,(R (R Z5866 u56 56) u120 120),Z2472,Z2472⟩,⟨Z3385,Z6970,Z3385,Z3385⟩⟩,⟨⟨Z794,(R (R Z4768 u76 76) u90 90),Z794,Z794⟩,⟨(R Z1790 u36 36),(R Z5366 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2658,(R Z6310 u28 28),Z2658,Z2658⟩,⟨Z3615,(R Z7131 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z7471,Z141⟩,⟨Z1079,(R Z4942 u90 90),Z1079,Z1079⟩,⟨Z2030,Z5728,Z2030,Z2030⟩,⟨(R u57 Z2938 57),Z6733,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7688 u28 28),(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5066 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2318 u13 13),(R Z5806 u107 107),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u126 Z3204 126),(R Z6844 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z652,Z4623,Z652,Z652⟩,⟨Z1634,Z5243,Z1634,Z1634⟩,⟨(R Z2504 u110 110),Z5986,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3451,Z7016,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 (R u98 Z1856 98) 100),(R (R Z5383 u90 90) u107 107),(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨(R u100 Z2695 100),Z6382,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3689,Z7168,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z7216,(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R (R Z4874 u76 76) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1909,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1909,Z1909⟩,⟨(R Z2767 u125 125),Z6498,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z288,Z3971,Z7519,Z288⟩,⟨Z1116,Z5008,Z1116,Z1116⟩,⟨(R u121 Z2126 121),(R Z5753 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6763,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z446,(R Z4283 u90 90),(R Z7748 u28 28),Z446⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2402,Z5828,Z2402,Z2402⟩,⟨(R u126 Z3293 126),Z6889,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4709 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5283 u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2582,Z6094,Z2582,Z2582⟩,⟨Z3512,Z7068,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,Z7261,(R u65 Z32 65)⟩,⟨Z973,(R (R (R Z4895 u56 56) u76 76) u120 120),Z973,Z973⟩,⟨(R u98 Z1956 98),Z5632,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u126 Z2818 126),Z6594,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4047 u76 76),Z7562,(R u7 Z310 7)⟩,⟨(R u7 Z1146 7),(R Z5025 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,Z5769,Z2196,Z2196⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6799,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z500,(R Z4518 u107 107),(R Z7768 u28 28),Z500⟩,⟨Z1553,(R Z5167 u84 84),Z1553,Z1553⟩,⟨(R Z2448 u107 107),(R (R Z5850 u56 56) u120 120),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3352,Z6915,Z3352,Z3352⟩⟩,⟨⟨Z771,(R (R Z4751 u76 76) u84 84),Z771,Z771⟩,⟨(R u100 (R u98 Z1752 98) 100),Z5308,(R u100 (R u98 Z1752 98) 100),(R u100 (R u98 Z1752 98) 100)⟩,⟨Z2640,Z6162,Z2640,Z2640⟩,⟨Z3550,(R Z7097 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,Z7420,(R u65 Z69 65)⟩,⟨(R Z1049 u29 29),(R Z4919 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1997 7),Z5716,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2865,Z6702,Z2865,Z2865⟩⟩,⟨⟨Z334,Z4118,(R Z7595 u28 28),Z334⟩,⟨Z1187,Z5047,Z1187,Z1187⟩,⟨Z2261,(R Z5791 u107 107),Z2261,Z2261⟩,⟨Z3121,Z6825,Z3121,Z3121⟩⟩,⟨⟨Z564,(R Z4590 u107 107),Z564,Z564⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z5195 u90 90),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R Z2480 u64 64),(R (R Z5870 u56 56) u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3413,Z6976,Z3413,Z3413⟩⟩,⟨⟨Z804,(R Z4778 u76 76),Z804,Z804⟩,⟨(R Z1817 u107 107),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2662,Z6334,Z2662,Z2662⟩,⟨Z3642,(R Z7135 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3873,Z7485,(R Z164 u36 36)⟩,⟨Z1095,(R Z4946 u90 90),Z1095,Z1095⟩,⟨(R (R Z2056 u36 36) u56 56),Z5732,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u57 Z2942 57),(R Z6738 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4191 u90 90),(R Z7693 u28 28),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),(R Z5072 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2332,(R (R (R Z5811 u56 56) u107 107) u120 120),Z2332,Z2332⟩,⟨Z3211,Z6854,Z3211,Z3211⟩⟩,⟨⟨(R (R Z675 u13 13) u30 30),(R (R Z4639 u56 56) u120 120),(R (R Z675 u13 13) u30 30),(R (R Z675 u13 13) u30 30)⟩,⟨Z1641,Z5260,Z1641,Z1641⟩,⟨(R u57 Z2512 57),Z6006,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3456,Z7024,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z849 65),(R Z4855 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 (R u98 Z1860 98) 100),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨Z2719,Z6395,Z2719,Z2719⟩,⟨Z3694,Z7189,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,Z7227,(R u1 Z15 1)⟩,⟨Z917,(R Z4879 u76 76),Z917,Z917⟩,⟨(R Z1920 u69 69),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2772,Z6518,Z2772,Z2772⟩⟩,⟨⟨Z292,(R Z4010 u76 76),(R Z7526 u28 28),Z292⟩,⟨Z1124,(R Z5012 u107 107),Z1124,Z1124⟩,⟨Z2149,(R Z5757 u107 107),Z2149,Z2149⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6783 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z457,(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7753 u28 28),Z457⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5150 u84 84),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2409,Z5834,Z2409,Z2409⟩,⟨(R u126 Z3306 126),Z6894,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4726 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),(R (R Z5289 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u98 Z2589 98),Z6114,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3521,Z7077,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,Z7288,(R u1 Z36 1)⟩,⟨Z980,(R (R (R Z4902 u56 56) u76 76) u120 120),Z980,Z980⟩,⟨(R u98 Z1969 98),(R (R Z5644 u56 56) u120 120),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2838,Z6646,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z317 7),Z4078,(R Z7568 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5029,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2210,(R (R Z5776 u56 56) u120 120),Z2210,Z2210⟩,⟨(R (R Z3093 u28 28) u64 64),Z6803,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4543 u56 56) u120 120),Z7822,(R Z518 u27 27)⟩,⟨(R (R Z1575 u27 27) u29 29),(R Z5174 u84 84),(R (R Z1575 u27 27) u29 29),(R (R Z1575 u27 27) u29 29)⟩,⟨(R Z2452 u107 107),(R (R Z5857 u56 56) u120 120),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3359,Z6947,Z3359,Z3359⟩⟩,⟨⟨Z777,(R (R Z4758 u76 76) u84 84),Z777,Z777⟩,⟨(R u98 Z1756 98),Z5312,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2646,Z6182,Z2646,Z2646⟩,⟨Z3568,(R Z7108 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R Z7434 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,Z4929,Z1056,Z1056⟩,⟨(R u71 Z2013 71),(R Z5720 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2872 u120 120),Z6717,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4138 u84 84),Z7628,(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),Z5053,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2268 u36 36),(R Z5795 u107 107),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6833,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u93 (R u77 Z628 77) 93),(R Z4599 u107 107),(R u93 (R u77 Z628 77) 93),(R u93 (R u77 Z628 77) 93)⟩,⟨Z1606,(R Z5201 u90 90),Z1606,Z1606⟩,⟨Z2489,Z5954,Z2489,Z2489⟩,⟨Z3425,Z6986,Z3425,Z3425⟩⟩,⟨⟨Z808,(R (R (R Z4790 u76 76) u90 90) u107 107),Z808,Z808⟩,⟨(R u100 (R u98 Z1848 98) 100),(R Z5374 u90 90),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2666,Z6350,Z2666,Z2666⟩,⟨Z3649,Z7154,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,Z7494,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1101 u30 30),(R Z4951 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u100 Z2067 100),Z5739,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2946 57),Z6746,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4223,Z7702,(R u71 Z370 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5081 u84 84) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z5815 u56 56) u107 107) u120 120),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R Z3234 u64 64),Z6870,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u77 Z679 77),Z4651,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1649,(R (R Z5265 u56 56) u120 120),Z1649,Z1649⟩,⟨(R u121 Z2538 121),Z6022,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3471,Z7035,Z3471,Z3471⟩⟩,⟨⟨Z864,(R Z4860 u76 76),Z864,Z864⟩,⟨(R u100 Z1864 100),(R Z5393 u90 90),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2741,(R Z6410 u28 28),Z2741,Z2741⟩,⟨Z3710,Z7195,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7241,(R u65 Z19 65)⟩,⟨(R Z941 u27 27),(R Z4883 u76 76),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1924,Z5604,Z1924,Z1924⟩,⟨(R u62 Z2789 62),(R Z6542 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4022 u76 76),(R Z7530 u28 28),(R Z296 u69 69)⟩,⟨Z1129,Z5016,Z1129,Z1129⟩,⟨(R Z2161 u34 34),Z5761,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u57 Z3021 57),Z6790,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z484,Z4430,(R Z7759 u28 28),Z484⟩,⟨(R u93 (R u77 Z1487 77) 93),(R Z5155 u84 84),(R u93 (R u77 Z1487 77) 93),(R u93 (R u77 Z1487 77) 93)⟩,⟨Z2420,Z5838,Z2420,Z2420⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z4734 u76 76),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R u100 (R u98 Z1740 98) 100),(R (R Z5295 u56 56) u120 120),(R u100 (R u98 Z1740 98) 100),(R u100 (R u98 Z1740 98) 100)⟩,⟨(R u98 Z2605 98),(R Z6130 u28 28),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3530,Z7081,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,Z7400,(R u1 Z41 1)⟩,⟨Z989,(R Z4908 u84 84),Z989,Z989⟩,⟨(R u7 Z1984 7),(R Z5708 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2846 u56 56),Z6666,(R Z2846 u56 56),(R Z2846 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4086 u107 107),Z7584,(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z5036,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,(R (R Z5783 u56 56) u120 120),Z2245,Z2245⟩,⟨Z3105,Z6807,Z3105,Z3105⟩⟩,⟨⟨Z548,Z4562,Z7834,Z548⟩,⟨(R u93 Z1581 93),(R Z5181 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2461,(R (R Z5861 u56 56) u120 120),Z2461,Z2461⟩,⟨Z3376,(R Z6961 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z783,(R (R Z4762 u76 76) u84 84),Z783,Z783⟩,⟨Z1765,(R Z5351 u90 90),Z1765,Z1765⟩,⟨Z2652,Z6218,Z2652,Z2652⟩,⟨Z3610,Z7125,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,(R Z7447 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1067 93),Z4933,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2021 71),(R Z5724 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2876 u120 120),Z6725,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4162 u84 84),(R Z7647 u28 28),(R u7 Z342 7)⟩,⟨Z1210,(R Z5062 u84 84),Z1210,Z1210⟩,⟨(R u100 Z2285 100),(R Z5801 u107 107),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6837,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u93 (R u77 Z635 77) 93),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u93 (R u77 Z635 77) 93),(R u93 (R u77 Z635 77) 93)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5207 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2500,Z5971,Z2500,Z2500⟩,⟨Z3433,(R Z6995 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4797 u76 76) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1852 100),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2681,(R Z6362 u28 28),Z2681,Z2681⟩,⟨Z3665,Z7161,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z267,Z3881,(R Z7502 u28 28),Z267⟩,⟨Z1106,Z4987,Z1106,Z1106⟩,⟨(R Z2080 u120 120),(R (R Z5744 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2951 121),Z6752,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4242 u56 56) u120 120),Z7728,(R u1 Z395 1)⟩,⟨(R u91 Z1373 91),(R Z5120 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2358 62),Z5819,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3255,Z6880,Z3255,Z3255⟩⟩,⟨⟨Z689,Z4670,Z689,Z689⟩,⟨Z1654,Z5271,Z1654,Z1654⟩,⟨(R u121 Z2547 121),Z6031,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3495,Z7040,Z3495,Z3495⟩⟩,⟨⟨Z879,(R Z4866 u76 76),Z879,Z879⟩,⟨Z1893,(R Z5397 u90 90),Z1893,Z1893⟩,⟨Z2748,Z6430,Z2748,Z2748⟩,⟨Z3719,Z7201,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,Z7211,(R u1 Z4 1)⟩,⟨Z909,(R (R Z4871 u76 76) u107 107),Z909,Z909⟩,⟨Z1900,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1900,Z1900⟩,⟨Z2761,Z6466,Z2761,Z2761⟩⟩,⟨⟨Z284,Z3899,Z7516,Z284⟩,⟨Z1113,Z5005,Z1113,Z1113⟩,⟨(R u121 Z2115 121),(R (R Z5750 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),Z6760,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4275 u90 90),(R Z7736 u28 28),(R u65 Z428 65)⟩,⟨(R u91 Z1384 91),(R Z5140 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u62 Z2367 62),(R (R Z5825 u56 56) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3261 u125 125),Z6886,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z710 7),Z4691,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z5279 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6074,Z2560,Z2560⟩,⟨Z3505,Z7049,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R Z7253 u28 28),(R u65 Z26 65)⟩,⟨(R u91 Z961 91),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1949 u34 34),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u126 Z2807 126),(R Z6565 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4039 u56 56) u76 76) u120 120),Z7554,(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5021 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u98 Z2177 98),Z5766,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u121 Z3046 121),Z6795,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4466,(R Z7765 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2431,(R (R Z5844 u56 56) u120 120),Z2431,Z2431⟩,⟨Z3337,Z6905,Z3337,Z3337⟩⟩,⟨⟨Z758,(R (R (R Z4748 u56 56) u76 76) u120 120),Z758,Z758⟩,⟨(R u100 (R u98 Z1749 98) 100),Z5303,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨Z2623,Z6154,Z2623,Z2623⟩,⟨Z3546,Z7091,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3809,(R Z7413 u28 28),(R u65 Z66 65)⟩,⟨(R Z1044 u29 29),(R Z4915 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1993 7),Z5713,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2862,Z6690,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4110 u56 56) u120 120),(R Z7592 u28 28),(R u71 Z331 71)⟩,⟨Z1182,(R (R Z5044 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2254,Z5788,Z2254,Z2254⟩,⟨Z3118,Z6816,Z3118,Z3118⟩⟩,⟨⟨Z557,Z4582,Z7851,Z557⟩,⟨Z1589,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1589,Z1589⟩,⟨(R Z2475 u64 64),(R (R Z5867 u56 56) u120 120),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3386,Z6971,Z3386,Z3386⟩⟩,⟨⟨Z798,(R Z4771 u76 76),Z798,Z798⟩,⟨Z1791,(R Z5367 u90 90),Z1791,Z1791⟩,⟨Z2659,Z6322,Z2659,Z2659⟩,⟨Z3616,(R Z7132 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z155,Z3864,Z7481,Z155⟩,⟨Z1082,(R (R Z4943 u90 90) u107 107),Z1082,Z1082⟩,⟨(R Z2052 u36 36),(R (R Z5729 u56 56) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2939 57),Z6734,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7690 u28 28),(R u71 Z363 71)⟩,⟨(R Z1232 u120 120),(R Z5067 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2319 u13 13),(R Z5807 u107 107),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u126 Z3206 126),(R Z6845 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z663,Z4627,Z663,Z663⟩,⟨Z1637,(R (R Z5244 u56 56) u120 120),Z1637,Z1637⟩,⟨(R Z2506 u110 110),(R Z5990 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3452,Z7020,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z840 65),(R Z4849 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 (R u98 Z1857 98) 100),(R (R Z5384 u90 90) u107 107),(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨(R u100 Z2700 100),Z6386,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3690,Z7169,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R Z7217 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4875 u76 76) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1911,(R Z5410 u90 90),Z1911,Z1911⟩,⟨(R Z2769 u125 125),Z6506,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z289,(R Z3974 u76 76),Z7520,Z289⟩,⟨Z1118,(R (R Z5009 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R Z5754 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6779,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z452,(R Z4286 u90 90),(R Z7750 u28 28),Z452⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5146 u84 84),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2404,(R (R Z5829 u56 56) u120 120),Z2404,Z2404⟩,⟨(R u126 Z3294 126),Z6890,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4711 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5286,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2584 u34 34),Z6102,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3515,Z7069,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,Z7283,(R u65 Z33 65)⟩,⟨Z974,(R (R (R Z4898 u56 56) u76 76) u120 120),Z974,Z974⟩,⟨(R u98 Z1957 98),Z5634,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2821 u120 120),Z6630,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4054,Z7563,(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,(R (R Z5771 u56 56) u120 120),Z2198,Z2198⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6800,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4523,Z7792,(R Z514 u27 27)⟩,⟨Z1562,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1562,Z1562⟩,⟨(R Z2449 u107 107),(R (R Z5851 u56 56) u120 120),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3353,Z6934,Z3353,Z3353⟩⟩,⟨⟨Z772,(R (R (R Z4752 u76 76) u84 84) u90 90),Z772,Z772⟩,⟨(R u100 (R u98 Z1753 98) 100),Z5309,(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,⟨Z2643,Z6166,Z2643,Z2643⟩,⟨Z3551,Z7103,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3824,Z7421,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u93 Z1051 93),(R Z4921 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2007 71),(R Z5717 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2866,Z6710,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z335 7),Z4119,(R Z7596 u28 28),(R u7 Z335 7)⟩,⟨Z1193,(R (R Z5048 u56 56) u120 120),Z1193,Z1193⟩,⟨(R Z2263 u36 36),(R Z5792 u107 107),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3123,(R Z6829 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R Z569 u28 28),(R Z4594 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u93 Z1594 93),(R Z5197 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2485,Z5871,Z2485,Z2485⟩,⟨Z3415,Z6978,Z3415,Z3415⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 (R u98 Z1845 98) 100),(R Z5371 u90 90),(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨Z2663,Z6335,Z2663,Z2663⟩,⟨Z3644,(R Z7136 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3874,Z7486,(R Z165 u36 36)⟩,⟨(R Z1097 u30 30),(R Z4947 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u100 Z2057 100),Z5734,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2943 57),Z6743,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4211,(R Z7694 u28 28),(R u71 Z367 71)⟩,⟨(R u57 Z1245 57),(R (R Z5075 u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u77 Z2334 77),(R Z5812 u107 107),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3231,Z6865,Z3231,Z3231⟩⟩,⟨⟨(R (R Z676 u13 13) u30 30),Z4646,(R (R Z676 u13 13) u30 30),(R (R Z676 u13 13) u30 30)⟩,⟨Z1643,Z5261,Z1643,Z1643⟩,⟨(R u57 Z2515 57),Z6010,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3458,Z7025,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1861 100),(R (R Z5388 u90 90) u107 107),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2731,Z6398,Z2731,Z2731⟩,⟨Z3696,Z7191,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,Z7234,(R u1 Z16 1)⟩,⟨Z921,(R (R (R Z4880 u56 56) u76 76) u120 120),Z921,Z921⟩,⟨(R Z1921 u69 69),(R (R (R Z5416 u56 56) u90 90) u120 120),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u62 Z2777 62),Z6522,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z293,(R Z4011 u76 76),(R Z7527 u28 28),Z293⟩,⟨Z1126,Z5013,Z1126,Z1126⟩,⟨(R Z2157 u34 34),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3018,Z6786,Z3018,Z3018⟩⟩,⟨⟨Z459,(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7755 u28 28),Z459⟩,⟨(R u91 Z1427 91),(R Z5151 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2411,(R (R Z5835 u56 56) u120 120),Z2411,Z2411⟩,⟨(R Z3315 u120 120),Z6895,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4727 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),Z5290,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u98 Z2592 98),Z6118,(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3524,Z7078,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,Z7289,(R u1 Z37 1)⟩,⟨Z982,(R Z4903 u76 76),Z982,Z982⟩,⟨(R Z1974 u110 110),(R (R Z5647 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2839,Z6650,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z319 71),Z4079,(R Z7578 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z5030,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2212,Z5777,Z2212,Z2212⟩,⟨(R (R Z3094 u28 28) u64 64),Z6804,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z519 u27 27),Z4551,Z7824,(R Z519 u27 27)⟩,⟨(R Z1578 u27 27),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2453 u107 107),Z5858,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3372,Z6953,Z3372,Z3372⟩⟩,⟨⟨Z779,(R (R (R Z4759 u76 76) u84 84) u107 107),Z779,Z779⟩,⟨(R u98 Z1757 98),(R Z5341 u90 90),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2648,Z6190,Z2648,Z2648⟩,⟨Z3569,Z7112,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,Z7440,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1058 93),Z4930,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2016 71),(R Z5721 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2873 u120 120),Z6718,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4150 u84 84),Z7630,(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R (R Z5054 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u100 Z2279 100),(R Z5797 u107 107),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u62 Z3181 62),Z6834,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u77 Z629 77),(R Z4602 u107 107),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1614,(R Z5204 u90 90),Z1614,Z1614⟩,⟨Z2490,Z5958,Z2490,Z2490⟩,⟨Z3427,Z6989,Z3427,Z3427⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4791 u76 76) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1849 100),(R Z5375 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2668,Z6354,Z2668,Z2668⟩,⟨Z3651,Z7155,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,Z7495,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),Z4980,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u100 Z2069 100),(R (R Z5740 u56 56) u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2947 57),Z6749,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z386,Z4227,Z7703,Z386⟩,⟨(R Z1312 u28 28),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2351 62),(R Z5816 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3237,Z6874,Z3237,Z3237⟩⟩,⟨⟨(R u77 Z680 77),(R (R Z4661 u56 56) u120 120),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1650,Z5266,Z1650,Z1650⟩,⟨(R u121 Z2541 121),Z6026,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3472,Z7036,Z3472,Z3472⟩⟩,⟨⟨Z873,(R Z4862 u76 76),Z873,Z873⟩,⟨(R u100 Z1869 100),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2743,(R Z6411 u28 28),Z2743,Z2743⟩,⟨Z3713,Z7198,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,Z7244,(R u65 Z21 65)⟩,⟨(R Z942 u27 27),(R Z4885 u76 76),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1926,(R (R Z5605 u56 56) u120 120),Z1926,Z1926⟩,⟨(R u62 Z2790 62),(R Z6550 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4026 u76 76),Z7535,(R Z297 u69 69)⟩,⟨(R u7 Z1132 7),Z5017,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u34 34),Z5762,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u57 Z3029 57),Z6791,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4434 u107 107),(R Z7760 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R Z5156 u84 84),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨Z2423,(R (R Z5840 u56 56) u120 120),Z2423,Z2423⟩,⟨Z3321,Z6899,Z3321,Z3321⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z4741 u76 76),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u100 (R u98 Z1741 98) 100),Z5299,(R u100 (R u98 Z1741 98) 100),(R u100 (R u98 Z1741 98) 100)⟩,⟨Z2608,Z6134,Z2608,Z2608⟩,⟨Z3531,Z7082,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,Z7407,(R u65 Z62 65)⟩,⟨(R Z992 u28 28),(R Z4910 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1986 7),Z5709,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2847 u56 56),Z6670,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4091,Z7586,(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z5038,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2246,Z5784,Z2246,Z2246⟩,⟨Z3106,(R Z6808 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z550,Z4567,Z7841,Z550⟩,⟨(R u93 Z1582 93),(R Z5182 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2463,Z5862,Z2463,Z2463⟩,⟨Z3380,Z6964,Z3380,Z3380⟩⟩,⟨⟨Z784,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z784,Z784⟩,⟨Z1779,(R Z5363 u90 90),Z1779,Z1779⟩,⟨Z2655,Z6226,Z2655,Z2655⟩,⟨Z3611,Z7126,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,(R Z7448 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u69 69),(R (R Z4934 u56 56) u120 120),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2022 71),Z5725,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2877,Z6728,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z343 7),(R Z4163 u84 84),(R Z7648 u28 28),(R u7 Z343 7)⟩,⟨Z1222,(R Z5063 u84 84),Z1222,Z1222⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5803 u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u126 Z3200 126),Z6838,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u93 (R u77 Z641 77) 93),(R Z4614 u107 107),(R u93 (R u77 Z641 77) 93),(R u93 (R u77 Z641 77) 93)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5236,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2501 u110 110),Z5974,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3434,(R Z6996 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4798 u76 76) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1853 100),(R Z5380 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2689 u36 36) u56 56),Z6366,(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩,⟨Z3670,Z7163,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z268,Z3882,Z7510,Z268⟩,⟨Z1108,(R (R Z4988 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2083,Z5745,Z2083,Z2083⟩,⟨(R u121 Z2952 121),Z6753,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4243 u56 56) u120 120),Z7730,(R u65 Z415 65)⟩,⟨(R u91 Z1374 91),(R Z5121 u84 84),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u62 Z2360 62),(R (R Z5820 u56 56) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3257,Z6881,Z3257,Z3257⟩⟩,⟨⟨Z690,Z4671,Z690,Z690⟩,⟨Z1655,Z5273,Z1655,Z1655⟩,⟨(R u121 Z2548 121),Z6046,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3498,Z7042,Z3498,Z3498⟩⟩,⟨⟨Z882,(R Z4867 u76 76),Z882,Z882⟩,⟨Z1894,(R Z5399 u90 90),Z1894,Z1894⟩,⟨Z2749,Z6434,Z2749,Z2749⟩,⟨Z3722,Z7202,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z7212,(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4872 u76 76) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1903,(R Z5406 u90 90),Z1903,Z1903⟩,⟨Z2764,Z6486,Z2764,Z2764⟩⟩,⟨⟨Z285,(R Z3903 u84 84),Z7517,Z285⟩,⟨Z1114,Z5006,Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R (R Z5751 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6761,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4278 u90 90) u107 107),(R Z7737 u28 28),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u91 Z1386 91),(R Z5141 u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u62 Z2368 62),Z5826,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R Z3263 u125 125),Z6887,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4699 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5281 u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2573,Z6078,Z2573,Z2573⟩,⟨Z3506,Z7050,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R Z7254 u28 28),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z4892 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u98 Z1951 98),(R Z5623 u107 107),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u126 Z2815 126),(R Z6566 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4042 u76 76),Z7555,(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z5023 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2185 u110 110),Z5767,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6796 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z493,Z4467,(R Z7766 u28 28),Z493⟩,⟨(R u126 Z1542 126),(R (R Z5163 u84 84) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2435,(R (R Z5847 u56 56) u120 120),Z2435,Z2435⟩,⟨Z3341,Z6906,Z3341,Z3341⟩⟩,⟨⟨Z768,(R Z4749 u76 76),Z768,Z768⟩,⟨(R u100 (R u98 Z1750 98) 100),(R (R Z5304 u56 56) u120 120),(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,⟨Z2632,Z6155,Z2632,Z2632⟩,⟨Z3547,Z7093,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,Z7418,(R u65 Z67 65)⟩,⟨Z1046,(R Z4917 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R (R Z5714 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2863,Z6694,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4111 u56 56) u120 120),(R Z7593 u28 28),(R u71 Z332 71)⟩,⟨Z1183,Z5045,Z1183,Z1183⟩,⟨Z2255,(R Z5789 u107 107),Z2255,Z2255⟩,⟨Z3119,Z6818,Z3119,Z3119⟩⟩,⟨⟨Z559,Z4586,Z559,Z559⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R Z2477 u64 64),Z5868,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3388,(R Z6972 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z799,(R Z4774 u76 76),Z799,Z799⟩,⟨(R u100 Z1794 100),(R Z5368 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2660,Z6326,Z2660,Z2660⟩,⟨Z3619,(R Z7133 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z162,Z3866,Z7483,Z162⟩,⟨Z1088,(R Z4944 u90 90),Z1088,Z1088⟩,⟨(R (R Z2053 u36 36) u56 56),Z5730,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u57 Z2940 57),Z6735,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4182 u84 84),(R Z7691 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2320 u13 13),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u126 Z3208 126),(R Z6846 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z667,Z4635,Z667,Z667⟩,⟨Z1638,Z5258,Z1638,Z1638⟩,⟨Z2507,Z5994,Z2507,Z2507⟩,⟨Z3454,Z7021,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4850 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 (R u98 Z1858 98) 100),(R (R Z5385 u90 90) u107 107),(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨(R u100 Z2706 100),Z6390,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3691,Z7171,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,Z7223,(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R Z4876 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1914,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1914,Z1914⟩,⟨(R Z2770 u125 125),Z6510,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z290,(R (R Z3978 u76 76) u84 84),Z7521,Z290⟩,⟨Z1119,Z5010,Z1119,Z1119⟩,⟨(R Z2131 u107 107),(R Z5755 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6780,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z453,(R Z4291 u90 90),(R Z7751 u28 28),Z453⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5148 u84 84) u107 107),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2407,(R (R Z5832 u56 56) u120 120),Z2407,Z2407⟩,⟨(R u126 Z3302 126),(R Z6891 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4722 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z5287,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u34 34),Z6110,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3517,Z7071,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3783,Z7284,(R (R u65 Z34 65) u69 69)⟩,⟨Z976,(R Z4900 u76 76),Z976,Z976⟩,⟨(R u98 Z1962 98),(R (R Z5635 u56 56) u120 120),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2825,Z6638,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),Z4055,Z7564,(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5027 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,Z5772,Z2204,Z2204⟩,⟨Z3071,Z6801,Z3071,Z3071⟩⟩,⟨⟨Z515,Z4527,Z7818,Z515⟩,⟨Z1563,(R Z5172 u84 84),Z1563,Z1563⟩,⟨(R Z2450 u107 107),Z5852,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3355,Z6940,Z3355,Z3355⟩⟩,⟨⟨Z774,(R (R Z4755 u76 76) u84 84),Z774,Z774⟩,⟨(R u100 (R u98 Z1754 98) 100),(R (R Z5310 u56 56) u120 120),(R u100 (R u98 Z1754 98) 100),(R u100 (R u98 Z1754 98) 100)⟩,⟨Z2644,Z6174,Z2644,Z2644⟩,⟨Z3564,Z7105,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3825,(R Z7424 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1053,Z4926,Z1053,Z1053⟩,⟨(R u71 Z2010 71),(R Z5718 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2868,Z6713,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4126 u84 84) u90 90),Z7615,(R u7 Z336 7)⟩,⟨Z1196,(R (R Z5051 u56 56) u120 120),Z1196,Z1196⟩,⟨(R Z2264 u36 36),(R (R (R Z5793 u56 56) u107 107) u120 120),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6830,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4595 u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u91 Z1597 91),(R Z5198 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2487,(R (R Z5872 u56 56) u120 120),Z2487,Z2487⟩,⟨Z3422,Z6979,Z3422,Z3422⟩⟩,⟨⟨(R Z806 u76 76),(R Z4782 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 (R u98 Z1846 98) 100),(R Z5372 u90 90),(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨Z2664,Z6338,Z2664,Z2664⟩,⟨Z3645,Z7141,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3875,Z7490,(R Z166 u36 36)⟩,⟨(R Z1098 u30 30),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2058,(R (R Z5735 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u57 Z2944 57),Z6744,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4215,(R Z7695 u28 28),(R u71 Z368 71)⟩,⟨Z1296,(R (R Z5077 u84 84) u90 90),Z1296,Z1296⟩,⟨(R u77 Z2336 77),(R Z5813 u107 107),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R Z3232 u64 64),Z6866,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z677 u13 13) u30 30),Z4647,(R (R Z677 u13 13) u30 30),(R (R Z677 u13 13) u30 30)⟩,⟨Z1644,Z5262,Z1644,Z1644⟩,⟨(R u57 Z2518 57),Z6014,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3469,Z7026,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z856 65),(R Z4858 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1862 100),(R (R Z5389 u90 90) u107 107),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2735,Z6406,Z2735,Z2735⟩,⟨Z3707,(R Z7192 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R Z7238 u28 28),(R u1 Z17 1)⟩,⟨(R Z938 u27 27),(R Z4881 u76 76),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1922 u69 69),(R Z5417 u90 90),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u62 Z2780 62),Z6526,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4014 u76 76) u107 107),(R Z7528 u28 28),(R Z294 u69 69)⟩,⟨Z1127,Z5014,Z1127,Z1127⟩,⟨Z2159,(R Z5759 u107 107),Z2159,Z2159⟩,⟨(R u57 Z3019 57),Z6788,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z462,(R Z4306 u90 90),(R Z7756 u28 28),Z462⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5153 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2413,(R (R Z5836 u56 56) u120 120),Z2413,Z2413⟩,⟨Z3317,Z6896,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z740 71),Z4730,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),Z5292,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u98 Z2596 98),Z6126,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3527,Z7079,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,Z7291,(R u1 Z38 1)⟩,⟨Z983,(R Z4904 u84 84),Z983,Z983⟩,⟨Z1977,(R (R Z5650 u56 56) u120 120),Z1977,Z1977⟩,⟨Z2842,Z6654,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z320 71),Z4082,Z7581,(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z5032,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,Z5778,Z2242,Z2242⟩,⟨(R (R Z3097 u28 28) u64 64),Z6805,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4554 u107 107),Z7827,(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1579 u27 27) u29 29),(R Z5176 u84 84),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨Z2454,Z5859,Z2454,Z2454⟩,⟨Z3373,Z6957,Z3373,Z3373⟩⟩,⟨⟨Z780,(R (R Z4760 u76 76) u84 84),Z780,Z780⟩,⟨(R u98 Z1758 98),(R Z5346 u90 90),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2649,(R Z6194 u28 28),Z2649,Z2649⟩,⟨Z3570,(R Z7118 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,Z7443,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1060 93),Z4931,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2018 71),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2874 u120 120),Z6719,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4151 u84 84),Z7641,(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),(R (R Z5055 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2280,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2280,Z2280⟩,⟨(R u62 Z3182 62),Z6835,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u93 (R u77 Z631 77) 93),(R Z4607 u107 107),(R u93 (R u77 Z631 77) 93),(R u93 (R u77 Z631 77) 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2498,Z5962,Z2498,Z2498⟩,⟨Z3428,Z6990,Z3428,Z3428⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4793 u76 76) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1850 100),(R Z5376 u90 90),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2670,Z6358,Z2670,Z2670⟩,⟨Z3661,Z7156,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,Z7497,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z4981,Z1103,Z1103⟩,⟨Z2071,Z5741,Z2071,Z2071⟩,⟨(R u57 Z2948 57),Z6750,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z387,Z4230,Z7715,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5086 u84 84) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),Z5817,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3242,Z6878,Z3242,Z3242⟩⟩,⟨⟨(R u77 Z683 77),(R (R Z4662 u56 56) u120 120),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1651,Z5267,Z1651,Z1651⟩,⟨(R u121 Z2542 121),Z6029,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3473,Z7038,Z3473,Z3473⟩⟩,⟨⟨Z875,(R Z4864 u76 76),Z875,Z875⟩,⟨Z1871,(R Z5395 u90 90),Z1871,Z1871⟩,⟨Z2744,Z6422,Z2744,Z2744⟩,⟨Z3715,Z7199,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7245,(R u65 Z22 65)⟩,⟨(R Z943 u27 27),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1928,Z5607,Z1928,Z1928⟩,⟨(R u62 Z2792 62),(R Z6554 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4030 u76 76),Z7537,(R Z298 u69 69)⟩,⟨(R u7 Z1135 7),(R (R Z5018 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u98 Z2164 98),Z5763,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u57 Z3030 57),Z6792,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4458 u56 56) u120 120),(R Z7761 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5157 u84 84) u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2425,Z5841,Z2425,Z2425⟩,⟨Z3322,Z6900,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4742 u76 76) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1743 98),(R (R Z5300 u56 56) u120 120),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2613,Z6142,Z2613,Z2613⟩,⟨Z3533,Z7083,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,Z7408,(R u65 Z63 65)⟩,⟨(R Z994 u28 28),(R Z4911 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1987 7),Z5710,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2848 u56 56),Z6674,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z328 71),Z4095,(R Z7588 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R (R Z5039 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,Z5785,Z2248,Z2248⟩,⟨Z3115,Z6811,Z3115,Z3115⟩⟩,⟨⟨Z551,Z4570,Z7843,Z551⟩,⟨(R u93 Z1583 93),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2465,(R (R Z5863 u56 56) u120 120),Z2465,Z2465⟩,⟨Z3382,Z6965,Z3382,Z3382⟩⟩,⟨⟨Z787,(R (R Z4766 u76 76) u84 84),Z787,Z787⟩,⟨(R Z1787 u36 36),(R (R Z5364 u90 90) u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2656,Z6294,Z2656,Z2656⟩,⟨Z3613,(R Z7128 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R Z7449 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z4935,Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5726,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2935 57),Z6729,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4170 u84 84),(R Z7649 u28 28),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),(R (R Z5064 u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2295,Z2295⟩,⟨(R u126 Z3201 126),(R Z6841 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u93 (R u77 Z644 77) 93),(R Z4618 u107 107),(R u93 (R u77 Z644 77) 93),(R u93 (R u77 Z644 77) 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5239,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u110 110),Z5978,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3437,(R Z6998 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z823 1),(R Z4832 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1854 100),(R Z5381 u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2691 u36 36) u56 56),Z6374,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,⟨Z3672,Z7165,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z269,Z3883,(R Z7512 u28 28),Z269⟩,⟨Z1109,Z5002,Z1109,Z1109⟩,⟨(R u57 Z2086 57),(R (R Z5747 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R Z6754 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4262 u90 90),Z7732,(R u77 (R u65 Z418 65) 77)⟩,⟨(R u91 Z1375 91),(R Z5123 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2362 62),Z5821,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3258 u125 125),Z6882,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z692,(R (R Z4681 u56 56) u120 120),Z692,Z692⟩,⟨Z1656,(R (R Z5274 u56 56) u120 120),Z1656,Z1656⟩,⟨(R u121 Z2550 121),Z6058,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3500,(R Z7043 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z884,(R (R Z4868 u76 76) u107 107),Z884,Z884⟩,⟨Z1897,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1897,Z1897⟩,⟨Z2755,Z6442,Z2755,Z2755⟩,⟨Z3725,Z7203,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,Z7213,(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1905,(R Z5407 u90 90),Z1905,Z1905⟩,⟨(R Z2766 u125 125),(R Z6494 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z287,(R (R Z3963 u56 56) u120 120),Z7518,Z287⟩,⟨Z1115,Z5007,Z1115,Z1115⟩,⟨(R u121 Z2119 121),Z5752,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6762,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z440,(R (R Z4279 u90 90) u107 107),(R Z7738 u28 28),Z440⟩,⟨(R u91 Z1387 91),(R Z5142 u84 84),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,Z5827,Z2401,Z2401⟩,⟨(R u126 Z3291 126),Z6888,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4706,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2581 u34 34),Z6086,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3509,Z7051,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,(R Z7256 u28 28),(R u65 Z31 65)⟩,⟨Z971,(R Z4893 u76 76),Z971,Z971⟩,⟨Z1954,(R (R Z5629 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u126 Z2816 126),Z6574,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4046 u76 76),Z7561,(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5024 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,Z5768,Z2194,Z2194⟩,⟨(R u121 Z3055 121),Z6797,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z497,Z4515,(R Z7767 u28 28),Z497⟩,⟨(R u126 Z1546 126),(R Z5165 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2437,Z5848,Z2437,Z2437⟩,⟨Z3351,Z6911,Z3351,Z3351⟩⟩,⟨⟨Z770,(R Z4750 u76 76),Z770,Z770⟩,⟨(R u100 (R u98 Z1751 98) 100),(R (R Z5307 u56 56) u120 120),(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,⟨Z2634,Z6158,Z2634,Z2634⟩,⟨Z3548,Z7096,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3821,Z7419,(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1047 u29 29),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1996 7),Z5715,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2864,Z6698,Z2864,Z2864⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4114,(R Z7594 u28 28),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1184,Z5046,Z1184,Z1184⟩,⟨Z2258,(R Z5790 u107 107),Z2258,Z2258⟩,⟨Z3120,Z6823,Z3120,Z3120⟩⟩,⟨⟨Z561,Z4587,Z561,Z561⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5192 u84 84),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2479 u64 64),(R (R Z5869 u56 56) u120 120),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3390,Z6975,Z3390,Z3390⟩⟩,⟨⟨Z800,(R (R Z4775 u76 76) u107 107),Z800,Z800⟩,⟨(R u100 Z1797 100),(R Z5369 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2661,Z6330,Z2661,Z2661⟩,⟨Z3620,(R Z7134 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3868,Z7484,(R Z163 u36 36)⟩,⟨Z1089,(R Z4945 u90 90),Z1089,Z1089⟩,⟨(R (R Z2055 u36 36) u56 56),Z5731,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u57 Z2941 57),Z6737,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4186 u84 84),(R Z7692 u28 28),(R u71 Z365 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5071 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2321 u13 13),(R Z5810 u107 107),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z6847 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R Z673 u13 13) u30 30),(R (R Z4638 u56 56) u120 120),(R (R Z673 u13 13) u30 30),(R (R Z673 u13 13) u30 30)⟩,⟨Z1640,(R Z5259 u107 107),Z1640,Z1640⟩,⟨(R u57 Z2509 57),Z6002,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3455,Z7023,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z847 65),(R Z4852 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 (R u98 Z1859 98) 100),(R (R Z5386 u90 90) u107 107),(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6394,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3692,Z7188,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,Z7224,(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4877 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1919 u69 69),(R Z5413 u90 90),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2771 u125 125),Z6514,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z291,(R (R Z3986 u76 76) u90 90),(R Z7524 u28 28),Z291⟩,⟨Z1121,Z5011,Z1121,Z1121⟩,⟨Z2136,(R Z5756 u107 107),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6782,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z456,(R Z4294 u90 90),(R Z7752 u28 28),Z456⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5149 u84 84),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2408,Z5833,Z2408,Z2408⟩,⟨(R u126 Z3303 126),Z6892,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R (R Z4723 u56 56) u120 120),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R u65 Z1700 65),Z5288,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2586 u34 34),Z6111,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3519,(R Z7072 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3789,Z7287,Z35⟩,⟨Z977,(R (R (R Z4901 u56 56) u76 76) u120 120),Z977,Z977⟩,⟨(R u98 Z1963 98),(R (R Z5640 u56 56) u120 120),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2836,Z6642,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z316 7),(R Z4058 u90 90),Z7566,(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z5028 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z5773,Z2207,Z2207⟩,⟨(R Z3092 u64 64),Z6802,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z517 u27 27),Z4531,Z7820,(R Z517 u27 27)⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z5173 u84 84),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨Z2451,(R (R Z5854 u56 56) u120 120),Z2451,Z2451⟩,⟨Z3357,Z6946,Z3357,Z3357⟩⟩,⟨⟨Z776,(R (R Z4757 u76 76) u84 84),Z776,Z776⟩,⟨(R u98 Z1755 98),(R (R Z5311 u56 56) u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2645,Z6178,Z2645,Z2645⟩,⟨Z3566,Z7107,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7428,Z88⟩,⟨(R u93 Z1054 93),Z4927,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2012 71),(R Z5719 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2869,Z6714,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4127 u84 84) u90 90),Z7627,(R u7 Z337 7)⟩,⟨Z1203,Z5052,Z1203,Z1203⟩,⟨(R Z2267 u36 36),(R Z5794 u107 107),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6832,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4598 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u91 Z1598 91),(R (R Z5199 u90 90) u107 107),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2488,Z5939,Z2488,Z2488⟩,⟨Z3424,Z6980,Z3424,Z3424⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4788 u76 76) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 (R u98 Z1847 98) 100),(R (R Z5373 u90 90) u107 107),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z2665,Z6342,Z2665,Z2665⟩,⟨Z3647,Z7143,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3876,(R Z7491 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1100 u30 30),(R Z4950 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u100 Z2061 100),Z5736,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2945 57),Z6745,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4219 u107 107),(R Z7696 u28 28),(R u71 Z369 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u77 Z2339 77),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R Z3233 u64 64),Z6867,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z678 u30 30),Z4650,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1646,Z5264,Z1646,Z1646⟩,⟨(R u121 Z2535 121),Z6018,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3470,Z7032,Z3470,Z3470⟩⟩,⟨⟨(R Z859 u89 89),(R (R Z4859 u76 76) u107 107),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u100 Z1863 100),(R Z5391 u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2740,(R Z6409 u28 28),Z2740,Z2740⟩,⟨Z3708,Z7193,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7239,(R u1 Z18 1)⟩,⟨Z940,(R Z4882 u76 76),Z940,Z940⟩,⟨(R Z1923 u69 69),Z5598,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u62 Z2781 62),Z6530,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4018 u76 76),(R Z7529 u28 28),(R Z295 u69 69)⟩,⟨Z1128,Z5015,Z1128,Z1128⟩,⟨(R Z2160 u34 34),(R Z5760 u107 107),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u57 Z3020 57),Z6789,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z473,(R Z4310 u90 90),(R Z7758 u28 28),Z473⟩,⟨(R u93 (R u77 Z1476 77) 93),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u93 (R u77 Z1476 77) 93),(R u93 (R u77 Z1476 77) 93)⟩,⟨Z2415,Z5837,Z2415,Z2415⟩,⟨Z3318,Z6897,Z3318,Z3318⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R Z4733 u76 76) u84 84),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R u100 (R u98 Z1739 98) 100),Z5294,(R u100 (R u98 Z1739 98) 100),(R u100 (R u98 Z1739 98) 100)⟩,⟨(R u98 Z2602 98),Z6127,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3528,Z7080,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,Z7398,(R u1 Z40 1)⟩,⟨Z986,(R (R Z4905 u84 84) u90 90),Z986,Z986⟩,⟨(R u7 Z1981 7),(R (R Z5651 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2843,Z6658,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z321 71),Z4083,Z7582,(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R Z5033 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,(R (R Z5780 u56 56) u120 120),Z2243,Z2243⟩,⟨Z3104,Z6806,Z3104,Z3104⟩⟩,⟨⟨Z547,Z4559,Z7831,Z547⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2459,(R (R Z5860 u56 56) u120 120),Z2459,Z2459⟩,⟨Z3375,Z6959,Z3375,Z3375⟩⟩,⟨⟨Z782,(R (R Z4761 u76 76) u84 84),Z782,Z782⟩,⟨(R u98 Z1763 98),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2651,Z6206,Z2651,Z2651⟩,⟨Z3609,Z7124,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R Z7446 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1064 93),Z4932,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2019 71),(R Z5723 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2875 u120 120),Z6720,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4154 u84 84) u107 107),(R Z7646 u28 28),(R u7 Z341 7)⟩,⟨(R Z1208 u56 56),(R Z5060 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u100 Z2282 100),(R Z5800 u107 107),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u62 Z3191 62),Z6836,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u77 Z632 77),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5206 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2499,Z5970,Z2499,Z2499⟩,⟨Z3430,(R Z6994 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z811,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z811,Z811⟩,⟨(R u100 Z1851 100),(R Z5378 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2675,Z6359,Z2675,Z2675⟩,⟨Z3663,Z7159,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z247,Z3880,Z7499,Z247⟩,⟨Z1105,Z4985,Z1105,Z1105⟩,⟨(R u100 Z2074 100),Z5742,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2949 121),Z6751,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4231,Z7727,(R u1 Z389 1)⟩,⟨(R u91 Z1372 91),(R (R Z5087 u84 84) u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2356 62),Z5818,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3254,Z6879,Z3254,Z3254⟩⟩,⟨⟨(R u77 Z686 77),(R (R Z4663 u56 56) u120 120),(R u77 Z686 77),(R u77 Z686 77)⟩,⟨Z1652,(R Z5268 u107 107),Z1652,Z1652⟩,⟨(R u121 Z2544 121),Z6030,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3475,Z7039,Z3475,Z3475⟩⟩,⟨⟨Z877,(R (R (R Z4865 u56 56) u76 76) u120 120),Z877,Z877⟩,⟨Z1879,(R Z5396 u90 90),Z1879,Z1879⟩,⟨Z2745,Z6426,Z2745,Z2745⟩,⟨Z3716,Z7200,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7246,(R u65 Z23 65)⟩,⟨(R u91 Z954 91),(R Z4887 u76 76),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1939,(R (R Z5614 u56 56) u120 120),Z1939,Z1939⟩,⟨(R u126 Z2803 126),(R Z6555 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4037 u56 56) u76 76) u120 120),Z7549,(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),Z5019,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,Z5764,Z2166,Z2166⟩,⟨(R u57 Z3032 57),Z6793,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4459 u56 56) u120 120),(R Z7763 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5158 u84 84) u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2429,Z5842,Z2429,Z2429⟩,⟨Z3326,Z6903,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z749 71),(R Z4745 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1744 98),Z5301,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2619,Z6146,Z2619,Z2619⟩,⟨Z3534,Z7084,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,Z7409,(R u65 Z64 65)⟩,⟨(R Z996 u28 28),(R (R Z4912 u84 84) u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1990 7),Z5711,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2849 u56 56),Z6678,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4098,(R Z7590 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z5040,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,(R (R Z5786 u56 56) u120 120),Z2249,Z2249⟩,⟨Z3116,Z6812,Z3116,Z3116⟩⟩,⟨⟨Z553,Z4575,Z7847,Z553⟩,⟨(R u91 Z1586 91),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2467,Z5865,Z2467,Z2467⟩,⟨Z3384,Z6969,Z3384,Z3384⟩⟩,⟨⟨Z788,(R (R Z4767 u76 76) u84 84),Z788,Z788⟩,⟨(R Z1788 u36 36),(R Z5365 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2657,Z6306,Z2657,Z2657⟩,⟨Z3614,(R Z7130 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,(R Z7450 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z4941 u90 90),Z1077,Z1077⟩,⟨Z2024,Z5727,Z2024,Z2024⟩,⟨(R u57 Z2936 57),Z6731,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4177 u56 56) u84 84) u120 120),Z7674,(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5065 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2316,(R Z5805 u107 107),Z2316,Z2316⟩,⟨(R u126 Z3203 126),(R Z6843 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z4619 u107 107),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1633,Z5241,Z1633,Z1633⟩,⟨(R Z2503 u110 110),Z5982,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3439,Z7003,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z825 1),(R Z4834 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 (R u98 Z1855 98) 100),(R (R Z5382 u90 90) u107 107),(R u100 (R u98 Z1855 98) 100),(R u100 (R u98 Z1855 98) 100)⟩,⟨Z2694,Z6378,Z2694,Z2694⟩,⟨Z3677,Z7167,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z270,Z3885,Z7513,Z270⟩,⟨Z1110,(R Z5003 u107 107),Z1110,Z1110⟩,⟨(R u57 Z2089 57),Z5748,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z6755,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4271 u90 90),(R Z7734 u28 28),(R u65 Z422 65)⟩,⟨(R u91 Z1376 91),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u62 Z2364 62),Z5823,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R Z3259 u125 125),Z6883,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4682 u56 56) u120 120),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1658,Z5275,Z1658,Z1658⟩,⟨(R u121 Z2551 121),Z6059,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3501,Z7046,Z3501,Z3501⟩⟩,⟨⟨Z887,(R (R Z4869 u76 76) u107 107),Z887,Z887⟩,⟨Z1898,(R Z5401 u90 90),Z1898,Z1898⟩,⟨Z2757,Z6446,Z2757,Z2757⟩,⟨Z3727,Z7204,Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41143 ok41143)
