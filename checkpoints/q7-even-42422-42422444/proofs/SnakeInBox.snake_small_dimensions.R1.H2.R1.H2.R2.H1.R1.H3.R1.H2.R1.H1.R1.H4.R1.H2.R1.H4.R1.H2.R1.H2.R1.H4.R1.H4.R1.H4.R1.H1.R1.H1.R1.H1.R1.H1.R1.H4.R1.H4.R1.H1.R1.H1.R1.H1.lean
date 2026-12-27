import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s36012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 1071965575314260038) (lf 57349)) (node (lf 88521223397525) (lf 918817894920978456) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 116556286296116) (lf 5033730115) (lf 5033730115)) (node (lf 1876132) (lf 972881982243979272) (lf 1876132) (lf 1876132))) (node (node (lf 7379382255801213173892) (lf 954846693215076376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528088969251) (lf 126454307012636) (lf 55528088969251) (lf 55528088969251)) (node (lf 118761216090248) (lf 918836586618650682) (lf 118761216090248) (lf 118761216090248)) (node (lf 1957999) (lf 6272586620770541846548) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 119856096297012) (lf 3288604689) (lf 3288604689)) (node (lf 6862972516324592599178) (lf 15301640232) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 8634112164368642523208) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 828750302701420570) (lf 3162371) (lf 3162371))) (node (node (lf 6715326495144419672198) (lf 1026937272601968724) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824083) (lf 119858310889516) (lf 12550824083) (lf 12550824083)) (node (lf 12765570287405265141786) (lf 666607516205088776) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522861) (lf 828759099599880230) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597573) (lf 3457387) (lf 118760007041086) (lf 1597573)) (node (lf 6375596059) (lf 900805692213231644) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 8412553067204515938358) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 972891877848776712) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 954848891969896476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125355399856260) (lf 1035913683047989276) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206509461699) (lf 1035930176930496570) (lf 129206509461699) (lf 129206509461699)) (node (lf 1958065) (lf 855785094202769428) (lf 1958065) (lf 1958065))) (node (node (lf 1812111379) (lf 1035930178205564986) (lf 1812111379) (lf 1812111379)) (node (lf 95119232770189) (lf 116556286296104) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 8634112166567665778764) (lf 5839167571) (lf 5839167571)) (node (lf 3293449) (lf 8191102054232423186464) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462601) (lf 1053967666459263076) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505339063) (lf 918828890037256236) (lf 135802505339063) (lf 135802505339063)) (node (lf 778319) (lf 6493974564656153624584) (lf 778319) (lf 778319)) (node (lf 3440955) (lf 891803992664358950) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 14496366660) (lf 1409392645)) (node (lf 2214830105) (lf 8633850931400998748188) (lf 2214830105) (lf 2214830105)) (node (lf 98531217785703672605851654) (lf 8634031089679745056822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 7453178237092054122508) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7526974222789667537028) (lf 116557561364520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1035927981061849222) (lf 918828887084204072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 13691191372) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 999917874464931860) (lf 1859795) (lf 1859795))) (node (node (lf 46732801122323) (lf 15301640199) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 11543150636) (lf 7449468967) (lf 7449468967)) (node (lf 1531287650685304852) (lf 1035947767908483158) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3162391) (lf 87967910101024) (lf 3162391) (lf 3162391))) (node (node (lf 7969822186296669536392) (lf 94568200896536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1515672) (lf 1053936878858616876) (lf 1515672) (lf 1515672)) (node (lf 7181475939) (lf 738665112659066888) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 1071975469979385898) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 3408255) (lf 8781650089261079969866) (lf 319495)) (node (lf 6644080675) (lf 819740902141902876) (lf 6644080675) (lf 6644080675)) (node (lf 57729259986953) (lf 126456320278586) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355938164155175485482) (lf 101164465553420) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695883) (lf 1035922481624170540) (lf 1695883) (lf 1695883)) (node (lf 1400875) (lf 900819985864507432) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 128658162139236) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 118759605059606) (lf 7986798679) (lf 7986798679))) (node (node (lf 702645114753925252) (lf 109960223178824) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11215841098488869093392) (lf 8486322023603420708908) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104422856248573974) (lf 101166210785318) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211553) (lf 972870989006585892) (lf 3211553) (lf 3211553))) (node (node (lf 120407194820755) (lf 109961363914776) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576148527) (lf 15301640244) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 792708305771692040) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 909831590682116158) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548869) (lf 3490145) (lf 111063023288394) (lf 548869)) (node (lf 720662262378037388) (lf 954846691940007960) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97322144410151951708749891) (lf 128649974693940) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273252903) (lf 909801896486141960) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1138699) (lf 1026904287253135384) (lf 1138699) (lf 1138699)) (node (lf 55528357437477) (lf 8633977032190565351452) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979639883) (lf 8634031091878768312378) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960495) (lf 6051252713483388846100) (lf 7449960495) (lf 7449960495))) (node (node (lf 10805715085) (lf 126452897726516) (lf 10805715085) (lf 10805715085)) (node (lf 8633913991695749628042) (lf 954873077803057192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436448841) (lf 8486457149184428113996) (lf 5436448841) (lf 5436448841)) (node (lf 3260675) (lf 855785094605422618) (lf 3260675) (lf 3260675))) (node (node (lf 819742003734659206) (lf 116557293224020) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11363716796102272647188) (lf 11543707692) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410684874907) (lf 8191020976244990836744) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309873) (lf 101166210383910) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3285391) (lf 999917877283504190) (lf 1204363)) (node (lf 10805829783) (lf 1053928081825529884) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021381) (lf 116560447045686) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108012517094375590) (lf 118756383457288) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000834017453136196747268) (lf 1026906486276390940) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 56628540153895) (lf 8634058096983858167836) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634004080183119200394) (lf 13422477384) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 958563) (lf 999900282278887444) (lf 958563) (lf 958563))) (node (node (lf 10134659219) (lf 13691314252) (lf 10134659219) (lf 10134659219)) (node (lf 96768634470540) (lf 128649974693928) (lf 96768634470540) (lf 96768634470540)) (node (lf 5839151123) (lf 1026937269984608340) (lf 5839151123) (lf 5839151123)) (node (lf 3244301) (lf 792721499911225376) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349909) (lf 7526974227183351070744) (lf 101715631349909) (lf 101715631349909)) (node (lf 100617327796375) (lf 8634031084182186917932) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967062734) (lf 7305631303900850290696) (lf 14967062734) (lf 14967062734)) (node (lf 3244351) (lf 999917875672891430) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 8781560015069509140550) (lf 4630683653)) (node (lf 88521357631641) (lf 900805692213329948) (lf 88521357631641) (lf 88521357631641)) (node (lf 127007486189767) (lf 1053942375477067830) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030211084387) (lf 828750301761896460) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 253969) (lf 125353654517800) (lf 253969) (lf 253969)) (node (lf 22542605918217) (lf 1053936877918584872) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124496039062568972) (lf 126458065109076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 991349) (lf 972865490508840982) (lf 991349) (lf 991349))) (node (node (lf 29139004465157) (lf 15436144742) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819243183) (lf 94563771777068) (lf 12819243183) (lf 12819243183)) (node (lf 14497259730) (lf 125352379449430) (lf 14497259730) (lf 14497259730)) (node (lf 3293463) (lf 891800694129475616) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 10200973336) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 1053942375476805684) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913024067) (lf 747672309497905160) (lf 6913024067) (lf 6913024067)) (node (lf 3457353) (lf 118759605272624) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1368199) (lf 3539327) (lf 999913473465630800) (lf 1368199)) (node (lf 11208532131) (lf 837755298369716252) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874249) (lf 7822320309438543102010) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857656139978) (lf 999900281742016524) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433759) (lf 1105972) (lf 1433759) (lf 1433759)) (node (lf 90068884478223274941366282) (lf 12482723880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 15704457322) (lf 6375989319) (lf 6375989319)) (node (lf 16577773750) (lf 8191210135125922136086) (lf 16577773750) (lf 16577773750))) (node (node (lf 954848892909928580) (lf 1035937874786959432) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11879686289) (lf 7379535393577343860780) (lf 11879686289) (lf 11879686289)) (node (lf 14564360344) (lf 5903588682303826657288) (lf 14564360344) (lf 14564360344)) (node (lf 3227941) (lf 855785095276511268) (lf 3227941) (lf 3227941))) (node (node (lf 8043492070650799079562) (lf 119856968712216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228309039) (lf 918844280247222324) (lf 4228309039) (lf 4228309039)) (node (lf 59930430971973) (lf 8191147077034557440008) (lf 59930430971973) (lf 59930430971973)) (node (lf 3473749) (lf 104465953521726) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 1071971072872398928) (lf 286739)) (node (lf 87971467526284) (lf 83570937479192) (lf 87971467526284) (lf 87971467526284)) (node (lf 14161633475) (lf 1053962166686400564) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 74773770567688) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 614411) (lf 83571944390680) (lf 614411) (lf 614411)) (node (lf 55528894275589) (lf 8633995046589074866204) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 1053944574500323386) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 972865490374623252) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879456905) (lf 128652189450292) (lf 11879456905) (lf 11879456905)) (node (lf 24741897609229) (lf 954875276826345512) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448525) (lf 1053954470104973388) (lf 14027448525) (lf 14027448525)) (node (lf 3449251) (lf 999917874867585050) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768329) (lf 125353654517846) (lf 18143619768329) (lf 18143619768329)) (node (lf 30239992635415) (lf 8633977040986658373676) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410617757850) (lf 7305586267904576503816) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473717) (lf 118759605190694) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597587) (lf 3359091) (lf 936857579513495620) (lf 1597587)) (node (lf 12819095707) (lf 6862963500321660567580) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115943859833552900) (lf 126456051843126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731273498697) (lf 1071931485487693832) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293082253) (lf 85770967646236) (lf 95118293082253) (lf 95118293082253)) (node (lf 88859811120685952419553286) (lf 1026906485001322524) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 128656283091016) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 891794094777991188) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 119854821228584) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 8634058127770183745620) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 909828290536620064) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007061) (lf 8633778871607937433624) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925142) (lf 8412697176895033917484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966964382) (lf 720650714149552136) (lf 14966964382) (lf 14966964382)) (node (lf 3547567) (lf 972874287944171562) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 999917877820375110) (lf 11074084997)) (node (lf 88521290514584) (lf 1026906483658752028) (lf 88521290514584) (lf 88521290514584)) (node (lf 1035941177416278150) (lf 8486529194683838267446) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 59930564976683) (lf 972867688861040652) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81605370723245044590002182) (lf 9060679720) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 57727112241161) (lf 109955995041832) (lf 57727112241161) (lf 57727112241161)) (node (lf 114362968260748) (lf 15301640278) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023543) (lf 828753600967917590) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 15704342539) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 94566053478444) (lf 16040452267) (lf 16040452267)) (node (lf 14497259668) (lf 8634103167064992415834) (lf 14497259668) (lf 14497259668)) (node (lf 3244315) (lf 1071975469308297248) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 1035911484024455192) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 1026922976333217844) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772459235) (lf 8191102041038283653128) (lf 15772459235) (lf 15772459235)) (node (lf 3293515) (lf 96764003123248) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40134926016521) (lf 702645113813434392) (lf 1071978764487688286) (lf 40134926016521)) (node (lf 11476983971) (lf 8633913981795782049820) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614601) (lf 8633977048683239768122) (lf 114912455614601) (lf 114912455614601)) (node (lf 1071985919098699946) (lf 891789699013197836) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187857) (lf 109960491499572) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 1026922976333217832) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 8486457146985404858440) (lf 14027448519) (lf 14027448519)) (node (lf 206716307144808) (lf 972886381230080022) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 84022336846697872777953286) (lf 954875280248963148) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 8412553061706957799468) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 7305541231908302716936) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 101166076461092) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 10201530392) (lf 1286173) (lf 1286173)) (node (lf 105015911309471) (lf 981896874993221684) (lf 105015911309471) (lf 105015911309471)) (node (lf 107598678076773038304280644) (lf 891813890416492552) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408215) (lf 114361557975108) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 122058139566174) (lf 1106053)) (node (lf 4228128799) (lf 774704900767809564) (lf 4228128799) (lf 4228128799)) (node (lf 55530236715075) (lf 125352379449396) (lf 55530236715075) (lf 55530236715075)) (node (lf 127008828350631) (lf 972886380290555912) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1663115) (lf 85771235524636) (lf 1663115) (lf 1663115)) (node (lf 125905692565637) (lf 8634031075386093895708) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 8486529196882861523002) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911023) (lf 828753600833699860) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 12482723851) (lf 14027202705) (lf 14027202705)) (node (lf 11068532857727317475340) (lf 112158239719464) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027432081) (lf 981896877006602316) (lf 14027432081) (lf 14027432081)) (node (lf 3178761) (lf 738678306798600224) (lf 3178761) (lf 3178761))) (node (node (lf 101715094462613) (lf 1026940571136852058) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512780695877238806) (lf 8043699245025388494892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087631) (lf 7453178234893030866952) (lf 6376087631) (lf 6376087631)) (node (lf 3424567) (lf 891803990382641190) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3506547) (lf 1071965570347876420) (lf 872488965)) (node (lf 14966841503) (lf 7822194192156302082076) (lf 14966841503) (lf 14966841503)) (node (lf 47834058006599) (lf 900819989085880374) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273269289) (lf 7453151215494289850380) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 112710479093893) (lf 1138728) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005875298467) (lf 94561490010152) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928551710789) (lf 119860458373196) (lf 59928551710789) (lf 59928551710789)) (node (lf 13651122103079349665842) (lf 972886381095862292) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161240211) (lf 1138774) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 1053968763756265512) (lf 3154468903) (lf 3154468903)) (node (lf 981901281160872082) (lf 1026937271326900308) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293455) (lf 101165808025632) (lf 3293455) (lf 3293455))) (node (node (lf 119309428007049) (lf 1026904284635398168) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515702) (lf 8634103141776224976940) (lf 1515702) (lf 1515702)) (node (lf 193520355377184) (lf 7305649318299359805448) (lf 193520355377184) (lf 193520355377184)) (node (lf 3227973) (lf 101166479114282) (lf 3227973) (lf 3227973)))) (node (node (node (lf 738671712145571973) (lf 3506557) (lf 8781650087062056714310) (lf 738671712145571973)) (node (lf 1335331) (lf 100066027552796) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 116560715481146) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355938164705535475786) (lf 972870987395973132) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1433745) (lf 11543085067) (lf 1433745) (lf 1433745)) (node (lf 57727649128457) (lf 128649974415400) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 125358956118106) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 8191147084731138834454) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657349) (lf 983051) (lf 86321931657349) (lf 86321931657349)) (node (lf 8781505959783715651750) (lf 7822239236948668891180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426780905495) (lf 1053962167626055770) (lf 65426780905495) (lf 65426780905495)) (node (lf 3391773) (lf 7674593222366639472676) (lf 3391773) (lf 3391773))) (node (node (lf 102814874558611) (lf 102264782405656) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155389082) (lf 13690830900) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504007363) (lf 7453250292487068925960) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 118759067811888) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760605869319544422404) (lf 837753102634795032) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15235113123) (lf 116558702215196) (lf 15235113123) (lf 15235113123)) (node (lf 972891882211819656) (lf 8043699252721969889338) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7315693645) (lf 999876090070286348) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 116557561364532) (lf 5435957261) (lf 5435957261)) (node (lf 102816082649251) (lf 13690830888) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972619) (lf 981894677983346760) (lf 14966972619) (lf 14966972619)) (node (lf 210014640652382) (lf 118757322981398) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 84023517546408279781031942) (lf 1053954472319729740) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 109962706092076) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275530) (lf 5903624711100845686792) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260715) (lf 999917875538673700) (lf 3260715) (lf 3260715))) (node (node (lf 18143888187405) (lf 918817892639277080) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015575691422) (lf 112158239719476) (lf 105015575691422) (lf 105015575691422)) (node (lf 107598678076773038304034852) (lf 101164197412872) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391835) (lf 130854232637508) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 936859785516154954) (lf 90117)) (node (lf 88521223397517) (lf 8412670144302153367576) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570601027) (lf 119852807929908) (lf 5570601027) (lf 5570601027)) (node (lf 1892455) (lf 8191210127429340741640) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 83571944112152) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 29140078338083) (lf 128653330300956) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 8043735281518988918842) (lf 1663051) (lf 1663051)) (node (lf 7449960551) (lf 828747003763834900) (lf 7449960551) (lf 7449960551))) (node (node (lf 5436088337) (lf 125351036878855) (lf 5436088337) (lf 5436088337)) (node (lf 8633859947400709554314) (lf 15435874344) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125297862) (lf 1035937873511891016) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3187075) (lf 7453205266386399789082) (lf 3187075) (lf 3187075))) (node (node (lf 711652314142883974) (lf 1035944471588290644) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 837769598262853778) (lf 125355869110316) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610245066955) (lf 7305577260705321746440) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178801) (lf 8191147093527231856678) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204359) (lf 3506539) (lf 7674737351848366751806) (lf 1204359)) (node (lf 4228112407) (lf 918820090991149084) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 837769594302578742) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846534) (lf 8191291192222633558024) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000833945388945089052676) (lf 954848892238331932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1026915284114751620) (lf 1053928081825906716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314800843) (lf 1053944575440011322) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040730801) (lf 101165002424340) (lf 16040730801) (lf 16040730801))) (node (node (lf 5570207763) (lf 1053944576715079738) (lf 5570207763) (lf 5570207763)) (node (lf 97318390243469) (lf 119852807929896) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1035940072535146572) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 747685506053357600) (lf 3326217) (lf 3326217))) (node (node (lf 119307280507017) (lf 1053968765970890854) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802102669479) (lf 954857684774584364) (lf 135802102669479) (lf 135802102669479)) (node (lf 778271) (lf 828750301493461000) (lf 778271) (lf 778271)) (node (lf 3506491) (lf 909818391173873702) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 130856380121156) (lf 2483134469)) (node (lf 2214830097) (lf 774704905868115996) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768226848774) (lf 954863184614424630) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282128667113555558440) (lf 972862191302819852) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7527046280383705464964) (lf 9060401192) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1035927981531652230) (lf 954857684640038952) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928551661581) (lf 14227783764) (lf 59928551661581) (lf 59928551661581)) (node (lf 1859763) (lf 999880488116797460) (lf 1859763) (lf 1859763))) (node (node (lf 29139004497941) (lf 15301927012) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 900814488306352172) (lf 7449600047) (lf 7449600047)) (node (lf 12544308434414017740820) (lf 119854821228630) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211543) (lf 7674737335355692335136) (lf 3211543) (lf 3211543))) (node (node (lf 7969822190145161576584) (lf 7527046284777389129752) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1531963) (lf 12214255668) (lf 1531963) (lf 1531963)) (node (lf 6778806339) (lf 6494001586253917896712) (lf 6778806339) (lf 6778806339)) (node (lf 3260743) (lf 999892582744703018) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 3441023) (lf 1071967769371410506) (lf 581639)) (node (lf 2886000675) (lf 102265050841116) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 128655343566906) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411962059) (lf 909828289194442764) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302663) (lf 1053936877918584839) (lf 1302663) (lf 1302663)) (node (lf 58826892337187) (lf 981884780365135912) (lf 58826892337187) (lf 58826892337187)) (node (lf 5302214727) (lf 15301804132) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 999900282413105174) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822122132367603810436) (lf 981894678989979720) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1369121227842879504) (lf 8633895976193365557292) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311307448473) (lf 7852589124) (lf 119311307448473) (lf 119311307448473)) (node (lf 3244321) (lf 828759099465662500) (lf 3244321) (lf 3244321))) (node (node (lf 120409073901723) (lf 112160387203096) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341815) (lf 15435874356) (lf 4228341815) (lf 4228341815)) (node (lf 59930162520133) (lf 7305703361494888349704) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375445) (lf 936853188446388286) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 118761215950928) (lf 548871)) (node (lf 87971467575444) (lf 981868287690981400) (lf 87971467575444) (lf 87971467575444)) (node (lf 13624729795) (lf 8053768244) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780423) (lf 936823494653018120) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 106507) (lf 1035911486239457304) (lf 106507) (lf 106507)) (node (lf 29139809902597) (lf 900805695434719260) (lf 29139809902597) (lf 29139809902597)) (node (lf 99739700883462732043010058) (lf 954865383637680186) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927759) (lf 6272613642368306118676) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 128649974415367) (lf 11879456909) (lf 11879456909)) (node (lf 1417261) (lf 1026930672914726952) (lf 1417261) (lf 1417261)) (node (lf 5436448785) (lf 8634031101774372962380) (lf 5436448785) (lf 5436448785)) (node (lf 3318163) (lf 118759605092378) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 119855827861590) (lf 1253401) (lf 1253401)) (node (lf 1387172460461588500) (lf 7527172396562072010796) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122060489244874) (lf 666607518621007880) (lf 122060489244874) (lf 122060489244874)) (node (lf 3375413) (lf 891813892429758502) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335435) (lf 3309935) (lf 118760007335998) (lf 1335435)) (node (lf 12819112095) (lf 85769960357916) (lf 12819112095) (lf 12819112095)) (node (lf 97926090784102505085681668) (lf 12214517814) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720617126) (lf 1071975467697684488) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 86321394720901) (lf 1035913685531148316) (lf 86321394720901) (lf 86321394720901)) (node (lf 30239724199971) (lf 981870488727535644) (lf 30239724199971) (lf 30239724199971)) (node (lf 8634058124478226456714) (lf 119860189937736) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 958547) (lf 101165002719252) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 13690830859) (lf 10403094675) (lf 10403094675)) (node (lf 95119165653132) (lf 8053768232) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107586627) (lf 1053958868151484500) (lf 6107586627) (lf 6107586627)) (node (lf 3260685) (lf 792721502327144480) (lf 3260685) (lf 3260685))) (node (node (lf 119307817394325) (lf 8043483061248158040088) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642742935) (lf 954857687056285740) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610177917086) (lf 7453205256490795139080) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277119) (lf 118758396723238) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 972891882009526342) (lf 4630814725)) (node (lf 88521223381137) (lf 918820090991247388) (lf 88521223381137) (lf 88521223381137)) (node (lf 927851487757353094) (lf 100063611895862) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030211084363) (lf 7453205258689818394636) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 385041) (lf 126452897726504) (lf 385041) (lf 385041)) (node (lf 57727112241189) (lf 94566053412904) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124497688531337228) (lf 128657088397396) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 958565) (lf 8191075027137100775446) (lf 958565) (lf 958565))) (node (node (lf 46732801187861) (lf 15435874315) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 981879282806980652) (lf 16040468655) (lf 16040468655)) (node (lf 118761551708308) (lf 126451891093590) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326231) (lf 936836690403262496) (lf 3326231) (lf 3326231))) (node (node (lf 85231410240267290920763402) (lf 900803493190074392) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 100063611633716) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913024035) (lf 7305658325498614562824) (lf 6913024035) (lf 6913024035)) (node (lf 3162443) (lf 101166881767472) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1630343) (lf 1105931) (lf 122060287049822) (lf 1630343)) (node (lf 11476967587) (lf 8043618171436002656284) (lf 11476967587) (lf 11476967587)) (node (lf 12101532530700077023300) (lf 900822185827434554) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 130857656139946) (lf 101164465848332) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695903) (lf 425995) (lf 1695903) (lf 1695903)) (node (lf 90068884532267569981440010) (lf 918836583665713192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 8412634141893413404744) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583272) (lf 891795194289618966) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954848893111279748) (lf 1053952271081603079) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 97318457409680) (lf 7527109346167288709164) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311240331416) (lf 6124949611188743929864) (lf 119311240331416) (lf 119311240331416)) (node (lf 3162407) (lf 909828290805055524) (lf 3162407) (lf 3162407))) (node (node (lf 8043618172539944263818) (lf 125354526933016) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228309023) (lf 954873077803057204) (lf 4228309023) (lf 4228309023)) (node (lf 59930430971941) (lf 792708308187611144) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490133) (lf 1071961177267748926) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 122060287705182) (lf 548883)) (node (lf 1302559) (lf 8634058094784834912280) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 119854821228596) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 1071931485487398920) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1155211) (lf 85764591550471) (lf 1155211) (lf 1155211)) (node (lf 88253503491431971867082756) (lf 918820093944234012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 113813212455107) (lf 102262635151418) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040943823) (lf 828752501322055700) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940553) (lf 12214919222) (lf 14026940553) (lf 14026940553)) (node (lf 59926403964965) (lf 1026932871938015272) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448521) (lf 112158239801420) (lf 14027448521) (lf 14027448521)) (node (lf 3514795) (lf 118757591416858) (lf 3514795) (lf 3514795))) (node (node (lf 18143619751945) (lf 126452897726550) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 900814491527741484) (lf 34638307581975) (lf 34638307581975)) (node (lf 999919527894007962) (lf 972859992011096072) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3506485) (lf 999900283486847014) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597603) (lf 3391859) (lf 118760543928388) (lf 1597603)) (node (lf 14966579355) (lf 94568469331996) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115943860034904068) (lf 128655075131446) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273498665) (lf 5903624713299868942348) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112710479126669) (lf 94567328481320) (lf 112710479126669) (lf 112710479126669)) (node (lf 88859811120685952352403462) (lf 8634112140179386712092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 13422755912) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 999880487445495828) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 14227767307) (lf 12013723795) (lf 12013723795)) (node (lf 3288719399) (lf 1035953265466703912) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 981901275053113428) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 936849888300892192) (lf 3211535) (lf 3211535))) (node (node (lf 101715631349897) (lf 10200875032) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076626847213796245654) (lf 8634058105779951190060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376005665) (lf 6125057697579801018376) (lf 6376005665) (lf 6376005665)) (node (lf 3457347) (lf 855785095679164458) (lf 3457347) (lf 3457347)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 118760544206918) (lf 10000375941)) (node (lf 88521290514576) (lf 1035913683047710748) (lf 88521290514576) (lf 88521290514576)) (node (lf 1035941177349128326) (lf 1053942376416755766) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801099) (lf 6494001588452941152268) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187979) (lf 837764098019508268) (lf 1187979) (lf 1187979)) (node (lf 26940786647049) (lf 112155286732840) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362968260748) (lf 15435874390) (lf 114362968260748) (lf 114362968260748)) (node (lf 991351) (lf 8191102048734865047574) (lf 991351) (lf 991351))) (node (node (lf 86321931657363) (lf 15704612970) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 6863008545114027376684) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470535) (lf 1026940569861783642) (lf 52232641470535) (lf 52232641470535)) (node (lf 3277083) (lf 999887085186564128) (lf 3277083) (lf 3277083))) (node (node (lf 87421711769747) (lf 1053925882802372632) (lf 87421711769747) (lf 87421711769747)) (node (lf 102816351084699) (lf 1053944574500094004) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789635) (lf 747672311913824264) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 972886382974910512) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79790579942186610048679940) (lf 702645114081869848) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12013854883) (lf 837755300651417628) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125705) (lf 900822188109135930) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742821) (lf 7674755338759085572108) (lf 7315742821) (lf 7315742821))) (node (node (lf 1140957193) (lf 112159246352436) (lf 1140957193) (lf 1140957193)) (node (lf 102815948431523) (lf 1053944574500093992) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 8634031099575349706824) (lf 14966989007) (lf 14966989007)) (node (lf 25502318700) (lf 8191246163922941165590) (lf 25502318700) (lf 25502318700))) (node (node (lf 84023517438318590189256710) (lf 981896878281670732) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187619) (lf 8486340038001930223660) (lf 3557187619) (lf 3557187619)) (node (lf 52232909905995) (lf 7453115184498247565320) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326247) (lf 1071957877390688292) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236565) (lf 7822320290746845429784) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844192430) (lf 1026932871938015284) (lf 105015844192430) (lf 105015844192430)) (node (lf 107598678076773038304280612) (lf 936849886690279432) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424599) (lf 14497022020) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1071978769453793374) (lf 1138821)) (node (lf 6375612447) (lf 85765396955164) (lf 6375612447) (lf 6375612447)) (node (lf 46734412128323) (lf 126451891093556) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805726941383) (lf 8191246156226359771144) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 819740903148535836) (lf 1155085) (lf 1155085)) (node (lf 94569074278532) (lf 954848890963263516) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206375243971) (lf 8634103149472806371386) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994831) (lf 8191102047635353419796) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7674638256168252833928) (lf 918836587893719098) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11068532859376786243596) (lf 981901273039798312) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027399313) (lf 8486529206778466173004) (lf 14027399313) (lf 14027399313)) (node (lf 3211529) (lf 6494001599448057430048) (lf 3211529) (lf 3211529))) (node (node (lf 119307280507029) (lf 1053962168901124186) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091763) (lf 8412634126500250615852) (lf 105015777091763) (lf 105015777091763)) (node (lf 778331) (lf 6051252706886319079432) (lf 778331) (lf 778331)) (node (lf 3522871) (lf 91266444984358) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 118761215098948) (lf 1409359877)) (node (lf 8191210140627843104918) (lf 774704903586414620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687899719) (lf 8633995060882726027318) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 972858892767887372) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552835717) (lf 109960223064104) (lf 112711552835717) (lf 112711552835717)) (node (lf 127005875364007) (lf 819749693805658152) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 125358016593996) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 8191246162823429537812) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 14630838362) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 126451891093544) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1035944470581657684) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 891800691847757856) (lf 3326223) (lf 3326223))) (node (node (lf 6789122479188201341064) (lf 1035911484024356888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416630936) (lf 1026915281094344748) (lf 12416630936) (lf 12416630936)) (node (lf 23622975520) (lf 7453223270889304653832) (lf 23622975520) (lf 23622975520)) (node (lf 3342661) (lf 891806191687614506) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1071965570348154950) (lf 1105927)) (node (lf 2617548835) (lf 8043600157037493141532) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 12482953274) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164705535475754) (lf 972874285930905612) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695889) (lf 900814488306286599) (lf 1695889) (lf 1695889)) (node (lf 10920940892388331929636) (lf 8053489704) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465227) (lf 128657491050586) (lf 5436465227) (lf 5436465227)) (node (lf 974951) (lf 792716004769005590) (lf 974951) (lf 974951))) (node (node (lf 117108525703317) (lf 1138808) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 819749695953223724) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672326) (lf 8634112179761805312100) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3440925) (lf 8191102056431446442020) (lf 3440925) (lf 3440925))) (node (node (lf 120407060603027) (lf 7527109335172172431384) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816283967642) (lf 14227767348) (lf 102816283967642) (lf 102816283967642)) (node (lf 15504007331) (lf 7674611221371986198536) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 1071975470382039088) (lf 3178833) (lf 3178833)))) (node (node (node (lf 110511187370117) (lf 10201653272) (lf 110511187370117) (lf 110511187370117)) (node (lf 8338730055520019054755) (lf 10469687324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362699792520) (lf 8412634134196832010298) (lf 114362699792520) (lf 114362699792520)) (node (lf 7315693613) (lf 828744804740546580) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731785) (lf 5771788295) (lf 2214731785) (lf 2214731785)) (node (lf 129204361715875) (lf 14227767336) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714443) (lf 8486529204579442917448) (lf 16040714443) (lf 16040714443)) (node (lf 210014640652350) (lf 1071975468637208598) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 100615582834835) (lf 116557292945492) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 112161729380396) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 6124985639985762959368) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309867) (lf 118758262505508) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635348) (lf 8412634115505134338072) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 860289795624386718) (lf 1026937269984591924) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876194) (lf 855758700554993672) (lf 1876194) (lf 1876194)) (node (lf 3440987) (lf 118760544862278) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 118760813297738) (lf 155653)) (node (lf 86322065875085) (lf 8486457120597125791768) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644342851) (lf 125351037157428) (lf 6644342851) (lf 6644342851)) (node (lf 61029942616135) (lf 855758702970912776) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 900803497552822404) (lf 981868290710913048) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 55528894275619) (lf 10469965852) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829040083011) (lf 8412670162993851039802) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076833839) (lf 7453178241490100633620) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5436219409) (lf 125353386082356) (lf 5436219409) (lf 5436219409)) (node (lf 8633913991695816810634) (lf 15704342568) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1712209) (lf 1053952272021405768) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 972865490777276442) (lf 3195139) (lf 3195139))) (node (node (lf 819738705199775878) (lf 1035944471856726100) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1387172460461703204) (lf 126455380754476) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066907) (lf 7674512142180183867400) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211569) (lf 792724800862027814) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335431) (lf 3539307) (lf 891817186803892286) (lf 1335431)) (node (lf 6375596055) (lf 954848888546983964) (lf 6375596055) (lf 6375596055)) (node (lf 55530236715013) (lf 109963377180726) (lf 55530236715013) (lf 55530236715013)) (node (lf 1108016365720846502) (lf 936823496263729160) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017446539126980612) (lf 85770967367708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125355869642884) (lf 85769960734748) (lf 125355869642884) (lf 125355869642884)) (node (lf 129207314768067) (lf 112163608428616) (lf 129207314768067) (lf 129207314768067)) (node (lf 1712305) (lf 936849887495585812) (lf 1712305) (lf 1712305))) (node (node (lf 1812127763) (lf 13422878792) (lf 1812127763) (lf 1812127763)) (node (lf 96768634470564) (lf 125351037157416) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107619411) (lf 1053954471044661324) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 828755800662294560) (lf 3178765) (lf 3178765))) (node (node (lf 119309428007063) (lf 126452897874022) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642841255) (lf 8412670155297269645356) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087639) (lf 7010483398720960593928) (lf 6376087639) (lf 6376087639)) (node (lf 3522875) (lf 8781559997477323096102) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 972888583474593862) (lf 4630618117)) (node (lf 2214797329) (lf 819740897712701468) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821735768159698950) (lf 981884780365398070) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757233557544) (lf 6051252709085342334988) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7527046286980976582794) (lf 119856096297000) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8486322024707295297670) (lf 981879282806915112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124497688531386436) (lf 119860995244116) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1728691) (lf 828750302432985110) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 15301640203) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 918828887084269612) (lf 11879702699) (lf 11879702699)) (node (lf 1531287650685190164) (lf 1035953265466703958) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3227927) (lf 972886381901168672) (lf 3227927) (lf 3227927))) (node (node (lf 7969822190145161560200) (lf 8412490000317058220056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638576050203) (lf 900819985864507444) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806307) (lf 828753600028393480) (lf 6778806307) (lf 6778806307)) (node (lf 3293511) (lf 855785096081817648) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 3473791) (lf 999917878491463760) (lf 1122439)) (node (lf 3422871587) (lf 7379535384781250838556) (lf 3422871587) (lf 3422871587)) (node (lf 44535120437257) (lf 12483231802) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 936849886958714892) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433735) (lf 1053936877918584843) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 1026920777309929512) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 128658296356966) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 101165136936982) (lf 7986667575) (lf 7986667575))) (node (node (lf 954848893111279762) (lf 1026930675263766600) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1369121227842846736) (lf 819749698234925100) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14564360392) (lf 108859503738950) (lf 14564360392) (lf 14564360392)) (node (lf 3277089) (lf 972874287541518372) (lf 3277089) (lf 3277089))) (node (node (lf 120409073868947) (lf 116558433779736) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341807) (lf 15704342580) (lf 4228341807) (lf 4228341807)) (node (lf 59930162520101) (lf 7453277314084833198088) (lf 59930162520101) (lf 59930162520101)) (node (lf 3391829) (lf 118760007991358) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3342691) (lf 999913478834339920) (lf 286731)) (node (lf 87971467575436) (lf 1026904284635775000) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161600707) (lf 1026940568519524404) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 118756383162376) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 1035911486507892760) (lf 221195) (lf 221195)) (node (lf 55528894308389) (lf 8412634117704157593628) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291179273090748661770) (lf 981886979388653626) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927727) (lf 828750302298767380) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940557) (lf 128651921014836) (lf 14026940557) (lf 14026940557)) (node (lf 26941055131685) (lf 1035937872303685672) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416017) (lf 954875279242330188) (lf 5436416017) (lf 5436416017)) (node (lf 3326211) (lf 999900282681540634) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768341) (lf 119856096297046) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 8043681230626878980140) (lf 1499191) (lf 1499191)) (node (lf 122060489244826) (lf 828744803935240200) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391797) (lf 909828290939273254) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597579) (lf 3342703) (lf 1071975471321563198) (lf 1597579)) (node (lf 14966595743) (lf 774704901304713244) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 119858981978166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 999873891047030792) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95117487743109) (lf 1053928083772227612) (lf 95117487743109) (lf 95117487743109)) (node (lf 88858040197222780681601030) (lf 8486529180390187106332) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058123378647646346) (lf 125357748158536) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974947) (lf 1071957876316946452) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 13691347020) (lf 12013707411) (lf 12013707411)) (node (lf 96768634421388) (lf 1035947767908483112) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107586579) (lf 116556286312532) (lf 6107586579) (lf 6107586579)) (node (lf 3293453) (lf 855785095008075808) (lf 3293453) (lf 3293453))) (node (node (lf 101715094446217) (lf 8412417942723020161048) (lf 101715094446217) (lf 101715094446217)) (node (lf 7010591510958326464662) (lf 1053936877918928940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967062686) (lf 7674566185375712411656) (lf 14967062686) (lf 14967062686)) (node (lf 3309887) (lf 999890383721447462) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 8191291226307494019142) (lf 9463472261)) (node (lf 725166411895472272) (lf 954848888547082268) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 8486430125394151096454) (lf 8412697182392592056374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030211084331) (lf 972865489837752332) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 647185) (lf 126453166161960) (lf 647185) (lf 647185)) (node (lf 26940786663433) (lf 100059182432296) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082829) (lf 14228062292) (lf 114912724082829) (lf 114912724082829)) (node (lf 958549) (lf 8781370837496880168982) (lf 958549) (lf 958549))) (node (node (lf 46732801122309) (lf 15704342535) (lf 46732801122309) (lf 46732801122309)) (node (lf 11745452199) (lf 1026915279751774252) (lf 11745452199) (lf 11745452199)) (node (lf 118761551708308) (lf 128650914381910) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162395) (lf 999917875270238240) (lf 3162395) (lf 3162395))) (node (node (lf 85232590831888008332066826) (lf 83568655499288) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 12482723892) (lf 105015911276715) (lf 105015911276715)) (node (lf 106993846205060452603936802) (lf 7453232278088559411208) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3195211) (lf 972881984928333872) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 126452897726475) (lf 1071978771601277022) (lf 1122313)) (node (lf 12013838499) (lf 8412553052910864777244) (lf 12013838499) (lf 12013838499)) (node (lf 12101532526851584983048) (lf 8043681238323460374586) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 130857655943338) (lf 891789696731480076) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695919) (lf 1138740) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 954865381221548072) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449862223) (lf 8633995070778330677320) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583272) (lf 999881586957123606) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237015) (lf 1053952273028038728) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 7822257251347178405932) (lf 1466419) (lf 1466419)) (node (lf 14564262040) (lf 6493884492663606050824) (lf 14564262040) (lf 14564262040)) (node (lf 3227943) (lf 118759605174308) (lf 3227943) (lf 3227943))) (node (node (lf 8043618171440365453450) (lf 126454038577176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732412989545260630046) (lf 1035937872303685684) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731139018789) (lf 855785093397463048) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539285) (lf 108863999754308) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 14497022056) (lf 548899)) (node (lf 2214846491) (lf 8486529178191163850776) (lf 2214846491) (lf 2214846491)) (node (lf 1017928978064261315) (lf 1035953265466703924) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407143526599) (lf 7453376393276635529224) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 85771235426332) (lf 1269899) (lf 1269899)) (node (lf 88255274378863047984037892) (lf 8412670146501176623132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416455883) (lf 8412697184591615311930) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 8191093040436098662420) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879587985) (lf 12214255627) (lf 11879587985) (lf 11879587985)) (node (lf 59926403964941) (lf 1035940071326973992) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027432137) (lf 8412697194487219961932) (lf 14027432137) (lf 14027432137)) (node (lf 3547567) (lf 6125057710773940551712) (lf 3547567) (lf 3547567))) (node (node (lf 88520954929301) (lf 128651921014870) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503578662) (lf 7822338316140471222316) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 8191029983444245594120) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 101166210678822) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 999907975236206660) (lf 7158066364012550996100)) (node (lf 12819095703) (lf 7379472334386467536924) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 12214796342) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 6272559594774731063308) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552868493) (lf 9328558120) (lf 112711552868493) (lf 112711552868493)) (node (lf 100617059360931) (lf 1035913684256079900) (lf 100617059360931) (lf 100617059360931)) (node (lf 59928820162635) (lf 116561923440716) (lf 59928820162635) (lf 59928820162635)) (node (lf 811059) (lf 81370840334356) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 1106006) (lf 14161207443) (lf 14161207443)) (node (lf 4228259887) (lf 1053967664244621352) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 8486529211176512684116) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 118759605141536) (lf 3244303) (lf 3244303))) (node (node (lf 119307817394313) (lf 900803493189976088) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653869361651826838) (lf 981879284820557868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 23623090256) (lf 6493992579054663139336) (lf 23623090256) (lf 23623090256)) (node (lf 3178821) (lf 118759605223466) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 1071975471858434118) (lf 11074117765)) (node (lf 88521290481808) (lf 1053928081825628188) (lf 88521290481808) (lf 88521290481808)) (node (lf 1646665) (lf 109963645616186) (lf 1646665) (lf 1646665)) (node (lf 61030076801067) (lf 828753600296828940) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187975) (lf 11543085063) (lf 1187975) (lf 1187975)) (node (lf 57727649128485) (lf 119852807651368) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758972044) (lf 15704342614) (lf 13758972044) (lf 13758972044)) (node (lf 8121147495) (lf 7010528442413815775254) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108257235091) (lf 983047) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 100067101294636) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 8634112174264247173210) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326235) (lf 6494001601647080685604) (lf 3326235) (lf 3326235))) (node (node (lf 102815008792731) (lf 83570937200664) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155454634) (lf 102262634922036) (lf 104466155454634) (lf 104466155454634)) (node (lf 15369789603) (lf 6494019600652427411464) (lf 15369789603) (lf 15369789603)) (node (lf 3391821) (lf 891809490222497840) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760533807327459983364) (lf 83571943833624) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15235080355) (lf 109961632350236) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013001) (lf 7822338323837052616762) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742797) (lf 999917873928060940) (lf 7315742797) (lf 7315742797))) (node (node (lf 2214731789) (lf 112159514787892) (lf 2214731789) (lf 2214731789)) (node (lf 129204227498147) (lf 102262634922024) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 954873080219074632) (lf 16040730831) (lf 16040730831)) (node (lf 7986864223) (lf 891795196571336726) (lf 7986864223) (lf 7986864223))) (node (node (lf 84023517546404981246148614) (lf 1026932874555457612) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3557187603) (lf 8633913990591875072044) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 7674476113383164837896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 891802893152731172) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236557) (lf 8486403077401597247512) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015844192414) (lf 1035940071326974004) (lf 105015844192414) (lf 105015844192414)) (node (lf 107598678058756990325784612) (lf 118759604944904) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490135) (lf 122058139484228) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 130854232637544) (lf 1204357)) (node (lf 2080595991) (lf 837755296490520604) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150531) (lf 128650914381876) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941351) (lf 891787499989942280) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 42333143932933) (lf 10469212171) (lf 42333143932933) (lf 42333143932933)) (node (lf 125355869642914) (lf 981870486714236956) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314784459) (lf 1026922977675739194) (lf 129207314784459) (lf 129207314784459)) (node (lf 1076488969238724782) (lf 747678908983590932) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1204243) (lf 102263641784378) (lf 1204243) (lf 1204243)) (node (lf 97318390292645) (lf 1035944469373550632) (lf 97318390292645) (lf 97318390292645)) (node (lf 941365585509941392) (lf 8634103159368411021388) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227913) (lf 828753601639006240) (lf 3227913) (lf 3227913))) (node (node (lf 101715631349911) (lf 119855828107354) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107957927) (lf 8486421102795223040044) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376054863) (lf 6125039683181291503624) (lf 6376054863) (lf 6376054863)) (node (lf 3359035) (lf 7453376409769309945894) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 114356189265988) (lf 2483101701)) (node (lf 1318945) (lf 8412490002516081475612) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 918834387595395126) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738601) (lf 6272586616372495335436) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112711552966797) (lf 109960491499560) (lf 112711552966797) (lf 112711552966797)) (node (lf 819750800901554310) (lf 837764092583575592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710733) (lf 126457528238156) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023635) (lf 891794097059708948) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 14630469643) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 128650914381864) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 1053958869091172436) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195157) (lf 118757993775136) (lf 3195157) (lf 3195157))) (node (node (lf 7969714099905612644488) (lf 83570937102360) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416630936) (lf 8634112148975479734316) (lf 12416630936) (lf 12416630936)) (node (lf 1859683) (lf 7674584199774221926408) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 972888581595545642) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 3359103) (lf 999917878088810570) (lf 73735)) (node (lf 2885984291) (lf 8412535038512355262492) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 119859250413626) (lf 57729796874311) (lf 57729796874311)) (node (lf 13355938164705535279146) (lf 792710507210866700) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1302667) (lf 918828891312324652) (lf 1302667) (lf 1302667)) (node (lf 10920940892388331929608) (lf 837769590141796392) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5436465223) (lf 14630715482) (lf 5436465223) (lf 5436465223)) (node (lf 974935) (lf 855785094336987158) (lf 974935) (lf 974935))) (node (node (lf 117108257235077) (lf 918844284206678088) (lf 117108257235077) (lf 117108257235077)) (node (lf 26941055115281) (lf 8043600165833586163756) (lf 26941055115281) (lf 26941055115281)) (node (lf 12618104422856248672278) (lf 1035953266674679908) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3522845) (lf 747687705076613156) (lf 3522845) (lf 3522845))) (node (node (lf 120409073885339) (lf 8633913979596758794264) (lf 120409073885339) (lf 120409073885339)) (node (lf 855786745484361882) (lf 704564) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772442819) (lf 828759097586614280) (lf 15772442819) (lf 15772442819)) (node (lf 3211601) (lf 104465953226814) (lf 3211601) (lf 3211601)))) (node (node (node (lf 110511187435657) (lf 918817896196046872) (lf 110511187435657) (lf 110511187435657)) (node (lf 1351717) (lf 119857237147676) (lf 1351717) (lf 1351717)) (node (lf 118760746303624) (lf 8486421110491804434490) (lf 118760746303624) (lf 118760746303624)) (node (lf 7315497005) (lf 972859992816402452) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473609) (lf 9060401204) (lf 3288473609) (lf 3288473609)) (node (lf 129205167055019) (lf 704552) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972615) (lf 8634103157169387765832) (lf 14966972615) (lf 14966972615)) (node (lf 210014640521278) (lf 999881587628425238) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 100615985504407) (lf 981901276328181844) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388627) (lf 116559775957036) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224209946) (lf 6493920521460625080328) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326251) (lf 999889284209819684) (lf 3326251) (lf 3326251))) (node (node (lf 1279038238836817932) (lf 8486421091800106762264) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 1035944469373550644) (lf 1597507) (lf 1597507)) (node (lf 15369781412) (lf 7305766411889671651336) (lf 15369781412) (lf 15369781412)) (node (lf 3473755) (lf 999907981276201030) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 999910180299456586) (lf 286725)) (node (lf 88521223348365) (lf 8634031073187070640152) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 126450683002932) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 891787497708224520) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 900803498022609030) (lf 981868290979348504) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 29140078370853) (lf 8486403079600620503068) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979623499) (lf 8486457139288823463994) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960527) (lf 972862191839690772) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731940489) (lf 125353654517812) (lf 9731940489) (lf 9731940489)) (node (lf 8633913990596238000266) (lf 983080) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465225) (lf 8412670172889455689804) (lf 5436465225) (lf 5436465225)) (node (lf 3227907) (lf 828753601236353050) (lf 3227907) (lf 3227907))) (node (node (lf 819742003801809030) (lf 1053958870097805396) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1387172460461703188) (lf 128654404042796) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 972858892499451912) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244337) (lf 855785095410728998) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3342701) (lf 936853183077679166) (lf 1597575)) (node (lf 10805829787) (lf 1035913683047612444) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 112162400469046) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 999917873659625480) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000834017453136398098442) (lf 981870490002604060) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1368103) (lf 8412697168098940895260) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 116561655005256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973613744) (lf 118759605043220) (lf 15973613744) (lf 15973613744))) (node (node (lf 3422773267) (lf 13690830855) (lf 3422773267) (lf 3422773267)) (node (lf 792728653582860428) (lf 126450683002920) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151171) (lf 981901273039814740) (lf 5839151171) (lf 5839151171)) (node (lf 3195149) (lf 828759099197227040) (lf 3195149) (lf 3195149))) (node (node (lf 88520954912905) (lf 85772107743256) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841239) (lf 8486457131592242069548) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376054863) (lf 720650711733633032) (lf 6376054863) (lf 6376054863)) (node (lf 3211583) (lf 936839988938145830) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 909835983359918150) (lf 2483200005)) (node (lf 10625473221738958618640) (lf 10469408796) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127007083520195) (lf 1026920777310191670) (lf 127007083520195) (lf 127007083520195)) (node (lf 1925227) (lf 6272613637970259607564) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980775231620) (lf 125353386082344) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26940786663461) (lf 1035922479140667432) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124497688531386380) (lf 125358553464916) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 135255098540210) (lf 7010483406417541988374) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 46732801155093) (lf 15301959780) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 954857684640104492) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 1053967664244621398) (lf 119311307530389) (lf 119311307530389)) (node (lf 3277079) (lf 8191246169420499304480) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 8486276976612030644248) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 1026920777309929524) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181492323) (lf 7010510420318724866056) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 101166881472560) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 3506559) (lf 118761215295568) (lf 1237127)) (node (lf 6644097059) (lf 7527109337371195686940) (lf 6644097059) (lf 6644097059)) (node (lf 57729259970569) (lf 7527172404258653405242) (lf 57729259970569) (lf 57729259970569)) (node (lf 129207851638955) (lf 118759604977676) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695879) (lf 1053936880133685292) (lf 1695879) (lf 1695879)) (node (lf 90067113590792198824411146) (lf 1035927976698888232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 15436021862) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 972881983183503382) (lf 16577781943) (lf 16577781943))) (node (node (lf 954846693886673028) (lf 1035937874518523976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11879702701) (lf 102266124582956) (lf 11879702701) (lf 11879702701)) (node (lf 119311240331416) (lf 122060287156318) (lf 119311240331416) (lf 119311240331416)) (node (lf 3178789) (lf 792723701350400036) (lf 3178789) (lf 3178789))) (node (node (lf 6862900449933387776138) (lf 10201251864) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341791) (lf 983092) (lf 4228341791) (lf 4228341791)) (node (lf 55531981545509) (lf 7674638242969750470664) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424597) (lf 999903583229689918) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 114361558171728) (lf 548875)) (node (lf 86321998758028) (lf 1035911484024733720) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 1035947767908483124) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 999873890375729160) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 352267) (lf 1053925885017407512) (lf 352267) (lf 352267)) (node (lf 55528894341157) (lf 8486421093999130017820) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 1026922976333447226) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503516619794991923246) (lf 7453205263087864905748) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715081) (lf 128649974415371) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 109959216431144) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 1026932871938097228) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3350935) (lf 101165405372442) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 125351037157383) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307680279) (lf 8486403088396713525292) (lf 34638307680279) (lf 34638307680279)) (node (lf 122060489179290) (lf 675614715459846152) (lf 122060489179290) (lf 122060489179290)) (node (lf 3424565) (lf 936849888703545382) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3482023) (lf 909835981346619460) (lf 1335443)) (node (lf 10671579287) (lf 6715389547731715719196) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115941660810297348) (lf 125356540198966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 8781650052977196253192) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112709673787525) (lf 1053928084040663068) (lf 112709673787525) (lf 112709673787525)) (node (lf 88859811084653856798556166) (lf 8634103132980131954716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 126457259802696) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974931) (lf 855765297624760340) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 14227767303) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 1053962166686400552) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 8412697198885266473044) (lf 14698586323) (lf 14698586323)) (node (lf 3326221) (lf 101165807730720) (lf 3326221) (lf 3326221))) (node (node (lf 119307280490633) (lf 8486204919017992585240) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925158) (lf 94566053756972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610177917086) (lf 972865489569316872) (lf 122610177917086) (lf 122610177917086)) (node (lf 3350935) (lf 8781650069469870669862) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 936857581124190278) (lf 10000343173)) (node (lf 725166411895472272) (lf 85767678754844) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1035937878814244998) (lf 981884782378696758) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 59930565173323) (lf 720652913172807692) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 647215) (lf 128652189450280) (lf 647215) (lf 647215)) (node (lf 57727649128487) (lf 426024) (lf 57727649128487) (lf 57727649128487)) (node (lf 13960323274) (lf 14630469718) (lf 13960323274) (lf 13960323274)) (node (lf 958517) (lf 828752501456273430) (lf 958517) (lf 958517))) (node (node (lf 83417800140907063963435012) (lf 15704580202) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 1053936877918650412) (lf 12819226795) (lf 12819226795)) (node (lf 14295908500) (lf 8486529214475047567450) (lf 14295908500) (lf 14295908500)) (node (lf 3195163) (lf 118757994070048) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897477251082) (lf 1026904284635496472) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911276699) (lf 102260353220660) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 7674593206973476683784) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 118759067516976) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40134925950981) (lf 9060679691) (lf 130856380121192) (lf 40134925950981)) (node (lf 15235063971) (lf 8486340029205837201436) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013063) (lf 8412616119798322495546) (lf 119311039013063) (lf 119311039013063)) (node (lf 129207784521898) (lf 999876089398984716) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7600842271574581133446) (lf 109960223064116) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 102816082665643) (lf 102260353220648) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 918844283200045128) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161204) (lf 82470351962134) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 47832447000599) (lf 109960223457352) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 837764094462738476) (lf 3691421747) (lf 3691421747)) (node (lf 119311240331416) (lf 630578719186059272) (lf 119311240331416) (lf 119311240331416)) (node (lf 3260711) (lf 999900283352629284) (lf 3260711) (lf 3260711))) (node (node (lf 8043618172539877081226) (lf 128653061865496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309487) (lf 954875276826345524) (lf 105015911309487) (lf 105015911309487)) (node (lf 59930162274341) (lf 101164197117960) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359063) (lf 111063023042628) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 130856380727406) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 8634103130781108699160) (lf 2214846487) (lf 2214846487)) (node (lf 46734143692867) (lf 1053967664244621364) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143526567) (lf 7674737322161552801800) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1400971) (lf 85770967089180) (lf 1400971) (lf 1400971)) (node (lf 125905692565667) (lf 8486457122796149047324) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206509478091) (lf 8634058113476532584506) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 6494001592850987663380) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 12214951990) (lf 14027071633) (lf 14027071633)) (node (lf 26941055082509) (lf 1053954470104891432) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724066449) (lf 8634058123372137234508) (lf 114912724066449) (lf 114912724066449)) (node (lf 3383707) (lf 828752502127362080) (lf 3383707) (lf 3383707))) (node (node (lf 84122774184073) (lf 9060679766) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578646) (lf 918828887755554860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087639) (lf 675614717875765256) (lf 6376087639) (lf 6376087639)) (node (lf 3359031) (lf 1071957877524906022) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3473779) (lf 108858631045188) (lf 1089541)) (node (lf 14966579351) (lf 7527046286976412385308) (lf 14966579351) (lf 14966579351)) (node (lf 47833655337027) (lf 8486403093894271664182) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500754985) (lf 828743704692031500) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95118293049477) (lf 327691) (lf 95118293049477) (lf 95118293049477)) (node (lf 127005338427555) (lf 1053928082765594652) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388921869) (lf 13690912844) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 1071938082557165588) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 704523) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 125352379449384) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 8634103163766457532500) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 999900283084193824) (lf 3260687) (lf 3260687))) (node (node (lf 119309428072601) (lf 981868287690604568) (lf 119309428072601) (lf 119309428072601)) (node (lf 9076653868811560468630) (lf 8486529189186280128556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 23623090208) (lf 828752500516749320) (lf 23623090208) (lf 23623090208)) (node (lf 3195205) (lf 999900283755282474) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 999907975907491910) (lf 11074183301)) (node (lf 88521156264080) (lf 85769960456220) (lf 88521156264080) (lf 88521156264080)) (node (lf 44535120453701) (lf 112162668904506) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 747674510937079820) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 11543830572) (lf 1302673) (lf 1302673)) (node (lf 57727112224777) (lf 126450682724392) (lf 57727112224777) (lf 57727112224777)) (node (lf 13960323212) (lf 983126) (lf 13960323212) (lf 13960323212)) (node (lf 8121147479) (lf 8191120063133374562326) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670547) (lf 1106040) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 7527091331768779194412) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 1035947769116541018) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375389) (lf 828753601907441700) (lf 3375389) (lf 3375389))) (node (node (lf 120407194837147) (lf 100065759117336) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466155454618) (lf 13422362676) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772475619) (lf 7305676339897124077576) (lf 15772475619) (lf 15772475619)) (node (lf 3457357) (lf 999917876343980080) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760605864921497911300) (lf 83572212269080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12013887651) (lf 112160655638556) (lf 12013887651) (lf 12013887651)) (node (lf 118761216090310) (lf 918836584336949306) (lf 118761216090310) (lf 118761216090310)) (node (lf 7315742765) (lf 118756651892748) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473613) (lf 116557292929076) (lf 3288473613) (lf 3288473613)) (node (lf 129205167038635) (lf 13422362664) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 981894675970048072) (lf 13893198023) (lf 13893198023)) (node (lf 7449862207) (lf 999917874599149590) (lf 7449862207) (lf 7449862207))) (node (node (lf 84023517546408279848181766) (lf 1035940073810214988) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959873587) (lf 837764096744439852) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 630578721601978376) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244331) (lf 936838889426518052) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 7822338305145354944536) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015844126878) (lf 1053954470104891444) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076771388835266596) (lf 999900281473581064) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359067) (lf 12348883012) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 909831583300091966) (lf 1335429)) (node (lf 4228112411) (lf 10469310492) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 102266795671606) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 909801898499457032) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217805837) (lf 918820095219302428) (lf 42334217805837) (lf 42334217805837)) (node (lf 1026915284114751620) (lf 1026906483659030556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416439491) (lf 8634112156672061128762) (lf 120410416439491) (lf 120410416439491)) (node (lf 1958097) (lf 792714905257377812) (lf 1958097) (lf 1958097))) (node (node (lf 1543675923) (lf 981886982677020730) (lf 1543675923) (lf 1543675923)) (node (lf 97318390292621) (lf 1053958868151468072) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1026932873280389196) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 747685503637438496) (lf 3260681) (lf 3260681))) (node (node (lf 119307817394327) (lf 1035953267949748324) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015777091751) (lf 8633995055385167888428) (lf 105015777091751) (lf 105015777091751)) (node (lf 778327) (lf 6272613635771236352008) (lf 778327) (lf 778327)) (node (lf 3391803) (lf 8191246172719034187814) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 122060286967876) (lf 4630585349)) (node (lf 2214846493) (lf 8486276978811053899804) (lf 2214846493) (lf 2214846493)) (node (lf 98530627489893313900199942) (lf 8412670160794827784246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139051561) (lf 828747003226963980) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 6346382602072256233604) (lf 112159514787880) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1035923583015338118) (lf 11543085096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162629) (lf 128656551526476) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023603) (lf 972891878654083092) (lf 2023603) (lf 2023603))) (node (node (lf 29139004465171) (lf 14630871130) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243495) (lf 819749693805723692) (lf 4228243495) (lf 4228243495)) (node (lf 1531287650685304900) (lf 1026940568519524438) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3227925) (lf 999887084515262496) (lf 3227925) (lf 3227925))) (node (node (lf 7969822190145161576596) (lf 6862963498122637312024) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416630936) (lf 1035922480349102124) (lf 12416630936) (lf 12416630936)) (node (lf 6913040483) (lf 8191093033839028895752) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 118758665158698) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 3383707) (lf 118760812642378) (lf 188423)) (node (lf 3422855203) (lf 8633895967397272535068) (lf 3422855203) (lf 3422855203)) (node (lf 44535120453641) (lf 125356808634426) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355929156955920744490) (lf 855785093665898508) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1433739) (lf 1026915282369413164) (lf 1433739) (lf 1433739)) (node (lf 10920940892388331913224) (lf 12214255656) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6376005711) (lf 126459138850916) (lf 6376005711) (lf 6376005711)) (node (lf 974903) (lf 101165136642070) (lf 974903) (lf 974903))) (node (node (lf 117108525670533) (lf 954873081225707592) (lf 117108525670533) (lf 117108525670533)) (node (lf 11215841098488869093392) (lf 8412535047308448284716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419007622332438) (lf 1053967665184194660) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178785) (lf 828755800930730020) (lf 3178785) (lf 3178785))) (node (node (lf 102815008776339) (lf 837753101628162072) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 14630469684) (lf 1564735) (lf 1564735)) (node (lf 15772442787) (lf 7010555456314998652936) (lf 15772442787) (lf 15772442787)) (node (lf 3244369) (lf 891817192172601406) (lf 3244369) (lf 3244369)))) (node (node (node (lf 684626317392527492) (lf 954846692946640920) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 29139809902627) (lf 125354795368476) (lf 29139809902627) (lf 29139809902627)) (node (lf 972891882211819656) (lf 8633995063081749282874) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13429720636300764741676) (lf 675621314945531924) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5435957257) (lf 119855827861556) (lf 5435957257) (lf 5435957257)) (node (lf 129205167022243) (lf 14630469672) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714439) (lf 1026930674257133640) (lf 16040714439) (lf 16040714439)) (node (lf 210014103650366) (lf 6272613645666841002010) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 100615985488019) (lf 1026937272333533268) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824099) (lf 11543429164) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 828743704423596040) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457325) (lf 828755801064947750) (lf 3457325) (lf 3457325))) (node (node (lf 1279039888305586188) (lf 8633995044390051610648) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 1053958868151468084) (lf 4765294659) (lf 4765294659)) (node (lf 15369781412) (lf 7674701293364533772296) (lf 15369781412) (lf 15369781412)) (node (lf 3490139) (lf 108864000032838) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p36012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4716292909e832f44f4052407f832e01fa8e1c0ef0052060a3edc7bd0e311cc606887db0e614706868862c85630ac406851bf8f7e1f3642687cca37b025c1a280ee8957026425551bb821603ba8dcc05d01a21cc4425871900ee001c15251b786d203ba8a2c0d1228a05ca8dac10b236512be04c84aea36701a41a380ee800b0e4c00251b18ca642628d7c039014946b638e87768e771cec06851ab80ba06440b951a98cae12428d3c71d0fbd469639880d0854b0a94157483390a620cc35c512780ba0b2401e80728ee31c743c3476d832203ec16683330009004602e803f08ce01d2002c05d000a20043b882ad0022001c893400580ba1c843a4800485631db415847ab90521eaa8d1c7450ea144ae00b80d122561c128d0c129233d06160338184a33f019c11b81828f7320ec3dc519d84d60ca23e3c7af0f8d44f689e80d0a3370154190826b05351cce39980d0a25b0f14068912d03951cf601d805d01f607cc03a873d029d4666085836aa32f4594123516780ae459a8cac1a90781464e02e80f3014201d48c8c71d0e51463e092817085cf0f14173518d8a4a165c2bd511780d2445a8c5c34907ed462604782e6a30f45ec16d8775108945ee364917a8f3f214c3cf477990521de23bdc7e10f5e1cba396c77b10021cb28c2c10b06460daa8a1c09302160c8c8a14a07940e050c0a38a98940f281c0a589b0a3070d1c15e46ed8dda4606379883f10a621423bac82f0ee9453606b80e3229945fe033812903091c4e38987eaa22f0d1c88b517da1b216da8bdc6d30dd91fe642987f8a2f31a0431248419086210239cc73901a145de3fa880b10cd1f9642987e4a2eb1b3c1b88386a2e71b742cf86fca2e30dc41c243fb84620fea8b7c62f212545b61bb83e30791217642f885d22051cf639e884d0e3545ae27a80eea2d314042d7476b820e1daa8b3c2690535446606b80dd2231457e367837122bd45963b1871d90761c728b1c1f3048d456e03082cd22b5458602f80d1228a05e28afc38521ea0f223cec85f0f39457608b82548f0b1b3c1c291010dd91c9e393878506c1431602790c4a2b700ec0395159909a1c9a84cc6b90de6426441851578e2e1bf28aac6c922a71c5c881514380aa02fa3b6d1430ed944f6398884b0e491dae049804d017d1c3e026804f041d1c2e3e380d10e1e1cea381c76b0ee21c0c38587190f8a44f239ac73501a144f689e80768f8320ec3e051518ee220043e2514f824a4502002c073000a05c23c2c84d0f094536027807ea29702648a4c4ef01dd451e8a280d0a2834504068474590761d128a2c745228720ec39a51418e6e43040b8513f81a21ce41b187898e161e2289ec00908811d064258740a277111c3115139831601fa88dc0d122361c6289bc8290ea544d63de875ea247448c3b55133843a05c2898c84b0ed544be032807e8e9f21343a747bd90961ef2896c74f225721343995129848e034488d875e83d702540f5476f81ae0daa3a3c74710521dba893c17100e644963a0912390961c62890c84d0e7942de04c90b6a23f1c2c3b8511d90c22076429881c854b1dc4068870b0e710a7614e801f0549446e4258730a233014c05f511784d20af2042c0650109445636986fb2227421437551118db61bec38bc85d0e2e213e42786f2a113141426741ef812a07ba1fac6d321110fce1fa80e907e51e6e07583f68e2b1c543cd50f5a1ea1e72887c27304ea1b1a389c713108d443612085b6a21702cc26b51098daa18d43755107839207ea882c13d0379440e36986fca20320fc3c6c8530f191f6e38187db0a1d43fe370843b0ab543de11c83f701da16c22dcc6f30b7243dc42850fd84de00d287dc6df0df91e5e42f8796a1f316d43f290f790a6201287ac85f0f1542ee1c3878f8de642ec3c746ef8d921bba41ac8350d711f9e42187e68fef1fdc42f8756a1e71ffc40587a2a1e3217c3fb50ef8fee217c41e4799822a0daa388c7110f320e5a876c6b90ff6210c41a47ef90be1fba875c3d707b20dfc18150e98eb6439e421878ea1cb1b940b7855ca1c70d3c18050e1869a0c0a86fc49d099d437637590db8b6a43664208843100d435e36685210a7d4356136826b07b5434e1eb83db012e09ac1a78302a14b102c85250d1813213dc20584aea19f2c44686863d1a0d4336710845d1c31432e0b0802f05414326003800106660abc3c1c3610ed6212c3c150c781b603ac127444b80d6112a862c065021e069c04050c38f8643064148746a17f03840738034a17b1bcc40890bb90862152137c26d04de1b1a85cc06b09ee112a85bc4f9095d42d60328117036a11d404050b38a0203ba858c22d0b5542be2cd85b8a15b043c03281b300fd42ae0d5856e84af0354071825284a3095c06b8250a15303a412950a780ca044404150a5813213dc25345ad845a09322d4c5ad01d616a2851c4f30b5d428627884710895427e2438675213b15e484dc6f30fee426642f884ea12f0d44182509584e20c02849c6c90dda17cc848c83f101f214c407508f8de61dfc4178856a11b1b1435e822f04620ec2845c12f0272082a844c6ed210f1bec842c83d2107217c42e50818d921b5c377507f827207a2378c6c90c821bc283ec6c90db21bba83dc5310a6600d283cc271069a0b1283bc59720eb14942bc46eb8d921baa839c43b08d5) (ReplayFast.packedGroup 6 0x1602939c14b03f949c640d8826a4df0f2c3ce8756a4db0bdc335526b909e0dc43ce83caa4d30bdc1ea52678fae1ff2932c3710795498e1358302a4c302440479254a4bf210440f525da3021bba92dd18d24b3495c3fd47a187961e8492bc8410ddd49562e0865ea4a7148c2bf43fb869e0f441fd525180c21f143e0911f249f1cd400682aea49b024427387caa497024c08480ee8f67007414d46118c22205c3d95249a2b21efa923c441248b1f6c03b52438082017c07a924110621d04392524183f2028291fc03f01fa0b642338076a47b175c33447ad866a1ce43d683ec832f01140cb523b807e116c22087db00e948e602680c0a46f08bc09881e68b0b161483f52358d8e09bc01a85d3054548ce111839302e148c609582270402079a865c33904c6432a917c0f9008a1304052522d83ce07ac09c858aa457081c128522988ea021a913c23503053a3e2ef8e8ea44b15c42d5522389e616c2910c031025a04bc229921f8c2a186c363440f881e1034363512d811e0cec8965123a2460aba90ec4f10899486e41087fb0af148661a48798a42f4354150512784b6449c89182aca42b11cc040521389be1f2a908c067046a03ba907c03908ca130403a920da322028a905c2370301482600e912ea40f17442fd5205a3f60fda901c34b06d548062708730a39b019c8e651ff867a1cd28fec3c5043e072a8fdc3f923f30de41ed50b3847242ca8fbc5d70cdd47d61ff843ea3e71a4c077516b846a019c8b551f189fa114a859c357216547be2e8866ea3db1cfc39451eb807203cc86551e98982028a8f3c03305411d1e278844a85671d1c15951e582e6478e8608708a3c313c428e51df8e32392a3c1c783055d474639680a0a38f0c2c06151af84de0a8a8d6c71d00ed46ae028912ea3530ffc22051a589e2114a8c9c35707ed454685e85f68d73156c3fa86b8a197028439682e890bf46b403b485b84421f2a42cc4e10a1d1dde1ab83f885270a4c3b4877690af013c8974855906e20242da4853822e1472428c7d9106d213609481828e4f1c9c050484b832244ca1dac4550ad90eb61d686bf0769210e8a88440832f022c0cb42a580c20a92158c06105611c0e031870285d70cec17542e7811e0b9a1b2c33506c920ee04891a88e7b048439e48398116464a41ac057219520c610b91d0905f01ac8e3482d842e46aa3b6c2170ed920ae04591ae80ef017403b407380ba01ca03cc05d00f101d602e80748beb1b2c2fa45f78d9617da0e5c08d03950ab603082ac814b022c05240a9811602a2174c08f05d1073604681cc83a302340e8444180c61102050c08b01411236048848c887f018c21f444580c61112221c0630885073e04681ce8567018415942af80c20aba0bcc05f02f105ce02f817282eb017c0ba417780be05da0b8c05f02e1122e048848a891f024424740a38116028a053c08b014d0e263678388870f1b3c1c3438b8d9e0e2a2a2c6cd0a89150e36685428a831b342a043858d9e0e12248c091092114fe366853e8bf31b2c2fc45f18d9617c22f9c6cb0be501fe033807e9043210c41a47f390861fca408c8431021202e42988308fab214c3ea475990a61d62383c83b0e0d1da641d87688e7f20ec39f47cb90964692380c84b0e011ec642587ca8f4b1ec43d247958f621e523c0c7b10f011d763d8875c9013202c40447ff90161ffa3fac80b0fe91fae40587ea8fb3202c3ec4409905e102240dc82f1041205e41788168faf20bc3eb47c9905e1f22409c82f10251c3642f870c8f5f217c40d467f8f5e19fa2e6c7af0b9920a63d7882c90331ebc40c47e18f5e1f823ddc7af0f752006400882a8ecb20a43b24705909a1c123dbc84d0f6d1bce42d86f2906f2164379483190a21bca413c8570de5203642a86f28d7320e435c47b3906e1ae2386c8310d7119fe413867e8b9b20342e644098f66102200bc70d002d1c2638480168e0f1c1c00b47058e0a005a380c701002d465e07d805d232d44ce092805f2265456e10a915aa3bb041c026912ea30701a48c151718d9e45c2870c09721c1438e04b90e2a14301ac85044a78132129a063c093018d030e04980c2857b01a415e44a9813212a2256c09909590b1603482c4858301a416042bf80d20afa161c06905850c2604b83088603025c1804303812e0c0a182c0970609425604b9094860f025c183444d80d611320c0c06703010626033818881030194040408780ca021a060c093018102fe04980be818b024c062418380ce060a041c065010541fe04a907e83d302540f441e7812a079a0f6c09503d9113e035844e88a301ac22850b9881642e2853c051214d41e60349078a2d70d5c8b551db8ec6091a8ecc18b22fd475e2e98414a32f465c039515b811a04840f981ca9d1f177401a477f905e1dfa725c0fd22b5061e03381869c73392c0fa81f31c71392e72581f71d1d0d7e080835e85d7023c10f83c505d6072a89cc04d020e019489c518f843e01841c9918e88a701ac22951d58e8a1ea2175c75305d5431e11685b08ef3431c2d847538ef21d4a3d6c8010f591f4e3d787d280ff013c03f51d38a2a133a3a6c84b0e99474608f818d02e1473e1469092a39b08a407751cb82f604ea84bc097212d47261a8869c8e6f019402880828aef15dc84c40d18e6e0342856c0512159471e08c84f101dd)) (q (ReplayFast.packedGroup 6 0x38729ebc23d03754f5601f807527a710b49e8c7b70e3536060358d8108be11947584d8180d601946c184571b013b1603380651d894d7e22f845d1c5948ee1ff923a8ee34d7c1c243618ee20d829e7c0e720e3038c2d850598f6e10aa7d7c0651c4d3b1673d8ec51afe019c0328d8d831a3632762c0671cf601946d14e7b9d8a06440c98e7a9d8b3a340c78ec49c07064479b4d9580ce01946ca83931c053e7e82c8fad1f3e18147d75059a0e2415c3039058a0e318243069070a79b4b8c40153cb858e37aa9e4c1dd04154f1e3c683869e3736741678da09d3f0b4416c8f1a91430c741b54871914221c26bece9f1afa0b4474b4f599eb20b446de53c5859a0b247b153c385923892333c6650cce188a381c33305490abe38182aea7830c249dfc37907ad4ef611781a303054eee12d93b986820aba8d6d1ad0fbd4ede026810701014ed627f844ca7673cac1668f22a7631a6c2eb8622a75f036c06c869ca75b045412953ab866e03dc39a53a9a21e0af23e8c48d0d1e20043e853a788261b1a0cac19503054e962c390a4a74704d40c453a1840a05aa745c10701050d76048865704c60d7415788290ee50d761ae877d85d21df4414c8290d1d0d761ae8e8b0d1d280e02b85fe8cc713ec33184130951273e241858e935b209c40d865890ff206c3fe487590ea21fc4d68147152921fe0a1814b140521d64e78a51028a2fea438c87110fe052c43a48a1a742225c0a388a0a74305140a188f6a387019c8e1539f8daa1baa9ccc6792731469623e91a509014e76211939b8b8217c29acc6af0d624d629ccc4210c7617c29cbc22b26094e5632c911d0df14e4e24e84d4a723173c2fd538f8fb220529c6c5d105e219aa265c67d013e209c3eb84caa717125c26953898b3615e29c3c0bd065147de04c809723ed391e3678e46a70b37147c4845b1f154e0e7bf8f8d0cae3e5a9c0c2a91f294dfe09e8388a247448c03b537d8d9249729bdc7ef0ab94de637185c721314dde2df86cb21314dd604c80950b1d4dce1ad831aa6e31fac29f536f851e45c2741c48720ed23e633e88f89c6f3a3474181f51c6d4db641f878d22e9237e04c809711bd4dae1c393698f2a212437748df8cf219d446f91ef11cd4d9e049801b012e00ac9b2c2a106554d8e31e9092a6c3024c04b8328a6bf204c3c8535d86de050c1c3535b86de0e1a966c13d041d3a2e4008738933f439c8b848cd933e232431788cc933f18dc31e899e9d034b343794e478f1e45c271ec83f0f1a45c271ac5c10be525d604b8e3d12ea07d40fb8e8a92eb38f404980971c6a07cc72348f98132025c33b867b12e9226624385789103148c2a0487781320254740487390e6226443b814b110122660a2814311f121ce4398899028e228a9acc54126af0e1c9aac7950fd93bfe049809504193a0629785909c7b024c04b80951c7a3bfc0fc8e80a6a7206c32d5271803600ac1504979a4e2196a4bac97923de25d29a8c5230b36427a9a7c6d9269d1c463888862a68b1e549a2534f872e1bbc38ac71510914d361b890baa697166c2bd53499042218a947d28f10194d1e962853ea68b21243754e4d83ee39329a1c70b087d4d061a68271057d4cfe008912502e14cf61a39334a6771ab4359855aa22319dc3419110a67309dc13c86c6a66f41dc2cb87f9100a16da99ac269057d46fe2718407088a46fc248533380c2096c3805331812213943e5532f85b23e526b4c0f7020235a2996c0532657042c18f80c2a65308c41e881e6a64f1b6c37d5325822a4c8e11580eea643045498fc22d01dd4c7627f8450a6370d1418e826b0601217642e883ca63318d48378fab0c1a414a98bd0910dd54c562e085f6a6274c14077809507b54c463e98016a48b137422f924508854c3e2ba848aa61b015c0b3530ba26e1cac0515309843a04940e551a7a34e143a983d19101414c1604b834f01dd4c0e33590d0a60304dc0f7514580be45128d1c21d0396468c0b9518984ba0c448c452ff821e06d404052fd8bb24bee37386c6a5f302d419452f78662097418682e8a5eb13ac3028440a59f08bc0988188a28f13dc9674177842e451c0bb52f387a2438a978c65b25df0f7c17083d4a5db1ab437c52eb8216030a974c3e320fa421437e52e7817a0842972c4b30b694b8e84186f8a5c308f42db52df8b7e17ca96ec5210a814b6629092d8a5b716dc4048866a5b345cc2a092d78fce218a96ac63d0dd505ae09581e682cb05ac00e8164a5a70d3c1fc52d18a5e1522967c40b08994b363ae81fca597204440f52c9821a030a963c36f0f2a0e12962c7eb106d4b0e2cd85b6a58314bc2a552618ce6498295fc7e5101e17c495ec6b30a7d16062d28580a4fb02f493e52bb817a077410752b98a5e153a95bc6770cbb213c3d7865ca56b167c2db52b38fce14fa958c8271036197a957c6c10bf54ab60ee92ab893a1642954c59522054a9e17b83daa54b4a542a052a387be0f5a950c49d0b154a7e40285b4a53b07742c6529b8baa00d294cc59b0af94a5e41f875903f94a563f59293908e1bba948c5230ff64a3e3f38540a51b1b4c377528b869e0fda944c83f0ddd4a1e0ed8034a50b057c2a752838baa174c01a52818a0a16d293fc541027a49f610884d7047a14142dd527b8a5e162a8dbc367236d49e6420907ca4ef056c2a552758a4a) (q (ReplayFast.packedGroup 6 0x1a478f8e130d4a20b4007846108b600142ac8d65036e062c08f8f291c960b3438c87411bae2342416ce13001e118422d80050316016c70a882d0d4a3f4270ac00f08c2116c0348f9a9c27003c230845f1c1f116c81e482d842e03ec08f8e4b059a0ccc38c871d0e8244c4416843b0872493a6f8c7e50a7d378e0fc81f31c8515662ac89569baf0d7c91993ce8ab3003ca02845f08c2375c2ab855921b9375e0029405031e003c230845f027a019c032888322f606f4423823d101216ea6e5c6bd0d8a0eda6b2c00f00ca4fdc6b242ab8082022c08f8217119603d439487250e8a1c1c3e582ab02e136e622a80e701aa14726c1d01b200e195c7db435f844a155c0b9400f80d6003c9f6835f001e01ac9f29400918f231c2328467209d231e8188469206d0d7e007835f00d63d242338f3a86bf35c41af800f00d6413c233903087eb1b5c2ad87f525250d7e1af8217001e019c0358ef508ce3baa1afc00f000a115407380d50a3a231c1af84b1032603ec01d806b0d4a0fd423382d100e61c6c8ac88cb1cd90fd60c9803b1ce23f5446591911c950d7e07380d508aa1474266819301f600ec035805b0d4a1a7c1af83411b06119c168902f07ea01ca6c1c341032603ec035805b208e3f5492691de918f003c03580691f32119c7d0435fa072119c82d400f80ca01ac0338d91000a37c400788c71b52085c08f818d02e61d243c490c10e8611541af8e171ae316cc707435f80ca01ac6d480e701aa14746c1835f0092381a1afc4b122b2019403580671b22047c0348dcb00b6232c6b88e07099a0d7c70a8dd7080226921afc0d5003202fc185806900d601946e58df3063e36e46f182c706660d7a465c1f9119537ce06a8019064202fa6c1c4b122b2019403580671b2236a408f80691b9604f4072805b003200940f892e7132635c42668e071c2a012420089a501221c246eb825b060636e490382a2934b023c131870493270104465c0f50145231e035806527ca3862461c151076b1cfc3a84245808203d4923400f801e01940358e1d048a0ed2445c5fb10db1b042a747038cee49721dac8d10c7618d446393911195091603580651c3a01a46e5864127b20b3c4d28de30d46189a007c06500d6385c6f8800f1c3206dc6d485b327d5003e032806b08aa15b470c400588aa01ac032800511863ac41da8df3001e4f8c6c1400f80d601a4033806509d209146e48d8f1c224f9411285570c12369c0078de10d46189c4c9400f8c120b3c199810124a2111400780150e050916274806900ce01941ff84591b16365c0d8855727ca08946d88dd30d3e01ac03480650c4e384c02d83410c1a222c43684450f82091439a4df39d6201ac0328d651be10ed6758806b00ca0ed46f88def08ae37ca1daceb107693ad603580651b4e36b422b8da89b0301ac0328d811c0e385c2318e1c9b03361470884571c490ed66c083b5118538c622b8dce9aeb35d422b8d6e9bcf378422b8de69b0b11747184d8180ca36046c24eb188aa3ac42338eb5118601ac9f6806b27c63af23b6c3930ed9029618b80a49d6301ac75a8fed11863ac41dac1b107693ad675a818b28153ad603593ed1186116c230940d03623ad2a06c00508b61184777855711053bbe0338eeea8170ed446153fd8f2a0e2a461d3fd000a230ca0254098dd6501e8808386918701a4033940708c23f647d588c31df1501e03594009187155c16688c2a80b01ac03294039c3238a422c8e0ca7fb01ac03286a527fa18ac8668e1ca7fb4fec9fe5401a066119c82953ff88b6118482053fd80d601948668e28a7f7117c2309066a24f0b2489353f5871a0fe29e7c85d22f54f2e0ee93be90f321e49b4d36922e935966b28df89e831ac41c34d89907e1e349ad462ba09611a4829426784ce0994386400580ca001431593cf1b1118ae002806b00ca3d046f8862b1c3138c622c8e0a9c2738c422c8e129e833d049e583c09e8300140328f40a797001403293cb1e833d046fc53cb800a01940d893cf1c4d41c62e086730be53d0603280051acb11646f74d63a796374a315c1b107810fd69268718800b18ac9fb8e0f27ea4fec83893fb00d201ac313868100ce06c41fa845b1dde3e6c81e8d630d464f947e880051e810fd6034806b0c4e1a04033904f1aca3e8477a86a327ca3f547a4800581fa0b341998191042e00141fa8890a7f7115423093e301ce038c03585b120a14fd631593f701c6035403593fb27fa119c9ff940127ea3d12a00c06b27ca3cea9ffc46700d6019ca0081b11dd606449ff540188ce01ac81953ff912218d444553fd88aa01ac9f19052a7f718ac9fb845508b611849f19040a0e3039c838906a8c5718ac23093cf1d8540d63c6838a8c57039c071806b2069189e31586bb0c4d4f9607180d527c94fe686d917aa7ef01ac9f6d3ed08ce116c7ff53ed9fda11847fb50358b623aea707ce0f27da119403593cf2069491e0fc92468e271c4c86b53f5835209529f9c6d30df14fc624e8668a7df0e4c19f8176a7db383c9f5c06500d64f3c70d53e98b0e16ba9f3c0bd09ad4f960db82549c1f117c22b80e701c601942d88e0ea7c706c42b653e1880e122a9efc83f27bb1e341c2536da6da45ea9edc39322813b1607180d5031609547625247814647b68f68150800f00540039246a7b301ac03286390876) (ReplayFast.packedGroup 6 0xc2407481e6a60f036406b8309005e079a974c12b02d14b7e28c84d6a5674acc40f4bc9892a126426680bb016a2f22935c67324d54a4e17781e301dd2f261908bc90c020b84241924d0d9e49be6659251a472331a927c34f265208c401180eea49b2fec5ff92418d9648e6339924097930c843008bc89d7f3a4475f85b31d812f2604d92391791491e2a092458d6e0e1a920c5c1256148e636681c705c202642419241248a48e49235245a48e19cc92247a186e21e82922cc5f248a29fa923ca8318c649160a5837124de07f2920c6cd038e0bbc0f180ef12864904740922111614906339894ea473213c740879d0f5e197c35a85c1079629b2740c6cd02963a02910c6d324b946068c0917a97930c7c2c48bc9005e079418483510d4d483e32f86b50b820f2c5e84bc9863e2f2435351c797ca19cc5f04bc986a2026434e88e9006a4ce417986e705c202642418bc9238e44c65f391e90c7a2b3a5e4d131006a4ce417986e7238e19cc5e98c1d1812468c5e451e997ce2f945f0917b0b82497c32f51df908245ea8e3cbd1178e301460c91a38b3e44b28c8c22704a544c6482867312191f4627387d0a25b1b7c9745125843e44b274fce9f2765444e04593aaa1c318dc9c050dd81fe4912866c4ff244137563398dd49b9b1b5c6e64dbd8a0a36f2052c043014936162308d84a12b4ffca0050858ce64e7281ec0f923d140e61a49324a06f04948d15031808249022c0c5250b0140be07c920e85cf0cec173436582020d9241dc4e710751cf60c9873c907300e441c4df384e637ca6b8c4db1ae135a61198d689197010446541958452065280dc67326293f5609893bc9063017c418482b81e620aa46fc67d11bd3a2e0268e8a8b0b08cc2c24fd1869a425275aceb501813ac67588f3b01853e6625584a90066104494e83069e77007c0108f29860603b42544f1f8d6615fa782c1dd0b1d3bd60ee8eef8b1a1b141ed40c79d6a030c06380db1c6212aa775c08d011e499275ac02100a64ae42564eb181b2036c1818033095139b6280835101dd393687483869c970a3c18c4e43827a0e2a718c1dd1b29387e878857e9c3309a415e4e1586f20eba709d25920ed382e31982890cf64b7a704c347058537ee017801d054137ce1ce82c09bd709a41604de7a4be1bba6f2c6c30c51378e2e885fc800f03f40034de18d8a0eca157d12500e9031608680c4800f001c15743638fbe0cdc28784b1238e0d8a6efc5011bb308e42d74dd780ae05a26eac42726293736290855e9b93378c7268f049b8f39ec6fa4dbd88be231a6ddc6e70b9e188a315c62b219936ae1ed831d21a5369e714862ba7f618aa6d2c14b25b101ce01c80729b43068c23a93b6855b096c19f82ac9b3f041c91c4d9984d60a7a6cac52f0b19363e119816a9b03176c01a4d738da6444c37c4d71880212cc2454d6f84e24382039c0f3260e01ca025c04b08c617b42164d6989f24fa26b2c5dd093619a24d2c11504a9264e17b832491a30d1c15f482d8042112a2f8c6790be11da61b790988ebf19e484945598dd620cc41f400f8c1a4ee2002c005001e156422d84611ddd1566002800f00ca019c6c784591b2d0ac6394876905290aae291853e819f1be484286ee800b359400283c0819b1a443134005905a15646b281b70316001408f800f08aa039c06a806900ca016c6c0875f11a20ac44d282170a3a12c426680cd1b9237846b78333020207e44c991591bad033622a80e701aa147426684b1042e047c032805b07fe012422c82ab019e03346eb9159119635da155c0e701aa147426680651aee039c06a851d096201a4032805b0556374a4d2c0651b4e11646d842b1801e1564416875f11a236046b281b70316001408f806900ca016c1588d7109c6101c4d28dc91b4e37846fd8333042e04049ed49a5823e01a4032805b009235cc6ce8da11b4a0ccc1119233072645043a18d690e0a269412d8d9f2336366a6b9c049023e01a4032805b042e35cc6ef8dc324660e4c19f874322821c144d280f504b637546b6919b1b6935ce08f813d08aa039c071806900ca35cc6e383351b7a155c6e88565257216aa6b9c101042e047c07380e300b60ccc8a08dbd0aae16c46ca4d7180ca35c2158c00f0ab220b43af88d11b0235940db818b000a047c072806900ca016c01282b11b5637347048de5042e0ffc02481010666375c3a791590e0a269412d8dd91b7635cc97983011b320f0c0f993089ae70c2c19092411ae536f610b8101228936e614d85fe8563003c6b28559105a1d7c4688d81036e062c15880049aeb135428e42b1823e138c03282b11b72085c6de8d751bb704046f54dbd80d201946f583331ba536e60328db09aeb115407380d50a3a12c420384e301c6019402d91451bae155c3e6848b0ae216ac71642b181ca038c034806508b237246d38de10c12085c08082cf06664fd415848d191a202440328db9099a35c670484591c3d234604580651ade11646bb475f801e20b446880651b02379c19985591aca06dc75a8101042e062c002811f00b635c470583ff009221ac3af8dd7048e269438281f103f2376c12d8d751be636f26ebc7431bae1cca6b8c82d0ab235940db8d711d691d7e3b1875f0e8a1f2c6ebc43902e5360641686a51b01234603480651c623722416c82d001e116c2ac8d65036e)))) (q (q (ReplayFast.packedGroup 6 0x4e229d9c6d327654fae29f855b08ae16d29f2c4fb27b71444937c6a71b4f0c7c26b462b8c56369a877ca1f0ce6170436991ce9b4b2aac6d28d429d5f0f7c9e74e95950a3abc54049a78296051c4d3497f8b364f3a4afd3db0c9212bc20985fb05e6192425780210542120c32484af004e00c4010816912be0cb4266809905de02d44bf80ee9c9b148c83e90ef271125fe19680b501360b844bf823d272e0f5c1b693e30d9e49bc74a86cf247239345539337153d39360a58e4d03fd4f06367923919b24cdc668499598224cdc604497f85c24f0411d83df07e20ee49f586cf24de4f944bf814b1552148c4ca53eb85c24f8a9e0c2f305de0b8411a93c107724f8c367926f1d2a4f96367923914fe052c4bf53e3a38e44c45f0495f92be4f6e18f93d98d4a135a8e7c63d239d3a565418ce119b62c142cd814b051a3a529decce919ca30cc8708b0492bf1924257841305e6257c19685fb277936262908d88a77b12bc9dcc0210541257e32484af038e104c170848301360c842ff895f273a1b3c91c87f68eaf1d5c9398aa71562496492947578eb61d5c42090f124a61bbc6a947f794fe331c3fb8cd8a76743bc375539d9506332c66d87f7a5321fdc939495f85c228249c08be48c93257c32451e9804a03941844c6f80ae0cb24afc0bd092a126417080990906257c8f481c703b6075c6378dc706124c1c1a2832d04fa0a649ce924d21ea1b3c91c8c84a73b2ffc87a8c88a3d3257c05e820f041a163409791e9003e4b7c0ac8309254b03a412a51e9a60e059c1248dc698df026424c849512be02f41708483038e076c0eb8dc706124c1c1a2832d04fa015c14c93e70a2a47a495293e70a0a4b9c11e86cd247243d464e8af118de19042dd92d5a1b245ea952d3e70a0a4b9c11e90f51936328c57986d325aa494686c85baa3d32f9436691c71d8943d693290f522e1371e012826b236e0cb24afc0bd05de077495d820d0b1a04bc0ca86bd0d8a371c1eb93970456095403488f787f206a41d9464991ee1634360853712be19248f44bc9979219828f4c49905c202642418bdb19964a94367925090bb21743774eaf8d064452324c8f712be163429b86c10a3e47a43248eae8cc3171c34186608c93126404c8649254b3adc9d593068c931b341708483247219223f1ca9f1a92052c36992a48c931b346718cd114fe317c36b814b0b3e0dc496e87e30fd6420c38688370c921be2757c49905c2120c9ce8eb71d5e4eae13585fea73b1b349c0d23917c14ca696d9172a633108c86b51e991ee257c992858d0d8a1af428f91e917c94c1e18480e5006947a66318a8319aa2a842cf814b0dba0f7c1f1854118661f8c1db87ef02da15726c4c14b1b113ae62f7854292bf163429b86c50d821af428f83d712be47a26c4c6d72549257e17982ef05c2257a624c51709ad2a865418da519a9257e24a80990932371c36783df0906257c01a93131d6e0fc44ca92390fda34a469c8eb9187d1fb655087ed153e3ae452e47ed82964b642a087ed188d2a865588da51a9126564ca8d3d1a563ae46204a5f9b1241f24cac99515422a8c75c8a5e9543052c96c854118921fb63f6879526b5265655b8da51a99261e1b7814b280e41f24afc3df00ca01ac00288ad130e3ab44af498780d601a44c386d30c521bbc41f883d0fca420c2a086fb22e6052c3418aa0930f265c6d288b0915b261c4568da5132949e64329172a4d745cc604524f90ca1bea8f4c58d0d8a0f5c17982ef0a6e1b041708be51412026424c8dc707be125424192391d5e006407783f11d6e30646028bc71d7345cc93c88629d6f0a642ff4eaf813200d4032806b11de3ab628a847a9d533a8475686f71d51379e87383869b8f02d496f4bc99042207a504c6c90d9a30024f0c22701dd272e13e838a82ef017c0bb48f79792125404c84d711ee48dc9839309264a493c9748eaf139627824f9c6091ae5278634f85150d4a464419685fb0d861aec2e78737076e451c2b283b9037a371c4f98a09263228124e5ceaf11ee4c249748099092a4c1c927932509ae272c91b85150d4a464419685fb0d861aec2e78737076e451c2b283b91b8e06f44d3814b1d7227844f3843b13d9272e75788f726124ba404c8495260e493c99292371396135a4eac6d30d06171c6f3866093971a7c28a86a523220cb42fd86c30d76173c39b83b7228e15941dc8dc7038227544e8931913953abe47b930925d2026424a9307249e135c0e382e10906145434f86a5065a09f4757926b24993abe24186cd23d23abc91c93290296317c1b883cb21ea0e22757c6cd19624ca4757842319c13abe0a58eaf1d6e1bdc759520f907e45ea762c6f3104e1e9440d920e91ef135c24a849901320f4c1e888f72702145400c92e901aa01a40338065232217ec35d83b70aca0ee40de8ec510f523be00288eea7030bcc0f29293006a046414c832ca4bf497c9cf48f789ae1254170809909064e0447b939ca703135c366849505c20264241851927024a4a9cec51925253afe36990929d4b0e2c8b8814b14e13a3612089ea92ff3a9474685b31d5123de47b898712fe1b3c91c487180ce01940de88711d7d4e064a19239129d49ae3678cc7199649ac62c532994fe298c9358a82a3d32f5c5f08be7238e18ec8f4532584e20d34184531588de189a984c01f003a) (ReplayFast.packedGroup 6 0x371e04c8581092a3bbc0f181e5093246dc6e393db064a0ca413684cd07aa0d5c353542fa7ee45eaa0fc5c10ce6505e85e85f2a7ef0dbc9ef53dba36e00d49e0c0bb06513aa62e086731359371e8db92f901dd2f4e06b942e932b13bc2a485310a5e12ba176d4471b8e505c94582ed27b650eca0f8ea917a64c94868856d132a13bc25780330822153c0cd81b1075a0e0c36386270dd14e0641f87f920ed4c1e09e854e9d53026413c8413260d2cce320863516652656a238dc717a649ba176cdc7288e4f6ca0f941717a650ec01382e10132120c2b185152526135c0b0907b06420bb41fb899528961b249e09380932b0f044ca8ea927ee050c4f753db9b8e511c5e985490a624f6c257544ba482338aa24cfe520261bdc80b54479b8e4ecc013943b05e651049f3809920f651162a7815b0a2a15b2a21d3f50ddd510604c907b0a9150fe0ab8034a767371ca1593b2a86b1b24958942d8b7a17eaa15c2f30132009ca1d907b0a9e1524a16856d02aa50aaa16c51509ae0c8430053b385e602646e38027287641ec9d949d3901621848b9499594aa274c1208994a767371c17793b328760b84a168549004e120c9208be1286a00c41c084af07ae03ac1fc943f278349049e0543f82aa472aa1ac48305c249045f082f305de026494980350ada104c249854f027a06ac0cd81af287a08ec1f883cd0d8e1b4467186ef107e1e343fc838706de313483b8c46a7834f04746ce8d14fd50b66e38ce9090650d4a16543d81de46dc05a8519023550ee01080bb287312bc28884d6a86f03ac1fc542d9962338431d86d30dd620fc3fc942ca86b145426b831f01764a4c01884af286713ec35353b385e6371c0138099285241ec9d9542d99b641dc66a53b39b8e50a401382e1285a4ecaa17c1e901b600c425753b3a766120c92094292612071ca178ce2a863167c69f542f995a334466c86d32532166c29287fb0ff221043f988050dd6156c22e85b4a85b0bcc04c854f025650ae9d58034a76750a498481c7090633846748cdb19624a6431d93b2a8530074010942783d203ac2574dc7813214bc24c84950b1a509c3d080bd03b6075c9428dc7260d495e3699256a7c71b243658c18a6134c2494947a18a5e16343d093098256153a3d0c52f0b1a509c04c9309038e12641708483260e09e413593390bfe1b449f187a10d9e48e4a1486cf2472338a3d0cce90f42318a9f1c48327c550a63d08c5ea84f125424c809903ba0794637852f00324a4c4925425800a25ba492c0051249508e002896ca52715242a7856302c131be0f282f30a5e4a4c01a80b509ae153c08c8c6ea8431b5c92e54118d9a203495890e70b7a5042a0fc02f00620c24a0ec0ed095d505e07480eb282d506e1a7934d84620fda94fc7f9253d44060e392649a632ab48bd4d2f805e07ba597c13d070d1e4e3678b2e8d571adc2bf4649828e0e1a013c0271a5d160632485810d560b8464f8793220234c436980bd0906166c377883f108e1fe440492990b6e071c11e820ca4ff0b8491c4d318d9e120c69892391a7149563399254a203327c36782e1090648e466c4b2fa472354a3c9c6490b0202f464f86ab09062cbc6988d3d1a6e166c88092992712071c35b820f041a04f411e83870f2620242db51018ff621048bd863d163d34c629184830b364e243fd87f90fce20142db8541047a04f49734b2f817a327c3558d311aa235643698b2f21e71bbc41f8aad0f1a3ae635b8384965f0a345974ea5849203ba6aac24b02cd1aae64f86aa9a9f1ab43754d2f81ce12ba64fd3e7193713bca0c4bc9882612ba556c83f108e1f94404927e8d5702f41708483249a1b343558aa78a464fb43fd87f90fce201493f495f8ffe219c37c47a3a7da4a443fc813d100a49f2355cc11247230322c0c64912be160435545598b8e1b542ac47918d9e4d322c0c6cf05c2120ca0d858124721e445538c85152a072493287a30ffe4a62553d41b0b02120c17086cf24721e445e9932521a2148c5538a6d06e22f243138aac9793171c36d8bc8954f052c24192908f232f4c99290d105c2120c6978aa7192a052c8ba87911036189c3308d4e8b03506c17084831aaa326c6448a99039249943d187ff0b01326ea0d8d5517a64c941708a830906052c879852321a2328c64d8ea5107e45ec3178627193d3a96367878d0fca202c75c8ea4a1e7072492990f324c935565e9932521a2325c5548d311aa2052c6ac936d0c5e189c6aa4f1fa20245ea5e9c4fb06a2505a355c95f0c92506c5e946a99e3e1aa4355865f10fe15fa78fc84f256243c478f541b9d8a0c240769419895e4eae20985fa9d8b09e49d54bd385c2120c92691c70d9a213c8788bd324723b145e88c0d039229425e9cbd3182229540e49252a82f0c2401984aea80f1b4c927d25927d916062c08d2a90471b6c34186611046206c1ef924e9047148c2e386db0cc2207c41188210ffe0db4a039252a82b08bc09881e8a8271bbc923c83f0f1a1f9492354118d6a0e24a07c27d0bfd5036a008d58a8171b3c91c880b25622ac441f86ad0ddd291683e8a44a80f071c1eb54058fd6150a948d29127d9500684d93eca7ff0af431353fb87e20ec29fbcaa9155e28a42cd828d1edd349e2cd859f1a4d3f367eb8fdb0dee3f329f2c5c72561257e9f2895ea7eb40d441f53ed8a46)) (q (ReplayFast.packedGroup 6 0x207c6008167034e20449cc81ab08f22faa68ec65d0caa3ca4a3982e122a61b3c69a86cf1ade0b84a2984831a394936147809f0631454e241865505c23ca4a39865d249934d65d48d0b1a6e2e7c147947a9a3b49046838ba527ca4adc69a86810c4d2ee696386f2973f2ee433d8679173d2ee65dc867d1a39393633b86751735197632a8f2928e63ac46b782e128a6120ca3c8e4d0d9a197455b8bc11a4a357c0ee820f0cfa109c2c6813d106e147ca02465da85248e4958865d156216f42e3868103ba51fc6ae4e4da8f2195479494731d6235bc17084831c9a517ca059153155d517e0ee820f28a304f49ff540b89060b843669239281539363669453090639345a78bf714aa19f40ee820f106e163409e87eb0a3e1502726c6cd1c9a514491c86810b7a2944a2f81dd28ff18b435e858ca8f31954794947305c2120ca3c8cc119d22f9c6718b890cea17042139255051e4b2c2fb547d8cfa51ee04f908f063151e632a8f2928e6120c17092b2a8ef1b34a3b4f29805e00c47945477969e305c5fb867d084e51d604f88370fb21322a39cf3b28e600cc6dcc4131b7151ce2548ec5217d4acea3492b2944b18f4512547180aa0302438cfb707f1195632a8871199551be33a946a90e321c432a8bdb199a1b3c65a8675244151b61468b06a73f18bc9cf4c458cea19cc65d49d58cea19cc5f9465590e2311432a8a83104b2f94a348ce88cab20944388c4513aa2a1452386d30dde20f4841946d14b20ee41b7865514f53ede06c80ed06ce12a419480210181195684186d30d9a14842cf870d27e619547db546d86f20f541ef917314f551ae369945893ab1b3443889d519822f9c33a814b106e1fac96e8cd693ab2754a34c14b27fd27564ea8bd8a8cf1a0c5f154298cea19cc68f5413821a0302a08d2c5139542462f8909122f54b1633a8673151925c62cf9154915b15947c8482590e20bcc962882505c251949c88ccb090622b436789711a1a4f9469d49718d9e120c4b8867525621ab49be497192e22a3a456ca0917de4f945fe4825904a22b467453ff8da6504a939c14b26b2510a456c871258a20945f28c45115a2a0a547c0990bf618042098299006922b61798cbf115a071c0a586cd0da61bbc92e883f0eb21f940fe84c30a8922b6a328c45013250a42c683df0d8210444568eb700692096962887127fe1b341708c4509064e44412867510ca27549f28ab493ab19d44e5c6cd244121960a59410904b4e441708c4509062194412831d0c0121965498d230296198440f87e725ba344a412c82513aa2a3a412ccbd02961b543418661103e209440d90e70eba219437d83df2852071c939809b13960cb2a1ac5cf0bf94ffe962887128a60bcc17782e10906519c33a86cd27ca1974a3494350d024ffaa34c6750d9a4f9432e86811b7650d6a1a8c1aa8cf120c5fc89d527222fd2a32c53703ca1632a31c4ef0951517e5f98c1727ca3052a2ad2450a854b16a2a82e110e2120c962945f2482342c695867928c31b74a2c8d3ca8bf341c69b8d290dba19d469c94598d9e49729f2c67527c94b16a2a82e110e23114241945f22a7490436794590296454c69284270cf24b142a25153a6b21bbc41f878d248a454aa2cc6cf156e2a8c54886d728b1517ea2a8871188a120ca2f8d5f1a8e3624557545f8d9e0b84a05814b19a232ec96e86752589502e54686752815517621390d6a8b71b4ca2cc67924b9515e1bc92fca8ab120c43882e1249a4ace5ec8be117ba2f9421392550a424aca56ccc170c7a2b62726ce4d0cb9514e20584f70951514672692b0a85316348fdc6c507ad454e3f286cf0a8214fc0a59153155e109c5485153903a495440586751519393633a924117e531160ee858d1dde14dc20882f30952036c07590bf016e083c106815904a921c62c08ef50eaf1d5c4388c4501d65062622cc450b02513472683db06f21ddc1fc83670d4d39363ab8581289a21c40f48031095e13ec26b86a71b4b450c3004c458eae16041ea8aab8d8617ea550c1e923f51fde339880a8eaf160443884830eae2f6c3fb8cca94b70dbc29290988fef1b3c6628cc722a6166c33983df106e0f643ff87ed838e15f23abc5810fee21c4a2684831c9a1d5c55047e3844e08ac1ec4757a73a135c04d875707be1f8c3f685230a4234fa3f1c6cd0ce620dc427880b0ffe420c41f93ed22e6369483e8c448eaf4e741ec81c70d9a1d5c3398e81106e202c3ff883f24a6296c83e8aaa8eaf1d5c35786dd0fc52a862c0887115414e761bc83f107a92a869ce83df15414e7624183d9038e513426b809b2739393643885811c9a0f7ca284e4d89060f541ec8379038e2f9472686730d9a20dc3ff925317bd39366068c191c9a2f1a3fbc58110e21fdc1ec83db06fe0de41fc80ed06ce12bc9dc83248fef160443881c7285207a41c083d507be1fdc5ed8ccb0d9e454e6628cc7199a166c33991528fef120c2c09451005e2a8436682a10656026c3fb8673106e3a043ff925314f951463668bdd238e274aa27c6dd22ad4ba61ea8dc7846207a2438c5811b8e513404c8499092a3bbc0f281e326ca01940358ead00324ba412b856510e14d968db93db052e0c926e3c5811dde371c00c92e926ca1334a275365803200949b2544f84ae01ac032887108f61592a26c4cd0d4a0ca2a25c3b90375) (q (ReplayFast.packedGroup 6 0xa1c58f460f887618d430749ad8d9a26b2307c6ef108a205c3074a458b7e290e36a916e8dc70dbc371870c8cab19cc33b8b4c84ef09dc32a8a3b999a332c5be867714371b4c9be47f58ce651aa32ec8090fea1fac36e8ab084ef286c32a82770cba2a6404c9465148a292451d86cd09062adc5218677104e206c24f9391156928ee36986ef108e202441e87ef107e1f94a2c8a3b0cee2a245588aa294771b4c3778847101220f43f7883f0fca28d451d8ab18a42167c9f54a9983ba163436086c51517434c2ff4a45948a17ec30081dd0d86434a52ac6e70765292632e8a4914aa052c2418a8b0d9a33a433b86f3106e209c3ca87eb1036150424f86b719ce34741c44a8b8caa2e2252aca4917cd29462cf9328949351a450dc65514361972522c51509ae17ec3b586c31d5a01ac3814a1b8d9a120c5a08be50cee209c40d849f12e34e445f148b197ae190456748978b121b1a381c4d70bf6180436086bb00aa48d2126c11506d603a412646638d9a4d1a32ec65d0e061b3432a88971abe2adc0ee858d1a9a2f0436286dd0b3e19ec33148978cba1c0c13b86550906225c4b888b0939745cc60548b194ae290c14786730d9a125404c8483116248e475486f3104e0b84340879510263bbc6dc901b03c62984211837915160f5428a83ef0d4e46ec26b48978d9a2ac40ee858d1a922eec36286dd0b3e19dc331c3d707be455a32ec70304ee125432a86630cba519450d8897139528b69fb907c9397290433d89ca94372abc36981dd0dde16346a3883d0d8a167c84183d707be440a482d3df0ddd1976331870304ee195424a89050cb925c677a82e12481241633989ca8cbb519432e889783ba3bd42c686c507ae0d3c181801f004a25bc9cb945104151976366865d1479198e38186550cc629545a78c1703ba19ec2c68c090d8a0f5c1ef89708cc71c0c13b84950caa120c44b86630b8219cc366880d256221041708ef51489198e3668662912f241451685c10ce61b34958889705c20a2477a8a1a912f1704339837925623aa4a0f82e10d0218ec77a939d07aa292444b83ef0a2a135c989810b0d4d28b61bc8a2d03ba3bd41eb8b4905c20f7c92a881b24f124161bc946514a224140ee8ef507ae0d3c1f883032626007c4b7c0b3041a355410747038caa1c0c4b7946902961b346af8bc1051e19ec5a2496f8caa09dc38186cd09062a644b78ba724720b843668673101a2044873814b1dde2e240e3828f1d02406c1c4809b08460dbc26b8515187125be36684950132120c5d3923905c21b34339880d10220de47778b89273a0f540e3828f07de3a0480d809b0846135c28a851912de03ba5d3c14b0d9a2eec33b880d0fce4b746a44a9b87160e1c35b86b10a8617b43754a99a8d21c0a526c63b230128e63418c1a944b18ec84247038d9a471c9108be68cc72d3432ec6d30e0517de264938f0bed09de32e8ef50caa09dc3318a4d0d9e2a6451c867728a6120c413881b093e2a5c5128a95103e12a427784fb1a69289654c86770d9e203440885c1051e17cc5128a9a95671b54a2c46638caa09dc3318ba91a162ffc33e92b68cc709dca2986550906198c40f84a909de13ec69a8ab30d9e2e9c33b88271036127c6644ba7972a4dcc5d34ab385262ff45048e4c8cc709dc32a848328a6198c60086cf090623dc5d588370fb21bcc3c08d39051e3aa43408d0d013e131c18d85051495198e47b946b0cc5292e1ad86a68cc71b2447b8b4717de2fec04f85c11d5220dc40686810d061f644088bfd098e4e642828beb0d4e189c23d834702220daa13bc65d1dea514c32a82771496198c5488a410cfa4acc557881f095213bc27d8d3515662adc36a9459156d4ace33e828f084e1b3441b880d0fd6204495e85f68cc7195432e8ef504ee292c36694530906198c40f84a909de13ec69a92b315262ad49b9c6751c994ace95992c78cee51aa959d46f146d198e32a865d1dea09dc9598a4309062a4c3318ab0a5673bd4a084f99851e36e61b7838494971b34a298483149628b452a86751b72207c25484ef09f634d47268a529b7329542418a4b14a2198e21386750d9a20dc40692390fb2204426483111ba909de32e865504ee198ca348d25178219f46dc4f2988224e9a5a2d3fd0de5198e366848317ee2d3c33e866328ed09de32e94530caa09dc5a2881f095213bc27d8d350d9a120ca348f290cea209c40d8db91e77127c5df4f299742348c758c6771c9b209c40d849e9b73027c74081c71ddd34d6a1a86270d4e36ec88b4d1d84fa50d25a2c2770cba1954a348b8911ee3bbc0e38e81013e330247bc6731c9909de32a827705261b345a086638de620dc3c08662903f00cc0108db88cc71f642418bd9013e131c28285fb0c02198c13e93730d4d127e2e386830cb10a4e33b8675168909de13b8655090630644ea86cd106e1f645fc84270992027c5a8427789064acc4ea83c317c22f6421385c10d9a20dc4068ea90fb2204419e84c91baa17c404f809d04ba462431e8292832b3ca479d8eb11ade02647cc81dd041a03b4075849f217e163410790eb04ee1af40b3819511ed197632a8f2928e6197468e881f1a6a2e7c95bd4611a55454e36b94589a6b0b842419241198d207e32a8f2928e63cec75882e128a6120c5f78bff149a2fec7cc81dd041a170492a84ef041e) (ReplayFast.packedGroup 6 0x26c09e838717e607f280dc6c307a93edea26943b03e2009c04c84d71b4a0c9413e829720f63ac62a78e45827a379e36994429aab07c43d08ea891af45f437747a19936207c26b84af01da036c0758d19017e00745504197a1ce4c1c1c440c7818e065c3d08be727221b3c2418cc10cea23567268ce68f43065c5f382770a5e38c42c68871092a12640cb80c728ca02643d094250de11e8624186cf27222e247588ce6832f065c50d46f183c631bc9b2459da8b220343588de6832f031c13b86f1272214bc2a7813d1c62163443884950962078c0e380990cee1e845198b7911aa235c5c291090c6a20fc42288470eb21f2440481fd03f6026c07a823f09ae141428c8b7f0b6a03bc2ce9073065e065a3d0c2770a5e38c42c68871092a12640f1946501321e8449293648de3031c50d867527221b4c3778cbd107a420c558859f196d17de85c8626818f09dc71886f10a5e16347db8be72262031c43886730d9e2e24659828f101a20dc6aa88111012406c23185b50b3e335a063c2771c623edc54282770a5e38c4a3291310b8219cc3788fb717ce120c6608b89013e0a3c2fb8421018e15242a78cb30ac609444f8816104824d5c72251319f6e338a877c5c70c1d3ede3788ea994362fee3398bfa90e34c2428a854f00a6135a378c6f110e2125413b852f0b1a078c718809909060bb4a268be70d9e338c4ab8fb68de321c424a849904ee14bc2c681e328ca38c417691310de243bc53f46f1a89a1bc4364809909063aa434086830d4e0da48db91b300d6189c4a4494386f20fbc1ea46f1838e02644a191b727b60ca400f809b2612153c5808cad027a4a5c37851c790924a32898c495013223a48e38be1236e1b4c2e0832504fa4d8c5674fb7a36e2d34754487184ee14bca328e31090621c43678fb72852338c2e092b1101a3aa417090e70d0651b46739131186a153c1b7937ea2630de429786e728ae1b1c25485db01b64dc485f4fb790e23114a354eb58ac6152a4eac4ef286521c65f382771c624f8c297858d03c627545f0945309063aa4920868128ce0b847db887107aa1afc361837f1ddd27561bc82771c622754a32852f0132120c4748be124be2f8c37394570d8e12a42ed80db006a3ad49ab832b05c244c29b8ceb506564d5e297935180ae153a9a3c59b0ff6218c94c9329a2064a8e0e392a297731b3c5dc53138d6e4e2224fc683093e447499352c78cea19cc68352b78cee4ada95ec6cf10154ade2cd924ea56719d4927529187f20f52944d0771a59384e04c80ed01d6124c01a83f907020f52264c3df07b109de13b84c90906331466686d31c26330a93cc5251a59497e339849f0c5e497a927c49f223a2ac291cc67b101548d66a690771ab14216211908526e220528e8c5211a8546ee147828d157d46269c086eaa2df42f49cd50f390021f12848d45707f20f5435f8eef857a18b2740c67b2135327e0a385408993132413b8cdb193e33a268ccec50605327e241940697d71a949f347578cf251aa264c27709921d5c868881f095e13ec25685111a6a120c3668beb1ddd2fd633b883697d7120c5fa8bea981f071c17083da97eb501c9638b8097d71b345d893ed0b36501c3ff8c1b10ce2ac25d8cb4b1d62303a558c6830db61be23abc4c904ee1d5c553d3ab09591e8e29186628eaf1d5c13b8c9e8deb0dbc41992888b03109c95f44c9899209dc2418581154e148c36694071d0219cc2e08ea92482213c17090f10af2494c37a81c70f452a9e66e87f5258e2ec22c0caa70caa1602553c6550d9a208e9108c128f472fac84c45818d9a5002264c82304ee13243d185810d9a09dc2418ce30ce6500466e45818da61d5c2c080bd065609f487947a38786120c3d1942906161b345fa9401156234623d1c6d3249e1fd4a378d14899309dc24184c90eae2a9c3d18c129a3b14549f34aa78da609dc24187570b0202f4195827d154e303456a86730b824d8a264c4831a3a30645fc8c130a46132268ec6d31a3a17049278bf1084e424431e8ad49a3b1b4c9278c0c904b051c9ff44c98ce6109c29f87e910261f5c40d8dd50992495413e809b05c20caa411c823104921960e383d8904707c443287570d9a09dc86884831a3a208c40f84af0a2213ec69a8eef971219dc42790f10f5e127c9f68d56904734740f888650eae208c13b848302961b3474086732472203442782e121ce43c4777828f07120db41ed81c724a63372777d3ed17693a063668bbb1aa619dca004d55851e507a68ed469104530e61bc83db273a07a25fdc6771705219613b84ad006212ac07580ed104607c455082e128d2052c2418bfb10ca19d49488d1897f749045fac6cd1a3e4d446a94bf3838e2fae1b683da90471b3413b8483104619cc42790f127da2f7a550c1e91541208e0f886cd04ee434424188230eae2e9c42790f10f5e2fac40f84af0a2213ec69a849f27da303a5f5cc0d0a462fac2bc4ba78cee2d02411c48321a207c425580ed01d613bc27d84ad0062208c2568413095613ec27786cd21a2120c42787af174e17ec3668c0d0a46427c5f5c5a518092e9e5f9849f1a6a2fd2411c1e90d9a19d44ea8bf11a6a2fd441182e115432a841ec4b4d8d021a9a55ad3570a892ac621386cd1d52209c91c868910261f5c6ea84c9098a0a448c480f923a12a8e2cf86f89493))))) (q (q (q (ReplayFast.packedGroup 6 0x2f92378c0c704ee1bc4a32875b19d21b3c670945b197d1d6e297854f027a1d6c46a87f519d1235604c84a901ce1804438c299052e00d23fac4130bfe09f46f3475b99d21b4c297854f027a510c5c3828716091bc613b80c71c625194297858d0132126424a88d50de221c4a11854f0a92135c029803502c206bc0d581b103362f941bf852f0a9e135c029809b027a078c0e387f50bb61b1c368875b236e31bc19283d504fa0f7c526475b8d9e2a840fe875b0eba210437986ef151e357a3fac1e30a5e303c8db8c6f287a0c943fa86e904dd303e05f80d902162ade34e86a6951f19ec5e046f18a5e21c4a1186f12722153c2a484d7027a014c01a816106fe17540d8819b0bfe1b1c13e91670dd20eb41ef8be5149b33548b9903510c1235613b852f0b1a031c718887128462a3c46a939117ca1b3c6748ce1170e32c433d8a4c95432abc5209373156d2a3e24a8499013231bca2648d584ee14bc2a780c71c6216344389423013212540f1851901de265424c94650ada05740d8819b006a1fd4374910f27791fd615a83ef07591e4e2cd9430893f2ed47cc8c4e818f031c24f87f509061e4c6098bf90cea166c9278c1b27224f8c8e28c0a8f27031c24f84ad0822008401984ab09de036c01390d104ee1e4ca20854f02b6303a3c9c0c7093e12ac36784ad006203ac07687f509062a8417088d5248250a43c98d1f2262166c7db48d5818e127c46a84ad006200cc0138a8e91ab031c24f87f5095a1044019881f285212ac0768303082613ec07590d1090600cc84886cf11a9303e2b6912f08f52ec62cd8ab0893f1fd45f38bb10d56127a5e9c54f0e07056c2b646aba6c609da24fcbb104ee1b3c3fa80c7004e026424186ab0d8a14c425780ed01d614449d3907b0e06127c1fc927f07a9127e3398531095e13ec07585330d8a1af428f90d10906384c5e983df093e303c9204bd387aa35bc1db8e150306056c0d285508e07031c13b8531095e144429986c50fea1c0c9c88ce28e07031c3fa80270132120c3818d52893f213c70f849e8d571b3c24186ab17a6338c339880d109e43c479d9313252e065a79dcc4f176a0a3c5dc4bd399364dfc1bf8bd28d571b3c241837927364e045e98d191aa619cc4068827109e490440d90f105c23cec1ea83db051e0f7c0e381970d56127e24f8d569aa7354c5dd92b71ab9346637385db0d8d2f4e68c854f09ae08141ed4bb184ee1fd40638483176219cc5e9944707ba153c09e8c390d9e203442790e721e24dc42cd938925321abc0e384c922ad2f4e241924105c20f743678673101a439c4058805252602642a7813d26e24eac26b8053223202fc06c8bd307f243aa9d5c5050b3616d29b8d35b189d4a4e241924105c24a4a94bc28f051a2b2a949cc390a9d4a46029810b017d2ec606387f504ee2ec4a2383dd19c6153c61c944d09ae50ec0138da5064a497e14b93aa9a9350ac13b4bb18d9e1fd406384830f42354c5dd8677109e43c483b8d488feb1fd40638bb1095a104401984ab09f613bc86884832522497c5f1945727b61a9a948c7f5018e2ec425684130bf62f8286cc5b721b24a325e2c67517b12ec60638bc5005e00cc25780ed01d614445d882f327ce2a825d8c0c7178a00cc257851104ee1fd49b8929309060dfc3398033095e13ec07580ed0d92434426b92970a3e1af436092911761426e6b783d497632ec484d9388a52f0dfc241854f040a49fc1ed5293806612bc07686c90132120c3698c450caa30342cd884f22ae43c41ef9299038e43aa948c62d1c2635bc9484e138d821af494b4c458baa17ea5e2c277018e009c04c8c45287641ec5e280bd2882511426b4bc584ee02640638027188a50ec83d87f5288e4ecc339854f1872384c257803125261b4c5e253dba306189a5e2c6c90dda202c31d883f17894ece5f08099004e50ec83d854f18724eae709941898730de461c812b07b531163fa80c726e24dfc622539b804e02641bc9381271e4e6c83d93a78172135a9cdc4d7272f08142a7538f87b60f5c1a78302a70313bc4ca84af082251129bfc0271936207c68c937f09ae12bc1bc80b91c254dfe64d881f1a32135c25783db0172076485f507d81da50da5e2d07d17894dc63fa80c70f42311632a8a1a8b3b1b242ce47f5818e1fd4256841104ee4dc462253738da60a3ca2153718ce63552622c0c70fea311413b53658a1216d2622c4ad0822153c09e84130906355436986750dde510c41f827d0f1a1fe42ff8387262634523fac7f51889477e31d8af69b8f19cc9be4ac5851e2b121eec6c50a660f746e383daa3671adc0cb4c4584ee311406391df23664d8ea23944d27cd46ce3648483236633645fd859b109e455487883df25324e240e386b3221344241ec51b39936346426b86d32365477e53e8a7f0b364e445408ab1143e218c31b91dea3674abc8d953098bb61b9c94b4d19903e507468c5297857218b28d9c54f027a081437783db107e0db49e351319542442617092b08ddb1b243764c45988a3d063398a1a87bb1b142988533284e0f726aac6c9101a439c2a7813d1e825162622c0c704ee3554256841308223ac46224fb78d66427a622cc4514353ac62ff827d1d6135560f88277090635549d9944d1f6e4a3441f87f90eb2147c839d38919b12fce6fd8aa08eb31e343ac84d70a9e) (ReplayFast.packedGroup 6 0x2b12410c36f0dca208288ed2db0df91bfe966911d0dfd4bc642790f11016218436e9173231a15dc1ef81c706da0f5a976c59b07aa0f6c1ef81c722ae2196357857a8cb7166c366880b0cb62184976465b8b36202c427886121e21ebc37f8cf10cb60f7c43252e5a79a16da18cc28f0631282e2cd859f141535562cd8d54a5a71a0c5c252cd8b82196a944c2770b1d06560ee81950b1d497e0ee929d0b224ef4830525b82b202e41075259a5b22d22888c423055538d659788328ee31dc471a50f9904e17049a950e5833206741054b9f89f63ca4257487f90fe196247bc8f7173d43762078452a13f1b2ca0f4dd58d9a42f46ea4de78416083402981669ab30d549d44d578aae4372695c6d724b53426075851c989f04d40c24c41a5ba15740c685b6895713e42554c3ba1e215ea5abc41f0a1243e41554a998a4a165c8724a8ba0c21642479c3db25a60f5a329d25f11e6194a524c80b10c21be2479c1dd15322a2c3628591103e208e27c84a88f47107c86b4653a4be23cc3298a090526208c47986530f46300492f8bf91412148c60e9363213d1e8e92f865311e6282414992208ca7497c5248eb10ca623cc6998bb51ab21b3c5ab8c4f23a20dbc36793790f452d5e42787af06f230ec3d1d3911aad194e5ab86cf1d6220dc42790830ffe1e8c67881c715160de496686528f471e8c41b88091a4a50342cd92e496af23cc3678eb1106e1ffc69e8d0d090e4a22524d25f1492379ca354a49a4be29246208b5728d531061bc86d31516071c92c439786de0e5a61dd1110d06171c9784a49987623cc9f28d091a561b3c5d48c4106de20348738a490709342661d88f327ca3424695c4870d9e1322684c3790d9e1b4c2cd883722ae1ffc1ef83d7038e46346954c3b91e61b3c9f2884f2106342c2cd8ab1272234223f4c523090e107c284853f098a1f5c3f446538d9e349461e84c90dbe166c1b785770ca61be25abc6d318762d5c33e867516c530ee29186cf06de1bbc41f878d10660e142de940e96af30ec33b8b568e13072c89b8708a80b107c15550dba1b61bba9f2d3e50cfa19d45d453e59a1619dc5ca52cd890e4fb2149c293259a2d3a061c20b041e04240614a8ba7ca2a2a97dc5cf25f550062439406a6971bcc3ca83850d62497292cd25919e1379e6f386750cee2e62678c52326952c2667886350c6e2c229fec59b170133c6678864116394fde02b820ea7eb0dfc1ea53eb86de1b641ca53e58d8617549c753df99961a0c66450878da6421c377525fa4be2a640ee93bd27b74ecc2d853bd81ba1aca9d9c4f3092a133a9d5d0671e9e16cc835539ba38a0f5217cc02504f60be407753978896189a607c6d3181d4e0604a80dd01be0fe495b537f812a00ac9c7525f91e616a492f827723a5497e2d4925ea6e7060c1d6525f91e609dc26a8093017217ec2ea85d3124a497a9b8c59b18214a7e8c68597253d4d8e2cb8c0aa64f2f4c2a448f39f6e23ca830c4f90b6135262cf859b1805305e87583d7121308ac10548ff8d924602479c5a9182e4e446a485fb0c021b0436185d50ba6153c86984ad02ae057c04a8035217e039447f88f3121a242434e859b0d06121c8305313a55e1522966c67d17ed35260138d48a56f0f5c1ec809723894a4e04a809707b149fe06980dd04aa3bfa92fd1c5006a493e0ec938ea46b2ed48c68baea38b0dfc1c08034a2cf0254049820ea29f1bbc898c6d90dae30aa85dc6cf217543ae105820f02120952849d43909a942461a28302982f305c7dbc52f10ee38c40ee859109f21acc2d84f3b8b2e4a7c83b4da580be453a691c5c70d064bc49934c17982e36946918d491d633ac433a867717413ac65e0867d1a49348e6918da519b9348e6d28c171a45219617088649a47166c36793911a92213c8418ce909922ac42438d229b4b305c6d24e8182b6387e2b185509b4b3524a358e1f0cea19dc6d28b989c3f36946f3cbb30cfa345a6d2c59b0da61bbc41f883d0f1a1fe484186fd07be2cbc2bd81c707ae1b143618eb0965f147c35b8b2e9aab167c6674d53890e493a6a4c4d50bf6180436086c3272e434a64dc287070931be2d293f2987318a43128c1b89fe112a60bc099004e13e46b485af0d6703a411c90ea8993213c87888271036166c94c9389038e1acc357865f22ae0b842644c0f827a4daa604c59f1ae52cbe597854e84df09bc14d4aa7838e15fa18cc6cf101a209c873877f07120c6404d92cc954304f411e820a951f0a1c6dc4a4d8db2516246ac14307151fee2cf910c8feb156c3adc7f30ff51d668bd9093107e1ad49ee46f18d621dc2176c053017d009e063875b183a031c013875b17ee1d6460b86790de23044364848305d91d6e3788027018e1d643ad86cf0906357c692867911a91d6e3ac80270de212b420880c704ee355465f867919c11d663788027154d1aae9fa917a87bb166c8ab4027818e009c5f242ed909e43c483b8c08804f031c67482770de21d6ca1d86ab07ba031c01382ed289a153c09e86d319c21bbca21883f051a1d6451446ab8d561d6e01380c70de21b3c24187f50eb5235642790f124691fd6a358ce10f4319ec5c3475b978248d47408d5e804f1bc464d827709ae009c3ad943b27ce36941ee8d490a9e0c9461c925e87bb009c04c83dd05e641ea3adc7a1188a4dfa378c6f1018e)) (q (ReplayFast.packedGroup 6 0xedc1e0813121c92b1e31a8ac6977f2efc31c8acaa4d719bc34a8300a4bf167c0674fb79f6e033a91ac37b24bd2f065e08fb7a5a62e1a5e0cd7317822e845df92551d62171c36d92352729156636485589bbb3edc6ee502ba0de40ac37b906aa4bf0df401a4f8389e614726cbcd970aae38726f4cde91f060b646e84de9859e0b446f4525d87c62ba292dc00511750d561aa82bea4b3166c67c52578b5216440eb85b10a0213cc353435d86820d7292ac6f9249f1b6c67340cf8da6033a91ac8671012420c2da8509096a33d4366884ea36731941f18c34a2f318dc4b35155a2aa434c6b98be706e23192869cca306e2434a8bbcc330d0630c28aac3cb19d22f9c6738cc10d9e2ac433a8716879745ec6b9883f0f3e0f2c869cc630d063182651d46717c9328665186831941404680886f71fc51fa633a87e89f6f0b4c1638dc49f331a841924f739bf23f2c1668f949ed7074c0a9824904113d7e29285a521fd2b8e2cd8ae29e8341ec01a81570a952b4631a8ad0991716546b94c8182fa06f2639cc8b1902107c6394f1f849208ea75cc0bd09a501ce6fa80731ccd31b636283ae98d731b42d28c6a96af3a945ab4ddd9f024f146ee4ea998b20f8c6144ea58b3633722a1c6d30a85384e06d80eb04a9379e1be83ae9b03092c7524d3d84560fda5b2cb651f020b446ee4c3b8aca18ac71488391ced304631b917a96af330466e8ccd16ae32ca607c43b1ff92ffe5eb8bdf17b22f6c2cd8b5697ef3c7c8b84bb580ce038c1fb83ac976714dc2c64ba987824dca5b2c2cf05b237125b1c13d04112d3e94e8f050a6a12a25a5c5230b8512ae25580c695b317049cc4a5b851e1d62486c2e1121924460ee8590921f1af42a4490d8906197a485c3c10759239606c80d707f1238e7af8f730cae3daa384c4871a251bfe0b78ee08dbf0d241fc465b8dce1892214c4270851194e3ca8eb88b8730ec42745438dba1b7c62540a7a2b2029a214c42319dd065e2919278832b194c0ca8ce1032e194c754431982b6153a17cccd1043f1b24a104197832a194c67141958632065410f819706da1b14607854e832f087c0ca819706321b14696865b1781087e0cb86cb183a1bfc5a7419586320de40ca81970da61b2c0f883c305f234f45fa8bb311ca238c5d48b630a46166c37a86ef0b86171441f883d0fca1fe484182ab0a8233c488184290282087a17cc319032a065c369836d0d96194c0f883c3121e242c5a78bff0cf60be460893710a462b648bd883f107a1f943fc8833257e420c2a08cf10b86171421491030242087e10f870885f30c640cb8bff032a2d3c33d890d12221b1432981dd253a16442ca82f924b62b645fb929f22f50be61c08de7169608f48be41979e82150c2e0867306320de4365819716ca2ebc37282f914b62ed20cbc543032a19cc18c836d0d8a1b2c1478197101934f617c83188a870c64362854324be304a378c6f10be534ee2ec8d8098a707741eb4bad8b4a2a824e7d1770ab91ace35b857a86331acc18c89cf0b361b4c5d68bf58d961bfa5d6cbad0a4a2fd2620c67b0cb52fd655086ee97971b2c7cc4bb98a462a825a5cad922f52a8641f883d0ff2420c994857a94a320fc41e88470fca1fbc4048c4093a7040c398485d8da621724e7c673063225be365922090c745cc92b88628d670c6435986d312de3edc4e986b30cf651ac18c496f86321b4c359896f139e274e5d9867328b1273e33d925c92df0c640ee83d707be25bca358673170d25be33d81dd0da61b2c8ab859525111ace18c86cb0d663edc4b749cba6f620f2359c3190d961acc4b7cb4b0dff19ec91046b3863207741eb83df0d662d245a38a5115424962359c1dd07b60b841eb83df0cf61b2c405882722aa218440d859524d6273c92a465b8d960a3c40684c9a1ce4c1c1c54319899215c40ca8d2d0d96150c406884f21e2166c97682e10632071c91a857b051e147c8d943198d96202c43083d707be274c37e8baf0d620c622a1cd2d0d9630745a88c0b0b822fd42cb85250ffe4bc42bc44c9832a3edc66e41958ca60654671449f8906133a0cacd2d0d96065424f8bc1176a170426492f1175d127e0ca8bb91a5a1b2c37987950a860db41bc8c53093e1b2c42790f119e2071c29185c12132132432d86df0cae0c645e54543977234b40ca86cb109e43c42a181c719e233722a1c1951a5a1b2c1ed82e1101621841eb83df22e6350c2cd91570d620c644e54195832a0be6362925e832b33a40ee83db271e007c1eb83df1a5a1b2c5dc880d0fce0be40ca80c30b2a04f496c8d13084e455c357854285f334b49bf924f03ba0f5c1ed82e1271e007c01282791ade0f7c86986cb12de1acc1f882f9092a16447828595216613f437f8e130d06513c6a546b3a6fe077447986b3018e163a696c67b0ce62f025dccd3d0b824d4c3658bb91a6613249788d2c98870f441db4bb9980207745d5828f1a7a4d4c365880b109e2ee443087af18860de41ed938f1a460b846b782791a764b343739178a77b04142874f99851e4d2a629cc1d1f32314a24fc67b0d96304c3c7849ea6f31ec4392529f8b0220fa37ac6d90de94226844929ea6c7146c35353538cf619cc5d4525d8d964972933d2670989426e1bc909b1c29493e017924ea5b702e4108525b83ba126492d91c48c930dbc3244ac5851a) (q (ReplayFast.packedGroup 6 0x43644384de78a224e2a4b1c18b06260c2c4ae92070aca180414c82971bce0ca404b934100e649e44b1407383e2083c1069259218a4ca40394963838e07740ec85a9006a009c00289612112258a6f3c30b03e21a947588eb904ee35a492c487183160c4c185895d03e221c46218299052e15949038f6106520d9c99e8eb10772496404a934d0bf61b0c35d85d31bce4d4c1db4f61a6360c2406c80ed06a21474353487183160c4c185895d03e2481c2b28601053221c475883291f924d047c89015059e01cc04193af02261a9a758d0a7267a40546fa807305a23e42438c31312ba180414b8299240e062c18583b924b20de404a81d91d620ca49a083d10bf61aec2e983b700ce21c2758c1f10d4a429c2fd85d31cee113c002925b22f230ea73dc3fb07f208ac1064e77a38a00d40ec8daa9cb700d40ec92b698870cac19685ff06ce17542e8830890e30de41e5887106f20f2c19585ff05e64d0436086bb188600d40ec8e5182a6472a621c37902b201640d981a1188608226c6cf7b1c520b247d54d7f86560cb41b3830898ff167c42a4c738c6e32ba5e9ce7b1b4636346bf4b939966339c31c8b0694730a2c8b849d585562e024d6c5310a9d0c4e9c88312932b19f433b8c7e90a31a44335431386262574903885109aa135c40f8995212614bc5e94851a40e0654428920706264dc44ea86c9135927569fe8fb6935b48844cfc67d0cee32fa428cbe718ca2e2466088510d9e45c433e878e8797025404b83da86274e441e58313240e257426a8483171233346748ce70cee171c34189ac90a32f9c1438b0687970c4c9038eb114122034873880b10c24e440ca83cb255e180413e8b570b16165492a8a3919410f2e90383131d620654504895d0906207c81e882301da03ac27d83f7259a071c4288b9304fa0f2c2b288b08797282463989d5101a267c1e54b93862628249038eb1090621444ae903d01da065473e83051ca121465d58ba11726107c2848851098922c645890209ca315947284d2f9a5e0c024ead0f517cd1fa62d78d690cc308e41eb4313a722481c3f4895d124a19842ca80cf0d021a9c27989d509aa4abc68488530625275604c881f1ad2083c30085fb00ae1ecc94d46619cb6481c3f4895d13aa13549038e77032a4a3441f881d0f1a120c33049d5a55e162c4ea903c9cef481c0ca87e912ba39dc90381950c0209f4946883f0f1a410a72dd2070fd2257472d84d51ec139de2b28fd91cee0c5c1878f7b1a863efa7b0d207032a1fa44ae8f6101d203ac6848ab69ec318042fd87b30baa07bc9fb829a9cb7207c25684af1cb31444a194e519ca23ec472d83111ec9321e643868319113946728830d062e3962728ce51061e3d82976d2230b1d4b36106820f21564654a245259841a4654107504396ce45c45a04ac7a4f212a2458d03f0dee410a330d2ed158e22c48b88287160a2c0c17286608fd31fa486cc95d27b12ffe35284d28fd3481c9c88e7d207a06543b7895d251a211c40492af062608f43f4858b0b2a16da3f4d28d107e1e343f48bff25da45c492c90d886270654946883f0f1a083410881c7025604f40f7858b0b2a033c1898ca322ea4bb25d9c1db176540f640f84a89cfb03b473e4d0981ae3422764c22f03051dbe074876e9cfb036c1b54d93808a40f26a1c26b060d0606117813103011ece01787b28e13350c3848d4c9b0f364c7488d87032239f26d7c11f02e5364e6d78d9303263b226d7c18d031e36ba913c34f0611434e1d99227075d2576300920721a60c8c14b80b1017a01544ae9391012617ec36085d30a9e055c966537ba0f64c9a9b9cd55279d4dc6297932692bb25749839207016e02c405e9391012617ec30086c30ba61754190832307b60764966535380ce00d2994cdf51f920b347c85307a40e0652504c6cf14114bc61d781a5076d45561a982bea1a701546224bc186ae1a72189cbc122aa0c4c67482e518c90c4e06790d306254bb6630863518a92b1e5638b7892bb180402a895d188b311414d52d3a886352295fd3af0d4d1fa65ab8bff0fd21b4c92c8bc1050e1bb433e8af8a4b338f414393fca4af2e7c2674de98932133a635c59b185925762fd85d10baa49e405b80bd012631ac9448035284623bc002942528de2572635c5fb0ba2175435d86c30d8249e405b80b1017a4e447458093095a4afc300827d06464a7c2b29257259a31ac28e869f01da03ac15f83f71bce0ee4a244c6b8aca1a9c315868106aa31ac92c8de9161d4b3685f80350a3a039455b52bf817a17ec2e89279095a1b049c88e8b0bc21804191929f0aca495c80a8fd92082417c714905320d60f0420084e3212a03f40c5923b27aa352492c84b915654a7e90e93b50d4d4a2629b81db23a2208c2c851d18b16163425481db217d34ce0cb91d11a6549e62e985faa4bb075c2c64c1d8b3e31da51cd171147230723f4cbff16ae45ec41f878d22e2316462a8c5d18c61fa462b4c179e82055c0ec813b0416067c60b518183aa0fc4124817d047538f62cd8afe98731af461c4c6b819e4a346a48e3d18d5439637392350d8d41a692e8ade9bbb37746db93c51ead2f561439170977f0ecc09ac1350d8d0f2e5ea82e518390c4e364917b1ae620fc65183cb0f1a0e141899180958f2efc3208ac6a0af415c9af9068a02340448064de79bce) (ReplayFast.packedGroup 6 0x19c0118bb48403175c93640d58cf24df202dc6dd0e2245ca011c3790765006600c80e701c616c4035806900ce008c36486d3251a20f4841805b0b3e45cc7d790511f523bdc7609135067e15544f9811f0446063c0b882670565016e011928d107e1f94369801901ce038c2d880d500ce019447e805b13164b044bd82011106361c0a3824f26d215040f8851f10d508060028961251a211c404806b00ce01940de823d23d616ea02dc00500d601a4033806520a23ea477b8e271d82033c42e89f309d6110c08f8223031e1f0c86081728047006407380e30b62265c035806900ce019402d859f0dba3ebc8288fa91dee3b046b3886f007615540c7811f112206f411e802313124b044ce85b7100a200c3fc908304ce41dc8c69173080e478c8c740238aaa1b742cf85b7100a200c3f2908304ce435c8b983ff23c648ca00cc13d01ce038c2d8806900ce008c00c8025040205a40b381f103161d242cf8faf1f523bdc80981a9000a3d3407d8879226a0cfc3b691271fae3de414d830b064620e473a48798b3e217496c89888e93080409e88fd12f64ffc4cb4201840224d2156d2211f250806100898b01ce038c2d8895711d23ebc36e813d01c601ac0348067004600648288fa91dee155491c887903e205840f4818b1e2244cc3a4911f10ba510c16482ac90f31b740348fa900ce3bdc03590510aaa48e4474813d01c6008c00c887902c207a40c58f11043a049489987430e9e4da40e548798dba01a47d480671dee01ac828855524723ebc0ad8879032203ec10b88850dba217419f893090f3038c06a82551e99080607380e30b6221ec49a88e904ae255c7d786dd0a5e163409e80e300d601a40338023003241447d48ef70aaa48e410081f102c2079c0c583c326d621741ba833f044648cc8ea83ec840301a4297858d01c6019c011820124ee079c44d837914a20eda100c0671dee04f4011801902c24a741008f4d032221e212bc95704ae21ee2cf893490d7229494e891c84af21ec0c586d10d76016c377883f107a211c3c6879f0ff2420c404893504ae0e3437388e910d62524558885d019e253c34083430d1619ac33482e1090641dc49d849d125216d42db850b043203443b287ab048e0fb46d2d17503e64992498c6ef108e202441e87ef107e1fe42928d2b20ee16d42ae808d09b63692492c11f0a52157212bc93510f61b4435e806700ca23a4489892506de3b8c498856324ee095c882936a9dc71bbc41f87e500ce019496e88d7027a08f4a25487b90f60354071825501ce019c03285b1259a0eec701cee31c0637da966c0e300d2008c42e83df17514a962418668a26b01a40338fa907263bda528c3df10b91976290883f107a211c52887e521061fbc404865d25ba435c88193f30ab616d42db814b07fe08642758103048e44d4220529b83924632717c06b00ca386c3068e2ea50f052c9ad4eb582b63ad292dc36f1ec149661b883c8872b0ddc1ca524f8d02033a4f9c60d13e548e642e839313964202910c06707263b8a8b2c0fb048e459403a51eb8a0a11e24c5c59f0b36262a85ed0bd0be147a62b192d0a2f30dc438651418f1a0dc4597870ca20f0de493450fb90da17fa874d26d05ee406a86cc6a10659431630f8354a08706348215095817a1352052c0f7014940c607a90308f0f1b3c9f143638f0e0d8a3b4c6cf0ed1422603093ee9087017c8a047ad84321eb2007c60d1086003a821c2171b5d40f6232803f00e9408602890fc9f7f1b2c91c4fb7809e02027d8c14b22e93d9688390e922e93d860a1936a9d8b0d2c9904eb18b3643ea73dc0930132135273bc09501321642722d095280532c634c86a6988732bc3418cb098771b0c35d83b0982f1d3c38d4b938da6493a30ec61d0d8d2ade11c83f692bb1b9c3144871a38a2ada189c675043d07be297853303dd01ce492831312ba21c4621829700e62d5c14c937a96af459c477c15b24fd21c6039831310e20de41e589630c0217ec13e82990d82174c55b854f11de3914a124ab7a0f6305c01a49638baa0a5c2fe48718626481c4ae89250c0230ec2fd8299052e0ca42e993811cb60bbc73d47e3a64a09dc31243399d8a0c22039d39100e509de3488699061101ce189895d00e609dc19c8c4310e20a5c5f5896286730c4c4ae860110e20ce41948f650a3209540ea822b041e0f5c096930c86730c743f189a484ef01cc1e0831312ba09dc621829710e2384c19c89638652481c18480d9254915be11381ee86730c4c14c8085061625740f8831d267a1a849038ac7067109de03983c1062625740f892070c0209dc19482ef0ade21c6108820d02564c322b7ce1310a62ada13bc299010a0c2c18e933d0d420ce413b84f9158d0ce62b78fb5200a3e447338df5202e0ce4131865723d501ce4ae831310e2509403989631886481c14b829917260ca404b830901da13542fd85d3179200d40ed8153041d01ce189895d17260ca4196826b00e6481c7b04073862625745c98329268221c40c5830b0aca01cc0ee8b56972721c40c58313061625740f88601214e17ec2e986a5089e2e4a61dc297053217ec36185d3079639da5c9cb93187521c60c5831306162574438896318860a6414b8eb10652025c9a084d509ae13bc2b280730bf6174c2e88bc923d24a1a7b2ceb90d4e396433291c89d63)))) (q (q (ReplayFast.packedGroup 6 0x4e444ad8093012a082443b887328d2256c4608637130921ce4ad88950c6e22aa2cec093012a08244ad887310ee256c443859d029622322cec59d12b5221e4ad88870b3b16744834887910e227c4ba887712b61944444888d930218f446048898d92349441b880d107e1fac87392dd15362642443c95b012e233442889a10c7a233a0b3c16711d921f624392408e5f14548e7459d8c7a22d218acdc91769059e8ea80290036059c43b888d03e2058444f83151cf621f225ec8cf1f5e232218ac88d0286256c00d802903e205848ea889f12ea034c0498887048216747198315097a222433f872f105644bc6bc4889803600ac2f085eb05423a22443c1431246256a43ec95b012e221c43e8487111e3ebc444489f8132024c04a8e39123e3c0c0fc8e40911b47544ad8093012a22347d78e7b11460824457889f0cea1b249a58ab304fa50d445548a3a3aa00a400d8eff02c122368ea8eff12b621ce454863d1129059e8ea895b012600a400d809502ce08244398e8527fe228a444c88910a218bc4464e85812a4754049801b0052059c10488730ad22ed2491c91f12ea19442ce491f8132024c04a8e391d09246e48f891b090e248a466c8cd12b5478e1e083b0a3ab0374069825490ff121c33a887f0af1473e04c809309a1463e049809706553a5e16882d91d2d206635f86c30c45191601c86451c32206439148c788c2231a7aac2d105b20b5c7aa516f8a4a15ea8b2c78d1b71379635f8de4a293025c04a91f8a26b0f8c8ab51338132025c3375127813202542c7911f81c203742d851058c7a0a343554383806600c41c150f98a3e153a879c675101543ae0188535129f16444a7858a944b18ec51250b1863e0d241ed823101dd418e82482f32735412601a81e5256d40f62e8803105ee0e0493691ef07b613ec0f284a69f5f025c04c91ee9f4b0bdc4c9832b021603027d1c375027e0e1a7cec3570cd53de68e681c09ecf203c9ee86b50be93d8e2c390b08de319e43784175823e05d2132c25b04ca0e127aec5f51e8f1ad41c247db8fb6095a790c0b506593c463ed80789e031ef43da4ef7844636ba779c0ff20793b8e013858a9da719cc8b74ec98dce0eda762c28d17ed0e4e7ca8ee507263fa22c1c0b1065910462088583095d3b061d783b3046a2efc0c14ebd8b22363c2c54ebb85e60f6a6e0c5011d891c5624e8f04872b0f8c36c8637072a1c548bd4661846619821cac2a90729358e75d8d631b813aee75d82cd05923d9a75dcf5d05a63e126c8c05d1b213a1e1b983869b23017c0318d90804b009400f939a94b71b4c33d8a5a973b166c9f949cf8dba273c37e4a25a62e28921e3c3e306ee0f1a44cc5251131225e44b83da90a3175c42842639d0e2e741314e9b899a014c964412f825604bc2c64e918d2248f2743c1f904c5395e7ef86091f0d38fe24c841498db1af46364e3b98c20f8c6184e2f807e100425d93d31c3303cc03b4df38432040c39d4d8786a20c226b3c4f108a10b1e4328f711f960b1c7ca486590ca0b541658f8090cb3d8c1678f568df3166c84190f110ca1be22f8c4210be13496366880a983330647d190470c1a418a60ccc191f3a18147d24c198c12181c8244c178e8e00840414bb59c763a1c0fa8e9084c739240f98e3e801f098c275800e973b07dc7804b9b966e2b6c1478aca95830a1c1448c1894a329445e3828716bd29461468289167d09be028826e8563010c18b82b1014926761668e56932f00f403a498b9bea064477043a385860afc1d1910e82e704940b94989824a07324c1d339060125ee11883d1245925b610b819122c9259e76185571d7925962b881e892c3101c271844092af00e403a494f8466079a4a4c237030d1eee3dd872e9277044c914493580a217ec1504931845209521a6c271069a0af2494ce1900a20364897491da1d608a4105491382623b2247ec10f04a902060c3818501ae0074040477389ee102c22946438c0e4eec3b988190c8523a6879868e917713b427085b48733017c03083988eb304f49b646f18eb21ab437848a581fa0d8403b489b8b2e16da448ca2d0bd6293237ac6cf0de922165d08ac10c6e18f45ce93911735220e26d850e90f71b5434186f890f31b042c685910826208a437d3490df921ae2eb86248b4f169c0684831894a162a401c6cb21f11c4e389928c80cf019c95b813100691db62ba8f068e9318343038ffe800f0ccc00347119abe197633c8d2488870bf417781948567089c04a811722910abe88782c0855b00ec09081f301f6073460b807484f337cc22990dd00660e8c1604267812e0d34077425789c6101c21f40e7824208540e640e3860a0c0413c866880d7043427784cd0182008425340238ba219aa00cd17526aa4b72002c8e904ae00644ab893500d6008c84080050b3e033c34082ac8047095c4ab89350782008a035c26704ae00644ab893500460f0401180e701c616c40c581b1036e167c927800500d2019c032859f019e01ac7698f211ba20abc74d406b80d6019c3068e2f1e8e3bcc75d82af81f620c401d82ae855b167c36b806b00d2197415688bb12ce18b42eb85cf0b7a25b44b28673239d0ab603580690ac6189c4c14267871a095c4ab89350772008a072c7b90859008e07380e30b62008c4899081107a420c034859f055a45ca011c0e500d2) (ReplayFast.packedGroup 6 0x48861a8866524c51c9e07b872691eb116447a4de18d7a378272ec6bb0d86397290ac15f02ae34ea161c3530585443696a910c9a9f1b2440686ed10221ab49cc4807a6ca2014403880f1082353c9cc5213963e18f469b51f98b6a15e4282849ea3e749e42fd86c10baa153c942943e87a70f4c9e091c4a26b167c89a405b82de016a8edd17d2101235e29086d70dde235c41f883d108e1f943f7880925ba435c2ae89250b6a012410b818d029e040c39f91da823701f4058811a8ef308b43bc405b87c60ddc02d51ef8a5e3ad28f5c15d0a9947569a083d4a38f0ae413d49cb93961baa8dcc1c90b8546b627a89d8a0f30b1483c83d4a2834e7c41f914110791e8633987a0a11f086c10c93ce8637027c847831aa353175c2ed8308881f19f440543838706103a8aec3b107660d4c5e5512387e63f92887cf1d1da206446e250a19efe0f147c342c586a60b12830c6cd251d41361468fa6a0970ddc4194fad89ba143a3ddc04508561eec0514fa78d9e209c37988130f2a17ca7bbc67b051e203c3c685f39e8e17ca7b9cd9d0d824aaa7b1c0630e153d6e6bc86249eb308dc2d84f55853a46741504f239d1e19ba156c19305593c6e0a1814714f13af6297849d1d7a153a5fec5070b424fe2359c6e12676184a1e4c8610f3e1fe435983c8940b079c0f682330b152746207844a916b22d4502814502962742502ca0502862ff278cc2d70bda01e49e8842e9e2b13bc2534f0f89ca4c3a781c20d00a6082a77fc05700aa083a74fd1c917820f5274ec12b03d13a5e02994129d130424742c05301813976207844e9ba3166c9724dcf8bbe3672385c8f509d61c2a6dfc04501ea07d498581cc9a2f06bc446408580a20212454c2f70655104e20984ac8f0b0dc43c248a78cf219cc68b48038ce6200a164c2c9114e22a46df85b31eb136fe7ad82d11b7d229e45382d7059637442d98dce85930b2478c8f7d0b663dda164ce5d1d0a0b2479185b31f593a166d885b31c5939769e18fa69ca73a4442890a50ccd39060be837927f5080634882009c731a548f941c180ae01440e04e379fd23ee41e28f0e9c6700c401081609c57026427c931e9a83167c6a04e2381f64cfa708c6bd0d8a0ec2700ce271c561bdc7004e0992260ec26e4c675090e499c44c498b93163cd25d6c67d28e91d4e1bc8dc2878f14945d642e9878e45b417487530399370e94e89110cc241826dac2f70cdd36ce1d083f89b3b12743374d9ba0f6153a6c5c4cf09aa35f608680be9af702e426a4b4b8d9a2d2a6bcc6c30d760eba4ecc35726451d564eb83e313b11cae02792148013137c07c84b70aea07343aa91370fa61cac2458009014535de08192129adb125c91e4d6b89e6431a6b1c19f0305352e32b841091430d144504c19869a445c1954bcba21e0afa5dac4fb069626425b2c4dd08ae46a2559c46125e92a6e10d9330952f13e47b14a538cca361a4fdc5010b6104de09b81390c41000e00191b893ab163425749c587ae0c22310c6190c421b1a0bcc1792186095a30ec6170c39270e27083430e6926be0cf915c9347115c8fa49a1a6720c22416c0eb01ae11cc4168082933b11bc85c435d89b61004246413589ce0d72099c1330269266e11c85b093331864363499180ca0444077498d84320cd43e54985811e0cec39a498189ea16c24bec40f214125de20590a092eb48946b8477d84562692208c33d0ef9003627c84108007000c006912292e7024426d91b892d327144a3c67d13f5248e33c89c284c7098c71b4921985e0f8c62f491f96aa0f8c5b34907999a2a140a58be6920303fc8d6888291eb0ffc97a461f89fe431430f803308a523c608f884291cf007c06048e183160f02441c4b31105233e27f8452919b352c31e8b268ef71dec28748c98cc2009a435c69110d52316009843e918322fc7b88f95059237e245fc8bf05a20b2c6db48bf9eae0b5c6e248bd9c120d3442848b987b608c41ea48b5935e2a5c0a38a52916722cc45a8d6d059e35aa45ac2d105b2394a459ce5d133a35da457cb651ee522ae74f8f1b1b61227e44f89b291533c541688d9a914f0b5c1658d9c914719ec21189d4913f090450f48958b5e449c07748879afa221c6c582cd1d39223e09b81e6910f3a5c1678d7a90e7358c4438f5510e6358c4438f551b6922360898fb691132b3c8dd8b00910f358c16a82d70596370a439c2cf1b651ebe33c924c8cb3117c22b8e108413118c82541699c4611848264167917205a40b38209097a4e4449044bd81be03748a483f9252508264ad864102ce05a410484bd0cea1ebc32c88f50e5e23c23d7c9690e5e25da32cd4350ca309f42ced1710f2a471a25ecfaf2722268a104ca1b12b5059e4ad863702d2178425e81670c6a22f439788bf090e19d42e3802b01be180c15f86c901c20264016884f0f5e19643408453183105a64ad89470c7a22d44ad89470c7a4d9c459862f1796025c339867b11ce214447041678412059c2ce8095003600a40b48093041916764ad88770ca221dc104813d120239ec4b9895b0d923ebc4cd86750c0209f45a241678412059c09e895b0b3a056c893890127fe25f2104c20901ba034c8b382528b3b03740698252841316744ad82090ca3266431e88c4841316747d7899b12b6024c04a8209114e227c4ba8651043e26322cec59d11da)) (q (ReplayFast.packedGroup 6 0x3a3c9364b45851e2d127a7c58f0a6a518a7a2c14b003139fe33c867319d9259e4b38e7e8d5f001405e92e727ce4254159820e8cc7198c357937c954f02f484a820f09062a9a79fc67b0ce62e4279ec0bd06553c3631e862f16193c062c0920e912b001495581e32542127486f8519112a38e417e866c9dfb001495581e5254212741e88f230cda42cc28c8efb815e134a67fc2f7203636d267ac0530a9d24463628910885333d42148cfe906300149e2883100693bc63638e8f800a3a3a396c01d016e0cac2b7ceff00ae0c462b7821085cf0f440f5404380860c4412e80a10e5a0b9a776c005017a0cac765836706d24b9c10789e10a223ae424b84f9092a3bb40138d7e9ddb00bc179856e8cb70ae432d41338266060a774c3ff08553b9e13e8a2c9db319e44064ed78a42412a76ac8ab03f222ca766c571094d2fb61b78bec9d9702f41964ec7819201d2761c5210cc53ace33c85bf2179389633a88fe9c3b4fc436092a09c1f1b149e28dbd85fe0f6a6aec2f7254e0f64361837904721ddc9364d038a5e41fa587cdbd11ed18e658786391aba18fc68146398c7218cc67f4b0f961e2cdc3188b3a9ab319647128e0f209d18a636186bf0d8a18a46ac88189b7b19a43378351130519666de86591c3922562888519112939be2ea82690bf934de55794691a6d36eea348cc693c302544f04c3b9dfa3d4c73c92431d8524d67378eed1e7e490c759492980a209a4011808301b236ec99a420988b20822468d04120a6115c833470ba0a2419422e906a86c71304022845707fe2d94780842c84f33cdc73481f51e19008e494816d04d201449e18deb057e455406c912f004606e461d41778206270a032c4e106c5008e13493c306aa4d046f58051057e036489782a10046062c07680e901be0e348aa88d1125205b40328c3b215a24d42e9928304f204740bb8fdb205a3f0482a8f510446023c080922909d216c4836417788ee0afc19780ed01d245549a0805f08aa1454a3185b11f7a05dc76390511fae40a481f8f4d04461c2a763c22509da48a40b8874b0f8e3b1c0808fd311ea3f3a763cf4511ea3cf20bbcfd920d63d3c829855709da04040bb41798aae05e2366c6cb0d9a34e2494c26912523b1c6dd826900a201946f582bf02f60a8406f9283126930ee61d89349d8f09a476384751b7609a49e04ec784d236ec86284710a2609a44688deb26820afc8aa835501d216c41978455126a30ec8568ed51d8e3b3437b8eca9dab3bec7738ed91daa1bdc76b4ee78432086c7744ed99de2023c0318ee71dfa3b64776870b82021c2a773c6f71dcd43161348477218a1a9c6dd933c8a9b4a3c2a653c78d8e4f1629b853500694f0e1348dbb80a20a842e78934826f111c09b80349253014489780d9266a09a44948617126924a69e1892900a244bc06c8dbb26694f0e028912f01b24cd413486191269029e05387dca78323441aa86a69b7709a46dd82a09f7b023c0488fbca77b36d427d926ca77701541504a73848229ca716c0db01ae16c26cbcd971c594e7e2ef82f50cd54e5617b8328968b1b3c0a58b44a193079429b813a9cdb025c736485b811a216a1b0c33301fa432445242d981fa0b641b0923e92e70b442348972a717009c93d5381a03a1d247ca537f869e3e729bdc3f3238a23ca9b4c6c10cd13c4622d8f10a6ab023c19887349e2347d401f8f10a6a70bdc0114d5f8d7e1b0c3124ba19742347c33e8bba974319ec33c8ba09a5b34b45dd86771abd4d2e33d867911094d2613e91708be318c42df85f0a677127491e462d93a218b2998c5490d8217fa8e5c37d23954cbe36d859b0df94ca65ef8a4703922f32769c19d04a1353e3658ed297db1b64a044ad7985e19e461346b18d624f1a568cad117da190456b4a878c7619e46a74a21950e18dc5105323848644aa990c4fb094d2b4631b8ad0a63f024c1935317a62e17ea826c67920994c6e05d84d2a3bf477c31e86411959477e8ef8b00a62f4a0c987c2990c01298e53183e314b14c365e6916d17853b3e7728ecf0bda3b7a3b8c371051a1dc2985c24114fd39ce65a8bd928d229da578caf10ce62bca64ecbe514e2052c644433b867e0cec7bf4c8587824572261c4b9097e130c7394a6d97a23214536946919391f8e36186bf0d8a4ce43f152e587c645ca96ac6730dd94b3629285970ab54b2633988fe8feb14943fa88989b93165c2848dc8a51f05540ae80348b0319e42c051ad822e46b2156c2150559260611c898095471b74551465988ba1962875c49921d53b1631e8ec4a51308b412a527789c24ef2926c02f249930e63608c38a4cf0b34997526589c64f82919c46f246547ae2b191ea934713744d1472b835e1caa5dac099176926be11489ae9ac708a46b151b5812646d24abc0f312ad386601c8e1884cf0d2469e40e783e6039a034c06904cd3a261038e889a2f11d468b436382020d8a810c065204149569f992548fd313e43f44bbf86fa2efa3b8c6730ee1498e367934a9bab19e46ea47ad82021eb2926c01d251130e629a8c3890431b3c4104e4b8cf6392a09ac061026934661bd8d18818f191c0634b338c762cca624c0af189148e6206854ea46713c44294cf78b3e33da916c6c90d9e304a87ec05721f905ce10e8172a4530b0415f838d065e210a39cc05f04461ce2912c587216d) (q (ReplayFast.packedGroup 6 0x4f12458c1b7033e0eca3f1c7e310870f7c91e47e38dce21ac8ef8167278601a41f886d30d4e3f3c085937d09a223da1acc6e706f2477c00181351c2a0c1e1db92f10342120209ac13507be48f4373886b02ce477c9e1851b026a01a41ef851500061b4c98a86250c4e1b042ed847128a6162c1ac83071fa60d241b58fcf190204f442e8d4927fe349a1acc34f235104d68ef851b2786000c3738167026a189c6f2869924520eda09ad1df0a2a1b9c43586d3026a0de41bd8d5f0fc61a8c183d2c50971066669393f2826b477c28a86e710d611bc238851b00064f0c3698167075e0edc0bd817d033203bc34c86250bb634ec09a8fcf097104d6197835910860c1c18581349087110c17780c507530a7402c4003a3be1b9c00185130d2e11249e186230ad222c2001c0030b2a477c373838d02ce23a42b48b1b0d860ea41ce83a51dc216c411682331e1602340928bbf201611dc1ce8f3502060e947f283a91dc2088c1c684470c3e40b480b84e10686210c4c5818d009e3a9a5dfcfe51dc2088c5df924f0c452efe79a8ee108e237d44c58e231fe52c6e2b488e90006477c58d88b113361b9c9ee4b1b91d20aec00191df0dce059c28d899b01de08dc8f1490b87aa3f3c6b748e98006266c2d882371215185e3738f59076d000e8ef86e70ad2000c289869708924f0c45886228007000c2b491df0dce0f0430b88e910d5185e2b483c10006477c30b88e991d2187c23b48e9a016404c0b386a728923f4c2d98f349163186423b46178ad20f04001900b20261b9c30b8625177e1a6476083790b663cd469e83ad04522ea230bcf9120261b9c36086c30bb235e41d98913046a3c2c4ea8183200a164c6fd81290aea35245058f6d1d4e051c1658b1a897323dc9be41359c0222c416c8fcc80d30fbca0e4003a3be146c28a85690dce0f0400185d710a21a44748886b1ca601a431189771fe604d425c83a5289112e66fa86e704260aec1c686c7211a3c2ca2483ab1a7a3b8479a898b024a388a09ac37903c60fc41eb40038da61bbc41f87e50ad20f0480991df0a36145422a86e702ce506409a800305764c940778fb50972187c7fd861707523b842ab940c8c2f15a41e090130d8e147c8468f4f1a92282c64f8d268973180c80b8623067a514c8028ff30cae10043e884b926f9000e28d851508aa1b9c30181670c4a25747c886990d4611c4a2980ef1f9237d44579005042603f419984e5000504d630186c30bb2518c80284e5026a4c9430c86171f6a3fec80b833d0cae23a44b041358dce180c1d783b31f22244c11a916b1e16462c945901704423f2409a8fb4a8331b9ca0c82bb1c1250761f880eea8330de41d783b307de4842a09c4ad0176424aa08d1dd08f5503e5ce8cd88feb1fd436b940d95fa18f466847f5a81a18f46688ce119761fd466c540d95fa2be457f87f51609502e567863d17c150262a494038a624fda9f1c5db27c54fee27e8e7f8b5216c467ec2330b2133ae6758e7f19f94fde8628550a7df14c42a453e38d8217642a653e194d2169453553dd87820ec411b8132a7ab056496d53bb8b1e075c0778519258f134c2c580af21f938261bc8e0907ad4b1619293bb06512aa69ff814b258a33c45544a6d94da18f496353d39b0205640dd52c795e2286a32ac65517c9484e963921299d739fc33a8cea93331b9c1d48998a7a323dc40553cd8da6166c86d53c7a1ca153a9e2c58b0b1a009c9a653c38d2e112431353c189e227429d8c59d18b54e6e11c80eea6f71b5c9be85e90e254ce6362928520594c5e0ab90e4a60b169436b90830fde4fcc30292cc863719f418d52b7a69a0fdc69e82390386163403d90fca51f1b9c28f86c10d8a25741db843502da157a1a5c6e706920d2c7ad528392260eda925c3df10c5490e0ab8d9aa47b1a04843523590c63342914c17d01dd2e362cd8e3117190f261f18eb10b3607241e452158b360dbc36c86c91d620f749e788610bd64f728f9c4a50cd147168de91c499ef166c67b51c590c632a28afc0bd04191e761f181c90f3a17ac8af479d83921e722fbc34d0bed45b60a594088f3b213c3ce916ca37b30941f18c54a2831a6c9d884f7247942a699c8306a0070de411983d69fbf50541db4a4585122912750c5bf0daa1b248a04cfb8c6e33ea6abcedd1bda3f9c7f18ea11fbe00ec6ab4e6581b242a2731ce651cc3398c25b84b31cc1398e7f784c11cc53996732900309763fc2188c311041d46de2b685508deb2cbc37a51ada05a0eca48ec9131239383e0c0891c8c5b1b04362862c82f3089408f8178921308c44844005800a383a736c0051cd9278600289e0a29700149e34137800a04da87ec00527891536002854ca1cb001487e50c5800a4a3a85ec005262d42ce002937aa163001490a50ad800a46b283fc00523e50f4e00283d29e4700147914e2b800a38aa69dc0051a7538e60028e38a0f700148a549d9800a27626cdc0051b35419600290b0a0c700148315055800a4392824c0052091413e0029282a07300149cd42b3800a0aca6e0c0051b81396e0028e5a9b0300146c04871800a21c27a0c0051e8140b60029234a05300148e2501b800a4ada7edc00523793f6600293049fa7001481c4fcf800a46da7e0c00524953ef600290b281df00140774035800a00d27a9c00520f52d1633d8b449ea3) (ReplayFast.packedGroup 6 0x1b4c22386190272035c3b781ed033220b409b885111420c7c02c8307027a0ec41b683aba6d6502a09bd1df0006059c15c84470c3207b437383c1026e382499283071c22153c41a805306550c1e36986ef107a1fbc21a816d1332147c2af940c83db3d4c82a41998902013c2a8413982ce1b9c8ef80030782008c15c811b088e186409b82bb0d4e1b4c0778fcf02660ec47088379111e260c6ca930303322c3c9be4137a6721b1c1d88f53122604cc1148f0282370f0400186e70a0a046c40c83b112263654474411ba3be0f04237944880471b9c7ad40038236008c11c80030d2e16c2001d1df026e0aec08d80230006059c11c81350dce2adc2d8844909f2188c2d486c10b22079464040238236165492791df000604dc15c811b0b2a1b9c1c6816703da036c289844909f2450435386230b5239f436085d90b22008c09c86d303160c1c42e8a6d07ce14e2183c167177e412209cc6c10b22076c75c8139016e34ea011c6c10572464410187531afe008c23d41ed8dce477c00181370572046c2d8822d04660c1c2d486d30756175c0f643ab8006084c369811b03160e348018538860f059c1058f0302a634ec89d8034826f046c09b823923be4f0c2d841398bb2084492681591a7504de8ef811b0b2a493c9e18d5f0c2d04d6289851b01dd046e08d86d30dce04d42eb86910c4610d423f93f1027104d68ef800308fa04dc08d81350576062c1c683ab004e2afc18343ab8da616241fb430780061b4c23e86ef107e04d408d839f0dce390401383df0d92059c84386810d4e3f3c8da84d127a104de09a811b07560e7c1d282b90576477c00186e702ce04dc2eb91410d22188c6c0862121160c1c418807b27a504de23e811b026a0aec8ef813701d62afc01383f6826f11f48ef8003026a046c1cf82b905761b9c0b38d81026e4d340b3847f0b1a3c0c87e447d8006477c09a811b07560e7c15c82bb0dce059c28a85130a3601a42f585d70d2211f472945eba69a14141ef8167210e23a4340887908fb4adc2378622847736ec53f41379c822c6a08dc6d30dce046c09b85d70d2207b69f88623086a04e6a06937d0272433c33c8cc6827314842cf83f4826f046c09c91df00062aa409a82b905761b4c0c5838d02ce07b423e81370476162610985398dde20f43f7883f0fca1e34a05940d24be29b49be859f22e214e42f58cc689730dac353423ba1d6477c23e813505720aec0b380ef189243f4816823b236a135a11dc61d0d4d04de09b823a88fb125455f423b976603bc9dd8c49093200d20f6c0030da61bbc41e87ef107e062c1c681ed281a08ec290859f10ba088c2ae423b8da61bbc41f81ed107a1fbc3f2940d24be167c29c41ed8d92484c405413782fa268208dc139155204d415c82bb0dce046c42886911ca649bc180411b82722aa409a82b90006477c373811b026e07b4075869708922afc0f586a71032188c2498e7d0d82504c85f817b02760ec40d881ad08f907b6554811b0c2a1a040f6881921a2133a0f6d1df00062aa409c8137026a0aec0b3811b047603bc0be86e70762242c0f68031082712bc267423b86d60666353810b09ad04de08d8139026a4c9455491df0dce04dc34b84490d4e39f479e8dfb033104de08d8139026a4c948ef800315520ae415d81671b02442c077817d0476104c09b836b8d02185209bc6a7026e0daa209c2bb02ce442c07781d305721b9c92b86a70b120daa08dc139026a4c948ef800315520ae436986e702ce12e496284131f9e046c39686150d021fd421a88188feb50342cf87f48e5b05f437382b907621cb4485c23b036e06cc240472da64a4b141b481ed003a37ec0608d7e88271a5c2248abf0826188a08dd1df00061b4c5548139097204d415c9325258a0aec37381671b02046c0be823b03a61624350813782ce206439681368b134c9496283070d4206660b386230e5a34ea09ccaa9026a0aec8ef80030dce0de409c81990bae1a4474886230c4216241eb419982ce009c1eb8abf03c603bc03e81990c3e11ea0ccc16712161a9a09cc379155204d48ef86e703322c8c2eb86910c460c1c310813907ad2c8e01384ce8fc71f8c69f419995520de41eb91df0dce394c0e38379000604d415c82bb02ce2c8c8c081df03321a041838623190334ec5dfc07b08f52c8e0138abf02ce03bc03e8b1b03d2007409b847a9637046c0ca4abf8d2e1124281411b9b0203bc7e7811a95531414369898b281926860eb8f1e91d31b4c474898b8b3e436a474d3cd21b61e4c3f1c63d1645185692f940c8a734b7429090d7124a156c2ae8171218623d20ccc6d30dde20f4841883f0ff2033c0cc8d49155251aa183c4470a72188209ac6e7026a0c1c1ef847f0c2a48f4353461587be0d24474447f87be355442e43078006477c3738167060e01ec3f18359875e06841db4307826a000c8ef86e7060e3794978847e860f0c1c1ac86a11abd0d668ef8003026a1b9c9788480860f477c22383070da61bbc41e87ef107e1b9c4358359026a059c35386990c2a50349478d1913424154962829d10e6262c26b80b926fa2afc33b8fbf1a6e2f924c5d4530b151f8e6f2844720590c1e8ef8003026a0c1c34086d30dde20f48418199281a4deca0743078dce18946af83071af10d6609a86e710d6009c3f1835891d348f443586250d82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aac2b483c10382065485e8963053200c408e924d03b2396c46685a907b63c2c1a783f1200a404c8cd8221026a399c004900a8383059c0e090bd006249341ac41c18382286c14993e50b3a051c4ca89be84df01ec0418e810006481c0f5827d00f61cb40018083009e059c555826f217a00c4926815306b207641ed919b041d0d6626186d30dde211c40483590761130e6a48ca3019d0d66377883f0fca1e3441e859d26fa0e1435b8359097e31e463b930518f90d6629f8c8706b10ec62da93cd1a92167c2ce8c8c84df1b4c0ca937d052616744ca8abd0c6e2dca0e0c6d31436510c149407b8e5a000c03d81c10bf61b0435d826f11d2153a137caab1909070603d872d0ad20ec203dc083000601ec083c563038101ee39680030106041c0f586d300f61bbc41f87e501da4cd406d804f28e203ac129851302ce2aac1c685fb240e1b0435d85d3035a09bc18590bd02f60edc1fb88cd219216a426185451a4e24d2261d37d098639ca137c5131cfa09bc35383a3919e11ea03dc72d0006020c08381eb0a2617ec2e9897d00f60a6423d8e7d119e1a9a0f5c601000506965f2867517dd041e04181670006069485e817b00620074396804f155617ec90386010d821aec08384a9035a04ec1d183b7178208c40f58fcf26c601a21d1c3a31306036406041eb846207ac87b858a93074d0499e8328835b06c40d691a4834b000c041872d130606944c545458556151486b813d2192300ca348a9c834b059c55585fb0c021b0435d85d30f6640848d28453034a11ec28d806923aa0eda4c5c0030106013c903860104fa1b4c377937d107e0a4c9f2878d24e645c44ca8a3093071cb4001816701062aac369804f0bf6481c30086c10d76174c08384a904fa1ecc86e902102fa11ec2d885050a36260c034909a930748dc2c986ef26fa20fc42382930f1a20248b885b527c249cc9f2497d82ce041c0bd904e86b34a34067883f1be2349a18ac0bf22864afa027c3150bf61aec360851527222aac64283590ad2013c240435982ce222c83f88e8862b17ec35d86c1240e1454300939115560c54240847712520d6413784d706461a9c27f8bc0862b17ec28a86012722059c18a81070372242e756854d8ee6133a18ac5fb0baa174c28a939102f6068c01a8ead00aa1dcc268408381061cb418a854c91d304a40b080570c010c5636986410c6a0c544c58b26919b208c01348b5a8e20ca22a6cc7315ed0c5632086350a122c520e0d27902ce17ec36085d50a99041e36181068107020c0e0872d000601cc1e0800326260c52447cdf51d4e064c79a47538ea618dc32089f48ea726d431a89ba820f1aec08343b187820c5612881651d4e3cd445a8637113d0706041856c820f0ecc3a983b081071cb400185fb1cba1aec36186c10c0209f490388430aca1b4c03981670382413c0bd915d062a223c041810725bd223e8ae8e45111d0c5609e81ad1c8a510c5eb41c18e5a000c2fd8e5d0d761b0c36092070c02210c2b286d3031601cc02b805500a20a6472281c1111e3b4c0be831527b616a218ac565119a33dca0a8e27207e39d486d8315205d23362c5858d004e48da447c1bd1cca0e8c1db83df1886421a0e0c05100ae059c0e081c502fa399412987990fea4afa421c167105b49e444585fb0baa43123fac5190a2203ba3a9ce6f22a91cb69c880028c43036c07582528c3f19d42438e4c8c3b14842cf89cf25b2447409e816d27ad186633c880a8b7719ec40640038006162630b86188abf1bbc42388090c2e162498585ba8753436c1d4859f0abd0ea62cf83a88c33337c31b8b00853f00cc010829e8c2f18bc31e8b028c2b18bc31e8679162917ae2f5821f0abd17ae10f83a88b1326e431b8a148abf2c9431b8d448a73346c31b8b12875318bc46643a596663c345998cfb1615038e071866c85af2b1456a42bb9bda0b5c7b4417f8dce0ebc1d882bb02fe470a0dfcb9d0fc501f66e889b6804714bc3634003a3be000c011807d108606fa0e1c3df210d06fe2b186e702ce0ea40be822b037e4f8c0cc865b0abd06fe2b186e702ce14e41d2839f038606fc4be807b02aa34ec31145398ac6059c29c43a98ac616240b381350d4e17ac1d484768bd7059c2b18589026a1a9c9e18991090116263738167057614e69f1862480fb477c00180230ac6059c29c869f00fa05f42c4847680fb477c00180230a721a7c34b86990ac6059c077807d09011626223861f1d921b148f5902c8abf188c22381ec8a73008c8ef80030ac61b9c0b3855f23be008c00185390572158c0b3844727ed157e9f1862287530ae415d8447089218648628fcf236a26441d481ec8a731b9c0b386251abe1b041db91eb02f634ea1d5d14d08f5013e8ee84d680470dac027802307be165442e40238782013c37380231032188c1d886c1122608dc54585a880470f0401180030da6013c373861927ba1b141b6854f027a0eaa027d1df0782000c3738167009e03b407585130892450455f88192612009c1fb83b1030600740948d9a809f013c23ec3df060f21742cf940c82732f4c50541378d82046e858854e809f477c00186d307821b9c364816700460ae408d86a7026e206431183b10d82175c2ec891313aa1bbc8e9883f27a23f3c0bf803508f6013c2a7413782ce1b9c8ef80030782008c08d86a70572) (ReplayFast.packedGroup 6 0x84c0e989a1230a083411687e31fc63f847f38f090012397a4d0c601075125ce04180030da606fc0b390bd11e6258c137c2c107721a9c340826f126b000c1f986371c763e1c1678fc491e700c400e81d90702406c1ed844302ce1a7447988e50d4e08ac832820c875316241b5d39106d509ce1a682bd04e622e21b5c36b075118a61a682bd04d20c921d4c0830c06000c00783b9037e0c2c31a86a706ce0ea407584d908924f0c1fc8629069a0af41ea825910863fac7d984110c9a286a1d4c0830d4e180c31a800302ce3f3c10982d11abe189c2239453004a210c1f98a311fc63f847c38feb08e60d046f680ff12e500960b388b903aa0c7c0128fd304190b46353816701063f3c1b386030616000c1a682bd04e600cc12c88b90952210c1f98fe31fc23fac7d984e11a95003e34f800e84df1bbc41e90831269003e04183a912c6000c31a81bf02ce42f4018851309520ee49c882c1003a146c22a826f06ce3f3c3009185063a3dac89784530ad23fec8028df5202e3e447da840705a2003a25cc38103c109be04183a912c6000c31a81bf02ce42f4018924d0a264e44160851b0c0212e400183f3077218d4536846f08ea22bc13787e31cad12e6018801d0df607641c090b307b608ac190820c875312e428286d3075112e63528635010606fc1b584b89253361c962436186c237b2450c78d2106268225cc003077212e4183830b1142210c1f98fc51bda3fac19b82d91fb9228618385130a360c2c0b387171eaa0a84190837f04d222e498a80ef1f9237d47f9832f05b11c5e00f8eff0e2e4b1422189e089730c2c0018325069a4c5455e86268673171c76b430788e224a431341bf810618d40df851b06d2036c06c86a70d3a4e440418635037e146c1b484b8837f000c0df80ed060e020c31a833901d6144c1fc8a4d0c0217ec361862111420f5455f4ac58a26396426748a191420c8472c84d0949b1624183c003037e03ac076863507f24e4434b8449278620641a683d5060d0ce600180830c6a06fc19c8a4d11ce000c04186350a2618840b390bd0062007407680eb07f2180418e9039157f000c1dc87e310ba3cb42d98fe2867318d40418167149a42f400e80c1000606fc07688e70a261a9c19683290d02140413e833928ca000c36986ef107a420c41f878d019e268431b84c2949b020c31a81bf00061624473c51301da1a5c9e186a7057a239c60c447d83c611f42c786c50cc111f60f1859083c33f3c18e88b8837f000c2a1808302ce06fc85e847d03c21bec1ef899b0006059c04186ef107a420c1dc90bd0062114c4b182c1210e1bf4a3284c30c0e18147c546fb8062007481c901b05de077c07741e18006150c31a80830dde20f484183b907e6059c85e803108a6258c160801d0fc6421c37e8e570d02165426190fd03c21a9c28a94630b1507860b390bd003a258c87e803106ce3f3c37d81e10952164a3f1c0031c7618dc83446fb8a2a18048c284d688fb4e440dfc5890c6a020c0b38307037e3f3c077869905de1a9c19283290a2a51c20dfc63501060c1c00185430dde20f484183b908fa1f8c34086fb07be06fa3f1c30b149a1a9c3f18abd88e2405c7e48ff31bea0cdc16c41bfa7e6165455e81be8fc7293423786a688fb18d418380030d4229343f1844700060ee423e80250466512255ec02703c647ec2c947e3860e000c31a8a4d08de1f8a55bc0270b1d00960b380251abe0f5a3f1c307156e0f7c4cd823110ba218c013859b0b1e1f8a55bc635000629342238167156e00961a6802523052ade04180030772357c33088b9004e404418f84cf1cc239ca183c843060d2aa633088f294db0fcc7c88fe5202e181c71d4a4d9032189c1a688b89463000c4219122944f11bc20a4a21843e30aa50ac62f1419273e0b385fb03821b0403d904e8987166c6a04083898626ec04186350a2a18049d38c448ea74ca49864083939e1b4c04189cf0c6a145450a85888107286c3a9863701062c5c33e8ac88987130c50d4a1589ae180418ac05506291d4e3a980831a4106fe2cf81be93eb1a9c88b8626939f4e444ddca1b12fb1e845fd8ce09087000c834863d12410d6628a91d325a20d623a9c67d0cea2ef231ac97d15a225f44fa8635139e25f48ef88430ea628844dd86d924b518d64be863515a1222e33e8a4c8c6b273c4be83a50c6a1904001888b027a297c57340838d921bbc041883e939f28544e749f580e60e9245ac8b50649273e4fa897d139d27d64fa8a1580e6477a4fac97d15a225f4584897d0006190431a8ae70db21bbc41f878d250e289a4eacce50cee2e124e7cad1161251a451049bb80062b8431b8c36937326e45c58675172126e633b867d19d926869f98d491b722b8a4ccd03906520d9c1fc498b899e37a42d48026918f231c6c28e0708c6385a4c1c54f036215224bed39123bd24d683486fa91d31e3454748859a761892396c6d70daa301a38bc05500ae08422cecd810421151607481328987267c4428675170d0ec638b8aa286b3434423b426f96722c5459694011639070600e81c10c0107ae6808677171d070693c81670bf61b0435d93c68107202c8798677110901ee0ab854e809f32d433e8b7c8007000c0b3807b03d6013c2fd92790d821aec98b854e809f000c903872d04de07ac13e807b03e2000c041804f02ce)) (q (ReplayFast.packedGroup 6 0x35da15ed29320910aee36786e280cf4a4c0334007859a001a15bd29320c50a96949903884f345fc70742739e7a243484a425ba2f620fc3c685c10de907867fb8fff08ae403a0e2c00911fd0706490867b123d06fe2b4901483133d4c75a413791024b0c8ad8cf0820f176422385351c7d041619192ea814f14942d291b880fb04f495c402582964b72007cc3f178e51a452e400d8dae1b6462340098c6a002401289cf001a01f4041800e80fb003431a8009004a273c28a800e804b00340048635004a01f4041c35923a6158c26b8773282101f6001800d01060094004863502ce029c85e9279020e180400e825100fa0d9c8c2810507e62afa082c31d003a12e4075899880fb49e435393af225e0e8a012c6a5020a18d428a851b00060ee403e9471001a37ac00480830616115449a8589020e0a64128889f225e3c9c7248da31e3a3cbc0228024820b1a9404186350a2a146c00183b900fa51c413e86d30a2600240b388b505e60bbc09a8105217a17ec08381c103be21e45e48251225e366c2d4917f037e04f49698e02820b18d428a80a7801a003e00785ea80fb1a9400686d30c6a146c28a85050012020c1968e850c0215442b1855e804b0ccc452400d810604dc9c8860300060ee40068699004a210c1f98104804b003434c86810012020c9c8807d0006029c35080250542062486a819984621dda0c4cf5505420c849fa402584fa150c1dc805126ae22bc377883f114220f2006c07d001a020c09b8003077218d49c8802510860fcc0cc407d80120034041813700060ee431a93910c06078442183f3038a000c04181370c6a002400681e107e60ee49c888431ed211547f5807d1f0e0b2c32185ed1fb901f60018083026e18d4004800d03c20fcc1dc939110863f8c7f584e10d4e01f41b483670c060c2c1a682bd18323cf47d9802f006609642ed82d1082203ac22486570312188c7f086bd095a208c75a858d225e4e8415d8d5683c3059c01286970d321a8486c8325016e02c417980ef10e23d4c223854f1d6a0eaa012c1670d4e0d9c09c80a72786189c7e784470049029e139834d057a0fe49fa400d810604dc00183b90c6a4e44301800d10860fcc0538199038b1a64082c6a11fc60c2c7e28629125204147c3825906660b3a0cccfe308aa059c35389f51fd60d9c1b49185063a445c22484e101de397c7d98f870426022c07c833d00c21cc425884c1096e514c80f40a7814e1a640018083026e00341f9939110860ee47b48fe30c061a841858fc50c5224a408282d51f0e09641b040a78006020c09b800d07e6002431a939110860ee47b486a706d201f405383590ac63f7489785ed05762c02053c003010604dc00683f3077218d49c888431fc63fac27086a706d2180c0b388e705a203047e78f871cbe084c1a082cb04b6022c07c82a480fb0d9c7f58f692722007c0e291831afe3f8431380bb28a5003604186350006059c006807d222e4f0c0f080a71abd01f600686a100f9029e350800c80fb020c0068367026e18d4001813900fa474c4c580a680fb04dc0418003001200341b3813906d20ee431a939102ce239c1688fcf0c4e22e4a29831f05e601f47a9826f225e23047318af880fb115401b81990ac611cc12888c1113e3cc47998da312023cba006c083026e002431a939100061a9c34c8629056e01f41ac91d30ac6009c41a800d0a9d01f66fd86a70d02000c0b3807d04f23d5401982f328e2239481c407d9bf6000c1dc819900a2015c9ab8563115e01f215bc003010604dc35386990c521a5c00483b90c6a059c196832510ca0bcc15b91d3016a02ec1b580ee856f1a040b382b704f23d4c1c0921f04de504215bcd9f00060ee400e819900a6158c95c807d8a86094444f818517a601f209cc6c50d7e4ea46af41378c6a020c004800302ce04e409b93910d4a1a7c0e98629069a0adc96241d3a62a243c31241398d4a04e20e2c01f0612460c7ee8fb31f0e17b432b82cb166904e6001813901060fcc31a939110860ee428a851b0c0611540e281d2859f0b3c3c141c5a8e23f1418588b51eaa0d3402888af0389074e001813901060fcc31a939110860ee47e285150a36180c22a8f6905aa074a1b0c3330f05074e7e2830b116a0cb41a68d9f038b0d847c341398c6a144c28d800901064e4409c86a50d3e071438b82a11eaa43541348205262a15420e2c69f0d4a059c09b8325065a0bbc17980b703a604d209cc0830c6a002400183b90d4a144c28d85152722059c45a834d05de0bcc0e28dfb0542014402b9357115e04e20e2c1670a36145445a834d0a260cb44328e970182367c95c801d027316a40e2889f04a2061409c8f36838b158c7bc81c486d7009c4c590290cc109e67a9826f02c2366a137c5630a91074e0b388711ea6111c20a8819119106fe5058279200e26a44d58487136100260048635037e347404140a7804e4894554400f8c2a14e433a8b350c6e356a004c1bf03e2020c185863508aa000c0b3800f07720dac1d490bd12c60074018924d095a002407680eb09b20fe472d81d30c0246143f18fe31fc2397c25b80f9014e143a0e9c083001e0dac1d481bf02ce42f40188003001203b407583f912c6007472d86d304dd00260018083037e003c1b583a902ce42f44798031249a12b408e83b903e20fcc4b983671f9e) (q (ReplayFast.packedGroup 6 0x11a4706445b88b63e82327d31d08291926232874720cd18a64638d588c1f416c82386571f7516062c08ff28b0740047cb8609203916066fa845b1ff50ece8aa83b2882743ec73d89ad212601546cd8963017e036c08684128ab30de4875902c8a1f4bf469d905487231b5436b8cd284771b5c87741ad847606b4619407d80fa1aaa14ace7b21f617fc13cc15502ba413a11dc23b052a06b4004917b11fe20f413c8677035a08ec1c88b59167e2d6c6c485210dae28bc0ca939116a62d842e383aa84f32f0c6148c2b28d214844038a58847700240d6839111fe19dc5aa8279052a08ec2b181ad226230ac61293911862171c8bb860e872306b400486fe852b00240d688ff0cea309a0d6c1ad052a2f9436c80090dd620fc3c68b87151e2c1214ac1ad17ca0e44287829506de1b6400485591505143e0d68be50a1e33822acd16d1995143e36c80090dd620fc3c686b116090e460d68cd5035a1b6413c80090dd60e4465f80bd0a1e332c2908aac8a1f056c7768ee717c90e460d6800912a225340f8827903161b643758847101220f4841859f22e62a8c9fc85b707d60fa445d850b22510dde440813d154d0ce67458dc484e7170413990708627463c7e7858301dd0aee33a8b6a853701cc2fd85150c0217549d393e70535096e0ad83cb0c6a431211dce7b12c650220d6c1ad0626002411d83770db21bac41e87ef108a205c12d8bdd17ae0ce45ed425b8bc21b64375883d0fde211440b883f0f1a1b249ad8db9101609f40238677286a0e44943813f194e330c4998cc90b8e10ec12d82ba872329d453d8a7907222a021bbc23b00121b643758845102e0a545ee8bd727222f8c3668ace852b002436c86eb107e1e349ad86fb1b71096e309852705524ccc1328767052908ee00486d90dd620fc12d823b17ae2f845128bda84b7002436c825b25aa2f8212dc0090db21bac41f86c91016096c1bb8cd08823211c40488450f9216d42a9846a86ef1e349ad813d0ff2196c95c864f20ee33620d6c6d904f200243648411035a1bac41f93910bf6180436185d504fa45945ee8bdb17c615641bb90790772438456741ad8ac6387c9c89279035a4052208c3130db2002420885810dd620fc11d8be10a1e2f6a11dc23b0d921fda2c0c27906b3158c1ac441186261b6413c800908221924375883f0fca18a436c8581047519262b192c10db21bac41f87f925aa192231ac37f05e618561ed88b91d39104609e86d900121b24375883f0f1a1fdc20845598a4250b44194339872225c2189c63500121b6433186eb108e202441f87e50d920c4c9c887830ab21bb493e867713aa06545bf833916cd1566300827d145a2f6a189c63500121b6433181f106261bb433a8615196e24b485e8521066615646a488d68ab30dbc9c885588627330c1898cb48ab3156465e463580121b6433186eb107e1c5c3f18634900f02f4698463580121b64375883f0f1a18d45f086ed1b722fec13e8eec8fc71f943c1c13d14be2f6c96e8bdc8e2f198c36c80090b0232ec33a86ec8b031bac41f8673043e32dc2c08cc28c5318a45f0466384f23a0438b80090db21bac4238809107e1fe40ad866321f64c9c95c827d0a3e28b45ef8bdd0b2e47e2331c6d926fa19d430a892d0cc51c5e00486d90dd6211c404827902b61c5c3c192351242065497392bb047a4b0c66c47838db2371a38bc63519760c4c6684649997633447418cd888234d6c5f0437786de0dda13cc279186609e44f7864904f2002436c86eb107e1e345f2935d1b724d6c514827d051a04f450390fb0821192600486d90dd620fc3c68279160a19245c38a8f17c9192613c895300121b64375883f0f1a1c5c670866317ca1924665471784f22c1400486d90dd620fc3c68be50d630a346dc427984f2275c38b86b104f22b7c5e18b55001245ec41f878d17aa065460f46ff95be2f0c37f8c2e8d631ac438bc279001229641df825104823ce2358c279122e002438b8c2f0cc62f0c614917b028e20fc35887778972510a38bcadf17861bfe2e08673051a3afa37dc27d027a43ea37ad0b7004d1b362e386cc8dc7269c78d89e48d9b0aa421d8612897309f430042798d9a002413c83bf04a23ce444f86d90dd620fc3c6860127220efc6f590e109711b36366819500121b64375883f0f1a0efc371827d1a8636e45e68b4105ca3ee2371c3bf0dc600240df46e38d9a09e437190fb0bfe057c0ab8e7b209d1b8e004861511fd1b3613c927f0012198c1df81be8cc7180485e89630532490a2afc2d3114909e600486d90dd620fc3c682790c86157c4f5465b8f1a0dbc71a464380124b2231cd1bb11120a245a0462997ba2f64a2e8bda84f300241df863913d6334413c86288c73002431ac6d925a918a60b78ee48c2b19dc2f5c67516f50dde1bb8bcc8bb3116c6fc455f97c24d7453f45398cfa107c33143918a421b641c8427384fa09ca287c6731a490e462e385590876184c1c88dcc8103143c04086fe8a1f1bfc0c3917f0452223a25ccbe315024d744f644498cea28da223c99516e910465578a1726ba2f92014c0290df50d2e36790f2868f0d1c1a543ab8d9e45e21d2c3a50c710ea636e92cc874718ec403436b8bb6196a173c23105cd0d8608b9288866700c492642d58d921b32168c03d1e310b3e0499064859b04044c642cb8436) (ReplayFast.packedGroup 6 0xf2429592c3279a0fac48c817695f331749728cce918f45ec41f87f918d630b460f93cf2536231a3a9ca6314fa3ac452c44c58da61bac41e90830ea606b45ef84c517851d4e36986eb107e1e7c3a94a3582461ac40d68b2d1d7a06b43588a351517145486f4a358d6206b4091849d1d222cb48758565089e0ee45454a2f85ee2372091c6b102461b4c375883f0ff21e3441e86cb1f7e28bc47f8b41146a474c597848315f250bc1b785e50e192be69c48b5c946b1bac5a088ff108e202441e8797210620fc3c686cb16aa28cc5f6942f06de3e8c02385e5050a1c341cc8b8116f223645ce92c30a562ff490a8343211e4c8a517c1ad224e14bc9508595279e225448f412382461b4c3758847101220fc3fc87e50f1a1ac45998a35145e28cc5a0928716f928d628a90df0359228e17f82a482471b4c375883f0fca2ccc47f812316fa228c5a194691469048e35881ad21be06b4358849d1d221b4c2b88b330a22159422890530246417a55ec5951c39048e04880630dd620fc3f2883d0d6212c436588ff157a2be45f6942f06de011c2f282850e1a048c4fa4abd96862d1c2118abc966719ec47f4b2da24e2c8a593c0bb27252c965ce8ad127112c8e24e8db519fe1b0477e4b13893a14bc93d92ab04664f6a517ca2f16b22d74588c88115ae33c257cca2f151e2d6256bc1f325852a7629793f125421a04645487f8b3e2a72358c2f904fa2c4c3588a2d184d1ac65898bd88823120c9c442f9804a18042088cba804b180420882f90d6219f433a80250c021044001837919a233845c192690b3e3aba012c60108221ac40018a7f19a22f8462f86d706e23d8437589eb107e211c3f287f91012009494d8cc719b2167c9b291e919591ac60d68601082219f46688ad717061ac457191a318bd1ac6300841114fe331ca348be08bdf169443f441196222c4c3398cbf15f21044571890e88231ac45568af916261ac453b8bd9000645ec41f87f90822315c65c929b196d1046001917b107e1e347d1883d21061e7c3698c5706e24db48b88eeb124e3d8409e81490bca17bc14289e325820eac2b18cb7194a218c551859f0a4e10441f391db02ef1c1c0bb4af996262be453b4b1d82960e2c2f7945495f332d45ec814b220a2be258dc5d720a92c5633c8aad800623fa358cb13155a309c36c863d17b24d143584b138cf22c46556863d11fd2ab657c8679043e2bf232ec5e10cb9176e2ed8aac9033177440c461d8dba18720bfc37d02fd2c3e36e91348b3b459c2ce40d381a64b1a585c4591ec520c69ba883087a702541e942d188ce0b42167c2151b7d042e08582ce9613089c6ca4b0385c2392a56ec36f06e22b7243fc52510fd2b8e17b8fa51332007401092b915b21b0c570d2e9254d2b666da93bd094d17c633c92bc898b3ac45ce83df0d0243a2235c6790be24d94284842115b2166c2cf84c5237e11aa56fc4270bf125a65af839516e1248e251802683c318a40dc81e0911f25a44478922837f0f040df4ad586f24a0c1eb4ad386f207640a9817b211604ea568c68125492b261e09014933f43142b645eb933e17ac5c34ac3991219d463a4abf8a4a0eaa3cdc0ed0f352af65a390d716912abe29792b924621f8a188c01d02be0c42556c37b238d18b63738d6f060a425c85480ed0c592aa611b8d94954f0bfc4384a8f82964d6492386ea88931124520411182220cb2207c40f15a5293e60181c9149d2a2e1f98fe51ff6231c8de843b1c752a06561867d162126567ef83d6888f31ec33e8b708577111c4ca82ba94f3378c0044a6d8d222144748834d214a189a4e5c6d713952936827914a84f71b1c13d8f52946f03ac2544a31a28e4ed43364a25892e03ba50bc773119e19b2503ccc119d2121c66e49f5880e4c4493249ef837221ca082c055020927965808af91e022bea388d4290e21275e144886493ab04f420949cf884e3aca4d8c77308ed104e95c84129357165c84e49a9a40e00224d3c7f50d4d10a600f80be883f107c21449a18d964542354c4870d51105620a803493333e9402988a8931b424c0298d7d017e133c06d8bc8931738e43354415a1fa10524a3c947226525ce01a84a51e4525c632d80971d1e47cc01a49538cf628da4a6c6d70daa3512486c8771219251e3608e76926b15e483a89298a4634a248bc6790de51976a14865c921f19e433d8b7a921b3a3c011490193e2090454248f98a2a135a479c0e9060622e2473cd0519de121c67c48df8b2a1a0470e48dd87aa22e41fc48d7a446133a468d37521fa1632464c1dd0a6a12942c848c798560f8c62d416982d211a49af8e1a84130824468489f918e19e433d8b948413082481d845d20651056252841488bf3814813845f2049107e44f841f1a71231e5d2867d1a0d228647c88df11b9107e20f84231a3d227e21084231a19223e33d894690f344cc71c865a90cb1b2ca0b40e3889a4ed48a380ed01c5210e9358668906b167c6a647838b521e0a40cc49b0cdd1fde27c866c8fc72a2c2c647839d4a404a3b3cf4b08be3d2238bced5110d195e32b871708c6119471447179c42119c83345f78d223a442fb88508c93410472286491c511bfe1d290148cc7198c6e246fb8df6181c30490008df73e2c3028f968d9b403c7fb84c11cd5198e7c5845f1f1d196e335866d01323a3a32bd0412076)))) (q (q (ReplayFast.packedGroup 6 0xc360e388ff0ce619e44538d2b1a210c262f0830882f30c1408381d3035a0e342a792b90d8a12b48db85a9123a45ec1e0845511fe4064772883d1d5640243398679114e05e43f783a91a210c2647b88fe860b074c0d683050a9214c40ad815f07822ba415c927f1e810c160ab815f03a606b42a383051a3223bc858803522761c0a182c1d3035a057c0ab8547060a45243ce430582b60f0434b86990a8e178418280330ea60c2418680d7062618e47b8430d82b6057c89786a1264e11546fc8ff71f723dc47e5803f06620c342af43058a8e056c93f815f2162415208dc1950609041e0e9811b0a5e21dc94281ad0726415408393268727046c43b90b12571046e1c986c116ae046a1c9c393098a145499344c5a39e0e4c94285e103a60704363905506da26b49f3813d22f620fc3c683870caa23fa1c9c1d30bc21b141c993a7239e07047a982b90bb6474c26245db973e4702262d3a7239e3d4c75c81950c5a0a742ed43938a621b140e98515278214442578d7b072639ec7a9439383820ae44ae41d38bae214489981d30dce0e4c17f83790d8e008c7a984c50c1a14549d344c58bae074c3738e910d2242e4311439383a63a441c984c5094a1832262c3930dce175c8999339004618321c9ce910936175c34893f122662ce41b5831103d9074e2eb88510d2217dc1a681c110d6357c0e98a6d0d7a1a9c26291ef1b862aa499583bf07e60e4c3668c268c1b394c3738a6c800f41b482e8fa920a23f5c71384e70c1a001a5cac29d240e2e525dfc657243a39125deceff1b312e560ca8d42972712747484b8fa54e1b0c6da4b8b8bae19ac18e829c964b20fc41e87f921062c925c3c4571f592e161e79300918b1ec46b844e98e821ef42ab84e9118a0d7a5bac657278239125b9c46908ba37f2598c2111662083a088d1dd0222021a5b8c0ef239a08ac7084b6b9b56462a574c6bd15d12d867c584e91f252cf6001911496774a2c8c583288bdf2cec59e85c70bdd2d7e17985da96bb4d048aa83d490ff166c43f4b5b8d823adc7a94b31844e26922f7cb2b16322cc42f78b3c96b302fc02a860096ab1dcc6b384ce84f317ec13c8e1e929f12744a74b538fea134a0b4c16920ad2d2672e85fa968f01440d191ac96871fd426b48df8dce237a59fc4831e451866365861896731b9c4288fd110d52cd6241909c966703a40c14b2d9c6626b2256cf2909592c262b6906a95f32e4c37e47798ef22c22574c6c10d8a3b02554c913155228ba20ad2b902be055c747841495cf4a144384ad7a7de3d040af8550951742e426a42d78a620b5a531c069005128964c58e3905fa28943344a55a5424fc46ce92ab1c5a08cc7364a2f8a5e1f8a4d8ca350329210e24e90df2726210c00f8d7c923f07cc8c648df94aa04a486948a38e2a06523cec3790a1d18e62f086388e4f196c33784fb13b11a7674587370c9f044c26b46179362133a226c27d027a3bb2188c0b706210d1607480eb0d390cfe05d815d00b10b5e6b2849b0c9d09d684f8be48493025c98f4153803a076c061c153018507060d68123038202f4124939506ce1a8451786c324d9092609181c1017a0c2c0f885e107e609d428a8519238a18ec3528ecb270e1cdc1a683b9049222bc7358fe91f2a3f2c01b833f0e4d09d609193e70381092605e8f551d9507060d685e10382145412485f70749092609181ad0382145428c86170e2a12f428286a50d3e09241df80871bf23f2c1df85e1053a3dc416993cd05ad09266b287150a32144428a8a6304920d1413a844d0d821b0c99387e90aca41bc829906b1f5618342614617838214548e2863b07e617841dc829d1fd23dc448f828920d10d16334866d0886360445193d51d1d092646f82490f3907060d681c102ce048c1a2861710a21a442218d650d4e4e9c3b783f90d610d160d681230c2e175c42886910d4e4fc43b7834523321e64697820c946b4e9c52c86b08383048c0d681c1274e296409184bd035a1ac438a83df146a2172531c5d710a21a4474888df0886125c6c041c1877206b486f83f30b5228d40e08fe694b3126c2674a359a92296c9fe41c18bc2070447f4a2185e24e1a4fdc1d907b5275e24d80348e2b4ab4360871491bf4f54451883290632ecc41845178a2e442a463c68124bd228e0ec8153041522467a98ef09067359433582ff00691e7633586690886289238ac49d27e21c5423e89fa8ea700cc9dc400583ba4a7478180048d63228c72d44c582be4ae21e9c67b13ad0f262cd8ad70af507260e48cf08733445446f93ce84eb0b049a082750cd509be2b1940304dd048e0d684c50732080409183c91122286c33d8b4087932d5433d8a2087330e641e48123035a1ac41e984c50d22175c9f8863d15d21b2c3ce83e310c6333a262c61702450f261e4812287a70e6409183c90c7647140d686b114c62a2c90a8a7c87931ac452c81ad0792127460f8c2d039234ac61543c98c7a18bc0d68e9115cd0e6635881231786291c0d6863b238a2a2c5e683c917bd052624b866c82170bdc4c988a91032024c05d9029054a41f40854123824628d43588149035a05dc1ef937282ef0bdc40c90e924d20f6435083d28293048c51a84c522f6211c404883d0f2e420c41f878d0da61b2c47f87531f46231c5f6942f06de0e640a482850bca20cc57c8b9d1d62) (ReplayFast.packedGroup 6 0x3e42093c0131e3a049c1038e99031a37140c78ed11f2200544d78f8e831b00547c7818b276e061623a8f90824f004c78e818b01e2093c89c8dc500263c740c582291da2063c9158e98802b004c78e818b04a200540098f1d031603c41038e99024e37140c789311da1049e89c801481cb3f4c3534015802a3e22052c9131da1010e07c877b014500560c580f1002a115423280871b89005672a80131e3a062c00a804301ba2692021c0131e3a01dc26080f900860c2c3bd922e8087004c78e8077098203e402181f10ef6364a021c18b0026093478e4015802a37147c08e550086011626087290f9e1f7c41580a524ee0c2c1878f571f2e3dfc135922106a20c0c7c6864706b9010e7c08dc50e3a2cda00ace5509820114093801b003a01447ab8f950bda010c0c28f81058e02941588729002a03920c2c1851f1611cc7c840438316010a0c2c4c1008a004c78e843507fe0d8c2168f910df61ed46e087bd1f26268c2ab81339ac63b42093c18b024d01de27084df1f2e37047c94013831603c40098dc500ee3b440c688571d31049e078912e80ef004c6e2818b01e201dc7c8410f81e201de904919f1f26010c23a8b5e808703c40434013847a062c0368193221e3a647c88129021e3e4c0218013030a060c46f80eb08a211bc5af4013808601b411e8f91021e3e4c0c98e99221e04a407d818b1f1604cc78383a70026059429d8d951f124e1401f83ff02c238cc0298e5503ea1c0c3dd84c11f1a12c478a8f8e802708d41eb812900da3e249c2818518da0ebc92e86d10ad23c1c5b08f93047a083429d81f1046a3e1c0748f8b043603ec02e806d0026154c0e78b9b07fe00fc11a8f87011a086c07d805d00da09ac1e28441024e1c6c03b8ddd063e1dba093c26b1eae09641ff8f87011a35843db8705085e049c2f385ed0dee18421e2c7bf0f821edc39a8ee9066a12c49968f80802714ec7c583ff007e3e1c10d80fb00ba01b48fa80130f7e1f1c5cd8d490f6e1c8c135842f00ee0a347ab43a780da08f4526413380da08f456d910e808701b411e810f1f26064c74c910f01f6062c36286bf0d8604cc72a8039087e0e9c1bc837b1f0e3e242d380431f162d842a28ae900723e4c10d80fb03ea1c0c7c68f8700723e4c02e83c511a2073e7bf833b039d2346045830114a60c2c7cb80a1068644f2021c1290306244c06e8f0703ea1c0c7c6840b0ee643943128f5714a6010c7bf45a79f1200e40368455270a119485c8f8f0e8e244c7c68e331e0e07c4381443f80da08f40c98e9923b2443a1e2cf891f0e022c02e91f50f821cd419a83431f021a847cb413380da08f408781931d32443c07d805d031604cc1e2917e80273e2c7bf9125130a004c3e09385087d0f161178f07011a08d47c380e900a6024c7c9821b02520de41bd902d02c20ff40f888d117363dfc19d83c5039e32342ba8f8d08163e2c5b093852685073e2d283c5011a073c89b85a697370c0418f83211bba38f2099c6c30d7e04ca5afc5b31f1d2d162d98f9289db07340928ed088c70ab47834133831604cc8874119a18e3c72087cf1d09da3712078ce2d02323e3c06d80d701b23e4c26f85b31e3a043c7e081151b8a39547c08b4508c604647c780f1234e2cda5a2c0d701b2036c08c8f8f1f2616cc78e8fc1168a39525a8c59709152d162608f88966f499c70c4ae992263c1a56dc18b1225118e08c8f8f1f2a118c7c44ad1842a085c7838fd51da12b060d18ed082330464536c69f1f2d28ae10d82191f2626047c344ed8316443c0c991a11d31046651581171e3a086c0868e550226371427681191f023e2402e91130e3a48fc7ca4a4d8316443c0c9884d1d3128ae7168f9293eb02f49c94973841e0b84880490983ba0bdc484453780064f3a0edc1db0a6e4aaa4aec2970532293248ec063012227d2484cd5d1de923de6ef87e90cd923be79e93871bf61a8435293a71ea122ce1e08ae8915714bc4a748a785de0ca2444c1e512e520862928820910f166c9f68ad114911e760e38cf08ecf1b3c4bc86b521751c5e8d981c112411c0e20084bb1e1e4de405146cd89e64e6a34cc6c10d8604ea34bc08f23fd0c16182869708c211746d646979e8611a46d446558ae216a2316c62d173518e60af8f528c5b18b4560929716a118b659b8ac1177517de0918b2115b628ac5a28aca8bb708e47ec455f8a4a169490d44c58ea6129a256c7e50f1a2c7469243bb828609047b2439b80123afa1c9c5571df10c4e1cd83ba861b0a6415b430985320a5c01a43058ece36c215cc8ab0e2e221c459804123da40c20f7c1ef0bf6174c2e8946308f507be903945283a70644779417d80c60244271873482f318e44448be1050e2e0a03dc10702ce002400185d710a23a44348817910d6188c138840b00f60704729407b8a5e4a1403d803482f3041c004869100062144368817902be055c0e0817d12e20bd49a5937c82fb041c0048003038229b20bcc6bd0a9d041e0e981ad0dce0c1495c85e103a606b4083830506124d9c0bc817d03de2d7c6cd41ef83a6041c1828309016e0c34107417d83a6041c0be830d1dfd05f62f081d30ea6041c184817926ce21c418690d482f3074c0d68179020e0c1418485e10aa24d9c188817d0a9e366c36281ef057222c4105417d82f2074c0838305035a16a4484817d1e3e)) (q (ReplayFast.packedGroup 6 0x5474c84b1099a232c72a40cd81e241ec27780151d321d448ad80cd1f023f6c1a490a0819b085400980cc81e73e04066c101048d02962ab80a500ff155c5608f9080af11cc0da808680970d1c00188af1379011627e93e88053255c079920c802b3e5402280151caa00a40f88f89019a1154009803f1f160ffc7c88d171b8a255c41c871906161ef497a8f970d46063c7c0403f88de3e4200ac029008a00547c480cd1d36081c102830b1e3a1a9478382151f2a1a7c7c0808d1f2e040419b82d91616073a014c015008a03c401484cd1d0900a602280291b8a345c7c84029819a39540228f890052012c01f80cd00da011400a851503de37ea025c0cd08aa004c4ab871900623e543de806d008a00542778f89115e230428a81ef0d4612a47cb8b8b11ea1dcc7c5402980da00a40258dd71181012e0228f89019a00a46eb803f9f2a115472a8f570bda145417c8644802b3e240668455005203c47c68015025201fc6e28f9103363e5401f816300a6015c0258e54807f3e24078801500fe371401f8f8d019a115400981f1023239544ab80f30976483208cc0151f2204a40cd919f1f263e3402280cd08de3e2c2718f9501e201fc6e28f890026081c1028f1d1e0e163c07d8575247626dc37d86a3115d00567688f8d002a3e42025cf57118217b471740159f12011406684550026345c2378dc51f16138c00a812704ae3c4472a87c3115e2304860804b2285005602280cd08de3e2c68b8dc500be3e2422a85571f2613cc00a81f10232049601f896c802b0114066846f1f16138c7c48d171b8a00fc7ca809108aa03c403287190f7a258437d89811f0e049478e82cd002904960d585ac80cb3714009807912ae22bc46091431ca9012e102824c808b3e447c780cd08aa004c078824f035606bc0cd8f1d1b8a3b441588f8b1f123e5477981670e321c8438e87b10f1216cc7c981251e0e012c7c088af008a0d9472a8f8700a601947de8f96824b13f46b4823312ea3e32025c0131de61c6c3db87190e82059c01f8f8b042e017408180f11ac20234092817310961b940fa82cb0f963e4c27084db1f2e3e347de90cd08163e1c1c782d10e0a096401a805702b23d5c14f804a85a3100c20286b883eb00fc078832f03ea3e1c2d98f9309fa4e6a0fac0f1067625b40f881f51caa0c7c17642b1849e06bc21a847b01990a7e07884b109823a1472a424f805215a20e9c1af1f6d033601488ac814313fc35340299f2200a47c7853b01e2151c7c480cd0ac6028425881d310ae37120e9c1d3002603fc01f8ef30e361c8c3db87e11dd210ac2198f8b07fa10047c68f9501321dcc42c85ed1f2e3d5c866861b21c9033612784b10199093e0148f8f1f12074c29d8013053e06bc127429f80523e3c7c481d30a76004c0788fb7049f371401f8ef30e361edc774842b1f16100485c8f8c83a703c422b84651f161cac6e240a181423e240148f8f0026158c4fc8a11097e51ac4e640a19f1200a47c7853b0026033422a81d31f160ffc127829f1b8a00fc0508ef2853f158c0788856849f3e240e98f8b0ac603c426084b3097e395474480531d0a3c740f882051e0e093c8978dc4849f08540098d611de61c643a685b31f2646847688555213a26220e9c56308aa3e242a3853b002603c42398dc51f2a03fc01f8ef302ce1c6438d87230e9a1edc3f081d3098212cc72a8f8d1d12014c74290a50816514c3b98f1d03e208140ab857116363c1c6ca920b042a13b20e9c013140210cc42c80090c5e3e5c34889fc819b3e240148f8f0a76004c07880cd1f161cac85c8dc51f1a119401f8ef30966100405040cd9f1200a47c7853b01e2115c1ff856d02b6066c0d581af1d0a3b4478e8dc51caa00fc0e984c10143416438d402981e2028401480cd23c23e0c7c9927b1f22345c9c28cf6819b03347c841cf9f1611c46e240cd8052151c2b1829f049e49ea014cf89014214ec00980f1013213bc28e8f911a2e158c2378dc503de3e547c583ff05a23d5c1588f1528c603340e780570a8e004c0788aa91da2155c7c9899b1f0e0eb437490e5235e00a43aa42b19f22345c6e280130a763e2405080f109de14747ca846f1f160ffc1688f5700ae07bc8f3429f802616a45058f92849f33f4911424d82e63c1a093c7db12ad028625880a11f2206ac0938f1c839f283c50a8a10824f14ec68b8dc51f12049c0c6c4671f29049e07d8127007e004c03a871b0f6e3ba42158f8b07fa1d1a093c03f0026115423780751f161c6c3db8ee8814314544468dc500263e243528f95115e119c4da401380263e4200ac6a31f01004e0098f1d031609440c68dc51f2a00542338f88802b02840f880131e3a00547c78127039e09345459232849b3e5c7ca818d002a3e3c0098f1d0316189c37d8b0d115e1df47c386f706c23e4a0e7c1271caa06346e2803901e600547c780131e3a1a8c27a8f8110a62cdc258920c8143049c72a818d1b8a00e400a8f8f00263c74078845508de3e540b3851301421a8c4ec8f81115e3e1c19a88a50616063e18783171efe2e547ab40a1802a3e3c28a8f891f163e5422a81f1024e39540c68dc5007203cc0098f1d1f2e1bec27588f50f7e1f143e3915910021c8c05180a1166e386425d830b1f0222fc7c69219172a07bc7c3833b053e1a3c3239462831b00547c7818b1276) (q (ReplayFast.packedGroup 6 0x1147c580f91f1101967c98065014a03d407d83391ca9029606284f300523e340228f8b09c6101c0328f89014a1d8438d80151d3201240318091002603c403a8dc515a21ccc19780c9012603bc11991631e0d032607880c509e600a40328d74818b00a47c680451f16138c20380651f1202943ee8f8f0206220a052c7cd00523e3407880a51f1e13cc28e84b10caa122a052c7cd0caa35c2032c45500523e340228f8b09c6018c04880151d32004c0788f8900ca13cc23a8dc51f2a03ec91d801102ce1bec38c8a2b0f960cbc0778233046e3c1c76881f3024901960228f8900523e347c784b3020611547c58f9500ca3c1c1198b870fbe1f743e087cd16ca35c437d857122d101960148f8d1f1e040c00a8e990026358403281f3042a04842598049080e018c04887df0fba1f0439f87b90e0e1d3c12b8b65029e10b41b985c5039a149437085e9213101960148f8d09662e1a022c0291f1a00540098f89008a3e3c081806508aa11cc6e28ef300ef1c8c3f0888280cb13f4225840d002a012e2a78564808b13f4237844b24721592014c0151d323e440258f1d008a39540fc8127133a011472a804b1e3a005474c81f9024e3e240248f910026031425880a51b8a4e14014404580ca13347c7804b1e3a2d1403b8f8b00963c747c880151d3242e4022845508e63c1c6e2865505590116119804480ef012c78e8065099a3e3c2588f8901ca3c1c0468215020a043c0648077013203c419780ef04723e1c1a1833b066a3e5c7c08665063e10a4181410f802a012c072820a820b115c26e806313a5039603b80c904664fa2064c065099a3e3c025818e80ef01942668f8f00963c7427c8b4480cb03240328f8f00963c747c880151d3201dc0728f8b214a42e49d2857108e63c1c1568dc481cb03946e28d9f0192012c00a8d69041503960328f8f09ba3e241ff806300ee03242ca804b1e3a040c00a8e990092120c0098d611de648ec38c87bd0e9a268c3708d691e0e0234090821503e61cf40e6915b0e0241d429283710b9643b2064c04b1e3a01945a28f8e80f3043c76840779f12115422b90b91f1501960258f1d1f222674062404b802a3a647c480491f22004c0328e55009613bc266923310a63e2c22a847500c637147ca8077065e1a7c7cb93150df623d4275894b247603246e280130f821f1c39a872301fa01e47c08105117d01de7c8804b09de019472a84cd10a611549198f8b1f12026400a8e99002603c471582b3239a3e4c5b08f071da2155c09081ab06bd012e7c48f910132004c0788f8f0232371402e80ff1de61c643a6813303363e2c27b840b0ee63e540258ed100ee03bc71589e1042608ac7c98f07267e3e1c26f885b06860cec1f08f970cca07442b884ae80ef03c400980991f223e3c08c819b1f1613dc3b98f9500963b447c48dc51de61c740748f8f1b8a03fc02e80f101ca3e1c1118cb100ee3f6c4c28f7e81cb0d5c072404b833e08a40c3804b2399066e0098f890232371477987230fc21c7407f805d00ca39547c881ef1da2358c0cd8229003a3c1c04681f504423e4c27c90c683eb13747c4809901e21cd419780ef09f63e5c34b83371efe2e1c7c084b1265507be26e8f910266004c7c481191b8a3bcc38c87410e3a03fc02e80f106be3e4c6b48e2b1e0e0cbc046821d0e6904ce00a8e99023a047c099411980ca39547c881b523b9019600a8f911d32019478381f7024e0464045c1b5127501967c48f91002a3a64009819b1da2047c54b8f9300ca022c7c58b6106be155c3a587c723ea03e622c8f94811726747c840659f22066c7688a971f26089400a8e99023e017c0458f890092004c0788f8f024e03e40f881ef09be3e2c27b90b913c21154239832f223601920f7c45709ba073e1af855703571d2c3e391f4833704c46b14163824207cc461915a817f00741c092a7017d04a600a8e99045208bc2318f1c824f3e440938f8f01f2005474c8041013604a47c5847321723e3425b80a30e4a1ec40b1418f968a3c720b1c47321723e347c780131f1213446b885710b523e4c2d985971e3a06d44fc41299f1e005474c804109ba3e2426084570085049e7c780131b8a40bc7c44119802a3a6478381f71b8a004c7c4902f1f1e3e444ce8f8b270a0ffc4ab8f950e321ef45598a6c820304040cf8f90820308a40788254819b005474c81f90082004c768811f019a1cfc0a8853b1f2211d42b240cd802a3a6439480cc81e7005474c90430e864564066c8cb09763e22052c4b1090613340808f891caa1ca48ac808b01ea1d140668f0712ee0292066c0151d3214140098121059e3cec0b98ed1034624ea052c0a50466161c85140a59f16018c00a8e99002603c47c98b61043602943998daf065e3b44117907a818b13bc07880c502323712062c0cd1f1613bc00a8e99002603c403681270e321c7c3de876501e607c40fc8e55018201ac06280210b0e4e142548f9309d23b441179237259e41ec17b894281e7004c7c48f9511ea3e5c3518a2b01e5049e07d80151d3200ec03680130251033600a8e990026049c6e2803b01f603343b1871d02534e1403a40cd9f16049c6e280fb002a3a6401d8f0703e613bc2828483002603c428e845500ea0ab47c487190e3a3cec3de8741019a05cc8fa8ed1046e2d82093c4ef01e2046623a851c8203) (ReplayFast.packedGroup 6 0x3fc154802881ff06b461a40f9835a2c1a07bca51159a2aec1478ae481e706b41dc862d11c633a2078c49d128e3dcc6e7866d1112078c34a8e390fea3bea022c587004d001e022912701e2001c07b80bd017603cc2c28e7e81ef4ecc00340f38b221b1475d90fc808b12540038587093a026407986a106ce3f3c11c8661277e0f6409c83b9069a06b43b98013008a339a079c0f30932001c2c3809901ee4354184803501764d5c96284d705de145428c87f50d3e1b3433093bf027215941dc86fe81ef0cb419280bb05e600d2079c00709321254017801d13360af2003d3751646009c00386a5099d001e267858b0a6a4dd4a3280f1017600d4782858f056e25ec1928269052e02d436286bd24f611f459185150a221a7c9e085651d164e5c5ba8069000e0e9465481ad274620d41c9860e81e311f42698bff114e1fd2073c91107b5039622f8b73204611846ff40cd81ea03dc79540cb8ba236d414b8299207a129401a40c98a462c92062c61f17c902a629781db153a4a1474740a5838e0f7c9df40a380a604ac102816081170aa4009407f8d9619ec84e40798a460dda03bc0bd12e63cf203ac0fd25ee00f442f406d816e0ca202bc1811292313c2c6404d9f4e09d2025c1ad077200fe67391b3007d012627f84f508ed004600880458e92160a01fce571fd100ee8d98f2c80273e4401f84550022371401d80291f1a004c2378f8f009a3e2201fc03b007e112c206801500963e4201fcf890022371401d80291f1a004c27884fd1f1e3e4c2328ef319521c642cb88c480233e4401d80111e3a03c402b403b80223c740808f8b00223c740788ed1007600fc2ab8f931f2206d42d681f123ba004478e8e550116049a01fc03b007e005474c8ed1023e00a47c68f8b080e138c03180111e3a02440248257008a1d0c3e6915924ca12342b8864700da3e4c2ba8f0700ea07c41018e550082028c07b80a90e0a3e04185825905c642447bf407580223c74113845503d2007497f8f9080db3b4401f80450e8645643a7806d00ea07c403c80771e0d01e60f880111e3a005474c80950406370472a8f81008203dc051407780223c7411680f11cda3dfc00a8e99023e004c81b91fd0786464c7c3406d9f1600a47c6840709c63b4401f8049088a01143a187cd091a171c932825708aa00ec00a8e99023e018c04880f11ac23e5c305864b0e6e3d5c023870504be01b42bb8f0680eb004478e822d01e2094a036c06300523e3404880151d32047c20380470e0a004478e822d01e2094c00a8e99008e44848ac80111e3a004c0f88203029e395414180a880cb0f44913404580523e347c58ed1007e012412b8455080e138c01d80151d32047c0318091002603c40ba835f02e63bdc1c68f931e0e3e1c39b8f57008e011424687cf0e0e09741fd8f7e808b03c404a8fbd00520112024c0151d32047c0148f8d080e138c00980f10f7e1f0c3e690c1091a05d41af81731dee0e347c98f071f0e02547de804587f64e0a01dced11f1600a47c680151d32004c6e2803b008a4e140248256808b371401f8ed11f16004478e85571f2608b402292230cc5011600a8e99007600a47c68f8b09c6004c0228f8f01fe469c03a404d9de603fc03b4045802235ac78e403f802a3a64768811f00523e347c584e300223c74009803f1f1e3e2425d8e55008a4e140e78d6b1f2501263e187c721821c8c7638dae808b004478e804d216a3e4201fc0291f1a12cc7c44011808a2d7c022821b00523e3400a8e9900263e2402480111f2200fc22a847508de37147c580fb00ea1c740be403f807e14ec456403f802a3a647c48049008a00a47c6801300ca3c1c09081f30aea00fc0a840659f1200a47c680151d32004c036822f1a123b4408f80651caa01fc00a8e99023e017c258801100523e347c48401008a139410d80910026451439987cd16a101b67c8806d00f2159203fc0fb067101e600a8d030a9d01b604a8f91008a08f4014801500f201b495c854f0d8208446d0869f1bc219a40d68ea480f33e246e2818d014901b67c88f8900523e34009806d0a223a2c72a84bb019a068c4fb406d805203c428e8e8b09a900fe1da80e6802303c4008803f1b8a06140368c171f1501b6022855700fe01e47c8403f8196005474c8f89009200a47c6804509ca004c036845500ea1c6401f80c51f1501b67c4818d00da3e4419780151f12011411e80f101ca3e2c2788747005a03bc06481bb135a159a072c013002a3a6402480cb00ea1c640148f8d09ca10d4062d23b09d23b440628f810d461bec7ca40c980523e34117876d025100460658f8900223714064818d1951032600a8e991f1201240148f8d008a1394009845500ea1c643de91f5007e3e2a008c0111da203147c080c91efe0cf43518f968193004476880c51f020cbc7c480291f1a005474c80970d463e5c1a18f87046a20bc7c58f911b42395425d8f951196492447a40c581e20cd419883371f0e3dfc7cb809722d500460148f8d1f12005474c8045208600446e280f31caa3a2c00a8e99023e00a47c684e50026115423881cf1f150046860871f01963e2400980111f2902960148f8d008a139400a8e99002603c402e803b01f601d438c87bd0f622a6c19780ef09ea13c47cb8f8b080e095c4b085970d0a1242032c4bb048901167c880651f26))))) (q (q (q (ReplayFast.packedGroup 6 0x224900419b8112066a187c08923c90c0e04488f085db022439c42e38112270a16cc0891be50b4e044912a85a3022484442cf81121eb2166c0890e61005e04480168597022439d40d18112034215ec0890e0d0ace04491608563022489f41bb97a606ec4f842ad9fee17647ff42a9920207860f08bf51d19022e0458ce6854b41f44cd42a18eb64a6a14fc67b1f4d0a561468afe83f31bac41f878d05060e2c4ea81f885071bac41f878d22e229aca348c8283f30024375883f0f1a45c464b834b18f1010610d81f90082465a13ac5691d4d022e625808b165509ce80c86091ff909b617b8889254d09ae33d8e4684bf0a6c477425d827a01da12cc07927ce2014940425781a61542105cea51f3e339a07dccf70b5241ac82e800911cd033607d80cd1c9d02462d0868b1ae5023e11f85a30b6d023640f80f8811309644ac808f12a2002412e894504be20fc3cf87f9041625640d68257113a02240468091032a0de483f89330c02494c14b8299127a43f46e1425f92b200248bd425da0e24b2c930408f84ae22744ac808d011e481c4a280d517ea236447590f512320de44849269127a0f7c2cd853684af095c475808f011a096487a8919000e24f44ac8d2b126d096613e88eb0c02251414688b684af25640f882f904fa096441f88eb12b228b412b425992b207c449586c90f1a43cc4a8895905f209f449588eb1b72245400192070de2251212bd17b00062452127c6cb122d08ce19990bc845b08346ca822d145d082e48c8eeb11d5035609181ad0382063c06a820b04662fd406a818f049e0e8c5bc424f8b2a048c5438b8d238908ce5fa81c116f6048c06a818f038206b4105cb5704164c9a10fc2f719fe2e3c0cc866c84171b04299852f0a62082c56c83110069063e0c780d581aa44c40e08bf5229e20fc10f8b7b04ae2df210fc7f9038206b409186c9043e32d461385210e2608cc62b904b0bce178c7238bd8846724241278cb8843f19e412b92bd17b5063e8a7883d210603540e08bf5043e2dec613818f25ca315a0c7c123035a08cc41f87f9107a0354740824f185a063c4f4424f9a56093c83b418f824606b411987ef0f2e03540b78a9917be063c1ef88c721d1087e33c821f01ab44c40e080d5196d08ce5ab823284af1b5c94a945c849f071c2418b8e8193242465c859b01921b0c5dc424da2f6211c404859f26ca20f43f78c09279e0d0c1d4818d1ebe091e21b87d0848b178414e423588861fd2119c52f1192370c94290288453082c1504223a33a0cb201dc3f3007508861dc8ce71cc62c640458c3c841700cc2ef82f5041508760fa803481f703ec6ed4217a6a20a8210accc119d2281c95942138132275a105c66b264219ba0b3c1670132025c04a8e3712364022103c5bf0c660f4a0fac26d04d64ba486a41ef978e052c52e41e9949e2f3a0f0c9c1048228ca0edc7951e8d039e0ee80e683a3076440c8e8f054a066433541cf923e226a0e6d455027a3bb413e8f5c8357001c596841301f226345018d8a8347166c5dc419f893a39fc950419b8dae1bac4238809256a30242cf908f0d1a1a2c4e985b4831f1b641cb40cb9f5e032a07cc0f9119901d61698074831b1b5c8c4418786fa39420c2c4f912450606899898a825b04b46eb417d9cf620b20bac231170905ce34d8d6c82c3025c55341518d96273a0a7c1e1041104e641891d0826719cc1394129a8d231a2093c00322f504466fd81e8810b0214088412580d2441a03cc7e50ff201e2090c367114d032e0658de2810f4edc327808682334cc414a856c821f1a449cf410587820eca080cc9313be05bc61140f3826a1a9a062cc13181603145fc40d38ac6034c4f840f18b822682012c4b10049034e06989a90ac603c44f5862f00f627b2078c0d31352000c2b1812313d5034e069860104fa17ec360917b107e1e342b1854f1c862722069c56313d6158c06981c10da6278c33c94591391034e2b1917b107e1e3406980f123a603cc4e48b2d01f22cbc08092b9027a4db496489dc8203120c505917b107e1fe447f85790ce6284a07cc0070de903ce078851501a645ec41f856300f64f9c0ca89c91eee271c75089be81e3034c8bd856301e201ec41f89c901e603e43ab89fe81f30de441f86730c3220f4841883f103a348c4fe40f3939218644fe8ea113b503c68bd883f101e0be413e90710c3227fa069d17b0ac6034c8e98b130906279c41f87f920ee27a2069d17b0ac6034a06cc619107d034e41f861913c5031644c8be4815f01a40d6404586f22652014cbf9018a304a003c00701a603c4014801f06f24e3c02280d301e2007c003802906f223cc9c79127015e040445184cf09aa1454288869f0fea2d6403489431ade036446b80f881b330e42c28565074a40aa069c49d01a611f446b40298202001c4519127035a03c40578029099e135434f86a50ed62d6402a80d910e617dc67140d99ade03ca014c0f10042007c0d68007020228240139225271e0db436180291a5a2034873862d070a2f9a057c0d901ae02bc5a14029a72200a42ff41018a5e152495c810100a6057447c856c8203449c297889501e3001c45180f11b1503fe37d938081e3009c893849d092a1264912899b20520f5a069d127093a03c470e847d05fe1a7c0698e3881f34a847714029835a37ac07c83b919ce) (ReplayFast.packedGroup 6 0x32cc5eb811318a9082e6598127107a420c0018201220e0f7c6528caf265e0e6465541df85ee097a0e6c53d039905b6291859b23f105a61b38a208263056c2ce412987ae0f5451a81d50469044e7628af6821b2fd465641058252299207fc49f271103ee95183dc81d7481c00940e1844a155c15940dba1c63f446e540cd86fe36f2045c003100d019e2b58ac880cb417c83585751e25012e36481ad024e210440680490c0209f40208013024e20f4841800927221b4c025878518c2318c33a8c1d10f5012e093825b107d012613a804127222f9c36780490972391a024cc9319420ec201fc1270c0220fc13e878d101608ec00491710716327433a83308027258c00993910581004e02083b9035a4e441f9803f0dd20e0c0098ce707e646cc01f8fe9119e181c7f5404592c601140748239046e2aac02581ad27220afc024404ba722011406e804b23e200c485e404b808a0d14673896301d20afc11c8237155603fc1dc8049876e1aec2fd4045955601044b190f70b52447c2d8922301da13f42808d3503220afc2fd86c10d761f8c91b83b7009500ee480803a808301042d48007008a038402085a9000e4abc02281850b22079402486c30d762574300404983ca17f493c8308808b4abc5638e7e808317ec01386c10d861aec2e985cf079601041eb83d505de012403290bd03ca077c5e58045026a019c300832116860882032c0490d8601041ea82ef0b9e174c35d86c117960194033c1ad008a0c34300406592c64c3c673844f00ce0adc1db8ea50772022c6078cb280931b0c02083d7079605b2020c10d20fa03ac06d83df0d860f2c36080270b16019427a84ff009201cc12980411d4a32cc0b4870b0aca074c2a740418d02033400193ab0aca18040be8040819b15b459e8ea512023d32024d07d0c0213fc27a80db01da173c2e986bb266a11ec02491ab03722d1a032c6c1004e162c086907d071a03ac06d80ed07be1b0c1e585cf0d76258c1858065169213c426790bd0d4e180413e8b6b230a04c40ec812b020a094c70f803d01f6000c61d8d4924e6033207dcce71d4a0852032c6c10b1641f406d89630a061a94289851100e622d403286010d860f2c39b80fa821b1b0c1e585cf0d761b0401389631d3e43742c582771f9e1a9c10583ef00d2269c09a810d02260cb4194806501f708cc72280fa841706b410542779d3e0f2c06b83f1015e082e83c820a84eb330433a8ce884b71b245f28bc5101508ee5e28be484670de414b85650ada2d6c19c825b065d08262cf8a68837b049c41e908302f72a8c5ee413b8782059413a411d800e03e401384930cc216aa072c3691e41033674a8a8280831a8493c829705324d8402088b51ea640b418490c525f605ec09d835505ce0eb2020c681071a0a5c185936100820f0c1bc81bd0a7649e45ad85a906124bec1e0811d02f605545318355119e062c13c817d02761364349862109ea1cdc45a947105ce364415c8af70bde0c14072816900062c1416784c3019a08ec76d82d11f0906f602083c1037a22d4903820927224722104c041078206f4903869f09f613fc10484ff08f606e402442098aca082407d41bda6c21a7c1bc90bd02f6298c562862109f61cdc2698565064218540de4041a6c20a5c14c827d06160f040c582330a7609e493c8b5b02fa16a460d8737205a0c2486288b528e204740bd813b0d3e09dc9a0941b23220edc15c86d115ee0c140b48b071a92130c001878500822bba119c68104fa08cc0938003107a420c3698281173a0a0a140c0031a9235ca119cbe7150a00f4340827d02960e2c3c5908327223a9492a4191853608ca0b6c1d92179013e147829e807b2bec0278cc5199a00f41a8816d0ba22df41a48cc9182220fc592878d0d6e326c5ed404f999a00f45be83491992013c62c8afb182220fc3c68bd517b5013e666803d06a2001c0278171935223fa0b6ca3b007b0d84666834919922bec31b93cf07be35cc9ef868121d231641f383e31d5230444238809108a1dd4341868d01220c2c36d892f1986476c86d810305b20b8c15887d30e3a1d141af845502da27cc21e918705ba09f401e89970c02064466389cb050214a415e416d999a2bec608883d0fde211440b863707ea0cd4359852902da05c415388e107590d7e6668cc306923324653856526ca093421d8cb5198a123c24e8b5520890d761ae835e86c3167c661435f86be0354666435f869233242df835f199619cc5218ccc86bf33341a48cc90b7e178436a862f06a2049c3af883f107a32d43c6908306be31648b88bda86bf0d246649107000e0f7c9978cc486bb0a345ed4351998e0d365be867b069233245228afa86930d346658ccd06a208045be8bf506910d4662c8bdb199a0d247628afa869b191c5ed834d2722331c2e08347073633321a6c67306934e446634347851a2bea19ed0bb0d6e4182045c3b9011501066cb896708760104738433b9f36116c6e943398a62475a19ac6d70ac10c5e9c8833518a60c5a19ac33527220ce418b84bd07de0fc47488691026a0614353899b0f32001218bc007062d0ce60039391062e0fbc1f881dd0236481219ac0072722049c41f87e5066a2fd46568cbb0a72331a19acb7b16fa2dfc3d18b78866331d45478a66865f472c1844317853a0be2188cb6916ee108c3898b6e8113)) (q (ReplayFast.packedGroup 6 0xee58991e900a6015c00380a30075016e120805b14c1028e3bc8aae80af347496888a301a64ae4589805323d2015c47c80a3145e06b41df91b307e603a476e8c35023604040b78fb31a9a0b945d7403b835a0efc01d40538a2a014a041cc0b154a0eec649405389ae03cc8ee890b0106014c26b80bb099e39ec9f380f3165a036c2eb810f03d9036e8ee80da8107014c26b80b5017639ec26793e701e64ae42978de9092a346401a8a63078204bc0bf40758a5e1dcc9fd927a80a701d443b8de9257223e4029902d01e6437c29780a3145e44640ab850f0105036e868847a80eb03cc03a91dd11f101d603a847b21a2474a03ac4cf093603cc26b91dd1cf601d42a4854f00a6079a03ac0f309ae47740aa80f309ae39ec03a80551b3609a4459407589ae1b0406d866b1cf6133c24d8231092e191c2ff819301e6115432384d723ba036c12882a907821a8403a41938d8217fc12b86bd01e6135c8ee8e7b08aa145c9d38d9b240609ec1e082b516e201d40bc8e93032636da03acf251e2e368c03a8f2681b70a042a785330d7a133c73d849701e609c46cd8c490506036c1e08e0881b70c0459980da850701a4871427184e222ca140c4cf1cf6135c24d80f323ba014c140854903cf2c6c0f3847a8503135c07991dd02ab151c24040f38ac63a0470f81550a92057435e86c10d8a0d6489988910a2a135c267828105f6199417a9119252203ca140c3590a2a158c428861684631b1467a902c83cf11bc2a6412f8a5e43dc1188d95025e079a0c1c84d030614cc2a74265a292441c17b81251f7a1fda112c081029b481c0d6408181aa003e6688c2f0db2004c377883d0fde20fc3fc8221001e06b404089eb02b6053410dd2b900ed05362cb852520ee43fc2418e9119bd02060c583bf0ada0202007c01305060534110800e829b062c0d681f1007a25046178be106de4a3452f883f107a05040a6878d0f3e1f943cb821b0502248462f93eb10ba421c9a7834104ca1654112829685034a344238809107e06b414a8b830a7232ec38a92c300ed086e9468847101220f4841883f0ff230bc52f813d128207c4364823d04364f2403b82811015086e946883d0f2e20fc3f2879f0f1a30bc52f814d02820dbc4a081ad1242317c9f5885d210e4d3c1a082650b2a086c14bc681052e0aac2d28417061d0a5e323807705d2387429c8cba852b1f940d6890900ee501403c8cba85072f844f5882500790a062cd912d0b363ac45ce93cd25864d941f583e91176143416c80d10fa644dc8ad92990af6192c295848c84eb001c64741f3a80e4b0c94c81f31529032e7d78b23019508c64cd82310b19098e0829394846b45cc96b945c8357041445440778356337403b81ad240e33620d5ccdd01aa01de13180770cee09d203bc26319ba06ac141828100ee325414d823480ef0a045c082630c8e3374093883f0f1a0a548b8827d0c0201da14ac28104c633740d58c0d05362fc433a8a1a85072e040d582630c8e33741e1837904ea19cc11a811d044702f4090837922922ffc5a99387044607541f889c48503098c323864319b9098e1318b8119ba336c9038bf519b109d65568cdc84c7098c66c81ab04ea098c1408cdb010b02f447c81691bce04c42b680bd02d2379c09888f926ce004c56b939f0446021435186568503337458a8cb884eb098c66e8003024e06ac13a893f19b2336c62e803d03be3c04064427786f2047484a427584c62f7c0d58cdd024e20fc3c686c922e245d413e813d1dda202c66c86791971098e66e8127107e1e34300827d04be2f7c8b88c5c80ef33740d580091aa245ec9b68bf7107e04f413e879f00ee0d2c68a41db8cf226840ed824e84bf481c020425b86f201a41ea83d705fa075407742598846004a0d5d22d17be33740d5920719b209645fa8127170220fc3c68ccf04b6317414a917084b709640fcd24b220d06ae5ef8a7d28d200f40d68cdb0012049c41f880b069619cc65c8cd9011a4e44300839104fa07e2046c041011a06ac209815d1b1509661108123189908ee53c875921f508e60919251024d08de30085150bf64e442e8831509ad08d6323800911fe19d45cc8c7900823452119c953151908861c6812319a229fc5f08987007a420452f883f108e04f43fc8809039e4ae466c42158bbe00bc17f837f019a367497441ef884e26820f5c1ef187d06be0d781b51d16098a0e6c52f1b8504362cd8258820f04f43574105816202dc883837900d24a9c9de81d91d1d004e659810d0026041c65680090d920414093883f00e61e3440589b90962073433b88db272207ac0cd8ca8839b32b45f28b91151251a457b8cf3050e390c2094105996604340d640139966041c656810d0d92004c0208127107e1e3440581cd0cea04143008c6726922fa2082c29b020a082e989817d0ad904165eb8cb3024e20fc3c6810514ea3ec465341cd80822f946388113897245c2083c10d19661b240d68127107a211c42090831012044c258880d1e7e19cc4b58107151232a4431859f15464ad404785b511760d0c12182cc820f06b45f284b1024e20fc3f2878d101e002405e810719e64ffc0e68d30820f25ac00481071952066c6804113996604340d68127107e17843648ceb101504369038cad196603549038cb30d92049c420810d101a32b433c8b790416) (q (ReplayFast.packedGroup 6 0x3409d803c81db0574076800d00be0704093883f0f1a203c001907122e240d464e8385000e1adc03b81c106f2049c55080ed001a017c0e08127107e1f943c6800310fe0404693415d81da003402f81c1024e20fc42086c9051a0574339880c82bb2c7c2568a288277070409380ed00be0a3441f84ad143d03b668e80a2815f37a415b8495015d01e602f86e30275017e03c816d0382028c476805f093a001c0458e91164e02262ac90fd25564a8452a819f246e43dc35d80ed17960eda02fc1c102da01e40518077024e211c404883d0fde420c41f87f9000635240a38b9d07be0d0c883805f0bae3a4459284830a4a07a42be405f80ee2e746a484b10e5a057496193cd211e040c044805f00c6158447d408b85ea373a03cc0a302da02f40e08127107e379c042803d011601e428f819f00ed021605185e1010905b60e08be50ce62ab20a4ce390291057603b8be31ebe014a0a3c127107a420c0018b3d220625fc340814682a7162c03b40d99b2a01da054c6d7157d028e5fa8b410146048c093883f0f1a02a48dd917081532fd40a98b668147028c0ae80d901aa028c3fc80a90a2a003409388471012437c03b816d007902a65fa864701aa000c0a9801302fa234c1888b6d015201dc1268b6e82fb2fd45a085e101461e340bc917081b303545fa812701b22dea0a9c5e102a603545fa896f02fa05fc03b8679024e211c40480070466223c3fd8b9682ff0784093884710124b0a0bec96f02fe01dc06a914902fa000c48793cd12fe14141ef8a3482ff228c487417d82fa03520adc83d0fde420c41f87f918de16940c783432205054e0a9834d02b605fc12282f90c8e0034012800717ea004c0918127107a1fbc841883f0ff2000c03b93fd220635cc1a18b7f031f14941d490ff048e41d20bfc15b024605f6093883f02bb1b243d0880a82b7056c0a985e101aa2fd4001812706f223fc44f88a300ee0f1c5d1415b82b6459c06a819525720de42d4918102ba26b409483ef0fea4e9c4388161005e177c7918879092e02cc2ce415d81aa049c420807706f22fd4364880d0cf20f1c5cb415382a62fd451994691681054e25e80d5032a049c423880902ba05f403b81dd02a6232406680351e0608f495a805282fb03541bc81a3024d057606a8127107e1fe43f284bd0e2a01dc88880130a2a4e9c52c86b107e205740668035030e2b4c360824b144905760e381d907a22cfc92941578cf22b7a0aad17d024d05365f08c2f1976222c5c14147957a01da0a2d09d23622922099c6cf109d046e0038076823333c401e405b866e0d0416d40578c5611e4009405399ae2f7402d801302320894093883f101e1e340298cb705f209f41c286b5273233441a5920719a9014e5ee805319a2015c66b8bdd00b6046c1128003024e20fc7bb8b7f0f1a203c838917119aa316c883807d08fd014e08d8cd700a605f44f3412f964a01da08dcbdd023229ec0418cd68233016c0978cd70266046c41f881d0f3e1e34407805b00262f7449c863b14b604645bf4133996e335c02d82250006046c4238809108a1f2441f87d5101e004c099846b19a104ce02d8072825f01cc668411b80b6335c079c1270449028e41f812701a9016e0798cd700b633440518bdd1272296c8bd8b7f107e203c3c6879f103a17c465b81198266335408781df18b5043e8b8917504fa0972079ccd700b633440518bdd14f6048c093883f0f1a1f94079800d007a040658e88fe81e7335c02d8cd10246049c41f878d101e2f740518cb705f219e413e85f280b7016c57e4083a8d200f202dc05b16fe335c5ee860104fa097c9d8405b99ae020c2e8805a81072f741438cd719aa19dc931405b80b617ec668405b8146483c4078e0b00b6334a029c05301063342029c0f300a624e483f40f3a7220e445ee803d028e1dda041cbdd19ae014c0c5893917ea03545bf8127107e1e340418cd500ae40d48b8813d18b60bdc0828b310651020e66b80d5024e20fc4078003010641c2051c003031d020e02b8bdc80b72f7466b878d051a45c462d880f0c7a41c47bb8cd504022dfa029ca7b00a600f40a2928d107e1e343f285410d6e0e1c5ee405394f6014c112800317ba050c355827d05f204646688057851a2bf2029ca7b001a0be40298123035a481c668405384fa049c41f878d11aa2f7201dcab114dd0036029805b029a014c02d818f001a043c01d80f300ee04043778057107d016e07989f100a6043c051803b00ee474c2418083266e016c539410f821e39ec83f410f8076028c0298e810b5204041f9810e82030404752410f877e1c5c7f34101831e1e4a051c03b0146040428b8e7b00a6153c4d686c10a66043c6cd811b017a065435880cd033220ca08dce7b0422424c35882ff0e4d043e28b8e8101724b6c10781d504a904060518e7b0076055c0af810115ae18e401a88f9017a065424d8a591d1e289a080c15f1cf6014c019810121260bfc0e880cc820302f410280cd0329028e01d85a900ee014c73d80a31d4a040408785631c3e057413785490c6a147c6c584830af21ffc08d8787106d046e10a8d2c821f0efc48082511e6d040602980eb046d036e1108c2e8147014c0c78e7b007601dc8e98483035a0854903826f04423a3499b8c4680af1fe486d8505099e120c2bc90750d6e301454f8f611419) (ReplayFast.packedGroup 6 0x343c2438d4680d709dc0d6405d80d60204093883f006e1b2402e806b137600dc62f8081024e20fc3cf878d006e043c5f0406b937634740d68127107e00dc364805d99c243cc65d400180f601d4000805d0196010202ec07b000201d402080770b36493c9a9400ba51a211c404883f0ff21f94588400180ea002c08d859b0016000403a83c3251a4f3442e80cf107e211c28284e107be0d0c3fc88092586040c10c84cf090602642bc857d0a5a072c89b80d11362224a005c07b00ea4c1c000807b1432288c33e817080031b4c03d86c914360004300827d00160894093883f108e1e343fc805d101251a4a21838515021adc03583c900ed01ae03d860104fa0894001807c801701ec000860104fa286c364800b00d645ec41f808f150201f402e408f80d645ec41f80010d9251a402e406b935201ea02ec40f1571002e03d89a900ee166c50d8001114201ec88689b304f22a04a348ace800307c403d8001046e004a000c07b03e2028c8bd8847101220f484188450f9220fc3fc87e5096201d41e1803717fa023c0358007071a01dc9e6897f173a14341a183ed0f521e9c3d587b90e9e034409b805d0002002c031843108d9028e001806a80f700dc5804075806e01d45804079a2e209f411d4075959e01d403c807b0146194453c40a3a2f6021e41f878d022501ee5678a1d28d22bb203ccacf00ea26a4300917b04fa20fc42386ab00fa1e343fc880900ee45c450e81cf15dd01d614d860104fa2b3c03a917b107e1e348b88aeb0da61bb433a920715e501d6300827d159e000c56e86d3120901ae11b8224806f0354093883f0c3200da02fd2fd163500de01b80a300ea017c09182f90006049c13e883f101e41c465b81f9197d017e02f8075006e01ec06a805300d632f41bc925f039a1a0c043407580be00dc051807900f601ac4968cb7197a45ec41e90830b3e497c43d8681197e4e7c04380750829021e4938077049a066a03cc123006e0be413e800318ae2fdc5ec406b8006035202fc0d50006049c41f880f00be09f483887e50f1a00dc051803d02ae2f6465f810122e201e453b4061921201da02fc00311fe00dc33c8061014600dc09382f900be19cc33c806b01460d7465f80798192315a035cb1712122baa02fc0a3006e463c09388410d9201dc5568ed900be1b2409388411db200dc62b803700c32f6400180370bc23b144f2405f8ce6028c17c812706f206ac2cd8bb91a1500de0e08127107e1f94076801300c200dc003813a806f028c03080370382017c9ec80bd00d5017e030805f0382049c41f80a300f23b2c9c3827d05de041c81a4079814601840e09149006e017c093883f00f209f481a813d135a4ae42a790930a6602ec10e4079814601840e08379229203b4001832d064a02ec05a82f31ea602142a481d3133e004c71992fd03622d54156406b86f245249ec80bb016a0c7c1ed88b900d6340c267854f015e1852035c379128622e43fa406180a60704093883f0fca03b40099319006e017c3c680030bc223fc01e8061027a45d48828af080c34ae402f81c1024e20fc3c6883d00ee01848b8806b015217948a9406b80c2070402f8127107e1e348b8828d006e190c594406180be0184146803715e619cc55681c080c307040018127107e00dc03b80ed0026203c258907102b6324201bc0a30382178402f80371bf6049c41f800304fa40d409e8079010e1d4c076801300c222ac34e85650c91018605185e1006e01dc0308321063a3d5402885e1006e03b43a9806b01da004c0e080030cb24f32030c0ed0026028c0e085e100be00dc093883f000609f481a813d1ece01e43c691710ea6108c21284190c8e211c40487f90962214451883850d6e0dd41b9814f01d2035c99a8737067619645df8061047216d42b682bd0b32062c3e7848d02c615fa0a7c8510ea628c4938814f258a0ca49cf80b51c71053e00990a706ce1fd4314408786f2001c17b8ae0810b39ec6cd407982d21aba01bc0a3006e021403c80bd27b23b2a042c037078203b40098085165a021c035856d0b0101ae22790b91d2100de051806b064a028c0e08003024e20fc02f80ed006e0214035814f05ea133c124849b065a431405d8d9a829f09243fc878d029e0bd4a04815d0906127424d8077218a2cbc6cd857f0af20cfc0e3887f037206ba0aec249029e0bd47488b550026135405d8e8b1ea6260c156414f8492004c40c832710a228c405d8e8b099a3c8c1568533130501ae35280a300d6369c428406b838203b4009800316aa053a01bc0ed0382028c01b836917d601ac045d14904020bdc0928265103228c4044c4970d261444281406b81da004c0e08127107e1f94051813b093a022c4a38e91011202ec5ff403781da017c0e08127107a000c25880a30d923b2c124899300d605742b890eb093a022c044929f0da6159400e80370dda3dec829905f129e0a142f2891d0a3e0dd4386415d81da004c02f80a313260704093883f0fca1e340018077222205b48b8815d1ee23dec576934113dd05b60e08127107e1f94076801300ee44441a3805e80d73b2c7488691093a1a9c035832c827701dc07fd111007903b6076805f0382049c41f878d0a2a04ec86f83850d6e01dc093883f0ff203fa0aec077024e20f4841883f0ff21e345ce83850d021adc208866c8277)))) (q (q (ReplayFast.packedGroup 6 0x2d740128d79076e2b5497881a11b19009600d808106f2002c00180090056177c5ae85dd0d820a748a480010026190401292f3005a3a3c438818700cd009601280090006006c0408127107e1fe41bc80370cda0f6c24181c703ba01dc3c9857c8057000c004801b010245241bc800b0056007c00e8b5d00761a0434a8693167a096c1ef80d701562ea40ac859c8077006c04083790016000c015801f16ba002414e8127107e1fe400080370cd219ac2419147005a314c1eb80770fd21e4c0e38f9f24ea3512016c01f25e63c0c387921910e500ae001800900360204093883f0ff245241bc80010026190401b80250cd219ac24182ff005a4bcc01d8161006a019c01580c28077006c04083790002004c3208003001200dc46484a11e5237643c983a1203100b662983d700ee1e4c3f640258006006c04083790002004c32080370d022cf41ef8c530f2635ca00dc0730007003c01d8127108e202441f878d000600dc005894d005a006c18580090c8e00fc66f894118be33448b8827d004a4df4048859f24be218c33f92b527f20d0c16c403f801200ec00d910707be00dc91a403b806e036a016c00f006e2f8200dc0370036003c0168221178d00b6007829d004a006c01b800b182a240c0168c05007611540cd403b806e003c00d8c05024e20f43f78845102e002c60a86d5053a0be40168009002610ec7af803b00ee16f436186bb1cba0e64309905307be0a9c978856c8077004c17c8f5f00ee001c421402d8036002c00080370c6e26a460a401b8016000401b800f053a006c0168287007e00ec00186370442314201fc03702ca21d41c58e930f2a0ef442481268077062c000802d050e006c007829d05f200dc004917b285e2fdc355883f108a211c0f5878d0eea202464d81470d6e00ec10c803f24be167c4e5805b11764fe40818302807f2a7c0a58d28807700dc007829d05f2055495a82750f2500b600d800f0016000401b8bb7147a2e9431b8a8e8037003c01b8b83001e0a7417c800d01e620fc3c6800b074a00dc0048001050e2f541c5801b000e1e4c2d48f7c803704f44d6800d0026038c64c8f750876323a007d2070011002e9c880370036003c005814c801f4e4401b800b001e0024006928d107e1fe4748802b8906127403b87931269008e03b87930af645bc494401b801208049c880370016248400bc86300a5002e9c88127107e1e34005801700122144348933b00ee006c748848306da1b1442388090ff200dc011831d00560e1c5f0402b806e04f4776854f03e5008e00b800b06fa00241bd8e910426006c05d8691267601dc241836d024e20fc3c680032722063401b832d04fa0e14602401b8012002c1bc8b38802f002c1bc8127107e1e349c88001006e1b2400b880b00d6111a00bc0090016005c00d837910a20bc469e86910dce000c8a0901d1fd2431c37b90188037002400586e70035005e005836d024e20fc3c693910046005a00dc39d10d5005e37380170035008e01b827d070a2f8200dc0090d22002c1be837b05f20cb405b89710c19005e00488510d2247dc9c88b8b063e0be48a08e53041a075c7e7400b80164e4400486e70bae1b1c74884830a3e049c41f87f9006e005c0119072802f1b9c2eb86c70a3e049c00d83171671002e00485d70dce1b1c28f81272722002c015801b005a005c6da82f7112d005e00485d70dce1b1c28f8127107e1f943c6883d00064e443018647000200dc369859f1a52263c6478c051a1e150429f8a39075605045fb841b04c2173400b402d80124e4409385d70dce1b1c28f86030c8e211c40485b70b6a040c41e87ef210600dc36993f322060d0c45d868f19a22004176855c803720fc3fc8037003500ae2eb86e70d8e147c093883f0ff200dc011801b80ee3a4424187930af1002e00485d70dce1b1c28f8127172604ba004c00b00562f34004802b148e01740d681c50012002c00d8127005600b403d8963107e1fe401e88ed039242f403b801d06fa43f497d8ca3037900b65d38be4805701740e280090016006c03d805d0012002c0d68127107a420c015808314e24e44104803a805701740d68087024d006e0d68127107e1e34364804b05760a4c03c803e801700240e2805d0082006c005829327fe052c22486770cfa2a42005c041035a049c41e9083000e01dc9c8800b005619dc541402b94822ec451f401b80ba002400d808d0079006e02e80410bd60712004c05d001201040ca400980ba07140d68127107e1e34004829b00fa1804561827d22e20692004c05d00e607140d68127107e1e3400d80090056180415d9349052500ae30085fb0a2a49e43d985d5274e00d2004c05d038a006c29d81ad024e20fc3fc8009032242f403b92af037e1e740c3401b80e606b4093883f0fca002404a802b012e006c01680930132037406f872f240a22849578045027249fc03b8167110201940db8b6280fb2d5c83f407b801a082a02ec03719c2017403d800922f6211c404883f0f3e1e3447f8053006e497c95a864d18be36945f0407b801245ec41e908310821b4c0d6837900f601dc5ce93470c961bb203dc009006e001c7128cba80bb017401b8a7e80eb00dc62f406b806e2e0c5ea8be080bb06b44dd805d00d6049c1bc883d210601d403b93cb03ba0f7c9548ab680eb210401b83c7268e) (q (ReplayFast.packedGroup 6 0x15a014c25f000200fc02380c7044600f402e823500a500961338011845600440418011045601b49b0801100620004365822b215a4a2c1f98b3b270e0c94101827d258a1d4c1b5939f28c602bc05492ed004a00a2008c01107820044021832907a200e40d4820e8087010c1f7801100724d8411580b11f8209540d981b7008a120432b8012808b04d42788e450025010e1dc8010807308ac1298117008500c612f8011045601b408b825504a606a40ce829b26c242b41fb83f30f362cec85e8353271a0e84101803106661a64022862508a635547cf80ae802308ac008803900d9020e73283f680db464c3534039802208ac01c825300870424194939505c200fc02080010b8219cc3c38b4d12f100e603680110456028404182551c2604249ca8329079a4d8412f8047015638b401f81f1004e2d3c03b809308aa3554803900d1bee39a424484870072010a041d3611b0241f4131801126c2092c6c0907d06f202ac05083df007e011c06380d51e0a01dc6aa9007090e020c30e806e8127000400980931fe23fbc6f78ff508d215cc243908500dd03569b08fbd0d4d031e71580c681434d84008822b11fa360483e8379014202ae0ef811d1d710286115936111fa360412f81b5034e00442a880ab014211da055c0931fe50046115811704aa094c9b0801101aa06d403686cd20f63c14055406d84be01b206ac22b022e094c008825f01aa01b61a78121064a01b4101921681ab08ac08b82530022097c9b090ad026a1fd4366907b01de0fe426c838d01aa011c17b866c81ab045c8f0801301263f1c7f68ff91fea16046f78337135e42ac07e8edf1d46047c0704011802208ac1fb8353019f22bc00740118456045c1299361215a0fdc945879b06a64e1c1928853060e11c400880ae804b3e9c72386330049032e2ca938b1aa902d60648787007e000433980071aaa16a401384cf0a0a2152023c047016a030e00385a9004e425205ac047019200fc00087870ce60164038878f22e211348ba40a58f1a1e7c0874047807e032400086730f0e011c052803b00e22c3c02940a5808e150c01f80c9000217043c3805d00b200ec029836f014a02d403b80a30abd02d619981dd1c6247bc11682a52416030c1df83d902de0c8476740a5807e004c2108dc900cf4dc403b404781921e1c01f800100a6019c2e0867300fa017402c80710dba167c1d8879106e2391c8ab86890d0e011c84c828507ce215429485270a160b4a033c0c9007e000433985c100a60de40e680771aaa029403b803f016a019c3fe87ff0dba121c40d88670dfa4bbc32f40a58266420c8789173014a4632064c07b009100060008ce28093000402440c5800206ea061c00113e102d600080c48053000401440af8002339a055c0010f0502a600087108147000450340938002107a048c0011a65023e000865c811b00045d040878002241a041c0010e110206000819680fb00044aa40798002256a03ac001192501ce0008c0a80e30004632406f80023432035c0011879019e0008bf880cb0004689405d8002330202dc001152501660008be680970004600403f800233a201dc001186900de0008baa805b00045c4402b80022a12012c00115e9008e0008bae803b0004595401b80022b2a00bc00114ad003e0008b0680170004552400980022c82002cbb300ed000e2978076800300249038003001e00240028001017a27d49f386a5065a3d546fd856e80030004002807480031b4c01b800b0002337c4a08cbb17c216246088bf726da0244422883d0dda0a2c13f87ef002e0f941f3801b00a6249486d84b5097e142c16985270b9210f4204401b8b3e014a007c00f001600dc66f801b003a003c0028001006e30441ca883f11d22f4200dc00f003600140058001006e2f1c61080f718a218dc5fb401d801e006c002800b000200dc4b48bb6803700249038005024e20fc3c6800100d601d2002c009240e006c002800b0002007414e83b900464d0416340238036007400283b9053a002c00080230d8a1afc15782c680470f5416182c6803b002400184bd000a006c3b7801d05fa39f44c88b95117a00041dc88c0803b001400d876f0dbe39f400488bd000600041ea83d9053a1b0c0ee866b0cde06042d786a3176a0454164401b800a000c00482f700360d9c1b488dd0d8649b40c0868103aa070c1ec401b85ee4e1c4c9806d121208a2002c127107e1fe4001914906f200240058001004a00ac9a082ff05fa006c0ee8c53177a0f7c1f885370b2a20c42c780050e1e128c90c8fc100b246546ee401b803a002c01b80030036049c41f87f900564d041bc87930a6e0f7c1eb81c703aa008c9428dcb1d02060a00ec0370012002c001801b024e20fc3fc801d00560bfc9a0914906f21e4c29b83df07ae071c0ea802303122ea200ec0370012000c8a4801d00621ac43c983df0a6d00ae093883f0ff200241bc800307b60f540e381d903ba0f7c03b8b3d0d0219ac336865b0d82120c9429253007900968a4837912120bdc08292a700ee4e749ca81c71f9e1a4c33684832531006e00181f10012000401b80130c82006c040812706f245244228775004a0c2c48482f703560414883827d272a0d6c16d82df00e201bc32388f70f263f0c8658e78804b006c04083790012002c00080130c820a7401586bb0bbe) (ReplayFast.packedGroup 6 0xbe01780330bbe00e2013c001006e018425e819510e217740138f531881009e000803700c200147df88610cf61b2c41b87ff032a05ec2cd86810cd2120c83a8072803f00142cd801f0012148c0308195006e000433d86cb004e2cd47484027815e000401b8207001d007e006800500c2065432a805516aa0224002859b0caa02040068061097a0654013801f0bbe033417f81d503a2250c0c080b302622c22013c00d00c2065402a8027097a2b5c57388710ada1b0436280b902524dfc0984055801a018425e8055032902060068061097a06541d2805582e6214474882ff09362b9c35e86c513a2199a025c09900d900e601a82ff0cb619bc27d8ecc806f018401640298b7a1ab4443400980c200dc0048195240e00a40008207015d00a60308037000a06549038e9100020b54241859b0cf6012c14786f30ca64272002c039097a01840ca8029000a0154040806d0a024da2014c44307b60f643618f9c800b01840ca8029019a023c7818e5b205200d41ed80051c5a176a047c08f218e0202047c08f022a045c06b8061032a030405f920481830f6405fc6650d4d023e0778e2b045647ec03b40298052010c036406fa0ee014a035c52500d6121c4d5406b80d61b943b440658b8219cc365880d2482121c035882100c9018605f825f0002018401f85c100de00e4365808f000e0f5c362806d09064422030c06100df01bc06082f7000e0f62060c0bf00de097c000803f011e001c060848700b903062e086cb221101be0e3825f000202fc060859b0186023c0238b4b00dd030e2cd8007040233fc87480af09061a0436d895f2531030612f80010cf2001c060803f21d2016434086f90265030612f80010cf20304878813300b103062439298810300e404040bf800e05dc06140bb800e05dc05a40b784b20002058c7531d9902ae31180ae814700041468058814302bc0008633001d02762418e91015d026e22a8440802710e4009409788ae004a049c45d0025024628680128117141c00940858c7e004a041c43b002501de2c680768103163c03b406d8b2201da034c49d00ed0156251807680a3078c03b4043894a01da020c1e500ed00e60ee8076805314d403b40278bba0b5a012c0070d9e1bcc3ca875d21763e8c74386b506da0f5c1ea9269038e0b8401f807d03f607f43b392b1047e03d404e86870d12121416940218842004a00ac1791341001e00a8007016a001c00a83df008202a400086cb0196513c0294015804a2144057801522920fc4010939511520da47e7933d04ca060471c85dd0cda285c2518d551f3d008601280070052009c00a837907b60fbc1f89149020a2b8c6cf832300aa00840f2826d121a09a46d980ce8043001c0128029004e00548a4810515c6481c1f783f117e5005601280070052009c83e88e5054a00e40108909043e00542534021a8e22b8a00ac8510ee60a9437488e5015e00cc0108531094a3ca416280c10632153c6aa831304e6005201cc00720fa00940148027024222a446e86c3079e19bc6ca80eb0989009e42880af001a009c0098043011609f407580010b7e18c44324029800e0094008800d1032010c013808b043e026407581df042a00a409088dd0d8a085a014c215013202ec01a8085025602fa013c36925f10046903806d0001001e012801110a202bc0148de3000e0174000800f0c66054401e40118082001c054802500520c94195809b06ce0da48c780110072237415286c5079e009c2c9403980d201440c280e6802300fc02080010b82001c054802500520c94195809b06ce0f7c00888dd00a2024403b8d55004a0f7c0208007007e00042e0801107b6071c2bd87ff10ce00a4192836711ba16a4255832b231e00e405b86a11b060e7c1d0888515f10046504836d06f2004202bc509002500a600380250052481c000805700db19e402e405790a202bc00085bf04fa01740f7803c8053001c13e803f008200a201cc38113f500a6000805d1baa00f2008c0771aaa02042a1886e800f001c01280110052097c8af938726ce05d435280aa805300a428a803900ae01049b380071bf61d4c0fa80f9263600d202bc039007e010400085c10ce628240038077004a0c94195809b007a148c028805706da150c84c405786ce2372028ca0906f20f6c37981c70eba00ac04381fc8073009490393670072039408583f10292049201cd20726ce009440c801100721b1435f86c306f20e04096866b277a23948108357242201161dc80c48073481c00388b902220f6a014c02904be0002014c013000e01dc0128029007e214405786310b7e00e401e804304fa17d440a87eb2221010e072808b021500e6211803c8053191c01440258072009418f82f7079a04745ff403985ee010405483df00631e1c405886122e6014a012c2f7007e0f4417080410002009403b880324821a0424186a708fa4bb2012c2f7004a0104000803f05c221f402e4025804a004c17b8029800e01dc01f8041016a00043c38673101a1f9c07f8000804b0bdc1e680250a2a0474267402585ee00fc02080010b8219cc3c383d1069e025c170803f12f24ac434086a70a361b3455b80a2802308ac00886df045600441b38369004a452407789a507be4eb4014837922920bdc71c8851273e4a9c9de81ab0cda2d740ec86bb1d1e014427784f71162))) (q (ReplayFast.packedGroup 6 0x166c05780071aa600fa003d207000100169c88001800e0174002802500e2000402c824f0f2a45c4146800e800b0004003805d005a00240028071049e1e549b7805880130004003805d005600b433c80530d960ec434080090a0a01641478a4b06350026015802d00b219e4029859f0d9616e411f807d04860ec436e91570686027c41b87d9098e139c06887ab05961f4c265841d049e1e043d7883b0a4a029c005836f07d9001e00480010d96001c0068053005a19ec00b400d804a001c2cd80130012014c01580710a4a1b74150855a800f00040088003001a001c02c8c410059003602c807100260044001800d000200641f383e500fa014c015801b007e01a4013806d1b1e086a00dc6dd06e21b2c2e0867318fe391c3c890990122022c1428291027e149c16940198002006436e805280331b2c0088035038e49643d288690de61bf43398595004e00fa009c01300b1005e40687f30751004e00280710002004c00b802c80270044006800500e2014c00480a50fe20ea4033400980020044031800900b2006400d801d001a0294402886100a6004c041859f22e62a8c2da85b707ca025c04982d91a9e20a200ec05d003a014c00d80010d9619e4587803a803b002400c8011086a011c00e86e70bae1a44311401d80b2000402e800f0142413200dc009000a01c200cc0010012001402c802d0032004403a828f0cf610d43658c4107623e9c35e86c10d0218140554019805a01640008017851e09aa005c28f0cf61b2c413880d00fe29242e1814521321dfc87384830d0200fc2de83890ce207dc58140098012009400d80010d960164015805d00e219e41b8801100a642ec053813d0286000c0174009805a007400d808d00021b2c00880190016016c413880d109e1dfc87390f1002e0a3c0198385004241dc2d28e8306ea0dcc25d800905d6392a010c28f03b5006600d805d003a006c04680010d96004404f80190042107441386f3109e204c3eb875d21e200a426384dd004607fc09e806f043500a600086cb00360234008801910162014379875d104e204c20e8021013e007427184b3004607fc09e90af0435008e03186cb0432003c7058289013651f418d82430f824d5200cc01b011a00043658019001d007600d808d0061006e0148011001a006c00e8097004600b4000867b02f217e2011c0291022000436585bb0059007600d8029002200340008059009e008c04180af003a25f40bc804c803b008c74884831e7601a200dc0290022003404980010022003404286cb0036007433d8c7e805300440068001005202140074029806e004400680530056020c057801100a60164000800f01461dc48b8803f0f1643c494d8028806b004400186cb01b201b42ca806922ae19cc01f402982e600a2019c003099100a600180691cfe009e034800302a5007e01a804100510056001801e802300f400a80111d86014a00ac05900220054016802500e2009c0438790804f0054016803d004e00cc02e401580b228240088039002a01c43c78bd5001d00e601e8a090022021c41b87eb25ba014a019c4270002481c02440278536347405b40198512081c5d6809d004d004600880190cfa00b200cc01900b9004600c8011009202a2008c011003300e4019805906e2010c00c80010ce600fc01e8259008a021c55a4039803200dc01c4045821a02f403484d48087006401c4033803200cc01cc0010cf600b2019c033006f0094038403380a600f40198d1d005500ce7a2805880330a6c019805900a600f400c802a8067481c01f8677004a00b200cc14b003201c200fc01f005301b44118076804b097c014800700c2000401f867300b200f4043833c800f001c12f8001005200fc33986cb00c2000c02c80b5106e01740158053101200943fd813d005f152c069805718fd001e01780bb000d00be12f8001005200fc339802f038e1b2c42790f10231001e003803306f20f54170802f038e097c0008029007e017433986a8806700bc0e3825f000200a401f86730d96018402c8033010e1bcc2cd8795248a170a019c05904be0004014803f0b8219cc36580b500d6014a017c029007e001c12f8001277e0f6402c82e1005e02d4032402f80c2097c0008029007e19cc003805907ae0db436586f30f2a021c1c34029800e4a4c12f806105ee441c67f90e924d20f6434986c50d7e0e0401780330052089c1178051016220648108044805343a434992931c723f3c014939480670bdc7cc402f840202bc00391070db649a41c090e90d02018402c8cff252600bc0858998805f04f435f836d0d8a09f4872838900861e2c2cd92e280530bdc1ea838107b233fc06b80ad12ca010c814402781e200fa00fc12b140a28dc0b5401580c24c1c00240098d9e1bcc32985c2800b00dc0008027000a002433d815f0d9643e42cd88371012170c0e392e11e0500260308005032a00dc000867b0012007c00a867b0d9600a200fc009003e0004213805c805320dc3ff8028804f01840ca8027003e001425e802f00661afc1bc90290bae214474886910886102c777403380c200dc000867b032a007c0138005097a00bc15186550b36000436581791d223dbc24183b9213a147c02f4027815e007c0308195006e000433d86cb097a001441b87ff005e009c00485230db64ddc678836d01f5) (q (ReplayFast.packedGroup 1 0xc02e807b0021000e016801100f20004258867d20fe00140088003000e00042fd92070c0217542e9886d26a2007c00a4007812a012a002c05d000a) (ReplayFast.packedGroup 0 0x180010022481c06440038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36012 : (runProg 6 (evenMask 217) (s36012,get4 s36012 0) p36012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h46 h48 h63 h64 h84 h90 h98 h107 h116 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R Z7753 u28 28),(R u1 Z3 1)⟩,⟨Z679,(R Z4857 u124 124),Z679,Z679⟩,⟨(R u1 Z1666 1),(R (R Z5380 u90 90) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R Z6852 u44 44),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z189,Z4012,Z189,Z189⟩,⟨Z868,(R (R Z4986 u32 32) u96 96),Z868,Z868⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z5540 u124 124),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2825,Z7056,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),(R Z4284 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1070,(R (R (R Z5121 u32 32) u84 84) u96 96),Z1070,Z1070⟩,⟨(R u71 Z2023 71),Z5698,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,(R Z7297 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z540,Z4568,Z540,Z540⟩,⟨(R u121 Z1280 121),(R (R Z5239 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2321 u61 61),(R Z6740 u98 98),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3534,(R Z7578 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3806,(R (R Z7772 u44 44) u98 98),(R u65 Z23 65)⟩,⟨(R u7 Z720 7),(R Z4909 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,Z5425,Z1724,Z1724⟩,⟨Z2659,(R Z6874 u44 44),Z2659,Z2659⟩⟩,⟨⟨Z268,Z4082,Z268,Z268⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5024 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1909,(R Z5579 u124 124),Z1909,Z1909⟩,⟨(R u128 (R u120 Z2913 120) 128),(R Z7128 u28 28),(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4404,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1108,(R (R Z5155 u84 84) u124 124),Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z5743,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3357,Z7420,Z3357,Z3357⟩⟩,⟨⟨Z580,Z4680,Z580,Z580⟩,⟨Z1374,(R Z5266 u124 124),Z1374,Z1374⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6782,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3593,(R Z7616 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R (R (R Z7813 u44 44) u98 98) u116 116),(R u1 Z40 1)⟩,⟨(R u48 Z771 48),Z4933,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1788,Z5469,Z1788,Z1788⟩,⟨Z2686,Z6926,Z2686,Z2686⟩⟩,⟨⟨Z295,(R Z4152 u84 84),Z295,Z295⟩,⟨(R Z967 u84 84),(R Z5062 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,(R (R (R Z5606 u32 32) u96 96) u124 124),Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R Z7167 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z450,(R (R Z4445 u32 32) u96 96),Z450,Z450⟩,⟨(R u7 Z1148 7),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5791 u107 107),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3422,(R (R Z7466 u98 98) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z596,(R (R Z4771 u32 32) u96 96),Z596,Z596⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z5308 u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u57 Z2512 57),(R Z6804 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z7684 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,Z7841,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z821 1),(R Z4964 u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1828,(R (R Z5516 u32 32) u96 96),Z1828,Z1828⟩,⟨(R Z2745 u61 61),(R (R Z6993 u28 28) u98 98),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4236,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1023,(R Z5090 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R (R Z5639 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),(R (R Z7253 u28 28) u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4478 u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1205 u56 56),Z5217,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2214 u44 44),(R Z6409 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3470,(R Z7508 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z638,(R (R Z4826 u32 32) u96 96),Z638,Z638⟩,⟨Z1564,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1564,Z1564⟩,⟨Z2560,(R Z6831 u98 98),Z2560,Z2560⟩,⟨Z3696,(R Z7735 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R (R Z7757 u28 28) u116 116),(R u1 Z7 1)⟩,⟨(R Z700 u110 110),(R Z4866 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1680,(R (R Z5386 u90 90) u107 107),Z1680,Z1680⟩,⟨Z2623,(R Z6857 u98 98),Z2623,Z2623⟩⟩,⟨⟨Z194,Z4028,Z194,Z194⟩,⟨Z877,Z4998,Z877,Z877⟩,⟨Z1885,Z5547,Z1885,Z1885⟩,⟨(R u63 Z2840 63),Z7068,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4294 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1075,(R Z5128 u84 84),Z1075,Z1075⟩,⟨(R u48 Z2041 48),Z5712,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3323,(R Z7353 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z545 u107 107),(R Z4582 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1312 u28 28),(R (R (R Z5245 u32 32) u96 96) u124 124),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2339,Z6745,Z2339,Z2339⟩,⟨Z3550,(R (R Z7589 u28 28) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R Z7791 u44 44),(R u65 Z28 65)⟩,⟨(R u71 Z736 71),(R Z4917 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1732,(R (R Z5433 u32 32) u96 96),Z1732,Z1732⟩,⟨(R Z2663 u116 116),(R (R Z6879 u44 44) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z272,Z4100,Z272,Z272⟩,⟨Z926,Z5032,Z926,Z926⟩,⟨Z1920,(R (R (R Z5589 u32 32) u96 96) u107 107),Z1920,Z1920⟩,⟨(R u57 Z2935 57),(R Z7134 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4426 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5161 u84 84) u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2099 57),(R Z5755 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3375,(R Z7436 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z584,Z4740,Z584,Z584⟩,⟨Z1381,Z5273,Z1381,Z1381⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6786,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3609,(R Z7627 u44 44),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,Z7822,(R u1 Z44 1)⟩,⟨Z785,(R Z4940 u90 90),Z785,Z785⟩,⟨Z1797,(R Z5477 u107 107),Z1797,Z1797⟩,⟨Z2720,(R Z6936 u28 28),Z2720,Z2720⟩⟩,⟨⟨(R u7 Z304 7),(R Z4168 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z973,(R Z5069 u84 84),Z973,Z973⟩,⟨(R Z1949 u46 46),(R (R Z5612 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7198 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z457,(R (R Z4450 u32 32) u96 96),Z457,Z457⟩,⟨(R u71 Z1163 71),(R (R Z5199 u90 90) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R Z5805 u107 107) u124 124),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3428,(R Z7472 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z609,(R (R (R Z4786 u32 32) u90 90) u96 96),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5323 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),(R Z6810 u98 98),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3656,(R (R Z7693 u28 28) u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,(R Z7846 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z840 65),(R Z4970 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1837,Z5522,Z1837,Z1837⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6998 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1046,(R (R (R Z5102 u32 32) u84 84) u96 96),Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z7262,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R Z491 u90 90),Z4496,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u120 Z1224 120),Z5223,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),Z6716,(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3491,(R Z7522 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z647,(R (R Z4830 u32 32) u96 96),Z647,Z647⟩,⟨(R u63 Z1571 63),(R Z5352 u90 90),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2572,Z6836,Z2572,Z2572⟩,⟨Z3712,(R (R Z7739 u28 28) u116 116),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R Z7762 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z4874 u107 107) u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5393 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R (R Z6861 u98 98) u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4042 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z884,Z5008,Z884,Z884⟩,⟨Z1897,(R Z5555 u107 107),Z1897,Z1897⟩,⟨(R u120 Z2852 120),(R Z7078 u44 44),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4300 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1082,(R Z5138 u84 84),Z1082,Z1082⟩,⟨(R u120 Z2059 120),(R Z5721 u107 107),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3333,(R Z7392 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z551,(R Z4600 u107 107),Z551,Z551⟩,⟨Z1355,Z5254,Z1355,Z1355⟩,⟨(R (R Z2346 u110 110) u125 125),Z6757,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3568,(R (R Z7593 u28 28) u44 44),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R Z7798 u98 98),(R u65 Z32 65)⟩,⟨(R u71 Z745 71),Z4923,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1737,(R (R Z5438 u32 32) u96 96),Z1737,Z1737⟩,⟨Z2669,(R Z6883 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z287,(R Z4114 u124 124),Z287,Z287⟩,⟨Z942,(R Z5045 u124 124),Z942,Z942⟩,⟨Z1924,(R (R Z5594 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u57 Z2941 57),(R Z7145 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4430 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1132 7),(R (R Z5170 u84 84) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z5764,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,(R Z7447 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z588,Z4747,Z588,Z588⟩,⟨Z1390,Z5286,Z1390,Z1390⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6791 u116 116),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3620,(R Z7639 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R Z7827 u44 44),(R u65 Z64 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z4946 u90 90),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R Z1816 u107 107),Z5494,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2729,(R Z6955 u44 44),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4182 u84 84) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z980,(R (R Z5076 u84 84) u90 90),Z980,Z980⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R (R Z5619 u32 32) u96 96) u107 107),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z3018,(R Z7217 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z462,(R (R Z4455 u32 32) u96 96),Z462,Z462⟩,⟨(R u71 Z1171 71),(R (R Z5206 u90 90) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z5824,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3445,(R Z7485 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z625,(R Z4794 u90 90),Z625,Z625⟩,⟨Z1487,(R Z5334 u90 90),Z1487,Z1487⟩,⟨(R u121 Z2538 121),Z6815,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3668,(R (R Z7710 u98 98) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z160,Z3974,(R Z7852 u116 116),Z160⟩,⟨(R u65 Z849 65),Z4975,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1851,Z5528,Z1851,Z1851⟩,⟨(R Z2771 u125 125),(R Z7020 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z334,(R Z4268 u90 90),Z334,Z334⟩,⟨Z1053,(R Z5109 u84 84),Z1053,Z1053⟩,⟨(R u71 Z2010 71),Z5667,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7274 u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z514,Z4514,Z514,Z514⟩,⟨(R u57 Z1242 57),Z5229,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z6724,Z2295,Z2295⟩,⟨Z3505,(R (R Z7529 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z652,(R (R (R Z4836 u32 32) u96 96) u124 124),Z652,Z652⟩,⟨Z1591,(R Z5365 u90 90),Z1591,Z1591⟩,⟨Z2581,(R Z6841 u28 28),Z2581,Z2581⟩,⟨Z3718,(R (R Z7743 u28 28) u98 98),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R (R Z7766 u28 28) u116 116),(R u65 Z19 65)⟩,⟨(R u7 Z713 7),(R Z4904 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1715,(R (R Z5406 u90 90) u124 124),Z1715,Z1715⟩,⟨Z2655,(R Z6865 u44 44),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4060 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z909,Z5017,Z909,Z909⟩,⟨Z1902,Z5572,Z1902,Z1902⟩,⟨(R u120 Z2858 120),(R Z7097 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4371 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1101 u30 30),(R (R Z5146 u84 84) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 Z2072 120),(R Z5730 u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3351,(R Z7409 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z575,Z4628,Z575,Z575⟩,⟨(R Z1365 u28 28),Z5260,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2403 48),Z6773,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3575,(R Z7605 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3840,(R Z7802 u98 98),(R u1 Z36 1)⟩,⟨(R u71 Z751 71),Z4927,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1770,(R Z5452 u124 124),Z1770,Z1770⟩,⟨Z2676,Z6895,Z2676,Z2676⟩⟩,⟨⟨Z291,(R (R (R Z4140 u32 32) u84 84) u96 96),Z291,Z291⟩,⟨Z958,(R (R Z5057 u84 84) u90 90),Z958,Z958⟩,⟨Z1930,(R (R Z5600 u32 32) u96 96),Z1930,Z1930⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7154 u44 44),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4436 u32 32) u96 96) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1141 7),(R Z5183 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2131 u107 107),(R Z5777 u124 124),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3388,(R (R Z7451 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z592,(R Z4762 u84 84),Z592,Z592⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z5299,(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6799,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3635,(R (R Z7650 u28 28) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3878,Z7831,(R Z87 u98 98)⟩,⟨Z811,(R (R Z4953 u32 32) u96 96),Z811,Z811⟩,⟨Z1821,(R (R Z5511 u32 32) u96 96),Z1821,Z1821⟩,⟨(R Z2740 u61 61),(R Z6978 u44 44),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4203 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z989,(R (R Z5084 u84 84) u90 90),Z989,Z989⟩,⟨Z1977,(R (R Z5626 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z7245,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z477,(R (R (R Z4463 u32 32) u96 96) u124 124),Z477,Z477⟩,⟨Z1177,Z5212,Z1177,Z1177⟩,⟨Z2209,(R Z5833 u124 124),Z2209,Z2209⟩,⟨Z3452,Z7496,Z3452,Z3452⟩⟩,⟨⟨Z631,(R (R Z4813 u32 32) u96 96),Z631,Z631⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5341 u32 32) u90 90) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z6823,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,(R (R Z7728 u44 44) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z165,Z3994,Z165,Z165⟩,⟨(R u65 Z856 65),(R (R Z4981 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1866 u98 98),Z5534,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u62 Z2789 62),(R Z7034 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4276 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1060,(R (R (R Z5116 u32 32) u84 84) u96 96),Z1060,Z1060⟩,⟨(R u71 Z2018 71),(R Z5685 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7288 u44 44) u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,Z4540,Z519,Z519⟩,⟨(R u121 Z1274 121),(R (R Z5235 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6733,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3522,(R Z7561 u44 44),Z3522,Z3522⟩⟩,⟨⟨Z663,(R Z4850 u107 107),Z663,Z663⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5371 u90 90) u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2586,(R (R Z6846 u28 28) u116 116),Z2586,Z2586⟩,⟨Z3735,(R (R Z7747 u28 28) u98 98),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R Z7754 u28 28),(R u1 Z4 1)⟩,⟨Z680,Z4862,Z680,Z680⟩,⟨(R u1 Z1668 1),(R (R Z5382 u90 90) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2613,Z6853,Z2613,Z2613⟩⟩,⟨⟨(R Z190 u84 84),(R Z4014 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z869,(R (R Z4987 u32 32) u96 96),Z869,Z869⟩,⟨Z1871,Z5543,Z1871,Z1871⟩,⟨(R u63 Z2836 63),(R Z7058 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4289 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1072,(R (R (R Z5122 u32 32) u84 84) u96 96),Z1072,Z1072⟩,⟨Z2024,(R Z5700 u124 124),Z2024,Z2024⟩,⟨Z3318,Z7301,Z3318,Z3318⟩⟩,⟨⟨(R Z541 u107 107),Z4570,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1282 u90 90),(R (R Z5241 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2332,Z6741,Z2332,Z2332⟩,⟨Z3545,Z7585,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3808,Z7777,(R u65 Z25 65)⟩,⟨(R u7 Z722 7),(R Z4910 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z5429 u124 124),Z1726,Z1726⟩,⟨(R Z2660 u116 116),Z6875,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z269,Z4084,Z269,Z269⟩,⟨(R Z915 u90 90),(R Z5025 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1911,(R Z5582 u124 124),Z1911,Z1911⟩,⟨(R u120 Z2914 120),(R (R Z7129 u28 28) u98 98),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4408,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1114,(R (R Z5157 u84 84) u107 107),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z5745 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,(R Z7421 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z581,Z4696,Z581,Z581⟩,⟨Z1376,(R Z5268 u107 107),Z1376,Z1376⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6783 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3595,(R Z7621 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R (R Z7814 u44 44) u98 98),(R u1 Z41 1)⟩,⟨(R u48 Z773 48),(R Z4935 u124 124),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1790,(R Z5471 u124 124),Z1790,Z1790⟩,⟨(R Z2689 u56 56),(R Z6928 u44 44),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z296,(R (R Z4154 u84 84) u107 107),Z296,Z296⟩,⟨(R Z968 u84 84),(R Z5063 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1943,(R (R (R Z5608 u32 32) u96 96) u107 107),Z1943,Z1943⟩,⟨(R u121 Z2962 121),(R Z7170 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z452,(R (R Z4446 u32 32) u96 96),Z452,Z452⟩,⟨(R u7 Z1149 7),(R Z5196 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2161 u46 46),(R (R Z5794 u107 107) u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3424,Z7469,Z3424,Z3424⟩⟩,⟨⟨Z597,Z4773,Z597,Z597⟩,⟨Z1447,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1447,Z1447⟩,⟨(R u57 Z2515 57),Z6807,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3647,(R Z7685 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R Z7842 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z823 1),(R (R Z4966 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,(R (R Z5517 u32 32) u96 96),Z1830,Z1830⟩,⟨Z2757,(R Z6995 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z327 71),Z4237,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1030,(R Z5094 u84 84),Z1030,Z1030⟩,⟨(R u7 Z1990 7),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),(R Z7254 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z488,Z4482,Z488,Z488⟩,⟨(R (R Z1206 u32 32) u56 56),Z5218,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2283,(R (R Z6621 u98 98) u116 116),Z2283,Z2283⟩,⟨Z3471,(R Z7512 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z641,(R (R Z4827 u32 32) u96 96),Z641,Z641⟩,⟨(R u63 Z1566 63),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2566,Z6832,Z2566,Z2566⟩,⟨Z3707,(R Z7736 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R (R Z7759 u28 28) u44 44),(R u1 Z11 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z4868 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2630,(R Z6858 u98 98),Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4030,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z878,(R Z5000 u124 124),Z878,Z878⟩,⟨Z1893,(R Z5549 u124 124),Z1893,Z1893⟩,⟨(R u63 Z2842 63),Z7070,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4297 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1076,(R Z5132 u84 84),Z1076,Z1076⟩,⟨(R u48 Z2045 48),Z5713,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3326,(R (R Z7358 u28 28) u44 44),Z3326,Z3326⟩⟩,⟨⟨Z546,(R Z4590 u107 107),Z546,Z546⟩,⟨(R (R Z1314 u28 28) u30 30),Z5247,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6746 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3563,(R Z7590 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R (R Z7792 u44 44) u116 116),(R u65 Z29 65)⟩,⟨(R u71 Z739 71),(R (R Z4919 u84 84) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1734,(R (R (R Z5434 u32 32) u96 96) u107 107),Z1734,Z1734⟩,⟨(R Z2664 u116 116),(R Z6880 u44 44),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z284,Z4104,Z284,Z284⟩,⟨Z928,(R Z5034 u124 124),Z928,Z928⟩,⟨Z1921,(R (R Z5590 u32 32) u96 96),Z1921,Z1921⟩,⟨(R u57 Z2936 57),(R (R Z7135 u28 28) u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4427 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5163 u84 84) u107 107) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2100 57),(R Z5757 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3376,(R Z7442 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z585,Z4743,Z585,Z585⟩,⟨Z1384,(R Z5275 u124 124),Z1384,Z1384⟩,⟨(R (R Z2449 u107 107) u112 112),Z6787,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3610,(R (R Z7628 u44 44) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7823 u44 44),(R u1 Z45 1)⟩,⟨Z795,(R Z4941 u90 90),Z795,Z795⟩,⟨(R Z1813 u107 107),(R (R Z5479 u107 107) u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2722,Z6940,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z305 7),(R Z4170 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z974,(R (R Z5071 u84 84) u124 124),Z974,Z974⟩,⟨(R Z1950 u46 46),(R (R Z5613 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7199,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z459,(R (R Z4451 u32 32) u96 96),Z459,Z459⟩,⟨(R u71 Z1165 71),(R Z5200 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5809 u107 107) u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3430,(R Z7481 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z620,(R Z4787 u90 90),Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5325 u90 90) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2522 57),Z6811,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3661,(R (R Z7695 u28 28) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3923 u32 32) u96 96),(R (R Z7849 u44 44) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z843 65),Z4971,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1839 u44 44),(R Z5523 u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6999 u28 28) u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1049,(R Z5104 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z5657,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7265 u98 98),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z492 u90 90),Z4497,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5224,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2292 u107 107) u124 124),Z6718,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3498,(R Z7525 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z649,(R (R Z4832 u32 32) u96 96),Z649,Z649⟩,⟨(R u63 Z1572 63),(R Z5353 u90 90),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2573,(R Z6837 u116 116),Z2573,Z2573⟩,⟨Z3713,(R Z7740 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R (R Z7763 u28 28) u44 44),(R u1 Z16 1)⟩,⟨Z705,Z4879,Z705,Z705⟩,⟨(R u65 Z1704 65),(R (R Z5395 u90 90) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,(R Z6862 u98 98),Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4049 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z885,(R Z5010 u124 124),Z885,Z885⟩,⟨Z1898,(R (R Z5557 u107 107) u124 124),Z1898,Z1898⟩,⟨(R u120 Z2854 120),(R Z7085 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4318 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1083,(R Z5142 u84 84),Z1083,Z1083⟩,⟨(R u120 Z2062 120),(R (R Z5723 u107 107) u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3337,(R (R Z7393 u44 44) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z557,(R Z4602 u107 107),Z557,Z557⟩,⟨Z1358,(R Z5256 u124 124),Z1358,Z1358⟩,⟨(R Z2347 u125 125),(R Z6760 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3569,(R Z7594 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R (R Z7799 u44 44) u98 98),(R u65 Z33 65)⟩,⟨(R u71 Z746 71),(R (R Z4924 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1738,(R (R Z5439 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2670,Z6886,Z2670,Z2670⟩⟩,⟨⟨Z288,(R Z4124 u84 84),Z288,Z288⟩,⟨Z943,Z5047,Z943,Z943⟩,⟨Z1925,(R (R (R Z5596 u32 32) u96 96) u124 124),Z1925,Z1925⟩,⟨(R u57 Z2945 57),(R Z7149 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4431 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1135 7),(R Z5178 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z5766 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,(R Z7448 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z589,(R (R (R Z4755 u32 32) u84 84) u96 96),Z589,Z589⟩,⟨Z1391,Z5288,Z1391,Z1391⟩,⟨(R u48 Z2463 48),Z6793,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3627,(R Z7643 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R (R Z7828 u44 44) u116 116),(R u65 Z66 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z4947 u90 90),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R Z1817 u107 107),(R Z5504 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2731,Z6960,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z318 71),Z4200,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z982,(R (R Z5077 u84 84) u90 90),Z982,Z982⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z5620 u32 32) u96 96) u107 107),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7224,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z467,(R (R Z4456 u32 32) u96 96),Z467,Z467⟩,⟨(R u71 Z1172 71),Z5208,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2200,(R Z5826 u124 124),Z2200,Z2200⟩,⟨Z3446,(R Z7486 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z626,(R Z4795 u90 90),Z626,Z626⟩,⟨Z1490,(R Z5336 u90 90),Z1490,Z1490⟩,⟨(R u121 Z2541 121),(R Z6816 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,(R Z7714 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z162,Z3976,Z162,Z162⟩,⟨(R u65 Z851 65),(R Z4977 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1853,(R Z5530 u124 124),Z1853,Z1853⟩,⟨(R u62 Z2777 62),Z7022,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4270 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1054,(R Z5111 u84 84),Z1054,Z1054⟩,⟨(R u71 Z2012 71),Z5668,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7275,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z515,Z4524,Z515,Z515⟩,⟨(R u57 Z1244 57),Z5230,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2306,Z6725,Z2306,Z2306⟩,⟨Z3506,(R Z7530 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z653,Z4839,Z653,Z653⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5367 u90 90),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2582,(R Z6843 u28 28),Z2582,Z2582⟩,⟨Z3719,(R (R (R Z7744 u28 28) u44 44) u98 98),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R Z7767 u28 28),(R u65 Z20 65)⟩,⟨(R u7 Z714 7),(R (R Z4905 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1717,(R (R Z5410 u90 90) u124 124),Z1717,Z1717⟩,⟨Z2656,Z6866,Z2656,Z2656⟩⟩,⟨⟨Z247,Z4062,Z247,Z247⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5019 u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1903,Z5573,Z1903,Z1903⟩,⟨Z2863,Z7104,Z2863,Z2863⟩⟩,⟨⟨Z386,Z4380,Z386,Z386⟩,⟨(R Z1102 u30 30),(R Z5149 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 Z2075 120),Z5738,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3352,Z7412,Z3352,Z3352⟩⟩,⟨⟨Z576,Z4636,Z576,Z576⟩,⟨Z1368,Z5262,Z1368,Z1368⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6779,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3579,(R (R Z7610 u98 98) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R (R Z7808 u44 44) u98 98),(R u1 Z37 1)⟩,⟨Z754,(R Z4928 u107 107),Z754,Z754⟩,⟨Z1773,Z5460,Z1773,Z1773⟩,⟨Z2680,(R Z6897 u44 44),Z2680,Z2680⟩⟩,⟨⟨Z292,(R Z4142 u84 84),Z292,Z292⟩,⟨Z961,(R Z5058 u84 84),Z961,Z961⟩,⟨Z1931,(R (R Z5602 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u121 Z2955 121),Z7155,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,(R (R Z4438 u32 32) u96 96),Z436,Z436⟩,⟨(R u7 Z1143 7),(R (R Z5185 u84 84) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,(R Z5781 u124 124),Z2136,Z2136⟩,⟨Z3390,(R Z7461 u98 98),Z3390,Z3390⟩⟩,⟨⟨Z593,(R Z4763 u84 84),Z593,Z593⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5301 u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),Z6800,(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3641,(R Z7671 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3879,(R Z7832 u116 116),Z88⟩,⟨(R u1 Z814 1),Z4958,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R (R (R Z5512 u32 32) u96 96) u107 107),Z1822,Z1822⟩,⟨(R Z2741 u61 61),(R Z6988 u44 44),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4205,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z992 u28 28),(R (R (R Z5086 u84 84) u90 90) u124 124),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1981 7),(R (R Z5628 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7246 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z479,(R (R (R Z4464 u32 32) u96 96) u124 124),Z479,Z479⟩,⟨Z1182,(R Z5213 u107 107),Z1182,Z1182⟩,⟨(R Z2210 u44 44),Z5853,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3454,Z7498,Z3454,Z3454⟩⟩,⟨⟨Z632,Z4815,Z632,Z632⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5342 u32 32) u90 90) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z6824,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R Z7729 u44 44),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z182,(R (R Z3998 u32 32) u96 96),Z182,Z182⟩,⟨Z859,(R (R (R Z4982 u32 32) u96 96) u107 107),Z859,Z859⟩,⟨(R (R Z1867 u98 98) u116 116),Z5536,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u62 Z2790 62),(R Z7043 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4277 u90 90) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1062,(R (R (R Z5117 u32 32) u84 84) u96 96),Z1062,Z1062⟩,⟨(R u71 Z2019 71),Z5693,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7289 u44 44),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z522,(R Z4554 u107 107),Z522,Z522⟩,⟨(R u121 Z1276 121),(R (R Z5236 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6735,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3524,(R (R Z7562 u44 44) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4853,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1605 u127 127),(R Z5376 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R Z6848 u98 98),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,⟨Z3737,(R (R Z7750 u28 28) u44 44),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R (R Z7755 u28 28) u44 44),(R u1 Z5 1)⟩,⟨Z683,Z4863,Z683,Z683⟩,⟨(R u1 Z1669 1),(R (R Z5384 u90 90) u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2619,(R Z6854 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R Z191 u84 84),Z4018,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z873,(R (R (R Z4989 u32 32) u96 96) u124 124),Z873,Z873⟩,⟨Z1877,Z5545,Z1877,Z1877⟩,⟨Z2838,Z7062,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z344 7),(R Z4290 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1073,(R (R (R Z5123 u32 32) u84 84) u96 96),Z1073,Z1073⟩,⟨Z2030,(R Z5703 u124 124),Z2030,Z2030⟩,⟨Z3319,(R Z7303 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R Z543 u107 107),Z4572,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5242 u32 32) u96 96),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2334,Z6743,Z2334,Z2334⟩,⟨Z3546,(R Z7586 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3809,(R Z7780 u116 116),(R u65 Z26 65)⟩,⟨(R u7 Z723 7),(R Z4911 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1728,(R (R Z5431 u32 32) u96 96),Z1728,Z1728⟩,⟨(R Z2661 u116 116),(R Z6876 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z270,(R Z4086 u107 107),Z270,Z270⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5027 u107 107) u124 124),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1914,(R (R Z5587 u32 32) u96 96),Z1914,Z1914⟩,⟨(R u128 (R u120 Z2924 120) 128),(R Z7132 u28 28),(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4422 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5159 u84 84) u107 107),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z5748 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,(R Z7424 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z582,(R Z4702 u124 124),Z582,Z582⟩,⟨Z1378,Z5271,Z1378,Z1378⟩,⟨(R u63 Z2413 63),Z6784,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3596,Z7622,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R Z7819 u44 44),(R u1 Z42 1)⟩,⟨(R u48 Z776 48),(R Z4937 u90 90),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1791,(R Z5473 u107 107),Z1791,Z1791⟩,⟨(R Z2692 u56 56),Z6932,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z297,(R Z4160 u84 84),Z297,Z297⟩,⟨Z969,(R Z5065 u84 84),Z969,Z969⟩,⟨(R Z1945 u46 46),(R (R Z5609 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2963 121),(R Z7192 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z453,(R (R Z4447 u32 32) u96 96),Z453,Z453⟩,⟨(R u71 Z1158 71),(R Z5197 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5802 u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3425,(R Z7470 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z598,Z4778,Z598,Z598⟩,⟨Z1461,(R Z5315 u90 90),Z1461,Z1461⟩,⟨(R u57 Z2516 57),(R Z6808 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3649,(R Z7688 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R Z7843 u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z825 1),Z4967,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1831,(R (R (R Z5519 u32 32) u96 96) u124 124),Z1831,Z1831⟩,⟨Z2761,(R Z6996 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z328 71),Z4239,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1032,(R Z5096 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R (R Z5643 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),(R (R Z7255 u28 28) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z489 u90 90),Z4490,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5220 u124 124),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z6645 u116 116),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3472,(R Z7518 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z644,(R (R Z4828 u32 32) u96 96),Z644,Z644⟩,⟨(R u63 Z1568 63),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2567,Z6833,Z2567,Z2567⟩,⟨Z3708,(R (R Z7737 u28 28) u44 44),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3774,(R Z7760 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z4870 u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5391 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R (R Z6859 u44 44) u98 98),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4032,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z879,Z5006,Z879,Z879⟩,⟨Z1894,(R Z5551 u107 107),Z1894,Z1894⟩,⟨(R u63 Z2843 63),(R Z7072 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4298 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1077,(R Z5133 u84 84),Z1077,Z1077⟩,⟨(R u48 Z2048 48),(R Z5715 u124 124),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3327,(R Z7359 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z547,(R Z4592 u107 107),Z547,Z547⟩,⟨Z1341,Z5250,Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6754 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3564,(R Z7591 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R Z7793 u44 44),(R u65 Z30 65)⟩,⟨(R u71 Z740 71),(R Z4921 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,(R (R Z5435 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2665,(R Z6881 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z285,Z4106,Z285,Z285⟩,⟨Z938,Z5042,Z938,Z938⟩,⟨Z1922,(R (R Z5592 u32 32) u96 96),Z1922,Z1922⟩,⟨(R u57 Z2939 57),(R Z7136 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4428 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5167 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2102 57),(R (R Z5759 u107 107) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3378,(R Z7444 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z586,Z4745,Z586,Z586⟩,⟨Z1388,(R Z5281 u107 107),Z1388,Z1388⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6788,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3611,(R Z7630 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7824,(R u65 Z62 65)⟩,⟨(R Z805 u96 96),(R Z4942 u90 90),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1814,Z5482,Z1814,Z1814⟩,⟨Z2723,(R Z6942 u44 44),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z306 7),(R Z4172 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z976,(R (R Z5073 u84 84) u90 90),Z976,Z976⟩,⟨Z1954,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1954,Z1954⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7201,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z460,(R (R Z4453 u32 32) u96 96),Z460,Z460⟩,⟨(R u71 Z1167 71),(R Z5202 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2186 u98 98) u122 122),(R (R Z5812 u107 107) u124 124),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3441,(R Z7483 u44 44),Z3441,Z3441⟩⟩,⟨⟨Z621,(R (R Z4790 u90 90) u107 107),Z621,Z621⟩,⟨Z1484,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1484,Z1484⟩,⟨Z2530,Z6812,Z2530,Z2530⟩,⟨Z3663,(R Z7701 u44 44),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,Z3955,(R Z7850 u44 44),Z141⟩,⟨(R u65 Z845 65),Z4973,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1842 u44 44),Z5524,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7009 u98 98),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1050,(R Z5105 u84 84),Z1050,Z1050⟩,⟨(R u7 Z1997 7),Z5659,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7269 u98 98),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z493,Z4498,Z493,Z493⟩,⟨Z1235,Z5225,Z1235,Z1235⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6720,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3501,(R (R Z7527 u28 28) u44 44),Z3501,Z3501⟩⟩,⟨⟨Z650,(R (R Z4833 u32 32) u96 96),Z650,Z650⟩,⟨(R Z1574 u32 32),(R Z5358 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2576,(R Z6839 u28 28),Z2576,Z2576⟩,⟨Z3715,(R (R Z7741 u28 28) u98 98),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R (R (R Z7764 u28 28) u44 44) u116 116),(R u1 Z17 1)⟩,⟨(R u7 Z707 7),Z4889,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1706 u98 98),(R Z5403 u90 90),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2651,Z6863,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4052 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z887,Z5015,Z887,Z887⟩,⟨Z1899,Z5560,Z1899,Z1899⟩,⟨(R u120 Z2855 120),Z7092,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4319 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1086,(R Z5143 u84 84),Z1086,Z1086⟩,⟨(R u120 Z2068 120),Z5726,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3339,Z7398,Z3339,Z3339⟩⟩,⟨⟨Z573,(R Z4606 u107 107),Z573,Z573⟩,⟨(R Z1363 u28 28),Z5258,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z6761,Z2401,Z2401⟩,⟨Z3570,(R (R Z7595 u28 28) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R Z7800 u98 98),(R u65 Z34 65)⟩,⟨(R u71 Z748 71),Z4925,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R (R (R Z5441 u32 32) u96 96) u124 124),Z1765,Z1765⟩,⟨Z2674,Z6889,Z2674,Z2674⟩⟩,⟨⟨Z289,(R (R Z4128 u84 84) u90 90),Z289,Z289⟩,⟨Z954,(R Z5049 u124 124),Z954,Z954⟩,⟨Z1927,(R (R Z5598 u32 32) u96 96),Z1927,Z1927⟩,⟨(R u57 Z2946 57),(R (R Z7150 u98 98) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4434 u32 32) u96 96) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1137 7),(R Z5179 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z5774,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,(R (R Z7449 u28 28) u44 44),Z3385,Z3385⟩⟩,⟨⟨Z590,(R Z4756 u84 84),Z590,Z590⟩,⟨Z1392,(R Z5290 u124 124),Z1392,Z1392⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),Z6795,(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3632,(R (R Z7648 u28 28) u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R Z7829 u44 44),(R u65 Z67 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4948 u90 90),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1818,(R (R Z5509 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2732,(R Z6961 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4201 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z983,(R (R Z5080 u84 84) u90 90),Z983,Z983⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z5621 u32 32) u96 96) u107 107),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z3020 57),Z7229,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z470,(R (R (R Z4461 u32 32) u96 96) u124 124),Z470,Z470⟩,⟨(R u71 Z1174 71),(R (R Z5209 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2204,Z5828,Z2204,Z2204⟩,⟨Z3449,Z7490,Z3449,Z3449⟩⟩,⟨⟨Z628,(R (R Z4797 u90 90) u124 124),Z628,Z628⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5338 u90 90) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z6818,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3672,(R Z7716 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z163,(R Z3986 u90 90),Z163,Z163⟩,⟨(R u65 Z853 65),(R (R Z4979 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1862,Z5532,Z1862,Z1862⟩,⟨(R u62 Z2780 62),(R Z7031 u44 44),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4272 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1056,(R (R Z5113 u84 84) u124 124),Z1056,Z1056⟩,⟨(R u71 Z2013 71),(R Z5670 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z3228 63),(R Z7276 u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z517,Z4532,Z517,Z517⟩,⟨(R u57 Z1245 57),Z5231,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,Z6726,Z2310,Z2310⟩,⟨Z3512,(R Z7550 u116 116),Z3512,Z3512⟩⟩,⟨⟨Z654,Z4844,Z654,Z654⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5368 u90 90),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2584,(R (R Z6844 u28 28) u44 44),Z2584,Z2584⟩,⟨Z3722,(R (R Z7745 u28 28) u98 98),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R (R Z7768 u28 28) u116 116),(R u65 Z21 65)⟩,⟨(R u7 Z716 7),(R Z4907 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1718,(R (R Z5413 u90 90) u124 124),Z1718,Z1718⟩,⟨Z2657,(R Z6867 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z265,(R (R Z4071 u32 32) u96 96),Z265,Z265⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5021 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1905,(R Z5575 u124 124),Z1905,Z1905⟩,⟨(R Z2877 u127 127),(R Z7105 u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z387,(R Z4386 u107 107),Z387,Z387⟩,⟨Z1103,(R Z5152 u84 84),Z1103,Z1103⟩,⟨(R Z2078 u112 112),Z5739,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3353,(R Z7413 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z578,(R Z4642 u124 124),Z578,Z578⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨(R u48 Z2406 48),Z6780,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3589,Z7612,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R (R Z7810 u98 98) u116 116),(R u1 Z38 1)⟩,⟨Z758,Z4931,Z758,Z758⟩,⟨Z1779,(R Z5462 u124 124),Z1779,Z1779⟩,⟨Z2681,Z6920,Z2681,Z2681⟩⟩,⟨⟨Z293,(R Z4144 u84 84),Z293,Z293⟩,⟨(R Z964 u84 84),(R Z5059 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1934,(R (R Z5603 u32 32) u96 96),Z1934,Z1934⟩,⟨(R u121 Z2956 121),(R Z7156 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,(R (R Z4439 u32 32) u96 96),Z440,Z440⟩,⟨(R u7 Z1145 7),(R (R Z5188 u84 84) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,(R Z5784 u124 124),Z2145,Z2145⟩,⟨Z3413,(R (R Z7464 u44 44) u98 98),Z3413,Z3413⟩⟩,⟨⟨Z594,(R (R Z4766 u84 84) u124 124),Z594,Z594⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z5303,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2507,Z6801,Z2507,Z2507⟩,⟨Z3642,(R Z7674 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R Z7837 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z817 1),Z4960,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,(R (R Z5513 u32 32) u96 96),Z1824,Z1824⟩,⟨(R Z2743 u61 61),(R Z6990 u116 116),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4212,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z995 u28 28),(R Z5088 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1984 7),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7248 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z481,Z4470,Z481,Z481⟩,⟨Z1194,Z5214,Z1194,Z1194⟩,⟨(R Z2212 u44 44),(R Z5855 u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3458,(R Z7499 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z635,Z4822,Z635,Z635⟩,⟨(R Z1499 u125 125),(R (R (R (R Z5343 u32 32) u90 90) u96 96) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2550 121),(R Z6829 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3690,(R (R Z7733 u28 28) u98 98),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z185,Z4008,Z185,Z185⟩,⟨Z864,(R (R Z4983 u32 32) u96 96),Z864,Z864⟩,⟨(R (R Z1868 u98 98) u116 116),Z5537,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u62 Z2792 62),(R Z7049 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4278 u90 90) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1064,(R (R (R (R Z5118 u32 32) u84 84) u96 96) u107 107),Z1064,Z1064⟩,⟨(R u71 Z2021 71),Z5694,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7290 u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z525,Z4560,Z525,Z525⟩,⟨(R u121 Z1277 121),(R (R Z5237 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6737,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3525,(R Z7564 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4854,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R Z5377 u90 90),Z1659,Z1659⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6849,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3738,(R Z7751 u28 28),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R Z7756 u28 28),(R u1 Z6 1)⟩,⟨Z689,Z4864,Z689,Z689⟩,⟨(R u1 Z1672 1),(R (R Z5385 u90 90) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R Z6856 u98 98),Z2620,Z2620⟩⟩,⟨⟨(R Z192 u84 84),Z4020,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z875,Z4997,Z875,Z875⟩,⟨Z1879,Z5546,Z1879,Z1879⟩,⟨(R u63 Z2839 63),(R Z7064 u44 44),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4292 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1074,(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124),Z1074,Z1074⟩,⟨(R u48 Z2035 48),Z5711,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3321,(R Z7322 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z544 u107 107),Z4574,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5243 u32 32) u96 96),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,(R Z6744 u44 44),Z2336,Z2336⟩,⟨Z3547,(R Z7588 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3817,(R Z7789 u116 116),(R u65 Z27 65)⟩,⟨(R u71 Z733 71),(R Z4916 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R (R Z5432 u32 32) u96 96),Z1729,Z1729⟩,⟨(R Z2662 u116 116),(R Z6878 u44 44),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z271,Z4092,Z271,Z271⟩,⟨Z917,Z5030,Z917,Z917⟩,⟨Z1919,(R (R Z5588 u32 32) u96 96),Z1919,Z1919⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z7133 u28 28) u44 44),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4425 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1125 u118 118),(R (R Z5160 u84 84) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2097 57),(R Z5753 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3373,(R Z7434 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z583,(R (R Z4738 u32 32) u96 96),Z583,Z583⟩,⟨Z1379,Z5272,Z1379,Z1379⟩,⟨(R u63 Z2418 63),(R Z6785 u98 98),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3608,(R Z7625 u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R Z7821 u116 116),(R u1 Z43 1)⟩,⟨(R Z779 u32 32),(R (R (R Z4939 u32 32) u90 90) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1794,(R Z5475 u107 107),Z1794,Z1794⟩,⟨Z2719,Z6934,Z2719,Z2719⟩⟩,⟨⟨Z298,(R Z4166 u84 84),Z298,Z298⟩,⟨Z971,(R Z5068 u84 84),Z971,Z971⟩,⟨(R Z1948 u46 46),(R (R Z5611 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7193,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z456,(R (R Z4448 u32 32) u96 96),Z456,Z456⟩,⟨(R u71 Z1161 71),(R Z5198 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,(R Z5803 u107 107),Z2166,Z2166⟩,⟨Z3427,Z7471,Z3427,Z3427⟩⟩,⟨⟨Z599,Z4779,Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5321 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z6809,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R (R Z7689 u28 28) u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,(R (R Z7844 u44 44) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z827 1),Z4968,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1834,Z5521,Z1834,Z1834⟩,⟨Z2764,(R (R Z6997 u28 28) u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z329 71),Z4240,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1044,(R Z5097 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R Z7261 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4494,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u120 Z1212 120),(R (R Z5222 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2290 u107 107) u112 112),(R Z6689 u44 44),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3488,(R Z7520 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z646,(R (R (R Z4829 u32 32) u96 96) u107 107),Z646,Z646⟩,⟨(R u63 Z1569 63),(R (R (R (R Z5350 u32 32) u90 90) u96 96) u124 124),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2570,Z6834,Z2570,Z2570⟩,⟨Z3710,(R Z7738 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R (R Z7761 u28 28) u116 116),(R u1 Z14 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z4871 u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5392 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,(R Z6860 u98 98),Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4036,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z882,Z5007,Z882,Z882⟩,⟨Z1895,(R Z5553 u107 107),Z1895,Z1895⟩,⟨(R Z2848 u56 56),Z7076,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4299 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,(R (R Z5136 u84 84) u124 124),Z1079,Z1079⟩,⟨(R Z2053 u56 56),(R Z5719 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3328,(R (R Z7360 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z548,(R Z4597 u107 107),Z548,Z548⟩,⟨Z1353,Z5253,Z1353,Z1353⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6756 u98 98),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3566,(R Z7592 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R Z7797 u98 98),(R u65 Z31 65)⟩,⟨(R u71 Z742 71),Z4922,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1736,(R (R Z5437 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2668,Z6882,Z2668,Z2668⟩⟩,⟨⟨Z286,Z4108,Z286,Z286⟩,⟨Z940,Z5043,Z940,Z940⟩,⟨Z1923,(R (R Z5593 u32 32) u96 96),Z1923,Z1923⟩,⟨(R u57 Z2940 57),(R Z7137 u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4429 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1129,(R Z5168 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z5762,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3380,(R (R Z7445 u28 28) u98 98),Z3380,Z3380⟩⟩,⟨⟨Z587,Z4746,Z587,Z587⟩,⟨Z1389,(R (R Z5283 u107 107) u124 124),Z1389,Z1389⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6789 u44 44),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3613,Z7631,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R Z7825 u116 116),(R u65 Z63 65)⟩,⟨(R Z806 u112 112),(R (R Z4943 u90 90) u107 107),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R Z1815 u107 107),(R Z5486 u124 124),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2725,(R Z6944 u116 116),Z2725,Z2725⟩⟩,⟨⟨(R u7 Z316 7),(R Z4176 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z977,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),Z977,Z977⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z5617 u32 32) u96 96) u107 107),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7205 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z461,(R (R Z4454 u32 32) u96 96),Z461,Z461⟩,⟨(R u71 Z1169 71),(R Z5204 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z5823,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3443,(R (R Z7484 u44 44) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z623,(R Z4793 u90 90),Z623,Z623⟩,⟨Z1485,(R (R Z5331 u90 90) u107 107),Z1485,Z1485⟩,⟨(R u121 Z2535 121),Z6813,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,(R (R Z7708 u44 44) u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z157,(R Z3967 u124 124),(R (R Z7851 u44 44) u116 116),Z157⟩,⟨(R u65 Z847 65),Z4974,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1849,Z5526,Z1849,Z1849⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7013 u98 98),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4266 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1051,(R (R Z5106 u84 84) u107 107),Z1051,Z1051⟩,⟨(R u71 Z2007 71),(R Z5661 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7270 u98 98) u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z503,(R Z4506 u124 124),Z503,Z503⟩,⟨(R u57 Z1239 57),(R Z5226 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6723 u98 98),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3503,(R Z7528 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z651,(R (R Z4834 u32 32) u96 96),Z651,Z651⟩,⟨Z1590,(R Z5363 u90 90),Z1590,Z1590⟩,⟨Z2579,(R (R Z6840 u28 28) u98 98),Z2579,Z2579⟩,⟨Z3716,(R (R Z7742 u28 28) u98 98),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R (R Z7765 u28 28) u44 44),(R u1 Z18 1)⟩,⟨(R u7 Z710 7),Z4890,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1714,(R Z5404 u90 90),Z1714,Z1714⟩,⟨Z2652,Z6864,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4058 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z897,Z5016,Z897,Z897⟩,⟨Z1900,Z5562,Z1900,Z1900⟩,⟨(R u120 Z2857 120),Z7096,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4320 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1088,(R Z5144 u84 84),Z1088,Z1088⟩,⟨Z2069,Z5728,Z2069,Z2069⟩,⟨Z3341,(R Z7401 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z574,(R (R Z4614 u107 107) u124 124),Z574,Z574⟩,⟨(R Z1364 u28 28),(R Z5259 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2402 48),(R Z6762 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3572,(R Z7596 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3839,(R (R Z7801 u98 98) u116 116),Z35⟩,⟨(R u71 Z749 71),Z4926,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1767,Z5449,Z1767,Z1767⟩,⟨Z2675,(R Z6891 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z290,(R (R (R Z4139 u32 32) u84 84) u96 96),Z290,Z290⟩,⟨Z956,(R Z5052 u124 124),Z956,Z956⟩,⟨Z1928,(R (R (R Z5599 u32 32) u96 96) u107 107),Z1928,Z1928⟩,⟨(R u57 Z2947 57),(R Z7151 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4435 u32 32) u96 96) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1139 7),(R (R Z5181 u84 84) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z5775,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,(R Z7450 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z591,(R Z4760 u84 84),Z591,Z591⟩,⟨Z1393,Z5298,Z1393,Z1393⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z6796 u28 28),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3633,(R Z7649 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R Z7830 u116 116),(R u65 Z69 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z4950 u90 90) u124 124),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1819,(R (R Z5510 u32 32) u96 96),Z1819,Z1819⟩,⟨Z2735,(R Z6969 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4202 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z986,(R (R Z5083 u84 84) u90 90),Z986,Z986⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R (R Z5623 u32 32) u96 96) u107 107) u124 124),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z3021 57),Z7235,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z473,(R (R (R Z4462 u32 32) u96 96) u124 124),Z473,Z473⟩,⟨(R u71 Z1175 71),Z5211,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,(R Z5830 u124 124),Z2207,Z2207⟩,⟨Z3451,(R Z7491 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z629,(R (R Z4800 u32 32) u96 96),Z629,Z629⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5340 u32 32) u90 90) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2544 121),Z6822,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3675,(R Z7727 u44 44),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z164,(R Z3988 u90 90),Z164,Z164⟩,⟨(R u65 Z854 65),(R (R Z4980 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z5533 u107 107),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u62 Z2781 62),(R (R Z7032 u44 44) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4274 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1058,(R (R (R Z5115 u32 32) u84 84) u96 96),Z1058,Z1058⟩,⟨(R u71 Z2016 71),(R Z5672 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z3231 63),(R Z7287 u44 44),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z518,Z4536,Z518,Z518⟩,⟨(R u57 Z1248 57),(R Z5233 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,(R Z6729 u116 116),Z2313,Z2313⟩,⟨Z3521,(R Z7559 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z657,Z4849,Z657,Z657⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5369 u90 90),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2585,(R Z6845 u28 28),Z2585,Z2585⟩,⟨Z3733,(R (R (R Z7746 u28 28) u98 98) u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,(R Z7770 u98 98),(R u65 Z22 65)⟩,⟨(R u7 Z719 7),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R (R Z5418 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2658,(R Z6872 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z267,Z4080,Z267,Z267⟩,⟨(R Z913 u84 84),(R Z5023 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1908,Z5577,Z1908,Z1908⟩,⟨(R u128 (R u120 Z2912 120) 128),(R Z7126 u116 116),(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4392,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1105,(R Z5153 u84 84),Z1105,Z1105⟩,⟨Z2083,(R Z5741 u124 124),Z2083,Z2083⟩,⟨Z3355,(R Z7415 u98 98),Z3355,Z3355⟩⟩,⟨⟨Z579,Z4676,Z579,Z579⟩,⟨Z1372,Z5264,Z1372,Z1372⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6781,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3591,Z7615,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R (R Z7812 u44 44) u98 98),(R u1 Z39 1)⟩,⟨(R u48 Z762 48),Z4932,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1787,Z5467,Z1787,Z1787⟩,⟨Z2682,(R Z6922 u28 28),Z2682,Z2682⟩⟩,⟨⟨Z294,(R Z4148 u84 84),Z294,Z294⟩,⟨(R Z966 u84 84),(R (R (R Z5060 u32 32) u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1936,(R (R Z5604 u32 32) u96 96),Z1936,Z1936⟩,⟨(R u121 Z2957 121),(R Z7163 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z446,(R (R Z4440 u32 32) u96 96),Z446,Z446⟩,⟨(R u7 Z1146 7),(R Z5193 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5790 u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3415,(R Z7465 u98 98),Z3415,Z3415⟩⟩,⟨⟨Z595,Z4770,Z595,Z595⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5305 u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u57 Z2509 57),Z6803,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R (R Z7683 u44 44) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R (R Z7838 u44 44) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z819 1),Z4962,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1825,(R (R Z5515 u32 32) u96 96),Z1825,Z1825⟩,⟨(R Z2744 u61 61),(R Z6992 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4232,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z996 u28 28),(R (R (R Z5089 u32 32) u84 84) u96 96),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1986 7),(R (R Z5638 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7249 u28 28) u98 98),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z484,Z4474,Z484,Z484⟩,⟨(R Z1203 u32 32),Z5216,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2213 u44 44),(R Z5858 u124 124),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3469,(R Z7502 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z637,(R Z4824 u124 124),Z637,Z637⟩,⟨Z1553,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1553,Z1553⟩,⟨(R u121 Z2551 121),Z6830,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3691,(R Z7734 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4010,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z866,(R (R Z4985 u32 32) u96 96),Z866,Z866⟩,⟨(R Z1869 u116 116),Z5538,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2795 u56 56),(R Z7051 u116 116),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4282 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1067,(R (R (R Z5119 u32 32) u84 84) u96 96),Z1067,Z1067⟩,⟨(R u71 Z2022 71),(R Z5696 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7295,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z531,Z4566,Z531,Z531⟩,⟨(R u121 Z1279 121),(R (R (R Z5238 u32 32) u96 96) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6738 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3531,(R Z7568 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4855,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5378 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z6851,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3739,(R (R Z7752 u28 28) u116 116),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36012 ok36012)
