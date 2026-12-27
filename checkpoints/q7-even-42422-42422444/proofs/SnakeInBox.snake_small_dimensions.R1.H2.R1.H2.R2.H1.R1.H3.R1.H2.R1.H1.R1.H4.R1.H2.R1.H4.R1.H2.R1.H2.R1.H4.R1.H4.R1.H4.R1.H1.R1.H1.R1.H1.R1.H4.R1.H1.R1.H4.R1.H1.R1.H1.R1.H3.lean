import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s19844 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026922976333217844) (lf 57349) (lf 57349)) (lf 1400875) (lf 8120967193) (lf 3457393)) (node (node (lf 647215) (lf 112158239719478) (lf 647215) (lf 647215)) (lf 11879694508) (lf 131407277777095) (lf 702645111196188696)) (node (node (lf 18143619768341) (lf 918844281589432392) (lf 18143619768341) (lf 18143619768341)) (lf 1630279) (lf 1859763) (lf 954848888547082268)) (node (node (lf 14966579355) (lf 127553416003606) (lf 14966579355) (lf 14966579355)) (lf 62128917192781) (lf 3408169) (lf 8053850152))) (node (node (node (lf 1597587) (lf 963880277192015924) (lf 1597587) (lf 1597587)) (lf 26941055131685) (lf 122060489179290) (lf 774702707851493400)) (node (node (lf 3288604689) (lf 102261024358458) (lf 3288604689) (lf 3288604689)) (lf 34638576050203) (lf 62129454243881) (lf 83567179104280)) (node (node (lf 84122707067016) (lf 1026932873280389196) (lf 84122707067016) (lf 84122707067016)) (lf 57729796874249) (lf 1827007) (lf 1026906483658850332)) (node (node (lf 88521357631641) (lf 114360350015526) (lf 88521357631641) (lf 88521357631641)) (lf 14295916691) (lf 3162439) (lf 1026915279751774252))) (node (node (node (lf 79790579942186610048679940) (lf 116555749425204) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719403) (lf 6510223393) (lf 112155286732811)) (node (node (lf 1812127763) (lf 954875276826345536) (lf 1812127763) (lf 1812127763)) (lf 434221) (lf 1630363545429098538) (lf 963853888912883736)) (node (node (lf 18143888236565) (lf 117655261151318) (lf 18143888236565) (lf 18143888236565)) (lf 129206375243971) (lf 3178765) (lf 109955995041832)) (node (node (lf 12013887651) (lf 127558247841886) (lf 12013887651) (lf 12013887651)) (lf 52232641372183) (lf 3293521) (lf 1026915279751872556))) (node (node (node (lf 81000833945388945089052676) (lf 1035953265466703924) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 16040452263) (lf 1603338648727339044) (lf 116557292929088)) (node (node (lf 117108525670547) (lf 119853210615872) (lf 117108525670547) (lf 117108525670547)) (lf 14161633475) (lf 16040943847) (lf 963853890657894424)) (node (node (lf 2214846491) (lf 108860778528776) (lf 2214846491) (lf 2214846491)) (lf 114362968260748) (lf 3162391) (lf 6442975272)) (node (lf 56628540153895) (lf 8120885333) (lf 3318163) (lf 94566053838892)))) (node (node (node (node (lf 548869) (lf 109955995140148) (lf 548869) (lf 548869)) (lf 102816082665643) (lf 12691900407449786056728) (lf 3424627)) (node (node (lf 1433745) (lf 116556286296118) (lf 1433745) (lf 1433745)) (lf 11879678096) (lf 135805726941383) (lf 83569326489624)) (node (node (lf 2214797335) (lf 954873079682203720) (lf 2214797335) (lf 2214797335)) (lf 118210990497987) (lf 8121147479) (lf 1026906483658752028)) (node (node (lf 1318945) (lf 91270202834976) (lf 1318945) (lf 1318945)) (lf 101553901350691461298487312) (lf 3195179) (lf 126451354222632))) (node (node (node (lf 1409359877) (lf 954875276826345524) (lf 1409359877) (lf 1409359877)) (lf 26941055082509) (lf 12913153249393756520526) (lf 85770967187484)) (node (node (lf 10805715085) (lf 102262634971194) (lf 10805715085) (lf 10805715085)) (lf 102816351084699) (lf 66527500738633) (lf 963853888912785432)) (node (node (lf 85231410240267290920763402) (lf 963886874932985940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 13490512009) (lf 135255903944894) (lf 85769960554524)) (node (node (lf 88521290514576) (lf 96768432144426) (lf 88521290514576) (lf 88521290514576)) (lf 14698569923) (lf 3342663) (lf 94566053478444))) (node (node (node (lf 110511187435657) (lf 1053959967663112244) (lf 110511187435657) (lf 110511187435657)) (lf 4228243499) (lf 7181492323) (lf 117653515960331)) (node (node (lf 14161191059) (lf 981901273039798336) (lf 14161191059) (lf 14161191059)) (lf 35738356211759) (lf 131407411765419) (lf 83570400428056)) (node (node (lf 18143888187405) (lf 125352379449440) (lf 18143888187405) (lf 18143888187405)) (lf 128656552321218) (lf 3293453) (lf 125351036878888)) (node (lf 29140078370853) (lf 135804653068487) (lf 3227993) (lf 94566053576748))) (node (node (node (lf 95118293082253) (lf 126451891093556) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622125) (lf 15369789605) (lf 119852807749643)) (node (node (lf 116558434312338) (lf 125351037239360) (lf 116558434312338) (lf 116558434312338)) (lf 15369576643) (lf 62129856913489) (lf 83570400690200)) (node (node (lf 2080595991) (lf 8560181037701221892104) (lf 2080595991) (lf 2080595991)) (lf 7449747535) (lf 3326231) (lf 8053588008)) (node (lf 26940786663461) (lf 6510272537) (lf 3391845) (lf 116553870131252)))) (node (node (node (node (lf 548875) (lf 119852807749684) (lf 548875) (lf 548875)) (lf 129205167038635) (lf 1558297154224275530) (lf 3424633)) (node (node (lf 1187857) (lf 126450683084854) (lf 1187857) (lf 1187857)) (lf 12550824099) (lf 9076843046387410583718) (lf 774702703086764056)) (node (node (lf 1677893641) (lf 963880279473832008) (lf 1677893641) (lf 1677893641)) (lf 1035945575395639430) (lf 2023655) (lf 85769960456220)) (node (node (lf 53330676293661) (lf 93469494558756) (lf 53330676293661) (lf 53330676293661)) (lf 114912656949392) (lf 3260721) (lf 837764092583641132))) (node (node (node (lf 73735) (lf 1035940071326974004) (lf 73735) (lf 73735)) (lf 95119232770189) (lf 14967070935) (lf 94561490010123)) (node (node (lf 11879456905) (lf 954865382027067450) (lf 11879456905) (lf 11879456905)) (lf 102816283967642) (lf 66527500509225) (lf 1035911484024455192)) (node (node (lf 102814874558611) (lf 116556286394452) (lf 102814874558611) (lf 102814874558611)) (lf 15638012041) (lf 3482023) (lf 94562295316520)) (node (node (lf 2886000675) (lf 114362497499206) (lf 2886000675) (lf 2886000675)) (lf 186922681647124) (lf 3391821) (lf 1026915279751790636))) (node (node (node (lf 109961364447366) (lf 1026940568519524404) (lf 109961364447366) (lf 109961364447366)) (lf 11879702699) (lf 15369789603) (lf 126450682724363)) (node (node (lf 12013756563) (lf 1053958868151468096) (lf 12013756563) (lf 12013756563)) (lf 35738356162593) (lf 129207784521898) (lf 900803494800850968)) (node (node (lf 88521223397525) (lf 125352379547748) (lf 88521223397525) (lf 88521223397525)) (lf 44535388921869) (lf 3244303) (lf 102258876825640)) (node (lf 88255274378863047984037892) (lf 1108007568553951430) (lf 3391835) (lf 918828888426643500))) (node (node (node (lf 94568470151309) (lf 109955995140150) (lf 94568470151309) (lf 94568470151309)) (lf 62125695672361) (lf 61029942616135) (lf 125351036977163)) (node (node (lf 84023517546408279848181766) (lf 1053967664244621376) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 14295867593) (lf 1657386792662138928) (lf 85766202261532)) (node (node (lf 6375596055) (lf 114358605185036) (lf 6375596055) (lf 6375596055)) (lf 6375989319) (lf 3277083) (lf 109959216431144)) (node (lf 57727649128487) (lf 6510256201) (lf 3391851) (lf 125351036895284)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128649974513716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 837765199746654370) (lf 122610245001371) (lf 3187075)) (node (node (lf 5435957261) (lf 918836583665762362) (lf 5435957261) (lf 5435957261)) (lf 1387137825643986964) (lf 62129454243941) (lf 774702706307989528)) (node (node (lf 88520954929289) (lf 109959216758856) (lf 88520954929289) (lf 88520954929289)) (lf 7047028807) (lf 2023663) (lf 954848888547180572)) (node (node (lf 87046201075363972919820312) (lf 96768163708966) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 6107619411) (lf 3359031) (lf 954857684640104492))) (node (node (node (lf 1237127) (lf 116554675683380) (lf 1237127) (lf 1237127)) (lf 96768634470540) (lf 122610177982622) (lf 3624304651)) (node (node (lf 14027202705) (lf 109957605818432) (lf 14027202705) (lf 14027202705)) (lf 483357) (lf 15638233288) (lf 83567179120664)) (node (node (lf 837756402579759250) (lf 1035944470044786772) (lf 837756402579759250) (lf 837756402579759250)) (lf 58829979623499) (lf 3227913) (lf 1026915279751708712)) (node (node (lf 15235063971) (lf 122059347443786) (lf 15235063971) (lf 15235063971)) (lf 6376054855) (lf 3178833) (lf 954857684640202796))) (node (node (node (lf 352267) (lf 126450683084852) (lf 352267) (lf 352267)) (lf 11745452199) (lf 15772442819) (lf 102258876825611)) (node (node (lf 83417800140907063963435012) (lf 1026938369496236096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1663171) (lf 62129856897071) (lf 7896161310237346398232)) (node (node (lf 87971467575444) (lf 87970057289736) (lf 87971467575444) (lf 87971467575444)) (lf 14027432139) (lf 3178773) (lf 102262634922024)) (node (lf 15302172834) (lf 1108007568553853078) (lf 3162463) (lf 963864885774172204))) (node (node (node (lf 385041) (lf 8053588022) (lf 385041) (lf 385041)) (lf 91880723694654925561987088) (lf 108203214782563847118798886) (lf 8053587979)) (node (node (lf 7895918115861830975622) (lf 126451354222656) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 116561924391106) (lf 2023651) (lf 85765531271196)) (node (node (lf 12819112095) (lf 127553281785876) (lf 12819112095) (lf 12819112095)) (lf 53331750412365) (lf 3244321) (lf 117654187327528)) (node (lf 57727112224777) (lf 5704851481) (lf 3309935) (lf 900822184887795764))))) (node (node (node (node (node (lf 90117) (lf 1035930175722176564) (lf 90117) (lf 90117)) (lf 90067113590792198824411146) (lf 8120770585) (lf 3482023)) (node (node (lf 81605370723245044590002182) (lf 963886874261880886) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 97318457409680) (lf 131407277777063) (lf 83566373699608)) (node (node (lf 13745439023113) (lf 918844283200045128) (lf 13745439023113) (lf 13745439023113)) (lf 98530627489893313900199942) (lf 1728691) (lf 963856087936040988)) (node (node (lf 12819095703) (lf 91269800181786) (lf 12819095703) (lf 12819095703)) (lf 62128917192777) (lf 3457321) (lf 1035953265466703912))) (node (node (node (lf 1597603) (lf 109957605818420) (lf 1597603) (lf 1597603)) (lf 26941055131661) (lf 120410617757850) (lf 83571943833624)) (node (node (lf 5436088337) (lf 1026922976333267002) (lf 5436088337) (lf 5436088337)) (lf 105015911276715) (lf 66527500754985) (lf 900803493190074392)) (node (node (lf 87971199107208) (lf 1035940071998275660) (lf 87971199107208) (lf 87971199107208)) (lf 7047028745) (lf 16577847519) (lf 1035913683047809052)) (node (node (lf 88521223381137) (lf 122056931524646) (lf 88521223381137) (lf 88521223381137)) (lf 14698602707) (lf 3211591) (lf 1035922479140732972))) (node (node (node (lf 79791760533807327459983364) (lf 116556286296116) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 1859683) (lf 116557292929076)) (node (node (lf 10134659219) (lf 1026932871938015296) (lf 10134659219) (lf 10134659219)) (lf 434205) (lf 1630361895557480490) (lf 83569326686232)) (node (node (lf 18143888236557) (lf 117655798022230) (lf 18143888236557) (lf 18143888236557)) (lf 129207314784459) (lf 3195149) (lf 112155286732840)) (node (node (lf 15235113123) (lf 130857453863016) (lf 15235113123) (lf 15235113123)) (lf 122609976631495) (lf 3342673) (lf 1035922479140831276))) (node (node (node (lf 81000834017446539126980612) (lf 125351842578484) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 16040583343) (lf 1603338648727339044) (lf 116553870213131)) (node (node (lf 117108525703317) (lf 1026940568519524416) (lf 117108525703317) (lf 117108525703317)) (lf 15235375299) (lf 16040943791) (lf 963853891194765336)) (node (node (lf 2214846487) (lf 114358336749576) (lf 2214846487) (lf 2214846487)) (lf 5436465227) (lf 3211543) (lf 125351036977192)) (node (lf 95668720124038) (lf 5839167513) (lf 3342687) (lf 1026915280557473836)))) (node (node (node (node (lf 155655) (lf 112155286831156) (lf 155655) (lf 155655)) (lf 129204361732267) (lf 12691900407449651839000) (lf 3252619)) (node (node (lf 1302663) (lf 117654187327542) (lf 1302663) (lf 1302663)) (lf 1466419) (lf 9076870068535266394310) (lf 83570400231448)) (node (node (lf 1677910025) (lf 954873080219074632) (lf 1677910025) (lf 1677910025)) (lf 127008023060679) (lf 8121147447) (lf 1035913683047710748)) (node (node (lf 35736342749213) (lf 114359947362336) (lf 35736342749213) (lf 35736342749213)) (lf 101553901350691461298454544) (lf 3244331) (lf 126451891093544))) (node (node (node (lf 2483101701) (lf 963882476215304244) (lf 2483101701) (lf 2483101701)) (lf 3288702989) (lf 105784551419033653416149022) (lf 85766202163211)) (node (node (lf 11879456909) (lf 7822320309438543102010) (lf 11879456909) (lf 11879456909)) (lf 104466155454634) (lf 66527500738601) (lf 981868287690702872)) (node (node (lf 85232590831888008332066826) (lf 963886876006727764) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 128107132035271) (lf 3260675) (lf 900805693824106524)) (node (node (lf 88521290481808) (lf 127554758180906) (lf 88521290481808) (lf 88521290481808)) (lf 14698569875) (lf 3162443) (lf 837764092583657516))) (node (node (node (lf 83572548509830) (lf 117655261069364) (lf 83572548509830) (lf 83572548509830)) (lf 7449468971) (lf 15504023779) (lf 119852807651339)) (node (node (lf 10403111059) (lf 116554675683392) (lf 10403111059) (lf 10403111059)) (lf 12819325103) (lf 130857656139978) (lf 7527172385566955733016)) (node (node (lf 2214830101) (lf 8053981280) (lf 2214830101) (lf 2214830101)) (lf 128657491853515) (lf 3326221) (lf 126450682724392)) (node (lf 55528357437477) (lf 122609976533143) (lf 3277145) (lf 7822320301741961707564))) (node (node (node (lf 112710479126669) (lf 128650914381876) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 15638241445) (lf 6442975239)) (node (node (lf 116558702747794) (lf 126450683084864) (lf 116558702747794) (lf 116558702747794)) (lf 14295867587) (lf 62129856716849) (lf 83570937561112)) (node (node (lf 4228112411) (lf 8560226073697495678984) (lf 4228112411) (lf 4228112411)) (lf 5302214727) (lf 3162395) (lf 954873077803057192)) (node (lf 22542605918217) (lf 8120885321) (lf 3424613) (lf 117653515976756)))) (node (node (node (node (lf 286739) (lf 6442975284) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 1558297154224275482) (lf 3449251)) (node (node (lf 1140957193) (lf 8053850166) (lf 1140957193) (lf 1140957193)) (lf 12550824083) (lf 9076870068535266164902) (lf 7822194189957278826520)) (node (node (lf 2214797321) (lf 981894676372734024) (lf 2214797321) (lf 2214797321)) (lf 1646665) (lf 2023639) (lf 85766202376220)) (node (node (lf 53330676293657) (lf 96768029491236) (lf 53330676293657) (lf 53330676293657)) (lf 14027423888) (lf 3309873) (lf 94562295382060))) (node (node (node (lf 188423) (lf 112158239719476) (lf 188423) (lf 188423)) (lf 97318390243469) (lf 122610245099679) (lf 94561624227851)) (node (node (lf 14026940553) (lf 963872581281824826) (lf 14026940553) (lf 14026940553)) (lf 532539) (lf 128108608659657) (lf 1053925882802372632)) (node (node (lf 120407060603027) (lf 8486529211176512684116) (lf 120407060603027) (lf 120407060603027)) (lf 128107132035209) (lf 3547567) (lf 900814488306286632)) (node (node (lf 11208532131) (lf 127556637229126) (lf 11208532131) (lf 11208532131)) (lf 14295916693) (lf 3440973) (lf 837764092986343468))) (node (node (node (lf 900803498022609030) (lf 1035947767908483124) (lf 900803498022609030) (lf 900803498022609030)) (lf 11879702695) (lf 15772475619) (lf 9060679732)) (node (node (lf 14161240211) (lf 116555749425216) (lf 14161240211) (lf 14161240211)) (lf 1597507) (lf 1957999) (lf 8633977029991542095896)) (node (node (lf 88521223397517) (lf 126451891175526) (lf 88521223397517) (lf 88521223397517)) (lf 182524299550794) (lf 3260687) (lf 918836583665713192)) (node (lf 125905692565667) (lf 999917328870719638) (lf 3440987) (lf 918828889500385324))) (node (node (node (lf 112160656195725) (lf 116553870213174) (lf 112160656195725) (lf 112160656195725)) (lf 62126769446957) (lf 61029942616103) (lf 126450682822667)) (node (node (lf 118207768879251) (lf 125351842578496) (lf 118207768879251) (lf 118207768879251)) (lf 15369609417) (lf 1657386792661942320) (lf 85768349745180)) (node (node (lf 6375858207) (lf 127552744914956) (lf 6375858207) (lf 6375858207)) (lf 7449731143) (lf 3326235) (lf 963886874261880872)) (node (lf 57727112241161) (lf 8120967253) (lf 3441003) (lf 126450682740788)))) (node (node (node (node (lf 1204359) (lf 7516717108) (lf 1204359) (lf 1204359)) (lf 1053937981860438178) (lf 120410684874907) (lf 3219847)) (node (node (lf 2214731785) (lf 954865381221597242) (lf 2214731785) (lf 2214731785)) (lf 11437512784544503578662) (lf 66527500755045) (lf 774702706844860440)) (node (node (lf 88520954912905) (lf 112158239883340) (lf 88520954912905) (lf 88520954912905)) (lf 4899528713) (lf 2023615) (lf 963856087936139292)) (node (node (lf 87046201075363972919820304) (lf 104464745218086) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 14430150867) (lf 3522871) (lf 963864884029063212))) (node (node (node (lf 1368199) (lf 1026937269984591924) (lf 1368199) (lf 1368199)) (lf 95119165653132) (lf 6510338129) (lf 102258474123275)) (node (node (lf 1204243) (lf 1053952271081603136) (lf 1204243) (lf 1204243)) (lf 532533) (lf 1925227) (lf 837753097870065688)) (node (node (lf 981871590655615122) (lf 1035944470581657684) (lf 981871590655615122) (lf 981871590655615122)) (lf 99739700883462732043010058) (lf 3260681) (lf 94565516541992)) (node (node (lf 11476983971) (lf 127556905664586) (lf 11476983971) (lf 11476983971)) (lf 6376054807) (lf 3211601) (lf 963864884029161516))) (node (node (node (lf 614411) (lf 128649974775860) (lf 614411) (lf 614411)) (lf 12819226795) (lf 15772442787) (lf 918836583665713163)) (node (node (lf 83418980732527781374738436) (lf 1053959967663112256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1728707) (lf 61030076833839) (lf 954846690329395224)) (node (node (lf 87971467575436) (lf 90169080578056) (lf 87971467575436) (lf 87971467575436)) (lf 114912724082829) (lf 3195157) (lf 109955995140136)) (node (lf 125355869642914) (lf 9076798001593970114710) (lf 3211615) (lf 981879284283686956))) (node (node (node (lf 647185) (lf 954873077803057206) (lf 647185) (lf 647185)) (lf 91882494582086001678942224) (lf 108203214755541699262988326) (lf 109957605818375)) (node (node (lf 963857191877664902) (lf 126451891093568) (lf 963857191877664902) (lf 963857191877664902)) (lf 125358017413314) (lf 2023635) (lf 837755296490618908)) (node (node (lf 14966595743) (lf 87970996813846) (lf 14966595743) (lf 14966595743)) (lf 62128917192783) (lf 3277089) (lf 117655797940264)) (node (lf 57727649128457) (lf 8120868889) (lf 3375473) (lf 918836583665713204))))) (node (node (node (node (node (lf 155653) (lf 102262098051124) (lf 155653) (lf 155653)) (lf 90068884478223274941366282) (lf 12691792315561036808216) (lf 3359091)) (node (node (lf 1187975) (lf 116554675683382) (lf 1187975) (lf 1187975)) (lf 97318457409680) (lf 135805324288199) (lf 83567179005976)) (node (node (lf 1677910037) (lf 7896161336625625464904) (lf 1677910037) (lf 1677910037)) (lf 98531217785703672605851654) (lf 135255098540210) (lf 981870486713958428)) (node (node (lf 14966579351) (lf 114359544709146) (lf 14966579351) (lf 14966579351)) (lf 101553310987325458780586000) (lf 3522857) (lf 125351842578472))) (node (node (node (lf 106663500726406) (lf 109958679560244) (lf 106663500726406) (lf 106663500726406)) (lf 24741897609229) (lf 1826911) (lf 83569326358539)) (node (node (lf 5436219409) (lf 1035930175722225722) (lf 5436219409) (lf 5436219409)) (lf 105015911276699) (lf 66528037642341) (lf 918817891967991832)) (node (node (lf 87971199090824) (lf 1035940072535146572) (lf 87971199090824) (lf 87971199090824)) (lf 14027399367) (lf 16577847487) (lf 1053928081825726492)) (node (node (lf 725166411895472272) (lf 127554489745446) (lf 725166411895472272) (lf 725166411895472272)) (lf 14430134467) (lf 3227975) (lf 1053936877918650412))) (node (node (node (lf 79791760605864921497911300) (lf 117654187327540) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 6913040483) (lf 116553870114827)) (node (node (lf 10403094675) (lf 112158239719488) (lf 10403094675) (lf 10403094675)) (lf 368669) (lf 131407411962059) (lf 1026904284635594776)) (node (node (lf 15944730714125) (lf 1026938370838528086) (lf 15944730714125) (lf 15944730714125)) (lf 129207314768067) (lf 3244301) (lf 119852807651368)) (node (node (lf 8338730055520019054755) (lf 8560226107782356140102) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 122609976631447) (lf 3424597) (lf 1053936877918748716))) (node (node (node (lf 81000834017453136398098442) (lf 125352379449396) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 1450033) (lf 195719848542244) (lf 117656804573248)) (node (node (lf 85772108734610) (lf 119854284357696) (lf 85772108734610) (lf 85772108734610)) (lf 13758963907) (lf 16040911023) (lf 981868289704280088)) (node (node (lf 4228128799) (lf 127552476479496) (lf 4228128799) (lf 4228128799)) (lf 5436465223) (lf 3227927) (lf 126450682822696)) (node (lf 126455045701766) (lf 6510272585) (lf 3514795) (lf 4295409716)))) (node (node (node (node (lf 548871) (lf 116553870213172) (lf 548871) (lf 548871)) (lf 102815948431523) (lf 1794139) (lf 3375481)) (node (node (lf 1433759) (lf 117655797940278) (lf 1433759) (lf 1433759)) (lf 3691421747) (lf 9076870068535266394278) (lf 83570937102360)) (node (node (lf 18143619751945) (lf 963880277863219272) (lf 18143619751945) (lf 18143619751945)) (lf 963880284776317062) (lf 7986798647) (lf 1053928081825628188)) (node (node (lf 35736342732825) (lf 127554087092256) (lf 35736342732825) (lf 35736342732825)) (lf 114912724066449) (lf 3309867) (lf 8053981224))) (node (node (node (lf 1409392645) (lf 112156629106740) (lf 1409392645) (lf 1409392645)) (lf 97318390292645) (lf 12913153249393756454942) (lf 918820090991050763)) (node (node (lf 14026940557) (lf 900822186498523194) (lf 14026940557) (lf 14026940557)) (lf 104466155454618) (lf 66528037642313) (lf 83569326587928)) (node (node (lf 102815008792731) (lf 963886876543598676) (lf 102815008792731) (lf 102815008792731)) (lf 114912455614601) (lf 3318163) (lf 1026906483659112476)) (node (node (lf 1335331) (lf 111062486171696) (lf 1335331) (lf 1335331)) (lf 8043744303020015894674) (lf 3195211) (lf 94562295398444))) (node (node (node (lf 900803498022609030) (lf 117655797940276) (lf 900803498022609030) (lf 900803498022609030)) (lf 4228243495) (lf 15772459235) (lf 9060483124)) (node (node (lf 12013723795) (lf 1026937269984591936) (lf 12013723795) (lf 12013723795)) (lf 12819325087) (lf 130857656139946) (lf 7822320290746845429784)) (node (node (lf 2214830093) (lf 1035953266137808996) (lf 2214830093) (lf 2214830093)) (lf 128657491845314) (lf 3162383) (lf 7516618792)) (node (lf 55528894308389) (lf 135804653068439) (lf 3342681) (lf 900814489917128748))) (node (node (node (lf 112711552868493) (lf 8053981236) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446959) (lf 127558718603428) (lf 9060483136)) (node (node (lf 1237015) (lf 128649974775872) (lf 1237015) (lf 1237015)) (lf 15369609411) (lf 62129454063665) (lf 1053925883742339096)) (node (node (lf 6375596059) (lf 91268860657676) (lf 6375596059) (lf 6375596059)) (lf 6375989323) (lf 3195163) (lf 109957605818408)) (node (lf 57727112241189) (lf 5839069209) (lf 3539301) (lf 119852807667764)))) (node (node (node (node (lf 548883) (lf 125351036977204) (lf 548883) (lf 548883)) (lf 129205167055019) (lf 1558295504352788506) (lf 3473785)) (node (node (lf 2214731789) (lf 8053981238) (lf 2214731789) (lf 2214731789)) (lf 102266595197074) (lf 9076870067985174806694) (lf 774702705234247704)) (node (node (lf 88520954929301) (lf 109958679756872) (lf 88520954929301) (lf 88520954929301)) (lf 5436416071) (lf 16577781975) (lf 837755296893321244)) (node (node (lf 87045020344130017658339344) (lf 127554355527716) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 14027391120) (lf 3424565) (lf 900814488306352172))) (node (node (node (lf 581639) (lf 963886874261880884) (lf 581639) (lf 581639)) (lf 792728653582860428) (lf 14967070879) (lf 94562295316491)) (node (node (lf 11879587985) (lf 954873077803057216) (lf 11879587985) (lf 11879587985)) (lf 483381) (lf 15638249700) (lf 83570400329752)) (node (node (lf 120409073885339) (lf 1026937270790029396) (lf 120409073885339) (lf 120409073885339)) (lf 1044949476249747592) (lf 3178761) (lf 963864884028997672)) (node (node (lf 11476967587) (lf 130855172161606) (lf 11476967587) (lf 11476967587)) (lf 14295908500) (lf 3457357) (lf 7822257251347178405932))) (node (node (node (lf 106507) (lf 119854821228596) (lf 106507) (lf 106507)) (lf 12819243183) (lf 15504007363) (lf 8053489675)) (node (node (lf 7748434236364146507923) (lf 116556286296128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 5033746499) (lf 62129856929895) (lf 900803496411463704)) (node (node (lf 86322065875085) (lf 81372987424776) (lf 86322065875085) (lf 86322065875085)) (lf 1495239061920104460) (lf 3293455) (lf 102261024309288)) (node (lf 11544076450) (lf 1108007568553951382) (lf 3473755) (lf 954857685445673004))) (node (node (node (lf 112161729937549) (lf 117653516058678) (lf 112161729937549) (lf 112161729937549)) (lf 62126769446953) (lf 57731273252903) (lf 7516717067)) (node (node (lf 118208171532435) (lf 125352379449408) (lf 118208171532435) (lf 118208171532435)) (lf 15369674953) (lf 1657386792259289136) (lf 774704901304713244)) (node (node (lf 10805829787) (lf 82473304375316) (lf 10805829787) (lf 10805829787)) (lf 7449862223) (lf 3178785) (lf 116554675683368)) (node (lf 26940786647049) (lf 6510256153) (lf 3506539) (lf 8053506100)))) (node (node (node (node (lf 1335431) (lf 8053588020) (lf 1335431) (lf 1335431)) (lf 1053944579064422562) (lf 122060489244874) (lf 3416479)) (node (node (lf 3288473609) (lf 963872580610555962) (lf 3288473609) (lf 3288473609)) (lf 11437512780695877238806) (lf 57731273498665) (lf 83566508015640)) (node (node (lf 720660063086346376) (lf 8486529206778466173004) (lf 720660063086346376) (lf 720660063086346376)) (lf 7047094345) (lf 1958111) (lf 981870486714056732)) (node (node (lf 87046201075363972919787536) (lf 108862791794726) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 14698586323) (lf 3350935) (lf 981879282806980652))) (node (node (node (lf 1630343) (lf 1035944469373550644) (lf 1630343) (lf 1630343)) (lf 96768634421388) (lf 6510338081) (lf 9060220980)) (node (node (lf 1543675923) (lf 109958679560256) (lf 1543675923) (lf 1543675923)) (lf 532525) (lf 61030076604459) (lf 900803493190172696)) (node (node (lf 981886983952621714) (lf 116556286525524) (lf 981886983952621714) (lf 981886983952621714)) (lf 99740291179273090748661770) (lf 3293449) (lf 102258474123304)) (node (node (lf 12013854883) (lf 122059750096976) (lf 12013854883) (lf 12013854883)) (lf 5839052823) (lf 3244369) (lf 981879282807078956))) (node (node (node (lf 1155085) (lf 7516979252) (lf 1155085) (lf 1155085)) (lf 16040452267) (lf 1876069) (lf 109960223064128)) (node (node (lf 86321931657363) (lf 117655261069376) (lf 86321931657363) (lf 86321931657363)) (lf 1859779) (lf 110620845065368920025317422) (lf 954846691940007960)) (node (node (lf 86321998758028) (lf 91268592222216) (lf 86321998758028) (lf 86321998758028)) (lf 13758980237) (lf 3227925) (lf 116553870213160)) (node (lf 15302230181) (lf 6510272597) (lf 3244383) (lf 1026915279752134700))) (node (node (node (lf 385055) (lf 109957605818422) (lf 385055) (lf 385055)) (lf 91882494649641645491159056) (lf 128108608643271) (lf 702645107438092312)) (node (node (lf 963857191810515078) (lf 128650914381888) (lf 963857191810515078) (lf 963857191810515078)) (lf 125358554284226) (lf 2023603) (lf 85766202359836)) (node (node (lf 10671579287) (lf 91269531746326) (lf 10671579287) (lf 10671579287)) (lf 53331750395977) (lf 3326241) (lf 125351037239336)) (node (lf 10920940892388331929636) (lf 8120967241) (lf 3408241) (lf 954865381221548084))))) (node (node (node (node (node (lf 286725) (lf 102262634922036) (lf 286725) (lf 286725)) (lf 90068884532267570048622602) (lf 12691900401952093700120) (lf 3391859)) (node (node (lf 1302673) (lf 1035944469373550646) (lf 1302673) (lf 1302673)) (lf 11879694480) (lf 131407143526599) (lf 900803493189976088)) (node (node (lf 18143619768329) (lf 954873078608461896) (lf 18143619768329) (lf 18143619768329)) (lf 98531217821735768226848774) (lf 8121147495) (lf 85768349843484)) (node (node (lf 14966841503) (lf 127553684439066) (lf 14966841503) (lf 14966841503)) (lf 101553901283135817486237712) (lf 3162411) (lf 125352379449384))) (node (node (node (lf 872488965) (lf 109959216431156) (lf 872488965) (lf 872488965)) (lf 3020251149) (lf 53332690034775) (lf 85770967089180)) (node (node (lf 9731940489) (lf 102262098100282) (lf 9731940489) (lf 9731940489)) (lf 105015911211163) (lf 62129454227497) (lf 954846689523826712)) (node (node (lf 1269787) (lf 112158240014412) (lf 1269787) (lf 1269787)) (lf 15638012103) (lf 16040845503) (lf 85769423683612)) (node (node (lf 725166411895472272) (lf 130853024677926) (lf 725166411895472272) (lf 725166411895472272)) (lf 14430134419) (lf 3260743) (lf 94565516607532))) (node (node (node (lf 79791760605869320014209030) (lf 1026938369496236084) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 3154468903) (lf 7181475939) (lf 117656804573236)) (node (node (lf 12013707411) (lf 963886874261880896) (lf 12013707411) (lf 12013707411)) (lf 35738356244535) (lf 131407411962027) (lf 1053925882802470936)) (node (node (lf 1946378253) (lf 117655798153302) (lf 1946378253) (lf 1946378253)) (lf 119860459299010) (lf 3260685) (lf 6442876968)) (node (lf 1351717) (lf 118211661586583) (lf 3178841) (lf 94565516705836))) (node (node (node (lf 81000834017453136196747268) (lf 126451354222644) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 26941189365801) (lf 195720049893412) (lf 117653516058635)) (node (node (lf 954848893111279762) (lf 119854821228608) (lf 954848893111279762) (lf 954848893111279762)) (lf 14295834819) (lf 131407344877742) (lf 1026904284635856920)) (node (node (lf 6375612447) (lf 7674737322161552801800) (lf 6375612447) (lf 6375612447)) (lf 6376005711) (lf 3277079) (lf 7516717096)) (node (lf 126455515504774) (lf 8120967255) (lf 3375461) (lf 109955995058228)))) (node (node (node (node (lf 155659) (lf 117653516058676) (lf 155659) (lf 155659)) (lf 129204227498147) (lf 52232909840411) (lf 3408249)) (node (node (lf 95668115996806) (lf 125351037239350) (lf 95668115996806) (lf 95668115996806)) (lf 3959873587) (lf 8781695141208057757862) (lf 774702702281457688)) (node (node (lf 2214797333) (lf 8412679177889687191624) (lf 2214797333) (lf 2214797333)) (lf 1035937878814244998) (lf 7986667575) (lf 85769423585308)) (node (node (lf 53328528777241) (lf 91270471270436) (lf 53328528777241) (lf 53328528777241)) (lf 14027423944) (lf 3244337) (lf 94561624293420))) (node (node (node (lf 2483134469) (lf 1026932871938015284) (lf 2483134469) (lf 2483134469)) (lf 97318390292621) (lf 12913153249393488019486) (lf 3624206347)) (node (node (lf 10805715081) (lf 7896161328929044070458) (lf 10805715081) (lf 10805715081)) (lf 104466155389082) (lf 66528037642281) (lf 1026904284635496472)) (node (node (lf 120407194837147) (lf 116555749523540) (lf 120407194837147) (lf 120407194837147)) (lf 14027399305) (lf 3350935) (lf 94561490010152)) (node (node (lf 2885984291) (lf 127555160834096) (lf 2885984291) (lf 2885984291)) (lf 1744981) (lf 3375437) (lf 94564442882092))) (node (node (node (lf 109960827576454) (lf 119853210615860) (lf 109960827576454) (lf 109960827576454)) (lf 7449600047) (lf 15369789635) (lf 125351036878859)) (node (node (lf 14161207443) (lf 1035944469373550656) (lf 14161207443) (lf 14161207443)) (lf 105015844126878) (lf 130857655943338) (lf 7896107267041817853976)) (node (node (lf 1946329101) (lf 1035953266674679908) (lf 1946329101) (lf 1946329101)) (lf 1679437) (lf 3211535) (lf 8053489704)) (node (lf 55528894341157) (lf 135804116066455) (lf 3359067) (lf 900814491527741484))) (node (node (node (lf 112711552966797) (lf 102258876825654) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605737) (lf 1892455) (lf 6442975243)) (node (node (lf 84023517438318590189256710) (lf 8053850176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 15369674947) (lf 1657386792662138960) (lf 85765396955164)) (node (node (lf 4228112407) (lf 93467883945996) (lf 4228112407) (lf 4228112407)) (lf 7449731147) (lf 3244315) (lf 1053952271081603112)) (node (lf 26940786663433) (lf 8120885273) (lf 3359079) (lf 6442893364)))) (node (node (node (node (lf 548899) (lf 126450682822708) (lf 548899) (lf 548899)) (lf 129205167022243) (lf 122610245066955) (lf 3539321)) (node (node (lf 3288473613) (lf 900822184887844922) (lf 3288473613) (lf 3288473613)) (lf 3557072917) (lf 1908841) (lf 8486276976612030644248)) (node (node (lf 84122774184073) (lf 109959216627784) (lf 84122774184073) (lf 84122774184073)) (lf 44535120453641) (lf 206716307161192) (lf 900805692213428252)) (node (node (lf 87046200935750735069642768) (lf 93469628776486) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 6107603027) (lf 3522869) (lf 918828887084269612))) (node (node (node (lf 1122439) (lf 981901273039798324) (lf 1122439) (lf 1122439)) (lf 96768634470564) (lf 14967038111) (lf 94565516541963)) (node (node (lf 14027071633) (lf 963880277192015936) (lf 14027071633) (lf 14027071633)) (lf 483373) (lf 15638249672) (lf 83570937200664)) (node (node (lf 120409073868947) (lf 1026937271326900308) (lf 120409073868947) (lf 120409073868947)) (lf 1663051) (lf 3211529) (lf 94564442800168)) (node (node (lf 12013838499) (lf 114362765934666) (lf 12013838499) (lf 12013838499)) (lf 1761367) (lf 3490125) (lf 837764095133827116))) (node (node (node (lf 221195) (lf 125351037239348) (lf 221195) (lf 221195)) (lf 16040468655) (lf 15504007331) (lf 4295409675)) (node (node (lf 1220629) (lf 117654187327552) (lf 1220629) (lf 1220629)) (lf 1630403) (lf 62129856897103) (lf 918817894920978456)) (node (node (lf 88521223348365) (lf 82472499068936) (lf 88521223348365) (lf 88521223348365)) (lf 182524098199564) (lf 3326223) (lf 102262098051112)) (node (lf 125355869642914) (lf 1108003719927611542) (lf 3490139) (lf 954857687056285740))) (node (node (node (lf 253969) (lf 6442975286) (lf 253969) (lf 253969)) (lf 62125695639569) (lf 61029808136231) (lf 9060679744)) (node (node (lf 711652314142883974) (lf 1053968763756265536) (lf 711652314142883974) (lf 711652314142883974)) (lf 15369674957) (lf 1666396739890462770) (lf 774704902110019612)) (node (node (lf 10805829783) (lf 91269397528596) (lf 10805829783) (lf 10805829783)) (lf 1712209) (lf 3211553) (lf 116556286296104)) (node (lf 57727649128485) (lf 8120868937) (lf 3285391) (lf 102258876825652)))) (node (node (node (node (lf 1335443) (lf 954873077803057204) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 122060489244826) (lf 3383707)) (node (node (lf 5435957257) (lf 981886979388473402) (lf 5435957257) (lf 5435957257)) (lf 1531963) (lf 66528037642343) (lf 837753097467363352)) (node (node (lf 87971199107220) (lf 1026932872743518284) (lf 87971199107220) (lf 87971199107220)) (lf 5436416009) (lf 1958079) (lf 85768349941788)) (node (node (lf 87046201075363972785569808) (lf 111061815083046) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 14295916739) (lf 3547567) (lf 94564442865708))) (node (node (node (lf 1122313) (lf 1053958868151468084) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 53332689952801) (lf 4295393291)) (node (node (lf 1812111379) (lf 109959216431168) (lf 1812111379) (lf 1812111379)) (lf 532509) (lf 1630363545429098570) (lf 954846689523925016)) (node (node (lf 1286173) (lf 1026938369496318038) (lf 1286173) (lf 1286173)) (lf 120410282221763) (lf 3326217) (lf 4295393320)) (node (node (lf 15235080355) (lf 127557308317776) (lf 15235080355) (lf 15235080355)) (lf 47834326425623) (lf 3260753) (lf 94564442964012))) (node (node (node (lf 80999653353768227677749252) (lf 8053850164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12819226791) (lf 195720049893474) (lf 112155286831115)) (node (node (lf 117108257235091) (lf 117655797940288) (lf 117108257235091) (lf 117108257235091)) (lf 13624729795) (lf 13503521126143398363182) (lf 963853889584152600)) (node (node (lf 87971467526284) (lf 96766150443016) (lf 87971467526284) (lf 87971467526284)) (lf 14027432077) (lf 3326229) (lf 119852807749672)) (node (lf 1368103) (lf 5839167561) (lf 3277151) (lf 94565516967980))) (node (node (node (lf 647199) (lf 109959216431158) (lf 647199) (lf 647199)) (lf 97318457409680) (lf 135805726957799) (lf 702645108243398680)) (node (node (lf 1253401) (lf 8053981248) (lf 1253401) (lf 1253401)) (lf 125358554316994) (lf 1859795) (lf 900805692213329948)) (node (node (lf 12819095707) (lf 114359276273686) (lf 12819095707) (lf 12819095707)) (lf 62127843418185) (lf 3227941) (lf 7516979240)) (node (lf 10920940888539839889416) (lf 6510157849) (lf 3441009) (lf 102261024309300))))))
set_option maxRecDepth 524288 in
private def p19844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a9623583b505fd2a8e09280f695430b5c1e589f094c7116c5314489890e122428245e3851201bc1c945d38bc6174c2084a9f872e104254ec0b9050d2a6e1b385aa953328d40304a97830a03da54ac179011d28562b08a1494b700e452d4a938496288a548c17b03512a3e12a818714ad2a360c38a66951711041c24a89818603f2543c1830072299a542c46f13e52a0e2a18576950311342684a7f8aba151253ec31f0882011c5128196939314e42ae85651392010a2a4c0270126152206cc55d0a860364160805e94f7008c0ec4a798882065a53bc9f503b100660778567003129d601182fa94e716ac50a4a7194020752537c13f01d504a614f812894db27d40ed4a6b8a720112528c2d713e5187e04e831f0c3d293606180f694970b5c18849d7888a275a522c2d7064e0bf2520c5b9070928fe23581d8947b02b451f4a37815a0d7c03a49f785ae0bf22a4c05f0a9208124e4c0db07be03ba16ec2dd05b614124b3c16d0b55187e2758369070d1876057811b142d186615a80d88c2700c4528454180aa1502305c367147909f6121827c8c13015451b4605892e259a301c9cb139117e60b18a448bef0d9452545ef80aa2932187c31f061d17ae01c89f6808b00c4022404180620102021c0310085011e01880468253015c094406380aa018a033c05500cd081602c82048257015c0954305806a0c1202fc05500bd0cf602d833c860700d41814307806a0c1a077c03301dd03c601980f08677016c19d406180aa0182032c05500c917961c08352840f0164103404b8072012a2f1c6130c11178630985ea8b6318742d845c98c1617222bfc60b0afd1576305855c8b571864520459f8c3216aa2cbc59f0b2d16162cf85848baf17942eb45b78bca16da2dac6030b69078e30f81e28bbf187c2f7459d8b3a178a2e6c59d0b99170e2ce85c28b9717842fc457b8bee177a295c5f70b9513de2fb857a83c7181427b40198a56006201dc03b03c5079601d81e483cf00ec0f340f7807203da07dc03901f503f601c80fc80a700dc02940f9807203e2534c2df13e10cce059833294cf098c0474a1182ee00e408a8a1094cb044c0cb4a5188820c7c5284a6388b2009250fc21f143d0c4601e83108ad718642b54a6180aa025c114802f00bd297e0c08a5694bb07344eb4a5b82ee023a52cc02305fd154e18583d6809f00dc02740838aa6020a52bc0b9011d15062a08062945300e4514404b822e012a52ac4eb070d294e16881948c37168429a45ad8b46169630d85ac8b27094404745518106164c077454d810615342a886190c1614d42d2804300120c0a528c047149f28940ce4a4d804e018a524c36300620b545244a4b8062292618b8304948f020c2a885390089155e2ab8082948b00c408380ee87b310fc1ec4a438a7216f2520c54d0105181e30e860709ed163e29c858e947f0d7c039427d85a209f251ec43f0715284e0418a13033916362f0858c947707640da8238944f030c51345a98b3a16a22a0c541010528e60da81d48a9f153c04143d981060e2c1ec854c946f00c4049805f008628d629c854488270e64213841284070164101458383fa160c30a4a338b8616742a545498b1a17842a44a31815608cc13f4a2f815608cc038452f8a5e170a0f1c25303c5160e3018582945b021c045804a8ba318742e846118c2618422aac555010528ae24d89d6943f02a450f4a29815e04640254a278072060c07b45878c32161a512c5790a73182c29c45438c36150a505c46109ee282c2f345898c3616222a0c54d0c321502297c0830a5e155a511c5510105288630585a48acb182c2b245938aca182c2a8452d8a5a164a50fc15700e1158630c8560943b01042cdc0830b3614d250dc03b03c515c62fb8570943316842ba4a17806e012a2b6c61b0ad9168630c85a0942b15d40cb4a138b3615d2508c0c301ed283e2b086190a6928362bb855b8c36156a505c61f0c0917c630e85f08c03032c09e459b8c321532028c03700a114c629886008a67008c0ea41bf8a66166a0dec1bd037e1412504c9f50049075e0da81d68b33187c2cc4a078736281607183b48f430aec3d046098c1213da2e2c6130b89173e30f85ce8b2b184c2ca4a0380420be2500c1b7036a0ac2492c25b0435248e01b80b10095248616f8346923f0b7c1a6447d88fa141248ec91d123e12642528924923f249c24d8922923b248448f849f1239259e187896b0632259a4ffc01f03b125a60c283cb08710c3e18e831512d10c3601e830f0a2a0c32026c037015e046c02649fd801200140008365062a0ef418180ef0b4e159e2fb856693f700f418789f988fa121428249f7830a0f3407e49f5836e06e428249f3807a0c3a4f8c03d061927be0bd843893db0d8c1c449eb804203aa4f4c0af02ee04640d345d98c3217624f3c1150186039a199c0370666013a4f2c0370162013a4f1c0370662013a4f0c0b505090f6630c85b887a70f6427d83d293b30b644ec49df807a0c9416b830e93bb00dc059832f009d276e01b80b3065e01324ecc359068d275e28b846113ab183c2f4c61d0bd1274e19c841493a3034c09d492b925624bc1f0894092570f9c1f9892a939f0e7c1d08024939b109c1cc84109397272c1f383eb1171272e45b83fd11ad272646f88ef07ca22fa4e3c1e103f9246e1bf83831235) (ReplayFast.packedGroup 6 0x144c28248978a2a12523fcc3b5018a2cea32ec7f905760ad444b449389261972453c2b5114d2fa6010834c97cf00840744be58ffe2f8e159881297c30aec15a88a091530ad4454489f856a227a5efc3f311d92f7615d88e297b70aec47a4299851a0a625ecc4ff09152f5e15d88cc97ab0aec4734bd387e621625e8c1a1011d2f3e288849497931c2c15f88168e531ca45e4491587e60fdc48a4bcd82fa032c09d4bcb816e0e52394c2c305761ca25e4c711057e2072393c7270e1d2f1e3078516978b0aec4684bc38be217f42774bc1888e1182233c1c708cd1c9615f88108c531c94314471d85861c72393c2c305761c9a38ec2bb0e3924161f383fd12092efe0128293177b0e9c2824bbb87c22112302c20d00490c3e302830e903f0ff440f4bb985861c82389c2c30e252ede1f3871a976b111c52ec4ab14b92ece5c48122975f2ebc5d8c2b50576226a5d7c7fd175b0acc406470f8e1e0afc40d4bab82ea023a5d4c2c305761c7a38cc707057e204a38ac251050d0ae638a82b88e1b205415f87088e031c0416182bb0e311c0638082bf101918a638682bf1031189e3148626974f0fc41f983dd12211b661f386d88c530b0c15d86288e2b0aec16182b50e291c9615d82c30e490ae637d82b8974b0fcc1ee884c8df70afc15986fa97470fc41f9882685731bf415c87f68ff3202415987f88c7b0fcc1fa86b68c4f189c15f863c974305d40d44a6b813e29aa541c09515052a8e0c28aa294fb027c53e4613813e184a5bfc09f16fd15fe24d857e969b027c5a64a65813629925cfc18715dd26c601789b0960f09545834b9d81720a0a558c02d1561182e051860a84fb028413e4609804e18225cdc18116d52d760168b5c967305dc59c4ae189322b822f7c0930bdd2e6616c8348972f04d42104b95883e140c1584b9384ba023a5c8c2bb171f0ad432c463585760b0431a4b79826a2de231bc2c10c6d11860e6846084a7094c0f3454d8a9a000c0088aac971b06cc0f24b8b8a6a010a5c4c0fb151204925c3c25d0992139a5c2c513074610c41e84adf88622b7a5c1c2b505661a824e2c9bb138612f44d54605938a18124b5c0b1050d0c3e4e2830f12d5271618d89c495e7009c5794b8188ce2c7c2784a67806e029c5334b7f863e11041c54b7d814e01ca5bdc20f04752de61ce841e95bb060456e4b778a0a0b7422bc45700492dd616b89f096e712044f94af381262bcc0204b71842208da1f1c3e307d20fbc4984b338662014a2bfc507088a2ccc28b41d18a8a15fc0e84b6f82a601ca5b6c40d08712dae20c813a9627058c05085508407080c2c68b1292c308bc1414493892625825b4c0bd077a03ba5b3c35f07212d960b883c101dd2d8e1ac89d916c32b5417c4b5f857606525aec149012a01824d8c22900c514be297838892c300f44b0831b063e26c24b0c03d006e258418a896296b704240b1819c938b0c7c19189c4801f169c51085671446003c0774b4f889611b227cc4ff09f20f5a249c313169d123e24984f9091d2d661a184ca96af0b5419d4b0f82d22c3a5aac51316a529fe53f80da956f2adc03046438576190a2c7c58f04f52d4e01e803907360f5a336c10912ad193633682bb0c99188e15d862296a307bc0f589928923112c2484b4f810a0e525a6c53b0b4e0c5c181800900852d2e27f8503038929ae1c28a6b0b792d260538052968f0d745a2c2d9068d2d0e043843101f92d0605f8145025506f60de8a1a8aab00cc0b88554967f0b8c2824b3d810a2cee16c80249673045407c4b37814e013a402c2bb10092cd628284c5898a0b8c1a44b338c1e17a422f4b31888e117a597c3a3083a2b6c1ed4b2d8952117a595c17915e12ca6226820b09992b662238ad9097d2c9e26a8449097d2c96037823896470ba40124b21932e267c25e89a6963f17842ff40d781ae0a6258ec9ab12e6088c4d7496f845225ba58dc2950a09273619c89cc8aa714542a94b19895e145a58bc339097d118625384608c2f0ce420841bf837e185a58ac027008628d42f741c38382070c2824b1380b209042aa4b1181720e4a587c0c10aa12c3602d836d0b552c2e0fd89a481e3042c0784b09815608bc03a4b07816a2a52582c0b5160705ec0474b01836a086257fc973005a25e24eac9d50a2d2b2e1d18aca88cb111c2324afd89e22bee2988614955b2ab41814af9804e0d440304af7881e0cea57aca43070d2bce51a805e95e3096c0474aef81a20a94218813c95db034409e455180661542110c241035e08841024aeb86e611c41824ae982fa032c07e4ae782fe0a9c12d82ce851302ac03a4281851202241404ae580de057a571cae315ca1d3c253886495cb12bc252874895c721b43a684ab10c52b8622284609417111450548a58576229256fc3a3083d2b76062813895b70b7c4f94ad988be17842f94ad786ba0b6417c4ad5873a0ed2569c39b07692b4610882b0959f11342654acd86861072565c135083d2b262288024958f11442278024958b0e7420e467384221332328c67305761942561c44d08d92b062da85d4843706d410d435587020d5255fc44709852af61cb84149577144c2944ab98152023a55bc5430b452ad60bd8ab3816e023a558c14900bd2abe22984ca955b186c0214aab87461072554c17d019604e2541c05f1506065a553c0b113c5)) (q (ReplayFast.packedGroup 6 0x21ee43d8c3e990711440e9846c990305d409e4c7f8576210a3f6c2bb0fd931f60128131185903ce07980d4977b0aec3f4479185661e424d4c0e315a9264628a8bbc92df26a44b7899098bf04cc62f448f90ce123a63dc25104ae1332619c2bb186531e60be80f898ef06dc0ea4c7582fa31ce06580f6915b007c0ea48ab915622b41fb88b091570fcc4554c6f817a03ba62cc44d18b112f625e8204921b0b841a3487b921a0ff443d487f8576209a219c433025f04bc20f487b90f621f41f9887e98c71d6c15d8740984f00a40214b51817a058c2a84907920e256c5a8898e8d9f1b3c61348ab87fa22aa53ec0cf0a091f2e3e683f30f95257e22684d1147211b23e7c7cf0fc20fc43eb4931830a048a08ec0f30239241e637895e8d9b24c43668401120d24c61fd83f30da1242e6318c20920b044c53e43f987f22414485893098e304cc2114c6f83ea07a44ae48a992ca26bc0f789a48ea3273c45480248e7b1d4415982bb0e791d463a8873e98db0aec3b44c6b916a0aec40f4c6980de0d8245ac8b5117e23541f888ee916b22d41fb83f31171257e4cc8b5112bd319e14a82dc8a9b00d42a648a981c20ed2403c8a905760acc40348a99152207261fcc3f1111319606380c90a092f460d18bd0985f30bc4cc81f312bd318e0bd815898c303341eb4c5f8756107a3a8c2b50ea1317615d8766985f07c40fd895c972b113410884cd185e04d45ca8527055d30be617844d18b7084462ccb4509a1315e40e886d04ea1d3a617c44d04221344266806f164a0d0411d825703a60a1c04280b5004a04c40ad4c19873210525d1c5870ae929762928504924b0944141473b89561cea433c51509190f461eb8a9707a11f1e24d84a510cd1f1609a84228f5308a457947a789d614ba3d2c447097d1e6e28589d48e631e9c3e3462189561d9a249c493181618843e287a50c431e6c62386210f5224941608c2f088e142c52e82bb0e612496149829109fa281c1fe840116a61a8c17380248f930fcc3cc479b988e1e6c5ea8c468f370b0415d83e70f75115e22a84568c43188460546978a2a2dda310cc4708020f9c3cd89250f920b045d1839b140e188460c857f0d2d315615d82c10e6130be15d87ac97470aec3dd479b988e0f9c20083f317461e6c3cc8a070d1d2e8e623840117462f5450382bd0d412f561f38c2e9747311c1f98ba290ab2f5442a4c5380ba0d5a600ca330709080e12082028f93302c3d4cc4507e630043e487a8980331141f98c0098a30fec1f086de9837020c2bd842a924b007c4924c0b9836302a627c2bb11951e9e15d87a68fb70af43ed47c78f8e206a608c2f101d11f1e16087c69033112428684d503c211e201ec03d011d0eb601183ac8927124c3d0435386720d4a3d0c7a1103220523d0c2bd0f41242e1ff890a97fb0e945f544f3870213ca2fdc5df0bf52e9e13982710ec1124e5fe8c1117fa124c60583f3174d122e2458c4d84c2286a625c30b06692b06560835297fb2ff43e449d3872e274a61ec02305f12ff661e849317f92b2e2188aca87f30fe44824c4987e60fdc1fd86d0988f1f246084c4597fa2e9a621c50b0a0e221a1fcc3f507f2245a620c291055530fe44983f110fd30f61f98c1a916b22d44654ba78f322e8e15e880c903f207c413885f07e2210a40fcba71746207a5d3c82307ee20e2486c88507ee21f2482c6eb0daa0fc436e43df87be2e9c4828c3c84273094155401d803a0714109808e87bf30fc48683de987f24a449883eb120d24361f083f71219123e4f8848e87bf245c1ef8942987b24b41f2890a98730fac4114c3187fa1a8a249c49305ea30e45038c0b18620ff41ff86b69877100c4114c3989260bd46058c37986e0ff41f2884c986f209c61ac3e7104130ce15e878e98631e5415e8808985f1e6c15e880e8e5f1cfc15e872e8f4f1e9c15e881a8d5310041f386a8985330a425684af0e8130a63a684b11049307e25784a310cd124e15d82f505de30bc1cd8513183e124c6144c2f85760bd43014c2d984a0ab2367c40107ce0ff43674c2b87362faa614cc25004a24960988924984f309c1f784031219309e36883eb0dbd309614882930049308e22881c4984305640ae80a903551426284850b1115283606d8a0d032d307e14884510a09307622589f298370b0415d87be983314445bb4c17804a0a445bb4c1581ee0f6a609c1cf039a1cda608c7a910392496158892505591f0e16087c2981f1404155477d83921df25e2cbc5107d22d61fe88b48ebb1d7425589d497b32f641e849d593aa2cc2162c6f705891bd60e781cd0e610b1616286f48def0aec16186f68f47205c15e87a28f930aec3e44c0b9816204a3e4c2c10f9130363df83f30f911ea615e87a898170af43cf4c09857623ba603c201024e0a2c1584a2b888a141c51541e3851a14340f147f38a0e1fca564cac908d9301620d8504980702340d24c018f920b0440e4bff85761c223e2c2bb0f89206616087c08f4b1e9415e88188def0b0437b49498a0e252237ac6f5057a1bf259fc2e1167d0b1615f82c497fb0aec16087b88f8b0b043e24bfb857e0b0c162c2c50f251c1e15d870697f30b0c4094bf785761c8a5fac3ab026e107a5f9c05d0479252624d8516928b25241ee8944891714542454bf185be0d225f7c50305592fb60ec823697d7) (q (ReplayFast.packedGroup 6 0x76148801c939302f44e446138226184a227c44f183932be192839096df02a45b74cad812a32ca435c1691959216e1118cae9093123c4f9483f88320d3212ec25d0992086a359c86b10b61acc1f9883e8d6734044248cff19fa1aca680c86b07ce216a67fc85b080221aa67eca070c512bf657e851697b314541858bd899f713845574cf9816a06aa67bc3d701860f4240cc4a11031071610b81c4820f26244be810712b933d60e38a2a99e710c41d18acc99e3298c2684757856a1d5a556c365155933be0b18196994b043c12c4483821a32920f3c48303cd25be02e822312dd300e0448c0299db007c0118ac905f931460578b2a95ef326c5128cd692eb0db457b417982f206a404482ce92af031409d4955818a05d409d492d815201ca494c4d1168e08ea2c1c211047513be1c084ee892312bc58c82750b050fd6185849087c70f8c1fa83fb080224a236ec35b06950fd61f1894307c60fd449646d98db21bac36e83dd0dc51b6e36d89750222255a36dc10b020a255236cc6d918a21b6a36cc3f30db12b06266834c88bf1264222845e8c2f0ce456086168f6702e41ca466d8cda1eca265c3450995313e6278838910b222c1f0888499d708442684ce986861342673c085016e2cec1b04ce586ce05cc2d54a9584c62a52142c25705092a6e0518a9a885f10fc21748c787ce0fcc4634cbd862e32f201ec2570079338e1b2816302120c541de8ce3002207ca671c109062a058c1de800e99c328841dc830299bf03fc07b4cdd82ca3372366c2d70d992c360b38b0c99bb0b440ce4a5784ae295a66dc41913b107c626481f08a47148c2824cd9881a0d3210ec2ad04390f660b383d8998b095c6624cd7813633560898042897b092c25e400f801e0c0a669c5650af2096415f819c941f283c0234cd183860872667c453099212320fac09d03e933361e083069997027c5234183830603f2664c0b514b529f60668a7c87b30d9c1ec4cc795a60be2662c0370162023a661c165048616aa660c0590492288a65fc18501f132f604f804499770294276838a98930ca40274c0d8626013a5c1c35917312c5620c891e9487172c2e0497b8232014a366c32716e50fe61fc86cd1892100c1fe86da92b70e6c1ea495991d20fcc46647f78d760adc15e87f68f73215c1f9883a8f672564085897a8d3730343dc46938d261a6a35dc2bb05820ad43d9469f97061aec15d869e91530d94220831507151d260ab80ea8de71d8c15d87488d13024c58a4685813e0c7c1c58a43008507e6519838683e7154400781ed802a0c0a0f5c1ed132a26940f5896483db07e40f981ed12b507e64c781f912b919f6158817f0555064661788a8831b06340c8418f838e2dc20c6c18d0326063c378418d8ec2063437941918d121a140c8867c9973034409c4cb78e7e1bd43b14cb5818603a2659c143032d3016011802105291816036860504752bee55b820d04252ade0128137185924ee010821105262a041588137068d218e1088b71047602ac03948618f8e218424f88628fbb0d74039479f8e8e215c0e5879e8efb304c3be87dc8c37186c6504939813232841a88ab6926b05bc6374933926e24f424c893a912f127c2528932893724d424d893890cf219c44b830b0971283622984cc92a7114c27084cc837b06f424a469585821a5212fc20d056106f612f81bc92a31b0c15d86ac929f1444270848c851f0784147494d887e066a3f8c031013a090404147b1817a058c50646178732185a3c6cc0505611e2e2858b188f130314064841e8f0f09745594785812601120fbc1650146155a0f8c25d043907a60f88995135e07a44d241f183e207dc0f6899883e3264c0f8898e895712ac4a787870f1a12643c5478395f613d2255c4ab0f121e1424f87828f1f1e3c3f881c90f611e3e0e681cb0f1d1e2624d84a50f1112ae25184ab095e25324a7c95312a212844a74953893a129c4a941d1805e08a40e889b083eb00ac0fa41fb83f6011a658c02b0085164627b85908cdb044c3364caf804e017a656c0c101dd32ae0e18218995310645a24ca78486284a0fac1f5008131e627b819c98cf0ef42024c21864a2dd25e1c0270085033e06780fc94f3008417d4a1b804600846334259814629e20ddc1bb04b2286a545cc2102ee056252cc0cb18f1275e16f83108fc30c5454542618686108a0f3c26103cd1f5e28389d68b1f02742c7804483b729640ed469397861a541f986928d371f5c3f083f50d352f0e20083fb0fa92c7e215812b0ada176a22fc4ef163e117a25fcbc3097d2aae2188aaa88ef103c4c143b188ee11cc4d94297852e0ec210ac2150412124a52ac0a514a9291e0188a46994b00a405f8141013604ac61f8042994705c41dd8c6e99430dac16a8302993f0c945504c9d817e05840954c9b887a059c5324c9981962e6a64bc44d09993256229867297df04d45f74c9387ce1932648c2bb0ca5323e2648348851f0a3c14d4c8d838e2b8257dcafb0a2d322e3398211181d2d361b28b4c991304046444a67830e299a37dc2bb0df526c604b89b0956302545584b3981862ce24e4c1051391178e05685e2801f00cc0074c8982c631ba556c107169a0c5c2b385f9002a00145564b0f80ae2c3a643c25716090a0e63d828281e7309401280dd02620e9c0794c85814e01d261fc56d0a6d) (ReplayFast.packedGroup 6 0xfcc3f44bbb87e62eea569c85d0fcf0fcc420448b97920b0c5fb43f58616320c225848b07e9049609280c302451c863f38bff0e41229615a88a48fe7142c3f9488797a620f2437c89107e6221a3fbc2b711411eae28a830b073633dc569443388660e8c62f8c148f231e4415e82b30f551e4643782b70f591aee35d87f70f221e4a26fc0a509bd2c1e2128bd887eb14541fa48f985d61cae06f8ad2891b2c1c395445788ae12323b3c0c3197d1d9617787508eb730a415d875a893f1d9424f475b8ece12b43ad449f983e127a3b2c2bb0eca12bc25188f8965f10c459747678eb612c43b348b1875210723a5cc5d0e99127e3a5849f0e991d963b3849f0ec91d5e3ab874c8ee724ac25786278c4e1dca3adc75b095e22f23ebc3fd0fad22be45783e71161231e46388d707c2232a5fec50117f92b261768ac897fb31dc2364b078586208a400c2b30576200250dc2bb0f452526173875087b70e6c1ed4433874610ca4a0c04f02451dd61ce85048ee71dcc1f387748f6f0af43db48bf830e023a374c4a50dd121c612b808e8dd321c431046e18dc225041f786e88dc310041f386e090e30aec57144e589ca023a3b1c2bb0ec51f9e15f82c310291a5e43882bb0fcd0e961d286968f630314073410182021ec243fc06f02b5209e4a48aae8ba70e642e946038c061c5a3a0c511160d190e321815c839f073c3a0460398d6209c503860318d6209c503887f05762fba413c827117e1af420088b8904f0aec41386a30802208a399ca1b05f5073e0e7873297df30d44114b93846e08ec0558286891312244f94a8b98ea2a2a00dc01b17252eae00d8baa8753006c1d44a098036282206fc01b01bd2c0e00d8b0297a3006c67644578036115a34bc01b0d2d295e00d8a56952b006c54a4afb80362bea55bc01b156d2b1e00d8ac68c0b006c3024bbf80362efa3c3c01b0f0d084e00d82129567006c5594b778036321a5aac01b18f903ce00d80f296a7006c5e8475180361d425a7c01b18492cee00d8c2c9657006c60b4ac980362b223fcc01b0ff12c8e00d8b3a960f006c5bb4b0580362c8a578c01b1655164e00d859295b3006c5824ab980362bc255ac01b160d2a3e00d8ab8951b006c55a4a7d80362a32531c01b151d297e00d8a5e811f006c0474025803600924e7c01b139d290e15d8822948311645fe48098ca619ca38bc6ff0e2e0b0c40446ff85760afc37f494994d21252488c06f04751c5619c8ad8875b0e044db4261803e0eb209bc01b04c204dc1a182a719e11b6e1088c0f19d519de5f787c48ccb194c282466185260392329c01b14c519362708c9487d30fa448846439902057a0cfc0b50e2903e606180f8833329f407c4077833e01dc0cc462386ca0c0a042c49f01090b1e206812a810b141c042408b89aa1aca042c4d515f900e6037823c806f01dc021401b8cc2006c31180370cc2193432140378116021401c8037058e048c07181a88c9b199432983f30c99191e0b381968037191c01c803701fe006c1d780e90db5191e33086430cee2d5433283ef0c8d19de64886608ccb0aec330c6770cc2324c33246618cee144c3268b5307e61982497c45311e713845e74819842217ee56882af0a02147c33944518a0a0aa465542c7806e00e4090425b84b633f2147c8190bf613c20d9c451036611b20dfc2c7051e06fc680479f86a217ba3bec77d0f3d20964b9814913191ed615a87b48faf252c48a892e8e1f021c52642fd95a62d3c17e41f3917a0aec412400f83e600440074417882e2432385c43f1481137e3088a4309bd1bf61b9830689bf0da412284eb09bd1b661b18351070a28cc03143e387c61b6237dc13f17350ea61d583a90049189e1f083f30ef11886479862111fd18461b484eb071517fe30884530bfd184616286fd0df619cc27085ff8e1e1c2c16286fd0df6084431386110bfe140422682ab0cfa1c2439482cb0fae071c5b885830156023a0c7c265031d184625086ee8bff1bf437d82c50ce6134c385870f1a1e1c2468884f10bfe18444a487289a231bec162826516e2071c51587289a1f0b1437e86fb1a06138437e870f058a1bec37782751a06134c38587290a0e2bf24a3c92b1296251c1ee893c987f327461f80409a1b116c10784cc941f042c50780ee8473084411c496780ae259a685c3bb10d529061b180a3161a29020bfc17f054a32e2684c0870729118e22281cd08c5341e1fb83f30f99270e1d183d48763270c1d889a498a302bc01b812718a22a54290841f09fe1332682c3bd13390106014809b021a010236ac0590482288a1f4c3b70d9e245c1f486d48b5b2d5c2d68ca09a07084464b49118d9e1b8c48883ff1285118e24e846298f731ec54e4d018a0e128c28b4cff89662d3a2a0c0990a8129162358a448b23028413c8591033915061a883630a81093604a806284930934124899699fb13f42818cd0830703340c148b785761aca410c8b70576208206fc0df004932b60b08cac890705842414ccd86e23332671c0a319c522a605188a88fe301643f841fb813a07ea585c17b035529561b48a5483df07bc5854b5786d62d5a628c03718a1328e11881d68fef087c3fb428581720a124a7c453129d2f0e0498bc28f0b009c3c24105820a328a64ec141193932ce0ab892c92ab05444aa460182fa180260ec0371411)))) (q (q (ReplayFast.packedGroup 6 0xea42118acd01a2148a2c8c24305a21642372c1e3058a218c15c43a7874e1b923dbcc3910891b962898c6117d5132e1ce86e509c21dec3db84b3041e132c0688ade8f0311343c04837852220da277c5e509de0cdc41d484789022484567483b89a62b3a41bcac307d20712413cac306620a0448341e983d6248c0f447ef953a106c63447eb841e24a23f4c61d06691f962718237015608ea372c4e1192d1b5e37283390dad1f5e4e88bcd07a91ee622988268f6f114c270894f13f22f3a259c44d0a22138425988268f37231447e833911cd138e271808e8867144c5558431086512fe19c84be8f031444270877b19f6248424a477b89c21dde0dd8a0c8967325c56784b30376333a3b1c76311111dd64a289368ec722341ee88928c4f189c3c0877b07ba1dda1d1c3a317d51d7622c82fa88672fc42194717899a133c22c83468e2710d4097470d805632f2265c653099600921f0c8af07c20fcc45947098a0e142c43747078ca61dd237fc9311765126e24d893c8d8b246c36243418682134237cc91f17d20f4223ec51508fa33da1d2c45313220e9401246e3823e2d22362c91912060e0448b43e98376079c64b4317862e25721f2c3e90d9e0f9223ac10b12f911ce6658a47012625c2238c47108e611d44da4471933a11c44d346bf96462a0218bc99d062e26821ffc095142508964c7896d044a265a1f6c09b03390f961f683ff07ca1b8a1f6c6eb07da250a35cc37d124d1a7648a87d712111a5e01c891104a2334219fcaab15be0cfc314c1330049181e01c8b2518d206d45918c5f17d10ade35f840107f6232a0f1c1e3056e1be415b81e30c0e0aec3f44607856e1a5c50381e307d70aec3f583e70fdd0ade0f186970fca1c4c43b83f310e6281c1f3887483c70adc0f18628856f0adc0f188b6856f078c34b82b703c6236c1f388ec856f281c5ef88d083c70adc0f183eb05ee181a306c7fd07e61ffa303c2bb05e6207a1f5c3eb0a161c3415b43eb87d60adc24f86970a160aec4ea8a070f71130e59b895c856f078c15b82f705e622d215bc49f0e0e1a5c1f5849f0a160adc4ea83f311d10ade503875d1199078e0f182c503c60fac34b8493140e0adc1f986b905661eda0f1c1e3093e130c15f82bb0d8e0ff41f986ff0e021e6c17a87088987078c36283fd07e61c5c380876305ea25ba0f1c50b0d2e0fac503849f03c6145c30785f10ba20aec159881f1076183434e83f5110e112441b83f30ffe213c1cb833913a6181c60384c2906f20dc19c8b2715a520ee41483f31059183628585170c1e17a430683f316622212306c50b13aa206a0f1c69707d6281c45a850b093e20ec28b869d07ea183442383f31026078c47548478c1e17c450388c9119e2c9c469483b8a1627544ac41e38892078c1cb88e08fef227c408469d95562fc45c243eb8fee1a7441783eb05ea2fba1f5c3fd07d6211210ec089043920d604f80428e072cdc553823c8d3b1a7424f870305761e6c42383e1107520be5dd883507ce20e2381c69d0e061a5a3b1c49f0f351c0e381850b093e145c30785d113aa1d8415d882f0ec622123fbc2bb0d391d863b0893f07fa243a3b0c3eb0c051c0e15d82bf0d8e0f9c381469d8d3a1d841618bb717511d8640983e7101d1af6158867d12ad1a7634e88c68d731fdc3df469d8a161a5c24f89cb178e26a42f485d116620bc417a88c311d223644e688e28d2f1a5c35c869707f62f1434e84030d2e1acc15d869711761eac17a88f70afe23c234ec3ef0d2e22dc46d46978d2e1af434e469788020fec35e88770d2e1af45de46978d7a100c3b082f50d2d1d8635e83ef08061004447888b10fa1eac2bf88908e3f0b04407470d893e145c30785e916621c32383c50b13aa25ba363c2bf0e0d1b165fc871e8d7b1af436286c705761a9e35383f30d591b1e24f850b0a2e183c2f482bb0d5a0ff435182f516621aba362c6bd0d8a10041fd82bb10711b1635e86c50802100c17a8a428d8b127c35e84010a16145c30785e905762cc442b46bd8d8e1af435fc6bf07e61b0a35ec6c70a16127c36183fd0d7a0bd44ea86c48d8f10041fd88cb0d8e1004201876105ea22e23b0c50b10262ed447446c788021d8235cc8b70d8d1a7635c82bb0d391dce61987730fc91a3e15e82bb0d1d286e13787d893c309c43dd419f8072067c48843f589660fd233fc2bb0cfd1bbe15d82bf0ddd27265918c688e1b0aec386467f857e19fa37ac6f5196e072c3c946f9857e0aec37c47d187061f42464c8c10672232221bc437011d25be5dc88148c23029430841bf8a0e06fa42dc09310b510be1b3842e8f5b028c3d6479981461e624a6c09b1559229e12a89e0914702dc585425b8546096a3f0c031143901ae0358ce68fab05b458f47cf805227223e5c26512dd1f0e0508cc28f6b059c54d442f82ce10ba3d6c3650fc11e660b3894c8eb71d6c3e7477385821eb23adc7cb1a0e0ff43ea4621859a0b2c047449f8c421d6c24b879905ea127c1fa87728f331cc4257872f98aa1cba15bc7b50f320adc3fe47b585821ed23d1ca1b0f861e8a417c8470576236240dcbd710751d8e17889a9105e2734428462195c60aec3108ae3095e12943b14805900a229c40d480585662012442c8e90576215a400c80111460ad440a428984660a22441c88507e60f9c44147e98fde) (ReplayFast.packedGroup 6 0x9e21fcc0cb07f20edc1e683c506060b4c50443f9816602dc0438b88875303e44bb437596ba25da176cc21064a0b5c18680b913320914059895d015a25b40138055016e262408982ed154225f41ba836f133e0d641c7437582c60edc16b80910fc22c4c48380bb0d0e0092176c0b312ba02dc4c48113076e02e44cc8245006202b44b680550122021c4d1843d06ea059c5398c1b027e050c20687d7130508764c4895d020e04345268976836706cc626419f8b7215d404e8441033a09d45bf4175826a2062099c3a918e2009206acc031756296c06a40dd81ba2b9443f80c502ea0374572887f018a04cc06e8ae510fe031401c819f05da009410683f8833f00e412880dd10fe2b94062821d033e04d43f78cd0843b0374572887f018a13ec27e821d15920bcc3a084b687f31a6409e421d81ba2b9443f80c5026505d6488813385da1d4a06ec1750266067c06e80e105e60fe20cfc2ed0ea60adc012417585da01bc0ae817502660bdc2268b950a46190c57680d30a0a2fac28c8b2916a60f8a099c06f0266068410e836105da1a9c0ae819f03a61d4c09886288d4f04cc17680dd0d4d08761798bca826701bc3e082ed069a1f246418709075204cc62f871302ba148467c81ab018e087459247c198d202dc3e047c988d6067a353c753033d18a635382ed0c511f0663482f307291ee6106821709251ede04d8a728f4f10641a346c58d8a21923cac0591525136e26d833c8f23050c4b9478185da04720dfc1bf103d1d5e1768b548eab11345ca8211107633a4431475383a600923a6c50513ea034459146f58136011a364c03500b60dac511469181860b7450444b3896632dc40a81c90f8103ee51680fa839f1bd40e7467d878627ea24ec137089a340c108834104262d3c568867d13a2297223dc49d088a11ea343c3c9078627d204bc0970da919b6091866d0d0d0dc61528aec83db15842d083c106e207b45b2426184c227d2137c6c904de1a4234cc08d0e9909be13a826f0d311b26138826f0d911d36043828686ff0dfc4f088dc8e0713843dc415f82be1c0c0ae4743967e0d1a1bfc27514350df63a1837d06fe1f7a3a1c7d10fa51cee17b811c8e7326741b889a28e5b0834611470999060092381c17519f106a606e81a88deb07340e587948dd30bac3a846c590da126443446b99812217a34ac8fb057621a2349cc7f11a913fe47f82bb10d913be42f8ba5108512e6362894b0d7224620dfc1bf080230ea259c45d0de9119e1068c408807038c4d48a0505ce13fc1d089cf0e061faa1f2cae3058213ba15bc20f1221019e22e86e903c60d0c22e80670806119c4ff8a7b07ca0bc415b82bb07f50f961fc83e50736144c504446780de067c488803915ca056c105820f153a03141438b3d06c1100e233806706860bc4301840307fa1a540df44678d26019e1a1834f027e117407f84b3043e01bc23383af01c6281c178815d15d212e44c0897312f22bfc05e8a7f00cd119e0f187090a2e183c2f48343096601bc30684670b0512ce1a1845d03ba1c8c50382f10c0612e425983fd18262652384c50b0e12220c185887a8c1b1cb41f98be117c61832396cbb1175a1832391cc0b07e63112353cbe902791a4e34982c107f71a9c1fd840110711c0e34e86430462243426846d989c6322a245c9530376253a1a1c1e30bfe0b1415c864d00da33d4245406d8422160c03683410c42084a185c45309c2254c18581bb179d04de1a18ceb0db613fc09b45ff8db20aec36c81e3057e17fa36cc6d90586078c36c86e5038e28ac5fd82b90c9a205a36cc6e5038e078c5158723058a193415c41c585220712367c72d0586215a0e2c45b03890d0622c834087b3028c1ec46bf8a262cba34ec34719d513be27784a50e7513be39c84af0fc5132e12287a688fb072c0e687c887c32c8c45843a781321b620dfc4b3140e30c4356411d83c604741d381bf089a0bbc1f0879108fa1fac3a843a783c606fc561844d09960e9c3f5887b0d3a220a1d3c4cb15860fa41d388270e5d0e9e1f483a689972b0c0df887b0996220a0dfc1bf03c511f61ce871308fa1f9464b447d841e1d920dfc11d08fa2e540df850b093e145c2778757056a1afa277c74d0e8613bc3a346bf8eaa13bc3a9447d837e1cba1f0c2ef0ea2113441b41bf83c606fc56183e907c204740df8ac305ea12dc177839d140a0ed43a886cf01c211f40e08515192e1b341e843e195860bd41d3c4b705b7113442388f2837f078c0df82db023a2b0c2268b950fd61e041f084b705662c1419383a7118d0f8645583e10d3b2c1419383a6837f078c16d849f0a16047428b81bf15862e5434e82b50576226427788a08d3b1a7449584cb864e2e1216dc1e3023a113456183e90502209c48384b7140630f459b804f015e2c8c01286bf01122b3c16d847f08a2056a0dfc1e3158606fc17a84b70e06132c3c0470385ea047456183e905021c0c50384b2837f2b0c1f4850b023a127c3db83f3103e204c67f882710b22e540df87fe8f6f21044148839163213be30a85310c1e16c4277470380a2241a259c7b707fa30d208ec1e3058a1b942598ac305e61c0c176844d05ee148c28989290fd6082c0128c65096e33ec1ae823d050e02d408e83f88967078c56186e507d20bcc25984b690770844494452386862d64674820f004a)) (q (ReplayFast.packedGroup 6 0x267401a89a3031602b44d080ab015226644c48011133e016c06489a7048a13ac1ec40c99346267c16a80a91312059c0558999006a02b44d0836703160244064899719c21b52064c99f015226240558999014e257405689a1011203241d182310436075c235895e87472574483870d131d032616a805b02ce00d405689a106ce062c0488087011214d429d853f0b422c343e184f70b862924181899b071611bc1db83c104da139c4be819d0a4a131c07f8198802302a44c481670156266401a80ad13420d9c0c58091002214d429f85390b42170c36a80c9070a18444cb82d3069e323c4d34011815226240b380ab133200d405689a106ce062c0488011070a32ec308834f134a269c23f89970daa0e8c51080c888ff323c5c3847f167d0e8e0548989014e25740c582798012335a064c18b015a268405589990c22269c1b38091070a0d3c054898902ce029c4ae8087060617dc1db83c108de25f45c389970fe215ec216840d068e008407e401181522624053895d006a02b44d08367031602442de85b9144203243da82cf12ce004407f810713060c0c1db8a58819302ac4cc8243048a09044cd89a7132e13241ae83490a4a2cfa022c9a3074603244cf82df008a25b40558999048a09044d3899706ba323a022c9a3074603244cf80ad13420d9c29785450a9614e42e18045133202d4058827912b914be4d183a30192267c16f852f12ba02c405789991312091412089a7132e323c264834f123e26c45ae898f12ee1e240da80248a5f03244cf80ad13420d9c2ab8999016a14ba2abc2df031609141208045134e265c2de8c8f0a720d3c3c282670bdd14be064899f00fa02b44d083670316024413c85350a7e17642e18385069e2484206842c86eb050c4c142799312009c0c58cd6819302b44d08367031612042de85bb0a72150c0648999015602d4058896d131225740138cd68193062c05689a104860914120899b134e265c13c896d06a226c44c781b50d9a13144ae80af01920dd44c440c985ae0ca40648024898b07bc3c2427984ca062c05380a912ba262413c89a5032207ec02080ff020e289c4bb4481831602b44d08091070a0d444b680ab1332091431443a3815a26844d18367031600344b680a7015602a44cc864312ba262405689a10316024408982ce808b062c05689a101220e141a78044859f00c42de85b90a721ed40018042808b24840c580ad1342184465d89a7134a120426283a313ad003605689a113460d9c0c5809100aa00344be803302e216ac2ab85b90b3a0e141a78351133e248420683bb0855003605689a113460d9c0c58091011200344c480af199225744cc8031004e0b3c4b389830a5e011429f85c30c871844314ccbb134e1b344d2452f92ba26640c580ad134207bc1fc8bc30a7e170c291c61104f10fe607f8c74859f009c0c580ad1342024429a85b9008a18440f782798d9a269a07dc95d004e00c44cc8055015a26841b3818b012202241a883a7070a29ac10f82230b72241c4cb896719ca2c044c182a71335003602a80ad1342268c1b3818b011209e41db82cf0b3e1ed40188001001a2574058899901f6267c1a883a7067a087c11482230976263c10d899681f700c44ae8a69009203ea167c18b015a268404885350b720e141a8899f14d20ca44ae802719a909e64d1816700aa02b44d083670316024413c85ab183616e42068385069e0d441674279831600c44ae83290cf5062e05689a106260c7c18a831d12ba26744d280b1014e02bc16b86cd133225b44c489f1134e13ac22083b7048a09e44d1818b02ce27ec1fc83c7006625f213cc0ad13420c7c4ae80b113320c544ce831d134a1b344d3824506d20c4c16b89f1076e02bc4c48441014e25b402a84eb0122021c550897d006604240b1852f04f229cc1a884fb92ee12261b9899e831702b44d08315133a0b5c18989f1063a2694366818b15750fe605689a106ce0154048852f18360d3c1a8840d059f24844cf427982922854644418b810e02245a782ce81730b64647834905f6265c25d846b0442263a056c091015a02cc4b6895d004e062c4d3827901720bb402140b98316269c059895d05da02e2195c1d7132d0bb6191831b134a1b344ce40b98316269c05b89890172059c0b283f8824b149c4cd40b98316269c05980ad12da02dc4c480b913320244176812506550dce09f8143130603145b5432b8a6e150c29c895d00622e0c4ec84c9132e1b5442d8739028610644c1425d8d1226c410f8223131e063612e8996824b062c4d380b3016e02e416f812514d22dcc0c88372824b0b7c29b85430a6a161c0c589a70166257405b8989015a25b405c8999010e0cac1c681911706323c25d89970482216c111813f0286081c0c68983053e049409c42ed933e13ec4ce8325133e13ec176899c8193031c064848889f714d42d0818b134e02cc4ae8031015a25b402a80b7131202e44cc836b19421f0c1dc83f99336149c4d142ed8316269c059895d0172266417686cd03dd0bb605980b705da0dce4c4866d0eda0f2c21e89a285db20843b683e70ee109e6059895d016e044c4c4418b8172266412280b312ba00c4056896d004e015405b898901220bb44ce83730636335c29a85370a7a16842d585430a5a059c0b081631346260c4be83f9131e2984114818b120e) (q (ReplayFast.packedGroup 6 0x25e1db80110316021c0448a8f12da2f0c29a85a10ac2025c4be886b15de260a04bc3b7002214040c580ad134203341e58a97133a068c3118ca102f2149c169899f05462e145604003876e004428084fd0a06062c05689a10112266c001896d012e26240578ad912ba266412180b902d605bc4c1897d079626741fc8bc30a6a16843118ca105a6267c3d3874d069e063205cc95d004e266402a80110316024452381ef120e06dc51f40979336025c4ae80b113320b441218165000625b405689a1010e110405c80ff021e04244bb8a4d12f902e602a866b07fd025e0b2800312da01541db8011031602b44d080910062009c22081130056335c29a853b0ac216ac27b8249059232b453280f1130604fc4be82a91551000e0c580ad1342024405380ab015225744cc898905a20594309802b0006067a015c4410226293c66b4011831602b44d08091002202e44ae809712da02ac05489991312110408980f9028e00ac0928cd7133614ec168816518f1051e1b4836506c6269c4ce899f07860f241ae8b34824b025c4b680b912ba02a44c48113015a268422080ab13320044015868509d60322015c0f9076e025c4b680a9131202e44ae8011015a26840028029005625dc4c78125134e051c4ce894d12fa0f341e28690828f03e41db809712da02a44c480ab01722574008818b01220f2c366897d0322058c5074125800a002400180f9076e02e44ae809712da02a44c48113015a268422080ab133200440c582450c222c4c2de897d14420f2c181899c81f302e404b896d0152262405689a10156266404380f9133a04944d3824519c62e244be4125815a268407c899d06ca025c4b680b912ba02a44c4811301562664008818b028e335c37a8003024a067e089803102ca1f0c0cf4147815a268404b896d0172257405489890226110405589990022024429d84f70a4e33744cd40f98172257404b896d0152262408980ad1342110405589990022062c16b89f1064e26940c884ed03f614f429f852d0b8609f4308899b0193149c4d34097828e004404480c913122b644cc80b912ba062c05689a101f22f0c344853f043e08a411185c3131e265c30f81d70436269c23584c9012e07ce1b1899e81f3051c00880890192262456c80b912ba02b44d0808701fe11d4088897701f2030c1e683cb078a0b74504818d1339051e00880890192262456c8999017225740c580ad13420d3c1a8899f05b21e9c4c181f30456051c30441f38172257407f847502221c3c4bb40c9817225740138011031602b44d0844119ae044c29b853b0a7e150c27b85c3195a260c0f9834f06a203220f9c18b015a2684048808716ba01841c2897706c612220cdc37312ed02e605c899d01622664008818b015a268416b832913e219f44d284ed03e502e6053896d00aa02bc4c480b11332004405689a1012202e41a78351133e0b6420b8b99168a1e9c2068983028605840cd8c9d025625dc05d80c10cca25f41e68117197d066e1b28035088215cc2b8856b0b86020c2ba88a904da066a05cc0ad13420d940578989014e25b4008818b010e1eb42de85bb144216942a18b5d12ee02e40048303076e0ef44be811701f102e6053896d015e26245ae89770122021c03080b9027e050c20681f192ae260a0c6c999131e0e8c51a89b0829b260c064cca9133d02e6048808716ba01845ab84fa802302b44d089a30876004204bc18b015a268404889a5098a13b457a40458876268a008c0ad1342268c1b3818b008a2674008896d0172262405780b512ba26640138017133e0d4407d83a704ce29aa00bc0af12ba009c05a8999019202b44d083670316024400b838514d616ec48385430bde087c111818c802f02d44cc80af12ba015401a80ad13420d9c0c58091010e0d3c1d4899705b22d1412083490976005c2c585890b1a14e42a78555178605b44be80ff18e6260a00bc22304820b6401a8205044206b400b898f16460eac0a6809702da05c44c180cb12f905365108539060613141db83c1154a2ce44be40b98192015401a80ad13420d9c0c5809102ce05341ec87b51446153c2dc810d0b120e144ae834f06a202c44cf899909da269419880b8829b032405689a106ce062c0a6895d0162266412182411336265c11385bd0b7628842d2854303e2267c16a8351194225d419d83c1130610344be82a70c0107c6048808909920ea44d8898f036a086c0f8821f054e0dd403243a9869e0b646474227831602b44d08091070a32ec1a78351134a11fc4cf414d819202b44d0836703160244013810d0a8a16f41c2834f06a2267c16c8c8f132e089c0a6805e821b009c0c5853919ad032601a80ad13420d9c0c58091134e03244cc80b5016226244ae810d133e0b541a883850e1616f42dd84e70b4a136a086c9a701922664058895d016a262401a818b015a268404384c709b2182c2de85b90a7217645e1842f01fe041c08683b7075113660648999016a26240b380b112ba02b44d083670316024426c84e70b7a17741c2842d069e14962068b4489cf062c0438a210a721bf46668bc3076e25f407f810d0751131e4ae80271312015405689a103161ed429a8cd68193015401a80ad13420d9c0c58091010e0914275861107b216f42dc89890a7216ac4b380af02e2260c4ae897d1786032c66f4011808a) (ReplayFast.packedGroup 6 0x2ac4cc8003134600344c48167015a268421f83670022140427e8503012202240e0821908a20a8c4c1899b00ae0b4465340018006268c006898902ce02b44d0843f06ce062c0488055005e0e142dd85b90b7e150c27b803f0f32065c03080ff0002009c3da895d124626641348064807f00fc4bb800d1312001c043813f028607c201fc0ad1342000c4d1800d131210fc1b3818b012200b40a4802f18020182017c007015a26841a78351168a267a006c003134600440438089151e02d44b68999001a25dc017856f007e087c111807f132e260c0b681c10432051405f8128807f00bc2a2808701122a3c4b680af12ba009c00380ad134202443cf8063133e0d3c5a2402f801a25dc0438089151e25b4057895d031614e40888bc2801b02bc05a80070006268c0088955130605b400681b7005e28fc0c8402f802200340db808701122a3c4b68055015e257401380b5133202b44d0800313460d9c0c5878508e614dc12182450482150c4cd89a7132e096c15182190992087c3cf899e801b021c0448a8f12da0154057895d004e02d44cc80ad1342000c4d1836703160244483898f0f0a11cc1148537048a09042a189a7132e1e7c03183a9133d001e00180110a06103420f8007027e02b44d0800313460d9c008808701a205fc09c899b055205cc4cb800d12da029c05580a912ba26644c487f1087e0b4427b83ed002f03fc10e400d8022001c09f817f1336034404381390552265c00189a302e602b44d08367012200344cc80b5016226244ae8031021a3302006c011000e04fc068808702720aa44cb805902fe266c1248003134605cc05689a101220994111800d12ba02bc4c4843f012e0b440a4819d12ee03fc330400d815a268400189a306ce004428084fd0a06062c01f8031004e332c2a089070e9a267a003c0ad1342000c4d1843b005e262405a80af000e25b400189a3017201f400680fb133a005c4cf40b9812202b44d0818b0006268c1b3800712da00bc4c480af12ba02d44cc80c1002210ac1db80c912fa060c4cd82430171030601385dd0bb615ec29c85430b7e1e1402f8271071500be05689a10006268c1b380110122021c21f81670182266c017897d019210ac2ce857d0212065a064c0030776268a060c003134602b44d080970f320b444cc80b11936257204bc0031346059c05689a1087e0d9c2ba85d90859001e05689a10006268c1b380110122021c05380ab015225744cc8989006210fc003802f13360b4412187990aea19bc672402f819a059c0c183b701ee10ac07f859d0afa065a003c0ad1342000c4d180a9131210fc0558999014e062c048897d020e33bc2bc85750afa14e40f685c30192148c4ce400381822574053896d016226640088003012e2624092818b015a26840488087088200bc09f8143031a260c4cf807f19720d8c1d3829f055200040038203132d00be07e80c112ba029c4b680110006025c4c48125015a268412c857d0b8603c401782d705b226744cf83510f5903c605689a101fa025c4c480110006049412c85770a861104060895d014e25b4058899901222a0c03080f102f30d4416c899e824b05940b1899b030625f2017c0a712da004427e8503005e00b44c78977018e307207ec0971312000c008850109fa021c07f8109033225f2060c0971312000c00880ad1342021c01f8031018203f44be8163024611040a3899d05ae27c419380c90a6a14ec29f84f70b86299409f8179133e06344b680ab024a0d740c881b70dca1a320c6c149033505e605689a10122016c1b184810b55051e1de894c824b00440c58b23168e031c068840d12ee043e241898281fb00440018087019a03f2060c0970006004428084fd010e03fc0cc8106812f000c008850109fa021c057895d012e022456c8999010e2a3c4b680af12ba004427e8503031602b44d08bc30a6a161c060834f06a2267c16c87a70692260c25d80f10c1205144bb80c7004a28240e0898f0442265a078c0110112087c1148223131e265c0db8b4f043103060c58bc30a6e150c013801109fa140c04880890d1226c4030821f044601fc4c7813f132e260c0db8a6d043205145a782ef13d625da04bc0ff033211d203fc0110a0213f42818089043e088c0874003876e02b44d08003010201fc1b4836506c6269c4ce899f0d9a0f2c4d2897d012e03c44ae8475018103c64cd818b015a268405880af065226644c482d109da22f2060c9a50022140427e8503031602b44d08091010e02244ae80f113122a3c56c896d1332064401384ed141e163c060821f0446260c087c451132d03c64ae80ad1342110406485350a76158427b85f910d6299405d86fb130503264ae818b17861bd44b680ab0321025e05689a100060da40644003800603c44ae8097022611d4088898901f328444bb40f1802213f4281818b015a268405880af1332262422080f107ae0b5c19489f308de149c26f89a681e302bc4c480a712da02c44cc83b7002213f4281818b015a268406683cb07a22674024811712ee05240168939133e0b645918c1d03821f2c11a87cc812f000c1db8011031602b44d0808712ba025c4c4844101e225f406683cb154626745a684f70a5610141d780f902c2260c5a1837081f329bc12c40f1815a268404b8989088202440b18cd3076e00444358b9f1305))))) (q (q (q (ReplayFast.packedGroup 6 0xca408d83d30dbd03c61dd8313001a03c407d899d020f0c9c4d240fd877605c400685610bb2342c2158983081a255207dc09f06ce10ec29a85b90b8e011c1c584af081103c604f817113fa07b45c5402b93420d9c21d8425003a0c4c003800d0146059c015897d00660eec07d86250dbe1ec41e98983064e0ca40788d0a81f725f41dd818908761094189800d02460ca4198899d07a626940f687790b8e10242dc84af0c15029e003800d0f620dd4340402b82ce2684051836708760074189800d0002012c4ae803101f6182c1c2834f00e625b402a8027178600ac29a80a70f6903ee0b380a3001a16f42df82cf0a7213dc5e1804719620fb44b6826b131e28bc4cc40f9814610fc0f6857519dd03c64ae800d0aca159c511853b047e2f0c023896d0322038e51881ea814f08fc136807f850e266200ec00707be0edc03f801d133a001c00680df12ba0c6c071834f014e159c07589a106ca03c404f898901f216a429f8bc30e9225b207cc34f003a2674003800d19420c0c4cf800915ae010c4b6853700b2150c4c1806110d604fc4f3897c81e30d9418d87ad0b7a288429c8279060503ae006835f06b225b404b899e81c700744ce831b000e003400082f905b2267c04b8ca112da169c659807302aa13dc4c4813f1306058412c83911341031e50c8ca080ff00744ce8007001a030c0628a0312fa260c1a7816900fe0edc43585690aca159c2e18579103e029c4ae804d13121eb44d0835f12da050c04a8b5e814f14ec006831b169a2f0c4d0835f12d901fe061897d003a267400083bd10420c6c053401d800e27dc00e80eb018e2944225899107bd007600389f705ae0be406e801d115a01fa066cb210da501fe00389f7089e27dc632846d090a294200ec00713ee0b5c17c807f130600040128ac7009e03740668bd10d9a269c0d6845d01c6263c000827f011a094412a801d132e266c150875b103e22ac0e4875881c725744c7834f001a266448381f503a214fc4b685c306be187c4d040cd85ae000452289a5009e257419180cd03221dac3b683f30ee1033613f8257109101fe00380c501d6000400389f705ae0be4062805900fe00940aa80dd16ea0f1c1e781c3141208943ad407f818a25040744059818a05440754007801a01644d08007019a01fc36880e3091902e61db89f080ff01fc4ce82d7076601644d080f112ba027c00380b912fa03340068001088210ec4c489a302f627cc4f8830d076e03e44c1886b0ace14ec5e18cb112da263c0ab86870e56069a07cc151018a2cac56e40f1800e037e000804e819b000418f80a6817301644d0800101720c7418f89a512ba045c59940b980b22684003807f133a2a844d1843b001a1b440718117019a257405c8a68819b267c4d18ac512262f3423b40b980b2268418f807f133a001c1d7800d076e0f2c4d1843b0da2101408a85c9104626242bc816705760fb203fc059134202e403f839b0602144c1eb40c9801a2d340a38567131221ac4aa898281832c3c4c18151174102e600080b9088210ec4c489a302f604540d540b980fe0edc02c89a1062a001c1d7800d0da2101408b852b169a257203fc05913420c54003882107720ef44d1897d030a2a22003c0c1000e0c4c02c89a1075e003400082f107660b9c198832712ba267403f896d196601cc4c48a05088202e436f407f801a2f0c29d853f09ee170c03f83b9077a268c4be8b391312110465687ad13060d443d3899e80ff00345e1853b0a5614d42b08097080a267c220843b1312268c59c87a700fe25f2060c007062601644d083af001a00041db839b064e26740608a0501c22ccc4ae8b4d0ace14ac2028441087626244d1817b02a2260c43580f712f9030602c8007064e267417883b7062626841d7800d000201cc4b682e7066225745a680970ace14ac4cf8405088210ec4c489a302f61e9c0d38983022a21ac4be4007862601644d083af001a000400380e301820bc4039896d01920c2406f80cd0a5614ec5e1832912b903361db800d080a101c21d86e50d0e268a064c39b134a0cd417a81170aa612aa060c00701c62694189805913420ebc00680010182267419a836505e20bd4039811b022e25b44c4897d013211041de8c67127e1de42e484a70b7a0e2a060c2f5000e038c02c89a100020bc4039832912da0c4c4ae800d178614ec29583af000203044d1843b081617fc36740c195221bfa003c9a500b22684006800105ea001c06084410876262458589a281831b9c37584a50dc102e61dc83bd13461d9c4be400780b20bd40038c4b0956269205acd0512f9016602c80ad80020e4a055ccb312d902a60008390814f013c4ae40978636019203fc86b130501f618d83bd00cb186c5e14063961e25f202cc00105e20e5201fc001072900be12b8a5a801b00344c480ff0002285c4ae8475022203e200bc09903f20182008c36906ce269c5bb89a2801b03fc0008113142e2572003c001142d000e1a883848003021c006800112da029c00b800112da029c4ae80310156266400189a3001a26240b380ad134210fc00383670022062c0488087007e265c017821f0462241c37a85910a6a14ec29f899b09ee170c1b8819d0c16260c1368966807f00c40b3843f06ce016412087f10daa0f6427b8539033a09d437a402f800225b4053895d0062) (ReplayFast.packedGroup 6 0x3e610f805d000203f4492822480c30004624806081b30b645b0892080c326840888113000625dc016800d133a01841a780d901b615642af856b0b9a03e44d183b90876101207cc2d9000625dc3d38b450692260c2068c9d168226240b58c51133503664d0809902220b644ce836500c20d3c1d782f9066203e44d280d909d213b44d3899904ae25aa06cc9a1133a0d9408881130132000c4bb802d001a0e2c2de80d90b7503e61a7800d0002110421d83dd1312268c581817b0f4e08fc0d589830232018a030c9a1133a0d9408881130132000c4bb802d001a000403080170a8a152c510855d0b86036c1c287ad075e10ec1ee898913460c1c58180f906622694276847104ae266207cc0f91041044e18a80f1133904464d08099000625dc016800d0002267c1a880610a8a157406d811112ba3034006800312ee00b44d0899f06a204444ae809900c2152c2e1836300020e141ee893918922672088c31f00b104360018977005a00345e18059069e24843d3840d0156260a084c365000625dc0168315002e0d444cf834f0132003422088a90b7e13dc0cb8cad02ce260c3d389a281fb25744c7800d1332241c3d440fb86ba0e4a013c00312ee052421f802681f32b5c4b6809901f20b644ce8365000625dc000805305f20d3c07d811913122d7451987ac81f70edc4ce8003001a00044be83d309f2047c581823f001e2c3c0b78983133620fc5788a95099903e618a899c81e30c4c16c8a6901e20c4c0018cc681e30c4c0008359009e0202055c00312ee051405f85350a6e15ac2a1812b000625dc0a2800102d6266c5788ab50155039e00189770282039c074895c81d7003412b8263133202844cd40e985b20cbc5b140e7800625dc0b08ca51342039c64d89a3193e27644ce840d0636120a073c161000625dc05f897d01ce257404d87cf0ade038c09540e78312000c08f89da8143028452940e3881a2762064c34f05f100f6000838b197613a44cc803d134d031e0018977001a06140bd818112fa26244c1814119dd030e0008c48808f0d744cf8363001a0c4c194832712ba269404f80ad0b7a16e429c85ab008e08fc0718c2e818327744ae40ad869e0d740f98384804f024c0068bc3004e14ec4d184f70c8d02ae4cb885b133102064d0831f12b901ee0b18cef077a029c2ba40599786024c54c404b905e13ba00ec57504d60672003c23f011d000e001801d065e0c94003895d133a25f41de80eb0159001e0018001000e00ae1ac8392800f0004003801d000603a44c48325133a0cbc4ae8313001a267c015817d00b204fc0aa804b12da268c5e180650a6a0edc21c859f081a2d5c1a7839280b3003451e896d00ca0edc574402b933e001c00e800301d2030c192899d065e2574189800d005628f4073896d00ca0edc1dc86ff134500ae0008007003a000c074898913060584192899d133e0dac197895d01360c4c006813f0056012c4d18185011e08fc2a683b70dfd012e1dc80c7193500ae0038cb48007001c4d0800308822624074897d1342000c22089890056268c00e8313001a012c4ce83bd00b20cc44ae80c9169a10342b3886b130610644cf85ad00ca0d3c055405992fa012c00e89a1000611043f48988809700744d0800308822624025802b134605ec0038001064e03041db8a4b0a22139402c83e280970c4c006808100f60da41b2836306f20dec00889a7133a267c4cc8327065226940c8895d03f614dc29e85430a5a097413d8a1f12d9000e4d0801d000e000c074897d00960d944ce8327065226940088999032213b43bf404b8056268c001817b003a0034000804b076e0ef44ce82d7064e0c44288895109ca01660d484568097000c00380c1133a012c0b480591305030601589a302f6268400e800d00020ca44ae809f011e08fc060404b93420074189800d13fa029c29a804b106a2572025c61d0007268400e8313001a00044c4800306520cc4025899d134a25f41de836519c6058c11f80a70b7232ec4b58998814f16842b08303002a03ba001c9a11312028c01589a3003a0c4c006895d01e203e44b680a71786009c091853f030a170c1b9899f06c6000a07cc0a3001a00040388073069e0d744cf805b06c60e142de85bb0a72169466b8047196200244c7833d145e08c4590899914fa067c4cd40f192ba26844c480a30056268c00e8313001a04fc013896d02aa260c0b0825909ee14ec658898f01e2048c4a84027814600340138bc30a6e14ec2a184f700c22be4656834f029903c6061813f12ba00ac4d189a1003a0c4c003800d02aa260c0b082590af215dc2be84f70a7215b42e18cd7000a04ac20685eb12d2267419a8b4d0f5a11ac1db834f19460774130828917d900ae4d0801d06260034000843b06ce00ac09f80f112fa012c4ae809f01f626240b38c9b120a03e42bc857d077214e42e1899d178632c41c2832712da263c1a78289032103ee00380f112fa03a6061811501d103e621d8313001a059c64d89050af215f427b85c90b862d34204860b133a12bc08340f1805604fc4d0836708760074189800d02e20eec07c895d01e2158407e80ef1312001457b40f9877603b4015813f134210ec212801d06260034194899d07a603e436f811b131100ae4d083670876109400e8007001a00ac4c489e712fa0eec07e80f112ba)) (q (ReplayFast.packedGroup 6 0x42d5857500be05044c18181011e095c4cc82d1033a1104027832f1341017e0b28017133e016c2d58575001a028412c899913420cbc3d9405382ca000c4bb800d0292002c55880a1043e0a144cc402d8026266c0b28017133e016c0018977049e017c4b6802d012a002c02980c1012700c40494053800625dc02f896d02920254009899b049e05944d18017133e016c189805312ba00c418d8a23133a1f3c550897c80a70c4c02f896d0016000c4d181890002014c08f8c9f133a0c6419989a480bf268c0c4800100be0c4c04c895d011a2d9c4d0409980020c7c18d89a1133a0d7c657405f8026266c1278165002e267c02d800312ee017c4ae80310052026c049c59b19ad017e009899b049e268c0c48003000200bc4ce803500be26841af832f0721017e0b28017133e016c0068001014611040fb8a730b86016609f80ad00e500be1948aa10dc5004e01780c11346061c000802f1572265c00b899f00b6000c4bb800d0136004c18d82ed133a269c6108c9f04960edc5a8897c8027026c00189770052268c0c38001005e2ae44cb8cd70a6e150c009896d0292017c42d821f133209545ce40138a6e156c29a8587000625dc014818700022ae44cb8017133e003451b8a3d14fa22fc10f813f134e2c8411f84bd040e004c30c402f9346005c4cf800312ee003400089a10016028c220896d14fa269c017895d00520c7c66b86850a6a14fc27585870b862664056807516120a2410f8997131e06bc25e402f934200044d1800b12da29f44d38189011a110402c899d002e267c16a8093134a0cc4017409389d2024c575402f801600ba049ca210b7a22a202cc00114fa269c0c38059011e08fc12a89990c2213ac2e085cb09ba0b5c1948a84811b000c189831516922674030caa1023d016600b800114ce061c55c8b20805f2cdc4b6400b800625dc0a4800a804f000427684e9133221c44d34011811a26844ae809f00620004013899b02de00bc00885931982265a017c9a5134200344cc819109da1a2a013c9a5134200341318ab5134e0644274868a802f000c013896d002e00bc1ae832901b100be013896d00021f7402c89a3133a0ee439c8017000625dc0178983017e009c4b6813f06ba03a44d0843b0a4a1f5200bc0591346009c4b683370002005c07d89a080b3009c4b6835d082e00bc013896d0006000403a82d9173201cc1da815905fe2c0c0bd84e3165100be013896d005e268c20c8b46805f00bc4d0802712da0cdc0018977001a10ec00b809300b2054c4c4816705b2028c0cb85790aca04144be817d01960d74000808f00c20d2202cc02712da0cdc01780591341024e01789a1004e25b409f833700b3005c1ae8b7c802f257404f8016805f009c4b6833700020d6c01789a300b204fc5be895d002e026c5d0898880b3016420d8001004e25b40178093025e28f2049c001004e25b40478a3d00b20004013896d005e268c1ad833702a6317c4c4816705b20d24030895d0136005a030c4bb047e3214012821f041606b46868997040a2e8c0754059804e2d1c4b6402f86b610640c087a70dba008422c813d00ea138c3394027800625dc0138989029200bc00589a300b2336c4c14059804e262400189770292002c05f816101ce15dc4ec856d058d009e0018977001a01844ae8093133a0c6c5e180271306051405580e30015009e0308337004e268c20c89d900b1024e19b8061004e268c0bd800112ba000c049898308320264005813f13a204ec64c80d10242035204cc41912d20484451409385be000c4bb814501e20432040c2df14d20c340408b9b138604ea040c2df061a2b6c534801f01a603441ea83a51629018600180e900b10176000897a80b3000c4bb814f001500be19b8027000625dc0a480e90015009e4ae8093002f267c00b89a10876257418f8367001a000c4bb8029008614fc2e18385069e14d42b0810512fa00c40008b45081a2b54013808f047e259c4c180cb005630f4591402b92ba268418f800312ee003401480430a6a1584082897d004e14fc2e185d908760d9c015899d077210a2015c03d020d009e001897702ee05f40878988802f000401540158c36010a005c00d002a005c4ae800b1332009c0c88af3043e0452013c00b1332005c4ae8015001a11ac0408609043e088c195400b802e020400b80fd043e257400a800312ee018405f8983017a25f400580bb13420264016800d000201645e1834f06a214e44cf82d916461e9c0da89a3132e0d9c0138989005e229c4d3899b02e61e5200bc00312ee018405e897d017e260c0be89a10002278c4d2801709d213b44d38cc51331005e4d0800100c2000c4bb80bd12fa013c194899d06ca28a44c48313005a04240bc8016802b0174000898f002a087c1128229124a266200ac9a10132000c4bb802d00be15145108111134a03e403080bd12fa00540068001009e28a41898329131226742208a8306ca0c140b2816708e2266c53e89a2822303e400089e281f303e407ec95d001a020430440619342000c4bb802d001a044416c811300c2257402c8bc30c120d3c29b821f0ab6036c1d780fd01f2076c17c846b066903f60018977005a00344d08111022601844ae8bc30a6e156c06d83af0c12087c02c834f17e203e40ed846901fa266408ac2231472265a07ec0010505) (q (ReplayFast.packedGroup 6 0xc7c4104011802625740058001134a00444d089df002a25f45b3896d0646000c4bb80bd0026257400b800d00022f0c29a856101de21ac49a81711306266c4d18a7d14c600640c88aaf0edd005600589df134a0b5c00189770026257401480071312005c4cf805b001a00040bb8aa10646296c4d1823f06da00544cd81730036295c4cc8191013a1f8200dc00b061a14a200ac013000e262400b8001150e2bc455a848f16420644229876e80232694001897700262574014800b000e262400b899f001a0d8c04f8321008614fc2e1801112fa05dc550804500790046006801312ba2694190800312ee00a404f80430a6a158429c8377000e262400080ed10d6260c5d581210021004e061800b800e2624005801b002604644ed4013933a257418d800312ee006c00a8013002e267c4ce800d00ca32844b685a90a7e309c04e85e31331006e00d80071312002c189805d062d006e00389891342002c017809f003500be00b899f0026267465085a90a7e001c4c4800b000625dc0068c27003728a44ae40158026002c4ce80071312005c4cf800312ee003400d89a113d2257418b8029013e005200dc007131200040058177034a001c4c480130016267400b899f001a04644ae8097003500b60038989002e267c0018977001a00a404f80430a7e170c1c2834f06a224b44b64013876e26740038989001605dc00b80cf15d2108c1dc89a3076e001c4f78988801726744be83bd002e267c4ce897d001600b4650831301be004a00cc00114fa005c00c402d800625dc05e8017133e0b541b5800d0002168c2d385a50ace0cf45b2886b126a268c4c1899b14fa00665738b20802725f44ce8017133e000c4bb800d12ba00a405a80190026328200cc95d06362672009c5a70b52159c29f803718dd002e4be800b13420d3c4ce801312da00644ae832f0151006600b899f001a01f2009c97d0016268400b899f133a0dac0038989000625dc0068a3d02a6260c0b48013133227744ae8029013a0c6c1de8043014e14d2009c5e31479002e1a7800312ee02f400b899f133a0b5401a80071312016c006800106a225b4496807516de04fc4c18169001602944cc822f0466265c4c783bd13fa06bc00c400b82d2000c4bb80bd133a001c4c48017133e002c2b185650ada1b24095823f081e268c0bd8a8e801705a40018977133a00345b44007801a00040098167000e268400580a3087e25b4018834f00e604fc0cb8579005a004c00389a1087e028c005896d000200c41a78073027e01d401784250312005c001897705ae032417d83af158a0564020897d020200a426140418c02032c5a787510ea61cb2018c007001625b401780410062130a020c013000e268421f80a3002e267c1b6816700b6000c4bb800d0082052c5394041805e000c000823f008225f4029802d00b2269c1228047133100b600389a1133a0c5400b899f05aa288400389a1005a188a02cc2d714a21b344f88515090e023c1e3850501ea0bf45a781b70529014e003800b12da004c4d0843f0146059c2128017133e000c4bb800d000215e42de8197033a27b409f814104da01c44c18999045e08cc0658bcd07c22d2c20e4041847e0004020807e808f08fc003800b12da00041258961132d01060018977017a00bc0098007134210fc0518017133e0db40b3805b001a132c4d38041071216f42b28c8916ca0edc5ba899c8083000c4bb80bd0026001c4d0843f0146059c00684ed04da26940ce86cd0af226742b28b64805f014c4ce8313000e002c4b68013134210fc0b38017133e016c001897700020ca44ae8031005e011c02040538626001c005896d0026268421f80a302ce005c4cf800d00020b541dc86230b4e288427b85bd00b20962020c13f00e500b61dc8012800f004c0b3800312ee0034016800712fa017c64485650ace15e429d8053047e01e40ca89dd12ba018402040538026001c4be805f000625dc05e80530626005c4cf836d02ce016c00685511626026c4cc89e512b9017e1db83c100bd001e01689dd12ba01ec4c1817d0062005c4cf801306da059c02d800d000210f400387b680f7257404d800312ee00c40168017133e004c1b6816700b600342078c3f193a15c42b580830aea08fc0ca806184d62a744cc405f98422672029c02d0026059c0018977087a0304017c02919ae2894532402d800625dc09f8149003728f44b640138312005c4cf800312ee268c009836b06c60dbc4ce89a1134e00b400d895d0052335c29a8561064a2a8416b897d0172322200dc1891346005c4cf801306d626741b189a100060cb400d402d80060c4c176895d003701844ed40139346062401689a700260bb44ae801b1342002c046896c803700b44d3801305da0302009c02d134e004c4cd81651346005c4cf805b000625dc000802f12ba00a404d8cd7012614dc29d82430492150c27b89990036014c063896d088208bc51b89a0805f00b44d380131336268c0c480030002025404c805f0492006c0c2811f13b6000c4bb89a3005a269c00080131336025404c805f0492006c0c08983028206144be8189001a2684005844112da01ec017899c8133268c0c48003006a267404c800b005e25b204cc035133a00cc64f897c812b028c4ee89a080bf268c01689a70026266c0b28017133e016c0018977001a) (ReplayFast.packedGroup 6 0x17615d804d83c61fcc02f87c707020fcc3c1883d101a099451581c705662dc43fe403d83c6019c01c834308ba0c2c48e803d10161fcc02f88310a2e28ac30a81c70a620acc3fd8acb04222dc413284f109a61c5a01ec039005e019c15d83f3118100e60f1830b0afe1e8a008c039007a013450382c1007e1004008404d843e0b045ea803e807b087c3914039843e0b1201bc1d30ec90056017802b009a00dc0368a07007200f463a801502be01bc117805d12a61afc0454015807a01b4503802b009a00dc289839b01c200540128a0916f500f6036802b009a00dc289839b15be00f4070802514120adc04b403d940e00f201cc06d140e00ac02680370072021456f809b004a038401eca8b121600f2042c0390056013401b8513005e01743998c2b01a20a543a9820f046d00e60368513073600e406e8a7680db0ae4026c02b04221934289802f07360134679806d068227d410989f311f21d44290809307b5013601582110bf600ac0268acb010a140462d4085809a04c401585130109024e1088bcd15a20abc14982cd01ed0136289839b0056218c4fa804d15be1fe4555404d80560844017839b076a1af462c82fb0a020b64675402b83c6144c1cd8729140e00ac2198acb0d2e27d419f402b8e52281c017839b01262f2c04e84b9069600ac1da8a11009a25fc0858962813b01bc1b082eb0699024e3948093013a144c017839b071e2b9401c80e105d6282204ec02f0f66024e3948a070a2600bc04984b90696262c01589b70f36064c35c4093940e0e6c03786f906c100be04987ab05ce0bd4178839b01420ed40708025013a0aec159803f005e200443281e31596026a017c05f0146201c34a883307022b2c22f8097005d028e0f1857f013605d4401409d85ea028c4038801013a15fc40b40a385ea028417382f10ea22b2c04b81e311fa1a5427f88c511ea239c26a84990e290286394809f86861c8204ec807100215fc452409b8046025e22d8096813307640dc8097841e022a049c2f50736144c53b8a0705e2024a04ac025169e097a049c6e50e5100ae555802b136d023656c815a81170d1c268408587361992041c467092501fe0dd8253046d003e0f0828d0a1a11140e684610bce17b42cc85df0b0a165c14d829d08f211ec0fe81ff053205bc12784d704ee040c007407d8576231a03dc49b112e24ca03cc621055501d65d3873680e70aec01f407197b62192032c1310682194c109851f0999002e250800a80c7177c23d406183ce06ca02fc01710d90176226875c80b30b6c4a7405385222fb2023c2bb11d501162268ceb172a2c8c24e893a8087112458b403f807e078c42f403f90261b1c5f28043105a011442b803f10b2114c605885d102619cc67584d3066e1d1c253827509e22e042fe81c70b62314c2c140459026302c5ca80448087010c42b806710bd00fe01f885f09461d1a022c2b3006100fe01f885c8087302c06e87188083037424e403f90be2f9401f88570a0e204c605874704ea021457e86b309a6340a01fc57f10bd00f6289895a806f3014520401980321d5201ac29d0b32179a018c7ff05762282017c08b10d900b62718808802300b400886ae805b1adc01683fa80231adc35a80670d4a1adc25286a1005e1ac428386ad070200443c1402f8d6e1a8401786ab0d3e19fc347817503c500be35683810d6e1294350802f03c61a7c64a868e805f134c27086b3088e12fa016c02d0cfe1a82016c02d05ea1a8a016c313037d00ae36b86ec8053261c3c8898c804f11c41d8401b85e6047200cc44d19d6074c49d83450049005e42e87e70e4e217400b884b140e100435a401787ce217200ac0c502aa0392009c1e10001004613a8682801b2184362400b89aa09d4147400785020774003873100160b044c9827304e21cfa005c0070e62311c0ee82810e5e002c4c982750f261efc37b83e70d36281c1bf400b988e1cc4003872f03ba0a044c9827504de10043df40078e6212cc00382750e5d001e3988c47000e1cbc00587830a161e3a005c77d0f421cbc0e58c470e62002c1c18381039e1e5c178847c80170aec259400787ca311a001c75f05761d12000c001001a000c4bb8017133e001c4c4800b00262574014801106260c9416b83271342027c02185370ab600541a7835112da01d4496813f16de260c05f80db075e0bfc00d8c83134604cc00c401b8016004419289a1002e267c00a835112da0d3c003898916de260c009895d013e103c0154019800e262400a834f0016004419289a1002e267c1a8896d125a0034009895d0626000c4bb8029013e010c29b855b027e2dbc4c180bf01b614fc2e18327134a0d8c000817b011e00f44b4823f07ba018a00ac00d002625740088313000625dc014800b064a268404f80430a7e170c00b899f06c60c9c4d2800713120e141c3843b134605ec013401180160b5c05c8019002a00fc4d08017133e002c00886cd134e0dbc16b801312ba003418f801b134610ec48086d1005a281c064401b807e2684009895d063e006400a800b05ae000c00683cb0786048436583b50191006600a801312ba00fc4d0809f002e267c00580110d9a269c1b782d7000625dc014800713120034000834f063e010c29f85c314aa0e144cc843b134605ec1e589f30242164c55780cc802b00fc4d0801312ba)))) (q (q (ReplayFast.packedGroup 6 0x1060028842807b001447e4035800a21e2019c005112500be0028894804b00143884023800a1d3a00dc0050ed1001e62f8002800b001c35d8025005e00140f18055006a01640148403008e0bd425a81e903b2343428c89f4800f009401e804103c6009401780070036015c01140258082016c04f4011966e279451d400583c60014008803309161dec193892e800b015402d86030962078c0128453008a00140c8896518f60c7c4df404588d6011202dc2f5005d011667f804480b30bc401a4057826a29c202ac1e300aa1cbc02b873f0e7a0b0c5ca86f080af1cbc0f180550dde2e5439e405580221bca027c911041a1ba2011c2f11292008c22d804e80a300b42c1404d873e11540de4041806a00ba00bc8df002e004446c40178e3e1eec40788df056a0b0c44e80170e3500de28d8504806b010401a8045009a00dc0f1404f836a022a01bc44d058a0ae40e98ceb12762c8a01ac041008a11ac01b82ef009a0e3c503860313e200d425884ad0e9500de01b804103c60134022838f089a180c177846b03aa007c0da81b700a2022c383830d061d00de02080370089013617b8040808b010439d802e80830044019c7a1006600543b040338c060fdc40d402580c21dda00ec3f10c05000e42a81e300060074012803310220b043de8b950fed00960208855003a00cc012873b038e1fb428582bb057a12443ce81df03c2037402c88528083007447287db00662e54402401d90aa004400e403380660b0c39240338e3a1c12017c1e3004a028401282b9006600940078291005e0b12019c025008a0b12012c60d007a078c0078007004a00cc0328217054e1d5a019c1e3000e010400381e307d2113453881c500361e045df8032804b183401e8007023a14cc456804d026a2804012404d8c1a00f400381e3001e01041f4800100b21dcc3d181e10e5d01062268ac317fa257c51c82b10f1a01945a2403d83c62e540ba8211005a08ec53d89ff0132019404a402d80d20174098812d0059003e288851307be012c1898947007a1a543b180410eea003c31340418a2600f43b185110d2a010402681d303ca004c313404d8082144c01e87630a221a54313807f00250106623803d8a2601f40254035800a0c3a019c3e9096e1444381403197ea0f82017c44d005d006646a801903c6203415a889b0062311200cc8d500222332007c28d093214340f0800f039a118c50580190bce0efc0314031972a1c02017c21119d601043c6874280532e3403f401d97ba214200bcb9503c5002616f82e30929001659b8973009e021c04880b3016202bc4df89af003a014407f8031022e00bc00b898d1302058c019844112e6001409f802912ae020420689bb06c60d4400485770b76153c5ad826d13d900262d2854306760024126400582c62a0c67780050af215945ba83b701dd00c60278051003a02bc4c680b101662cdc4bc8031104a047c4b989791562151c27b89bf194a059c55089c0803b26cc028804f016626fc1b280af131a02c44d78091166e03fc220831518c600d408b8981077a338c0b180a7003900d64c68441135e25cc4bc8031104a2ac42a3854b09ee170c03b8275115100c64d78973005f087c1148b1d1472265200ccae103c200d200bc0190c1e01d400b850b093e145a00bc62f00ea00643078d010ca2019c03d864d002e1e2c039401780f601d400c860f1a021944033864d0c6e005a00cc067005e024c018807b00da01d401e82bb009a0d0c327844d00320bbc34e404d80da174402b40318062019c036807b007a01d424e8343009900c6033807b00da2e5402d402f80da16c403d8085012e00c40ba8055005e1902018c0970b6201540184097812e01b2042c5d1075e021202dc03d00ea0044026405780f6015c02d801502ea192460c864a812f01ec09b8066812700f415d864480db01b401e4085807a0aec042405580b601541ab408580ae016c3228abd0c9500f631f863500ea078c01e8671010a0b0c3154085972a2e3a01ec0750cae142c0f1867500ae016c1a184a50a2e183c2e8803d02ea19a455e84150cc60e6400a866680f7078c03ac655057619e2039c633058218e2036c2bd0c6a18c2033cb910c7e0acc31d405d95a2084414982af059a00b2026c2bb0c9d00f632c82b50c7d00e616e8b548063197c159865a805f0b0c316401188ba078c033802f002229e453a804d0cba0ff422e802f03c600440338a7514f201342bf803100720acc475403988ba00bc0f18011007a019c00a804714ea29e4026865d0952142428b860f0bd22cb4221851116350046008802f00ce00e43df87af0f9a142c25485170c2a14c43ef837d09ea09d403a404d9646084436d851f099d011e1d0839d073e026c012403d8072313c01783f70c0500e61fe8603005f00bc01c88c7007a00e40f18067068600441f383ef0f7e100c361403d805e00e44638039005e0d0c0f1806700221eec20186c10802235a01cc02f07d601cc01c802f00ce0f9c15d882a80730f9c285802f002200e43ec84a507021e0c1bf873480730d0c01c802f00ce078c20182bb0d5100e601782bb00ce00fc391803907ce20aa01cc2bb03c60fcc5d7864d009900be0f1830b005e00fc2bf8046805f078c01c802f061600f402682b500ba0fcc0f1845d1886234c03d889b119e0e04515818f0f05) (q (ReplayFast.packedGroup 5 0xaac28084fd0a060abc005812d002600040088a771725004625d82570a522db4433807d095612d44e28b15004d0006009821f027e00f43268051042200b42558029096a08e434c8001135625cc12381b10a922594008896b1246012416586d8804b134c01e8449098201dc15d80730bea015401885b7067209945f983548047006400a80168027004c01180330479008e01b8041002600bc5ca80dd004601a41c9808f025a0b3459d82e900da00944db4033806e2e5406e8023001200f4588808105760ce402d83ad00b900be0448215059608dc03c825709fa14a2009c037008203745ca803d0012074c011807f006600bc03e81e5002500ce15d805500ba0ce44dc8427002e0fd402d8381071e26da017c02f00b200d40198381067209d44db8b11135901062128009172a00f406e8041007f00fc19c807700ea2a7c2ea80730b6a1792020cb9505de14840418750807f0aec02a4037972a0374005801f0a420ab42818b990039007e0058007803e001c00182e1012900c601580430be217f403b84f300e500ae26a8076803f002c00f4025937a103c4c24023881a0d2a001c41f0005007e2108002803b108c001400d886a000a005c1350005002603180090016007c565804a8017002401f800d0016010400e881f0c7a018c01182e50699008e63482e5071a03cc5a787b900f10076025800b801200fc006802b05e230da004c00d007a017c02b800b000a00fc1c0801d0046134c0048003004a00ac03084270c2d009602b803d00060ce402f838100820e5c1f883dd06a6180c03085b30b5e17842e78b310822125c583400980122b2c031400980c200fc00483dd0081002600e802309a60034031839d0a221f141a48bf1001201340dd80308047017c02b803f001a00f4005800500461e942fa85b70bc9008e02b800d007a0cdc19c8003008e0afc01286770a422e5a00ec05f00ae00fc1c0800d007a002c002807d09aa117a005c03f001601f4006801d00560bd461b401d8082012c1fa801c8017008c02f800d007a011c0058044801b017c0318037172a1604326805100fa003402281c700ce271c01140378bd22e54002864d00a2323403e4031855e04d4031401f85d60e74018801f0522083457d8079006e06e430240318062148455b40858862000a040c0550576015a038cb79000500f645b803c800b0014038407f800a31b203ec0050d2901ee002880680ef001427f4075800a1a4a039c0050d7101b600284b880cf001462b4065800a311a031c0050e510186002884c80bb0014477405b800a23fa02cc0051101015e002883280ab00144624047800a2072022c0050fe9) (ReplayFast.packedGroup 4 0x6c046800e803b109400080090026001400a802f0016023200dc011040208241068003045a003400980010976002427e85110a260ab403e800b00460094015400f80220804104820d000608b400680270a51003600980050002111c004804f001e003429484d3098217cc03b82bb0bc2006a006cad910fe04c452f89c8800700441068209000212ec001806f001a00a4289802d003a008421b402d841a21fc154803880432a34035836100423362014c00d000212ec014801d02f62db200ec01d0c0d00a6106887f05522d5401482dc803b01bc1068209003a04b43c3852900531ba4007401d855a05741498ab303423044684400d841a082400582ad10fe0a4c0358b03000d000e0088209040200040048013000a009c014802d0056002c15685030516000c00e800d066e023c55f80690be608f40ae8595038e035a015c0310a521444015807c80630014212802f888e0aec01a8055002e0a3419c850f0ba500b600a8abb084a00fc04240298026001400084470022080426085f30bc2002403b82bb00372f0400d40278026001400084470022080426984c10bea16dc004851d00460ab42818003057601cc03b805507020d4a011c013000a000422384c10bea175c004812700160aec03980550826274c011401180260aac0298c410076))) (q (ReplayFast.packedGroup 2 0x2d4c05b8be7000e002666c8360800b000c29080010012004c006801f000a020419c82bb00b6017400c83970bca16cc2f085c5052e1192006c013000a0004004801500e200bc15d8073084e005a001c001001200441008209041a000c116822f001a006c0078425003a008401f800a804300440018209045e) (q (ReplayFast.packedGroup 1 0xa9c1528b2505ba2a740044007800a01bc0ae887f00060b341658007009e03840478a0100d5001e002806f02ba21fc0018521059a0b2c00084bb011e) (ReplayFast.packedGroup 0 0x18c03d8065000212ec00182cb000a01bc28d80070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19844 : (runProg 6 (evenMask 217) (s19844,get4 s19844 0) p19844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h66 h69 h84 h90 h91 h96 h98 h103 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u92 := (R (R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96) u124 124)
  have good : Claims4 f s19844 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5334 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1023,(R u44 Z2261 44),Z3829⟩,⟨⟨(R u7 Z316 7),(R (R Z5462 u91 91) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1230 u84 84) u96 96) u120 120),Z2645,(R Z4744 u112 112)⟩,⟨⟨Z547,(R Z5656 u112 112),Z547,Z547⟩,Z1765,(R u121 Z2962 121),(R Z4942 u90 90)⟩,⟨⟨(R u71 Z746 71),(R (R Z7255 u28 28) u92 92),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2044,Z3509,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5354 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1077,(R (R Z2345 u110 110) u125 125),Z3982⟩,⟨⟨(R u7 Z342 7),(R (R Z5514 u96 96) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1461,Z2673,(R (R Z4786 u90 90) u96 96)⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z5741 u124 124),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1837,(R u128 (R u127 Z3247 127) 128),(R Z4985 u96 96)⟩,⟨⟨Z785,(R (R Z7592 u28 28) u92 92),Z785,Z785⟩,(R u121 Z2119 121),Z3642,(R Z5202 u90 90)⟩⟩,⟨⟨⟨Z162,(R (R Z5379 u90 90) u120 120),Z162,Z162⟩,(R u7 Z1132 7),(R u44 Z2472 44),(R Z4271 u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z5598 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u62 (R u30 Z1518 30) 62),(R (R Z2741 u54 54) u61 61),(R Z4829 u96 96)⟩,⟨⟨Z653,(R (R Z5799 u112 112) u120 120),Z653,Z653⟩,Z1903,Z3372,(R (R Z5076 u84 84) u90 90)⟩,⟨⟨(R u65 Z854 65),(R (R Z7766 u28 28) u92 92),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2207,Z3694,(R Z5241 u96 96)⟩⟩,⟨⟨⟨Z269,(R Z5403 u90 90),Z269,Z269⟩,(R u71 Z1174 71),(R (R Z2582 u54 54) u58 58),(R Z4430 u96 96)⟩,⟨⟨Z473,(R (R Z5625 u96 96) u112 112),Z473,Z473⟩,(R u65 Z1703 65),(R u127 Z2862 127),(R Z4873 u120 120)⟩,⟨⟨(R u7 Z707 7),(R (R Z6841 u28 28) u92 92),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1974 u110 110) u118 118),Z3422,(R (R (R Z5120 u84 84) u96 96) u112 112)⟩,⟨Z926,(R u44 Z2245 44),Z3756,(R (R Z5296 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5340 u90 90) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1051,(R u44 Z2267 44),Z3837⟩,⟨⟨(R u71 Z321 71),(R (R Z5471 u91 91) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1234 u84 84) u96 96) u120 120),Z2656,(R (R Z4761 u84 84) u112 112)⟩,⟨⟨(R u44 Z553 44),(R Z5669 u120 120),(R u44 Z553 44),(R u44 Z553 44)⟩,Z1793,(R u57 Z3021 57),(R Z4946 u90 90)⟩,⟨⟨Z758,(R (R Z7413 u28 28) u92 92),Z758,Z758⟩,Z2054,Z3519,(R (R Z5184 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5363 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1088,(R Z2422 u63 63),(R Z4070 u96 96)⟩,⟨⟨(R u71 Z362 71),(R (R Z5519 u96 96) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1490,Z2680,(R Z4790 u90 90)⟩,⟨⟨Z620,(R Z5754 u112 112),Z620,Z620⟩,(R u98 Z1848 98),(R u127 (R Z3263 u125 125) 127),(R (R Z4989 u96 96) u124 124)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z7633 u28 28) u92 92),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R u121 Z2126 121),Z3651,(R (R Z5206 u90 90) u124 124)⟩⟩,⟨⟨⟨Z185,(R Z5386 u90 90),Z185,Z185⟩,(R u7 Z1143 7),(R u57 Z2518 57),(R Z4279 u90 90)⟩,⟨⟨(R u65 Z422 65),(R Z5609 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1558,Z2761,(R (R Z4835 u96 96) u120 120)⟩,⟨⟨Z663,(R (R Z5841 u112 112) u124 124),Z663,Z663⟩,(R (R Z1920 u69 69) u103 103),Z3378,(R (R Z5082 u84 84) u90 90)⟩,⟨Z875,Z2232,Z3727,(R (R Z5245 u96 96) u124 124)⟩⟩,⟨⟨⟨Z287,(R (R Z5410 u90 90) u124 124),Z287,Z287⟩,Z1184,(R u98 Z2596 98),(R Z4439 u96 96)⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z5632 u96 96) u112 112),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,(R u98 Z1741 98),Z2884,(R (R Z4886 u112 112) u120 120)⟩,⟨⟨(R u7 Z716 7),Z6867,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1987 7),Z3430,(R (R (R Z5125 u84 84) u96 96) u124 124)⟩,⟨Z971,(R u44 Z2249 44),Z3776,(R (R Z5317 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5344 u90 90) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1058,(R (R Z2316 u46 46) u61 61),Z3860⟩,⟨⟨Z334,(R (R Z5489 u91 91) u112 112),Z334,Z334⟩,(R u121 Z1279 121),Z2663,(R Z4771 u96 96)⟩,⟨⟨(R u44 Z561 44),(R Z5678 u124 124),(R u44 Z561 44),(R u44 Z561 44)⟩,(R Z1817 u103 103),(R u127 (R u121 Z3055 121) 127),(R (R Z4950 u90 90) u124 124)⟩,⟨⟨Z774,(R (R Z7502 u28 28) u92 92),Z774,Z774⟩,(R (R Z2078 u103 103) u112 112),Z3548,(R Z5194 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5368 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1108,(R u127 Z2439 127),(R Z4191 u90 90)⟩,⟨⟨(R u71 Z366 71),(R Z5544 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1498 u94 94) u125 125),Z2686,(R Z4794 u90 90)⟩,⟨⟨Z631,(R (R Z5772 u112 112) u124 124),Z631,Z631⟩,(R u98 Z1860 98),Z3335,(R (R Z5060 u84 84) u96 96)⟩,⟨⟨(R u1 Z823 1),(R (R Z7749 u28 28) u92 92),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z2161 u34 34) u46 46) u58 58),Z3672,(R Z5216 u91 91)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z5391 u90 90),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u71 Z1158 71),(R u121 Z2542 121),(R Z4295 u90 90)⟩,⟨⟨(R u65 Z430 65),(R Z5613 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1614,(R (R Z2770 u118 118) u125 125),(R Z4842 u112 112)⟩,⟨⟨Z679,(R (R Z5860 u120 120) u124 124),Z679,Z679⟩,Z1928,Z3385,(R (R Z5102 u84 84) u96 96)⟩,⟨Z887,(R Z2236 u108 108),Z3735,(R Z5261 u112 112)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z5431 u91 91) u96 96),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1195,Z2619,(R Z4447 u96 96)⟩,⟨⟨Z518,(R Z5639 u96 96),Z518,Z518⟩,(R u98 Z1749 98),(R (R Z2900 u54 54) u64 64),(R (R Z4908 u84 84) u96 96)⟩,⟨⟨(R u7 Z723 7),(R (R Z6996 u28 28) u92 92),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1995 7),Z3446,(R (R Z5136 u84 84) u124 124)⟩,⟨Z977,(R u44 Z2253 44),Z3803,(R (R Z5321 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5348 u90 90) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1070 u69 69),Z2336,Z3866⟩,⟨⟨(R u7 Z338 7),(R Z5510 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1312 u28 28) u58 58),Z2667,(R Z4781 u120 120)⟩,⟨⟨Z577,(R (R Z5705 u120 120) u124 124),Z577,Z577⟩,(R u44 Z1826 44),(R u128 (R u127 Z3242 127) 128),(R Z4981 u96 96)⟩,⟨⟨Z781,(R (R Z7578 u28 28) u92 92),Z781,Z781⟩,(R u57 Z2095 57),Z3572,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5375 u90 90) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1126 u94 94) u118 118),(R (R Z2449 u103 103) u112 112),(R (R Z4255 u90 90) u91 91)⟩,⟨⟨(R u71 Z370 71),(R (R Z5591 u96 96) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u62 (R u30 Z1510 30) 62),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R Z4800 u91 91) u96 96)⟩,⟨⟨(R Z646 u69 69),(R Z5780 u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1879,Z3353,(R Z5067 u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z7756 u28 28) u92 92),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u44 Z2194 44),Z3689,(R Z5237 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5398 u90 90) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u71 Z1167 71),(R u121 Z2550 121),(R Z4371 u96 96)⟩,⟨⟨Z461,(R Z5619 u96 96),Z461,Z461⟩,(R u98 (R u65 Z1692 65) 98),Z2832,Z4859⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z6783 u28 28) u92 92),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u98 Z1951 98),Z3412,(R (R Z5113 u84 84) u124 124)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z2240 u108 108),Z3750,(R Z5282 u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R Z5441 u91 91) u96 96) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1203,Z2635,(R (R Z4463 u96 96) u124 124)⟩,⟨⟨Z541,(R (R Z5644 u96 96) u120 120),Z541,Z541⟩,(R u98 (R Z1760 u66 66) 98),(R u121 Z2955 121),(R (R Z4937 u90 90) u91 91)⟩,⟨⟨(R u71 Z739 71),(R (R Z7135 u28 28) u92 92),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2032,Z3471,(R (R Z5158 u84 84) u112 112)⟩,⟨Z986,(R u44 Z2257 44),Z3824,(R Z5328 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5335 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1044,(R u44 Z2262 44),Z3830⟩,⟨⟨(R u7 Z317 7),(R Z5464 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1231 u84 84) u120 120),Z2646,(R (R Z4752 u84 84) u90 90)⟩,⟨⟨Z548,(R Z5661 u124 124),Z548,Z548⟩,Z1787,(R u121 Z2963 121),(R Z4943 u90 90)⟩,⟨⟨(R u71 Z748 71),(R (R Z7322 u28 28) u92 92),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2047,Z3512,(R Z5178 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5356 u90 90) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1079,(R (R Z2346 u110 110) u125 125),(R Z3986 u90 90)⟩,⟨⟨(R u7 Z343 7),(R Z5515 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1484,Z2675,(R Z4787 u90 90)⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5744 u120 120),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R u44 Z1838 44),(R u127 Z3254 127),(R Z4986 u96 96)⟩,⟨⟨Z795,(R (R Z7594 u28 28) u92 92),Z795,Z795⟩,(R u121 Z2121 121),Z3644,(R Z5203 u90 90)⟩⟩,⟨⟨⟨Z163,(R (R Z5380 u90 90) u124 124),Z163,Z163⟩,(R u7 Z1137 7),Z2507,(R Z4274 u90 90)⟩,⟨⟨(R u65 Z415 65),(R Z5602 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u62 (R u30 Z1519 30) 62),(R (R Z2744 u54 54) u61 61),(R (R Z4831 u96 96) u112 112)⟩,⟨⟨Z654,(R (R Z5800 u112 112) u124 124),Z654,Z654⟩,Z1905,Z3373,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z7768 u28 28) u92 92),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2226,Z3696,(R Z5242 u96 96)⟩⟩,⟨⟨⟨Z270,(R (R Z5405 u90 90) u120 120),Z270,Z270⟩,(R u71 Z1175 71),(R (R Z2584 u34 34) u58 58),(R Z4431 u96 96)⟩,⟨⟨Z479,(R Z5626 u96 96),Z479,Z479⟩,(R u65 Z1704 65),(R u127 Z2866 127),(R Z4874 u124 124)⟩,⟨⟨(R u7 Z710 7),(R (R Z6843 u28 28) u92 92),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1981 7),Z3424,(R (R Z5121 u84 84) u96 96)⟩,⟨(R (R Z964 u84 84) u91 91),(R u44 Z2246 44),Z3757,(R Z5300 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5341 u90 90) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1053,(R u44 Z2268 44),Z3854⟩,⟨⟨(R u71 Z327 71),(R (R Z5474 u91 91) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1235,Z2660,(R (R Z4765 u84 84) u120 120)⟩,⟨⟨(R u44 Z555 44),(R Z5670 u124 124),(R u44 Z555 44),(R u44 Z555 44)⟩,Z1799,(R u57 Z3022 57),(R Z4947 u90 90)⟩,⟨⟨Z761,(R (R Z7448 u28 28) u92 92),Z761,Z761⟩,Z2055,Z3521,(R (R Z5185 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5364 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u30 Z1090 30),Z2423,(R Z4071 u96 96)⟩,⟨⟨(R u71 Z363 71),Z5522,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1495 u94 94) u125 125),Z2681,(R Z4791 u90 90)⟩,⟨⟨Z621,(R Z5758 u120 120),Z621,Z621⟩,Z1850,Z3323,(R Z4995 u112 112)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z7650 u28 28) u92 92),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R u121 Z2128 121),Z3661,(R Z5208 u91 91)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z5387 u90 90) u120 120),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,(R u7 Z1145 7),(R u121 Z2535 121),(R Z4283 u90 90)⟩,⟨⟨(R u65 Z424 65),(R (R Z5610 u96 96) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u127 Z1594 127),(R (R Z2766 u118 118) u125 125),Z4838⟩,⟨⟨(R u30 Z664 30),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u30 Z664 30),(R u30 Z664 30)⟩,(R (R Z1921 u69 69) u103 103),Z3380,(R (R Z5083 u84 84) u90 90)⟩,⟨Z877,Z2233,Z3729,Z5248⟩⟩,⟨⟨⟨Z288,(R (R Z5413 u90 90) u124 124),Z288,Z288⟩,Z1187,(R u98 Z2602 98),(R (R Z4441 u96 96) u112 112)⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R Z5633 u96 96) u112 112),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,(R u98 Z1743 98),Z2888,(R (R Z4887 u112 112) u124 124)⟩,⟨⟨(R u7 Z719 7),Z6876,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1990 7),Z3441,(R Z5128 u84 84)⟩,⟨Z973,(R u44 Z2250 44),Z3778,(R (R Z5318 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5345 u90 90) u96 96) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1060,(R (R Z2318 u46 46) u61 61),Z3861⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5492 u91 91) u112 112) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1280 121),Z2664,Z4774⟩,⟨⟨(R u44 Z564 44),(R Z5680 u112 112),(R u44 Z564 44),(R u44 Z564 44)⟩,Z1818,(R u127 (R u121 Z3056 121) 127),(R (R Z4953 u91 91) u96 96)⟩,⟨⟨Z777,(R (R Z7512 u28 28) u92 92),Z777,Z777⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),Z3550,(R (R Z5195 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5371 u90 90) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1114,Z2440,(R Z4195 u91 91)⟩,⟨⟨(R u71 Z367 71),(R Z5552 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u62 (R u30 Z1504 30) 62),Z2695,(R Z4795 u90 90)⟩,⟨⟨Z632,Z5774,Z632,Z632⟩,Z1863,Z3339,(R Z5061 u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z7752 u28 28) u92 92),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u98 Z2171 98),Z3674,(R Z5222 u96 96)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z5392 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,(R u71 Z1161 71),(R u121 Z2544 121),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R u65 Z431 65),(R (R Z5614 u96 96) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1659,Z2825,Z4845⟩,⟨⟨Z680,(R (R Z5866 u120 120) u124 124),Z680,Z680⟩,(R (R (R Z1945 u34 34) u46 46) u54 54),Z3386,(R Z5104 u84 84)⟩,⟨Z897,(R Z2237 u108 108),Z3737,(R Z5265 u120 120)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z5433 u91 91) u96 96),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1197,Z2620,(R Z4451 u96 96)⟩,⟨⟨Z523,(R (R Z5640 u96 96) u120 120),Z523,Z523⟩,(R u98 Z1750 98),(R (R Z2902 u54 54) u64 64),(R (R Z4914 u84 84) u112 112)⟩,⟨⟨(R u7 Z725 7),(R (R Z6999 u28 28) u92 92),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1996 7),Z3449,(R Z5148 u84 84)⟩,⟨Z980,(R u44 Z2254 44),Z3805,(R (R Z5322 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5349 u90 90) u96 96) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1072 u69 69),Z2339,Z3868⟩,⟨⟨(R u7 Z339 7),(R Z5511 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1363 u28 28),Z2668,(R Z4782 u124 124)⟩,⟨⟨Z583,(R (R Z5736 u112 112) u124 124),Z583,Z583⟩,(R u44 Z1827 44),(R u128 (R u127 Z3244 127) 128),(R Z4982 u96 96)⟩,⟨⟨Z782,(R (R Z7588 u28 28) u92 92),Z782,Z782⟩,(R u121 Z2112 121),Z3579,(R Z5199 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5376 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1127 u94 94) u118 118),(R u44 Z2459 44),(R Z4259 u90 90)⟩,⟨⟨Z387,(R Z5594 u96 96),Z387,Z387⟩,(R u62 (R u30 Z1513 30) 62),Z2719,(R Z4813 u96 96)⟩,⟨⟨(R Z647 u69 69),(R Z5781 u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1893,Z3355,(R (R Z5070 u84 84) u120 120)⟩,⟨⟨(R u65 Z849 65),(R (R Z7757 u28 28) u92 92),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u44 Z2196 44),Z3690,(R Z5238 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5399 u90 90) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u71 Z1169 71),(R u121 Z2551 121),Z4379⟩,⟨⟨Z462,(R Z5621 u96 96),Z462,Z462⟩,(R u98 (R u65 Z1694 65) 98),Z2838,(R Z4861 u112 112)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z6796 u28 28) u92 92),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1954,Z3413,(R (R Z5115 u84 84) u96 96)⟩,⟨(R (R Z915 u66 66) u90 90),Z2241,Z3752,(R Z5289 u120 120)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5444 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1205,Z2637,(R Z4485 u112 112)⟩,⟨⟨(R Z544 u91 91),(R (R Z5645 u96 96) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,(R u98 (R Z1761 u66 66) 98),(R u121 Z2956 121),(R Z4938 u90 90)⟩,⟨⟨(R u71 Z740 71),(R (R Z7192 u28 28) u92 92),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2038,Z3472,(R (R Z5163 u84 84) u124 124)⟩,⟨Z989,(R u44 Z2258 44),Z3826,(R Z5329 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5337 u90 90) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1046,(R u44 Z2264 44),Z3833⟩,⟨⟨(R u71 Z319 71),(R (R Z5466 u91 91) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1232 u96 96) u120 120),Z2647,(R (R Z4755 u84 84) u96 96)⟩,⟨⟨(R u44 Z550 44),Z5663,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1788,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4944 u90 90)⟩,⟨⟨(R u71 Z749 71),(R (R Z7357 u28 28) u92 92),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2052,Z3515,(R (R Z5180 u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z5360 u90 90) u120 120),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1082,Z2401,(R Z4023 u112 112)⟩,⟨⟨(R u7 Z344 7),(R Z5516 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1485,Z2677,(R Z4788 u90 90)⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z5745 u124 124),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,(R u98 Z1845 98),(R u127 Z3255 127),(R Z4987 u96 96)⟩,⟨⟨(R Z805 u96 96),(R (R Z7595 u28 28) u92 92),(R Z805 u96 96),(R Z805 u96 96)⟩,(R u121 Z2123 121),Z3645,(R Z5204 u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z5383 u90 90) u112 112),Z164,Z164⟩,(R u7 Z1139 7),(R u57 Z2509 57),(R Z4275 u90 90)⟩,⟨⟨(R u65 Z418 65),(R (R Z5606 u96 96) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u62 (R u30 Z1520 30) 62),Z2757,(R Z4832 u96 96)⟩,⟨⟨Z657,(R Z5805 u124 124),Z657,Z657⟩,Z1914,Z3375,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨Z859,Z7825,Z859,Z859⟩,Z2228,Z3710,(R Z5243 u96 96)⟩⟩,⟨⟨⟨Z271,(R (R Z5406 u90 90) u124 124),Z271,Z271⟩,Z1182,(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z4434 u96 96)⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R (R Z5629 u96 96) u120 120),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,(R u98 Z1739 98),(R u127 Z2869 127),(R Z4881 u124 124)⟩,⟨⟨(R u7 Z713 7),(R (R Z6846 u28 28) u92 92),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1984 7),Z3425,(R (R Z5122 u84 84) u96 96)⟩,⟨(R (R Z967 u84 84) u91 91),(R u44 Z2247 44),Z3763,(R (R (R Z5314 u90 90) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5342 u90 90) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1054,Z2295,Z3858⟩,⟨⟨(R u71 Z330 71),(R (R Z5479 u91 91) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1239 57),Z2661,(R (R Z4766 u84 84) u124 124)⟩,⟨⟨Z557,(R Z5673 u112 112),Z557,Z557⟩,(R Z1813 u103 103),(R u57 Z3033 57),(R Z4948 u90 90)⟩,⟨⟨Z770,(R (R Z7451 u28 28) u92 92),Z770,Z770⟩,Z2069,Z3524,(R (R (R Z5190 u84 84) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5366 u90 90) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1103,(R Z2425 u63 63),Z4079⟩,⟨⟨(R u71 Z364 71),(R Z5525 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1496 u94 94) u125 125),Z2683,(R (R Z4792 u90 90) u112 112)⟩,⟨⟨Z628,(R Z5759 u124 124),Z628,Z628⟩,Z1851,Z3326,(R Z5036 u112 112)⟩,⟨⟨Z811,(R (R Z7691 u28 28) u92 92),Z811,Z811⟩,Z2131,Z3663,(R (R Z5209 u91 91) u96 96)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z5388 u90 90) u124 124),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u7 Z1146 7),(R u121 Z2538 121),(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u65 Z427 65),(R Z5611 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u127 Z1595 127),(R (R Z2767 u118 118) u125 125),Z4839⟩,⟨⟨(R u30 Z666 30),(R Z5854 u120 120),(R u30 Z666 30),(R u30 Z666 30)⟩,(R (R Z1923 u69 69) u103 103),Z3382,(R (R (R Z5085 u84 84) u90 90) u120 120)⟩,⟨Z879,Z2234,Z3732,(R Z5251 u112 112)⟩⟩,⟨⟨⟨Z289,(R (R (R Z5415 u90 90) u120 120) u124 124),Z289,Z289⟩,Z1191,(R (R Z2608 u118 118) u122 122),(R (R Z4442 u96 96) u112 112)⟩,⟨⟨Z493,(R (R Z5634 u96 96) u112 112),Z493,Z493⟩,(R u98 Z1744 98),Z2897,(R Z4899 u124 124)⟩,⟨⟨(R u7 Z720 7),(R (R Z6961 u28 28) u92 92),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1992 7),Z3443,(R (R Z5131 u84 84) u112 112)⟩,⟨Z974,(R u44 Z2251 44),Z3783,(R (R Z5319 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5346 u90 90) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1064,(R (R Z2320 u46 46) u61 61),Z3862⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5506 u91 91) u120 120) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1282 u90 90) u91 91),Z2665,(R Z4777 u112 112)⟩,⟨⟨Z573,(R (R Z5690 u112 112) u120 120),Z573,Z573⟩,(R u44 Z1823 44),(R u121 Z3058 121),(R Z4966 u96 96)⟩,⟨⟨Z779,(R (R Z7529 u28 28) u92 92),Z779,Z779⟩,(R (R (R Z2081 u103 103) u112 112) u120 120),Z3566,(R Z5196 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5373 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1123 u94 94),(R u127 Z2443 127),(R Z4203 u96 96)⟩,⟨⟨(R u71 Z368 71),(R Z5588 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u62 (R u30 Z1507 30) 62),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z4796 u90 90) u120 120)⟩,⟨⟨Z635,(R Z5776 u120 120),Z635,Z635⟩,(R Z1869 u108 108),Z3351,(R Z5064 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z7753 u28 28) u92 92),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3675,Z5225⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5395 u90 90) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z1163 71),(R u121 Z2547 121),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨Z436,(R (R Z5615 u96 96) u124 124),Z436,Z436⟩,(R u1 Z1672 1),Z2826,(R Z4847 u124 124)⟩,⟨⟨Z683,(R (R Z6738 u28 28) u92 92),Z683,Z683⟩,(R (R Z1948 u46 46) u54 54),Z3388,(R (R Z5108 u84 84) u112 112)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z2238 u108 108),Z3738,(R Z5270 u112 112)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z5434 u91 91) u96 96),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1200,Z2623,(R (R Z4459 u96 96) u120 120)⟩,⟨⟨Z532,(R (R Z5641 u96 96) u124 124),Z532,Z532⟩,(R u98 Z1752 98),(R (R Z2904 u54 54) u64 64),(R Z4921 u90 90)⟩,⟨⟨(R u71 Z733 71),(R (R Z7043 u28 28) u92 92),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1997 7),Z3469,(R (R Z5150 u84 84) u112 112)⟩,⟨Z982,(R u44 Z2255 44),Z3808,(R (R (R Z5325 u90 90) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5350 u90 90) u96 96) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1075 u69 69),(R (R Z2342 u110 110) u125 125),Z3875⟩,⟨⟨(R u7 Z340 7),(R Z5512 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1365 u28 28),Z2670,(R (R Z4784 u90 90) u91 91)⟩,⟨⟨(R Z593 u92 92),Z5738,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u44 Z1835 44),(R u128 (R u127 Z3245 127) 128),(R Z4983 u96 96)⟩,⟨⟨Z783,(R (R Z7590 u28 28) u92 92),Z783,Z783⟩,(R u121 Z2115 121),Z3613,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5377 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1128 u94 94) u118 118),(R u44 Z2461 44),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R u1 Z389 1),(R (R Z5595 u96 96) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u62 (R u30 Z1515 30) 62),Z2735,(R Z4826 u96 96)⟩,⟨⟨(R Z651 u69 69),(R (R Z5786 u120 120) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1894,Z3357,(R (R Z5074 u84 84) u90 90)⟩,⟨⟨(R u65 Z851 65),(R (R Z7760 u28 28) u92 92),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u44 Z2198 44),Z3691,(R Z5239 u96 96)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5400 u90 90) u112 112) u120 120),Z247,Z247⟩,(R u71 Z1171 71),Z2560,(R Z4422 u96 96)⟩,⟨⟨Z467,(R (R Z5622 u96 96) u120 120),Z467,Z467⟩,(R u98 (R u65 Z1695 65) 98),Z2848,(R Z4866 u124 124)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z6808 u28 28) u92 92),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u98 Z1957 98),Z3415,(R (R Z5117 u84 84) u96 96)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R u44 Z2243 44),Z3753,(R Z5292 u112 112)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5447 u91 91) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1207,Z2642,(R Z4733 u84 84)⟩,⟨⟨(R Z545 u91 91),(R (R Z5648 u96 96) u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,(R u98 (R Z1762 u66 66) 98),(R u121 Z2957 121),(R (R Z4939 u90 90) u96 96)⟩,⟨⟨(R u71 Z742 71),(R (R Z7217 u28 28) u92 92),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2041,Z3475,(R (R Z5172 u84 84) u112 112)⟩,⟨(R Z992 u28 28),(R u44 Z2259 44),Z3827,(R Z5330 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5338 u90 90) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1047,(R u44 Z2266 44),Z3835⟩,⟨⟨(R u71 Z320 71),(R Z5468 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),Z2651,(R Z4756 u84 84)⟩,⟨⟨Z551,(R Z5665 u112 112),Z551,Z551⟩,Z1790,(R u57 Z3020 57),(R (R Z4945 u90 90) u112 112)⟩,⟨⟨(R u71 Z751 71),(R (R Z7360 u28 28) u92 92),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2053,Z3517,(R (R Z5181 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5361 u90 90) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u30 Z1084 30),Z2402,(R Z4058 u90 90)⟩,⟨⟨(R u71 Z361 71),(R (R Z5518 u96 96) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1487,Z2679,(R Z4789 u90 90)⟩,⟨⟨Z599,(R (R Z5750 u120 120) u124 124),Z599,Z599⟩,(R u98 Z1847 98),(R u127 Z3257 127),(R (R Z4988 u96 96) u120 120)⟩,⟨⟨(R Z806 u112 112),(R (R Z7596 u28 28) u92 92),(R Z806 u112 112),(R Z806 u112 112)⟩,(R u121 Z2125 121),Z3647,(R (R Z5205 u90 90) u120 120)⟩⟩,⟨⟨⟨Z166,(R Z5384 u90 90),Z166,Z166⟩,(R u7 Z1141 7),(R u57 Z2512 57),(R Z4278 u90 90)⟩,⟨⟨(R u65 Z421 65),(R Z5608 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1554,Z2758,(R Z4834 u96 96)⟩,⟨⟨(R u30 Z660 30),(R (R Z5814 u120 120) u124 124),(R u30 Z660 30),(R u30 Z660 30)⟩,(R (R Z1919 u69 69) u103 103),Z3376,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨Z864,Z2230,Z3725,(R (R Z5244 u96 96) u120 120)⟩⟩,⟨⟨⟨Z272,(R (R Z5409 u90 90) u120 120),Z272,Z272⟩,Z1183,(R (R (R Z2586 u34 34) u54 54) u58 58),(R Z4435 u96 96)⟩,⟨⟨(R Z488 u66 66),(R (R Z5630 u96 96) u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,(R u98 Z1740 98),(R (R Z2874 u103 103) u120 120),(R Z4883 u112 112)⟩,⟨⟨(R u7 Z714 7),Z6864,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1986 7),Z3427,(R (R (R Z5124 u84 84) u96 96) u120 120)⟩,⟨(R (R Z968 u84 84) u91 91),(R u44 Z2248 44),Z3775,(R (R Z5315 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5343 u90 90) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1056,Z2310,Z3859⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R Z5488 u91 91) u112 112),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,(R u57 Z1248 57),Z2662,(R Z4768 u90 90)⟩,⟨⟨(R u44 Z559 44),Z5674,(R u44 Z559 44),(R u44 Z559 44)⟩,(R Z1814 u103 103),(R u57 Z3034 57),(R (R Z4949 u90 90) u120 120)⟩,⟨⟨Z771,(R (R Z7491 u28 28) u92 92),Z771,Z771⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),Z3547,(R (R Z5193 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5367 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1105,(R Z2426 u63 63),(R (R Z4131 u84 84) u91 91)⟩,⟨⟨(R u71 Z365 71),Z5542,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1497 u94 94) u125 125),Z2684,(R Z4793 u90 90)⟩,⟨⟨Z629,(R (R Z5771 u112 112) u120 120),Z629,Z629⟩,(R u98 Z1857 98),Z3328,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R u1 Z817 1),(R (R Z7695 u28 28) u92 92),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2136,Z3671,(R (R Z5215 u91 91) u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z5390 u90 90) u112 112),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u7 Z1149 7),(R u121 Z2541 121),(R Z4291 u90 90)⟩,⟨⟨(R u65 Z428 65),(R Z5612 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1600 u91 91) u96 96),(R (R Z2769 u118 118) u125 125),Z4840⟩,⟨⟨(R u30 Z669 30),(R Z5855 u124 124),(R u30 Z669 30),(R u30 Z669 30)⟩,Z1924,Z3384,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨Z882,Z2235,Z3733,(R Z5256 u124 124)⟩⟩,⟨⟨⟨Z293,(R (R Z5418 u91 91) u96 96),Z293,Z293⟩,Z1193,Z2613,(R (R Z4443 u96 96) u112 112)⟩,⟨⟨Z515,(R (R (R Z5636 u96 96) u112 112) u124 124),Z515,Z515⟩,(R u98 Z1746 98),(R (R Z2899 u54 54) u64 64),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u7 Z722 7),(R (R Z6972 u28 28) u92 92),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1993 7),Z3445,(R Z5134 u84 84)⟩,⟨Z976,(R u44 Z2252 44),Z3784,(R (R (R Z5320 u90 90) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5347 u90 90) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1067,Z2332,Z3864⟩,⟨⟨(R u7 Z337 7),(R Z5509 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u30 Z1305 30),Z2666,Z4779⟩,⟨⟨Z574,(R (R Z5691 u112 112) u124 124),Z574,Z574⟩,Z1825,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4979 u96 96)⟩,⟨⟨Z780,(R (R Z7568 u28 28) u92 92),Z780,Z780⟩,(R u57 Z2089 57),Z3570,(R Z5197 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5374 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1124 u94 94) u118 118),(R u127 Z2446 127),(R Z4243 u120 120)⟩,⟨⟨(R u71 Z369 71),(R Z5589 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u62 (R u30 Z1509 30) 62),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R Z4797 u90 90) u124 124)⟩,⟨⟨Z644,(R Z5777 u124 124),Z644,Z644⟩,Z1871,Z3352,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R u65 Z845 65),(R (R Z7754 u28 28) u92 92),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2189,Z3677,(R Z5228 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5397 u90 90) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u71 Z1165 71),(R u121 Z2548 121),(R (R Z4319 u91 91) u96 96)⟩,⟨⟨Z440,(R (R Z5618 u96 96) u112 112),Z440,Z440⟩,(R u98 (R u65 Z1689 65) 98),Z2831,(R Z4857 u124 124)⟩,⟨⟨Z689,(R (R Z6754 u28 28) u92 92),Z689,Z689⟩,(R (R (R Z1949 u34 34) u46 46) u54 54),Z3390,(R (R Z5112 u84 84) u120 120)⟩,⟨(R (R Z913 u66 66) u84 84),(R Z2239 u108 108),Z3739,(R Z5275 u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R Z5436 u91 91) u96 96) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1201,Z2632,(R (R Z4462 u96 96) u124 124)⟩,⟨⟨(R Z540 u91 91),(R Z5643 u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,(R u98 Z1755 98),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4924 u96 96)⟩,⟨⟨(R u71 Z736 71),(R (R Z7097 u28 28) u92 92),(R u71 Z736 71),(R u71 Z736 71)⟩,Z2030,Z3470,(R (R Z5155 u84 84) u124 124)⟩,⟨Z983,(R u44 Z2256 44),Z3823,(R (R Z5327 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5353 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R (R Z2344 u110 110) u125 125),Z3881⟩,⟨⟨(R u7 Z341 7),(R Z5513 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1447,Z2671,(R Z4785 u90 90)⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z5740 u120 120),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R u44 Z1836 44),(R u128 (R u127 Z3246 127) 128),(R (R Z4984 u96 96) u112 112)⟩,⟨⟨Z784,(R (R Z7591 u28 28) u92 92),Z784,Z784⟩,(R u121 Z2117 121),Z3620,(R (R Z5201 u90 90) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5378 u90 90),Z141,Z141⟩,Z1129,Z2463,(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R u1 Z392 1),(R (R Z5596 u96 96) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u62 (R u30 Z1516 30) 62),(R (R Z2740 u54 54) u61 61),(R Z4828 u96 96)⟩,⟨⟨Z652,(R Z5796 u112 112),Z652,Z652⟩,Z1902,Z3359,(R (R (R Z5075 u84 84) u90 90) u96 96)⟩,⟨⟨(R u65 Z853 65),(R (R Z7761 u28 28) u92 92),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2204,Z3692,(R (R Z5240 u96 96) u112 112)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5401 u90 90) u112 112) u124 124),Z268,Z268⟩,(R u71 Z1172 71),(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z4427 u96 96)⟩,⟨⟨Z470,(R (R Z5623 u96 96) u124 124),Z470,Z470⟩,(R u65 Z1698 65),(R Z2850 u63 63),(R Z4869 u112 112)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z6829 u28 28) u92 92),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u98 Z1963 98),Z3420,(R (R Z5119 u84 84) u96 96)⟩,⟨Z917,(R u44 Z2244 44),Z3754,(R (R Z5295 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5452 u91 91) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1229 u84 84) u96 96),Z2644,(R Z4735 u90 90)⟩,⟨⟨Z546,(R (R (R Z5650 u96 96) u120 120) u124 124),Z546,Z546⟩,(R u98 (R Z1763 u66 66) 98),(R u121 Z2961 121),(R Z4940 u90 90)⟩,⟨⟨(R u71 Z745 71),(R (R Z7252 u28 28) u92 92),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2042,Z3491,(R (R (R Z5175 u84 84) u112 112) u120 120)⟩,⟨(R Z994 u28 28),(R u44 Z2260 44),Z3828,(R (R Z5333 u90 90) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19844 ok19844)
