import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s40083 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539277) (lf 972878685588357156) (lf 90117)) (node (lf 126455515504802) (lf 7527172387765978988572) (lf 126455515504802) (lf 126455515504802)) (node (lf 14564270217) (lf 14227767350) (lf 14564270217) (lf 14564270217)) (node (lf 9076870068535266164902) (lf 1103496271471706186) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293082253) (lf 3473789) (lf 999913478834339920) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 864793387331960872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223437) (lf 8412697187890150195264) (lf 6510223437) (lf 6510223437)) (node (lf 7449944113) (lf 6494019600652427411464) (lf 7449944113) (lf 7449944113))) (node (node (lf 1777813) (lf 123154631229492) (lf 1777813) (lf 1777813)) (node (lf 11585104751532957909034) (lf 1008900880973873196) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711950553) (lf 136354743648356) (lf 16711950553) (lf 16711950553)) (node (lf 2105589) (lf 7969732107153134878732) (lf 2105589) (lf 2105589))) (node (node (lf 53328528777233) (lf 16644137080) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161600707) (lf 1026926274868150324) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 1103478676735262756) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227941) (lf 6125039693076896153626) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3359067) (lf 936849888703545382) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 8265123215508996046876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 7822284280641524072506) (lf 14698537163) (lf 14698537163)) (node (lf 57731139051561) (lf 5460866824533992112136) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 647199) (lf 954848892238331932) (lf 8781587036667273412678) (lf 647199)) (node (lf 16040468655) (lf 1116998268757737512) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 9150593976835685220424) (lf 1728595) (lf 1728595)) (node (lf 1007667) (lf 7674701293364533772296) (lf 1007667) (lf 1007667))) (node (node (lf 972878685320413320) (lf 442379) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12685107357) (lf 8043681230626878980140) (lf 12685107357) (lf 12685107357)) (node (lf 12765696389844703002650) (lf 936823497538797576) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195139) (lf 8560081960708442816524) (lf 3195139) (lf 3195139))) (node (node (lf 15101075617) (lf 7084324429206577840156) (lf 15101075617) (lf 15101075617)) (node (lf 15369674957) (lf 13690830900) (lf 15369674957) (lf 15369674957)) (node (lf 6778806339) (lf 101166210785318) (lf 6778806339) (lf 6778806339)) (node (lf 3391789) (lf 891813891624452122) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3391845) (lf 855785095679164458) (lf 11074183301)) (node (lf 26941055131661) (lf 864785690750451752) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906513101) (lf 8486421110491804434490) (lf 15906513101) (lf 15906513101)) (node (lf 16040960203) (lf 7969660047360073564168) (lf 16040960203) (lf 16040960203))) (node (node (lf 5435957257) (lf 109960491499560) (lf 5435957257) (lf 5435957257)) (node (lf 4362477613) (lf 1026937269984591912) (lf 4362477613) (lf 4362477613)) (node (lf 14295916693) (lf 9150611993433217990732) (lf 14295916693) (lf 14295916693)) (node (lf 2007157) (lf 6124985642184786214924) (lf 2007157) (lf 2007157))) (node (node (lf 18143888187405) (lf 1008911878976176192) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 8412724198492798189612) (lf 1581121) (lf 1581121)) (node (lf 14832853197) (lf 1103492968776024076) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 828747003763834900) (lf 3178765) (lf 3178765))) (node (node (lf 15235113123) (lf 1008892084880834588) (lf 15235113123) (lf 15235113123)) (node (lf 13490512067) (lf 16643981364) (lf 13490512067) (lf 13490512067)) (node (lf 13134604255219359170596) (lf 1103490772168654896) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3359031) (lf 828759099197227040) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138699) (lf 3359091) (lf 8560262124484747264048) (lf 1138699)) (node (lf 103915460059301) (lf 123151745187880) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 7527172407557188288576) (lf 7449862223) (lf 7449862223)) (node (lf 7315693613) (lf 6272631650169745866760) (lf 7315693613) (lf 7315693613))) (node (node (lf 1220629) (lf 918828887084204043) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 16643981352) (lf 12550824099) (lf 12550824099)) (node (lf 1827015) (lf 136353669906516) (lf 1827015) (lf 1827015)) (node (lf 13872496543863466164312) (lf 7010456379322219577356) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6936696433977169445004) (lf 1026937269984591883) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197695665) (lf 126450682740788) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025195727) (lf 1103469879971020826) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 7674593213570546450452) (lf 3162395) (lf 3162395))) (node (node (lf 1026915284114751620) (lf 7379535384781250838556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745161) (lf 918844280247222326) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214755541699262988326) (lf 114361558327376) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3506497) (lf 7305658340891777351716) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155655) (lf 3260753) (lf 8560226089090658467876) (lf 155655)) (node (lf 26940786663433) (lf 8486403079600620503068) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 14630469686) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500755045) (lf 1103512764146368586) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479093893) (lf 85764591550471) (lf 1044953873154637912) (lf 112710479093893)) (node (lf 3288719399) (lf 981886979388424232) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 123158187999296) (lf 123709085573325) (lf 123709085573325)) (node (lf 7047094321) (lf 7010555456314998652936) (lf 7047094321) (lf 7047094321))) (node (node (lf 1515657) (lf 1138740) (lf 1515657) (lf 1515657)) (node (lf 103916399583387) (lf 7822257251347178405932) (lf 103916399583387) (lf 103916399583387)) (node (lf 2040025) (lf 1103458883646619656) (lf 2040025) (lf 2040025)) (node (lf 2007277) (lf 7674593209172499939340) (lf 2007277) (lf 2007277))) (node (node (lf 10625756950164884652048) (lf 837755296490520604) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13758963907) (lf 918844280247222324) (lf 13758963907) (lf 13758963907)) (node (lf 141302345441489) (lf 1103486373316771876) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227943) (lf 7305631313796454940698) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1071957877524906022) (lf 1409359877)) (node (lf 102816082665643) (lf 119857237147676) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 8486367067296275890234) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500509225) (lf 6124949611188743929864) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695889) (lf 1008892087766876188) (lf 8560226109981379395658) (lf 1695889)) (node (lf 12819226791) (lf 1008916274136809512) (lf 12819226791) (lf 12819226791)) (node (lf 1745107) (lf 125357748158536) (lf 1745107) (lf 1745107)) (node (lf 111830139851395718072385586) (lf 7969885227341442498568) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85231410240267290920763402) (lf 900822189384204346) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864795044787617948) (lf 7822338316140471222316) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 121510733373595) (lf 1103512759717183496) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 972878683977744396) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 8043555121041219354652) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276964864194) (lf 14227767348) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 1876195) (lf 1103492970520854566) (lf 1876195) (lf 1876195)) (node (lf 3522861) (lf 1044936278955327514) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3539301) (lf 7969849217236121141290) (lf 319495)) (node (lf 59926672416805) (lf 1008900880973791272) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906480269) (lf 8412670162993851039802) (lf 15906480269) (lf 15906480269)) (node (lf 16040681643) (lf 7010456377123196321800) (lf 16040681643) (lf 16040681643))) (node (node (lf 9731940489) (lf 123151745089547) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 1008926169741606952) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406036) (lf 8265123246295321624660) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958517) (lf 7010429357724455305228) (lf 958517) (lf 958517))) (node (node (lf 1279039888305586188) (lf 1008916274136809479) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926222913568) (lf 125355869110316) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101304989) (lf 1103500665357533196) (lf 15101304989) (lf 15101304989)) (node (lf 3293453) (lf 7969687075554907602964) (lf 3293453) (lf 3293453))) (node (node (lf 55528894275619) (lf 10469408796) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503843527) (lf 954865381221548086) (lf 15503843527) (lf 15503843527)) (node (lf 15369789605) (lf 972874284387729456) (lf 15369789605) (lf 15369789605)) (node (lf 3359035) (lf 936849888300892192) (lf 3359035) (lf 3359035)))) (node (node (node (lf 614411) (lf 3408249) (lf 936853188446388286) (lf 614411)) (node (lf 130303739125901) (lf 426024) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 9150485886046581620800) (lf 16040730831) (lf 16040730831)) (node (lf 1941677) (lf 7453223270889304653832) (lf 1941677) (lf 1941677))) (node (node (lf 29139004465157) (lf 1116987274916986924) (lf 29139004465157) (lf 29139004465157)) (node (lf 1387172460461703188) (lf 918828887084269612) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777753) (lf 123159932829786) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 7969687071156861091852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8117414155484147122316) (lf 1026940568519524363) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545760) (lf 900822184887795764) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1843297) (lf 1103472079396962336) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 7674638249566820237332) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 8264979100320919928860) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 13422362678) (lf 14564270279) (lf 14564270279)) (node (lf 135805726957799) (lf 134705745166440) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211591) (lf 828755800930730020) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 7010555472807673069606) (lf 548883)) (node (lf 57727649128485) (lf 8043699236229295472668) (lf 57727649128485) (lf 57727649128485)) (node (lf 99739700883462732043010058) (lf 15033172022) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274537) (lf 1103509466014089296) (lf 7047274537) (lf 7047274537))) (node (node (lf 7526974222789667537028) (lf 85765396856843) (lf 7969885257028256448574) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 12482723880) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 126456722931776) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657385142991847472) (lf 8560081958509419560968) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 12416458901) (lf 112159514787894) (lf 12416458901) (lf 12416458901)) (node (lf 102816351084699) (lf 7379562415175108132908) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885013) (lf 1103473177297993736) (lf 16711885013) (lf 16711885013)) (node (lf 1941693) (lf 7305676342096147333132) (lf 1941693) (lf 1941693))) (node (node (lf 10805813393) (lf 954848888546983964) (lf 10805813393) (lf 10805813393)) (node (lf 15369609411) (lf 1117002666804314164) (lf 15369609411) (lf 15369609411)) (node (lf 9445746397716005191888) (lf 936838890701586468) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3408169) (lf 7969732114849716273178) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483200005) (lf 3244383) (lf 7969930279830390702118) (lf 2483200005)) (node (lf 12550774955) (lf 123155772080156) (lf 12550774955) (lf 12550774955)) (node (lf 1495254455082893324) (lf 7822320309438543102010) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 136904835899593) (lf 7453115184498247565320) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113261375783050) (lf 10469212171) (lf 8560289163674697580624) (lf 113261375783050)) (node (lf 1450033) (lf 13422362664) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 8043735291414593568844) (lf 1728707) (lf 1728707)) (node (lf 2007219) (lf 8191291192222633558024) (lf 2007219) (lf 2007219))) (node (node (lf 102265051635850) (lf 981886982677020730) (lf 102265051635850) (lf 102265051635850)) (node (lf 34638576148511) (lf 9150503889449974857772) (lf 34638576148511) (lf 34638576148511)) (node (lf 120410684874907) (lf 1103466580496564236) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 8560181039900245147660) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 94568469331996) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964814980) (lf 1026943867054456884) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 15504007363) (lf 1044926381270302758) (lf 15504007363) (lf 15504007363)) (node (lf 3260721) (lf 8781587012478017601562) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 972878686393663536) (lf 9740205138888510980100)) (node (lf 11068532859376786292772) (lf 11543085096) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465223) (lf 8412697184591615311930) (lf 5436465223) (lf 5436465223)) (node (lf 130857723052202) (lf 6125039683181291503624) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10805715081) (lf 136348770959400) (lf 10805715081) (lf 10805715081)) (node (lf 864788446912544912) (lf 1026943867054456872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967054535) (lf 8412724220483030745172) (lf 14967054535) (lf 14967054535)) (node (lf 2023543) (lf 7969660049559096819724) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 13422911560) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 102258474139700) (lf 106115691389105) (lf 106115691389105)) (node (lf 8265136760400524181660) (lf 1103473178103300116) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244303) (lf 828750302298767380) (lf 3244303) (lf 3244303))) (node (node (lf 55528894341157) (lf 954848888547098652) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874311) (lf 1035930175722176566) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041039229092) (lf 1044931878828441648) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506491) (lf 7969849211738563002400) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1663115) (lf 3506553) (lf 1071961177267748926) (lf 1663115)) (node (lf 103915728511117) (lf 112155286749224) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 8412634137495366893632) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 8781388844198808289288) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 102258474123275) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578662) (lf 1026915279751774252) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 136354072559706) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445854497302812360920) (lf 828750301761896460) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6375612447) (lf 15033171979) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1008908577555300404) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 855771898385514528) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490077) (lf 936849887495585812) (lf 3490077) (lf 3490077))) (node (node (lf 56628540203047) (lf 7379562406379015110684) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614601) (lf 1026932871938015286) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608413863) (lf 1103509464806129726) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 828759099465662500) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 8560081975002093977638) (lf 1335429)) (node (lf 10920940888539839889416) (lf 8412670146501176623132) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 120410282221763) (lf 15435874358) (lf 120410282221763) (lf 120410282221763)) (node (lf 7047258185) (lf 1103509466550960216) (lf 7047258185) (lf 7047258185))) (node (node (lf 253969) (lf 837755296490422279) (lf 8191327250706466537534) (lf 253969)) (node (lf 7449600047) (lf 981890277923356712) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 112163608428616) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974931) (lf 972878683709308936) (lf 974931) (lf 974931))) (node (node (lf 12416458889) (lf 123154631229494) (lf 12416458889) (lf 12416458889)) (node (lf 846779546229620890) (lf 9150449846254446313516) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16711885001) (lf 1103486371437723656) (lf 16711885001) (lf 16711885001)) (node (lf 17249018049) (lf 828759097855049740) (lf 17249018049) (lf 17249018049))) (node (node (lf 123705863938193) (lf 1035913683047612444) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758963845) (lf 1008918473160097844) (lf 13758963845) (lf 13758963845)) (node (lf 9445746397715736690848) (lf 1044925281758674980) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3195179) (lf 7674611231267590848538) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122437) (lf 3408225) (lf 8781623047872106397734) (lf 1122437)) (node (lf 12550758563) (lf 9150620974244193681436) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 109963645616186) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020816129425608) (lf 5903624711100845686792) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3288473613) (lf 3624206343) (lf 3288473613) (lf 3288473613)) (node (lf 3288719401) (lf 1117004865827602472) (lf 3288719401) (lf 3288719401)) (node (lf 12544308436063486623764) (lf 116561923440716) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859795) (lf 8781623031379431981064) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 12483387450) (lf 1286173) (lf 1286173)) (node (lf 12886466746) (lf 9150539918246993887276) (lf 12886466746) (lf 12886466746)) (node (lf 990912328639266970) (lf 792710508485935116) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227913) (lf 8560262104693537964044) (lf 3227913) (lf 3227913))) (node (node (lf 11476983971) (lf 900805692213329948) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1035953265466703924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 1103509463463952426) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 6494001599448057430048) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9731907717) (lf 3457393) (lf 7969849220534656024624) (lf 9731907717)) (node (lf 97318390292645) (lf 109955995041832) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 123157785346106) (lf 6375989323) (lf 6375989323)) (node (lf 893029) (lf 7674566185375712411656) (lf 893029) (lf 893029))) (node (node (lf 14027071633) (lf 94567328546860) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 1117018059967332392) (lf 3691421747) (lf 3691421747)) (node (lf 14967005383) (lf 8486529211176512684116) (lf 14967005383) (lf 14967005383)) (node (lf 16712130791) (lf 6051225687487578062860) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223348365) (lf 1117004867103031372) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 116553870131252) (lf 141300197744801) (lf 141300197744801)) (node (lf 12913153249393756454942) (lf 134702523645972) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178773) (lf 7969714097152671875092) (lf 3178773) (lf 3178773))) (node (node (lf 125905692565667) (lf 1035913683047727132) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 1008911876090232886) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273252903) (lf 134703463465030) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 8560181050895361425440) (lf 3375425) (lf 3375425)))) (node (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 1071965575314260038) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 125351036895272) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 8412670166292385923136) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 7305658325498614562824) (lf 16040911023) (lf 16040911023))) (node (node (lf 116558702747780) (lf 116553870114827) (lf 116558702747780) (lf 116558702747780)) (node (lf 16711688377) (lf 837764092583657516) (lf 16711688377) (lf 16711688377)) (node (lf 14564368585) (lf 126458870415456) (lf 14564368585) (lf 14564368585)) (node (lf 1007707) (lf 7674566187574735667212) (lf 1007707) (lf 1007707))) (node (node (lf 1318945) (lf 1117019160754192486) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 918839882200645684) (lf 1663171) (lf 1663171)) (node (lf 123710025212113) (lf 1103500666699710496) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244321) (lf 7674737328758622568468) (lf 3244321) (lf 3244321))) (node (node (lf 11678310562) (lf 8265006121918684200988) (lf 11678310562) (lf 11678310562)) (node (lf 14564335817) (lf 1008922871206674486) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 1103500669249847366) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244363) (lf 8560081973902582349860) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 1044936279626416164) (lf 155653)) (node (lf 26940786663461) (lf 7822320292945868685340) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638012041) (lf 1008926169741606966) (lf 15638012041) (lf 15638012041)) (node (lf 9076870067985174806694) (lf 936859781422514250) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479126669) (lf 3506557) (lf 1044949475108126800) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 900822184887795752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223433) (lf 119859653066816) (lf 6510223433) (lf 6510223433)) (node (lf 7449747505) (lf 828755799051681800) (lf 7449747505) (lf 7449747505))) (node (node (lf 1319049) (lf 125351036878859) (lf 1319049) (lf 1319049)) (node (lf 11585104751532957909018) (lf 1026915279751790636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843417) (lf 136354877866086) (lf 1843417) (lf 1843417)) (node (lf 2105581) (lf 8560027917512914272268) (lf 2105581) (lf 2105581))) (node (node (lf 53330676293661) (lf 774704900767809564) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 1035933474257109044) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490593) (lf 792723702625468452) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309861) (lf 6493974574551758274586) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106663500660868) (lf 3391835) (lf 972878685722574886) (lf 106663500660868)) (node (lf 10994466657705893576714) (lf 8412697168098940895260) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698504387) (lf 8043645209526441345082) (lf 14698504387) (lf 14698504387)) (node (lf 8121032777) (lf 5682227753418909384712) (lf 8121032777) (lf 8121032777))) (node (node (lf 81605370723245044590002182) (lf 981870490002604060) (lf 8191327255104513048646) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 12885426216) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 123158724870216) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 7969849198544423469064) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 1138742) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 8265042159511796252716) (lf 12953559213) (lf 12953559213)) (node (lf 12765696389844702937114) (lf 1103500665089097736) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227907) (lf 855785093665898508) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454609) (lf 7379472334386467536924) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295867525) (lf 1008922871206674484) (lf 14295867525) (lf 14295867525)) (node (lf 6913024067) (lf 134702523793446) (lf 6913024067) (lf 6913024067)) (node (lf 3440941) (lf 909828290133966874) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1220741) (lf 3424613) (lf 936849888971980842) (lf 1220741)) (node (lf 24741897609229) (lf 918828887084204072) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432077) (lf 112162668904506) (lf 14027432077) (lf 14027432077)) (node (lf 15906463915) (lf 8559955857719852957704) (lf 15906463915) (lf 15906463915))) (node (node (lf 3288604689) (lf 112155286634507) (lf 3288604689) (lf 3288604689)) (node (lf 4362477609) (lf 1035944469373550632) (lf 4362477609) (lf 4362477609)) (node (lf 14832836821) (lf 125358016593996) (lf 14832836821) (lf 14832836821)) (node (lf 991349) (lf 6272559594774731063308) (lf 991349) (lf 991349))) (node (node (lf 1279039888305635348) (lf 1116998270033264704) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356162593) (lf 9150593961442522431532) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853149) (lf 936825696159399948) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 7010456383720266088468) (lf 3195149) (lf 3195149))) (node (node (lf 8338730055520019054755) (lf 1026906483658752028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893181639) (lf 864793387331960886) (lf 13893181639) (lf 13893181639)) (node (lf 13134604257418382426148) (lf 1103492971191943216) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408183) (lf 7969786161343779700768) (lf 3408183) (lf 3408183)))) (node (node (node (lf 106507) (lf 3391859) (lf 8781623053369664536624) (lf 106507)) (node (lf 95119232770189) (lf 125351036878888) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 7822320312737077985344) (lf 14027448523) (lf 14027448523)) (node (lf 7315497005) (lf 6493992579054663139336) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004465171) (lf 954857684640038923) (lf 29139004465171) (lf 29139004465171)) (node (lf 12483715234) (lf 94561624293420) (lf 12483715234) (lf 12483715234)) (node (lf 2023647) (lf 8412724223781565628506) (lf 2023647) (lf 2023647)) (node (lf 1693419988264583272) (lf 7305604284502109274124) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8117288054694580748428) (lf 1117009265149542484) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197630113) (lf 136347495350324) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321423) (lf 134702523695130) (lf 15101321423) (lf 15101321423)) (node (lf 3195163) (lf 8560036929110215540756) (lf 3195163) (lf 3195163))) (node (node (lf 125355399856260) (lf 7527109337371195686940) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101532535098593321030) (lf 954873077803057206) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 131407277777123) (lf 134704671424600) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522881) (lf 7674593222366639472676) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 8781623046772594769956) (lf 286731)) (node (lf 57727649128487) (lf 9150485866255372320796) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906121) (lf 1026943867054456886) (lf 128107668906121) (lf 128107668906121)) (node (lf 57731273498665) (lf 972891876976427088) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112711552835717) (lf 85764591550475) (lf 1044957171689521246) (lf 112711552835717)) (node (lf 4228259887) (lf 1008908577555300392) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573321) (lf 9150611986836148224064) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657385143260479568) (lf 7305703361494888349704) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1777801) (lf 102258474139659) (lf 1777801) (lf 1777801)) (node (lf 105015911276715) (lf 8043618180232095678508) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904298930389) (lf 1103463281693196296) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007261) (lf 7969741114352389636108) (lf 2007261) (lf 2007261))) (node (node (lf 10625756967207516225564) (lf 864776894657396764) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14295834819) (lf 954873077803057204) (lf 14295834819) (lf 14295834819)) (node (lf 123709622460577) (lf 1103490771363348516) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260711) (lf 7674566195271317061658) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 8560145025396877279270) (lf 2483101701)) (node (lf 11745468587) (lf 8412724189696705167388) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710733) (lf 9150449853951027707962) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835916005) (lf 6272523563778688778248) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433739) (lf 1026906483658555403) (lf 8191327260602071187536) (lf 1433739)) (node (lf 16040452263) (lf 1026930672914726952) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 9150620998433449492552) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 8191246156226359771144) (lf 2023669) (lf 2023669))) (node (node (lf 85232590831888008332066826) (lf 918836583665713163) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 666609718516678668) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 1044936278015803404) (lf 3449251) (lf 3449251))) (node (node (lf 2885984291) (lf 8264916049926136627228) (lf 2885984291) (lf 2885984291)) (node (lf 954875284611940484) (lf 1008926169741606964) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 15369789635) (lf 1103496269055787046) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 7969849208440028119066) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3457383) (lf 855785096081817648) (lf 581639)) (node (lf 59926672416781) (lf 1026915279751708712) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 9150539925943575281722) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15235375275) (lf 7969687068957837836296) (lf 15235375275) (lf 15235375275))) (node (node (lf 10805715085) (lf 125351036780555) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 1026940568519524392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967054547) (lf 8412697198885266473044) (lf 14967054547) (lf 14967054547)) (node (lf 2040053) (lf 7305577262904345001996) (lf 2040053) (lf 2040053))) (node (node (lf 88521223397525) (lf 1008916274136809483) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691421881) (lf 9150620983040286703660) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832804045) (lf 1103509461450686476) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 6051252713483388846100) (lf 3326221) (lf 3326221))) (node (node (lf 29140078370853) (lf 864776894657511452) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177416278210) (lf 981886979388424246) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15906709733) (lf 1103500667773452336) (lf 15906709733) (lf 15906709733)) (node (lf 3391803) (lf 972878685319921696) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155211) (lf 3424633) (lf 972881985465417790) (lf 1155211)) (node (lf 103915728511141) (lf 102258474139688) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 109964048269376) (lf 13893198023) (lf 13893198023)) (node (lf 15906676941) (lf 7674584199774221926408) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801187861) (lf 11543085067) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716796102272647188) (lf 954857684640104492) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287332425) (lf 125358956118106) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956185305) (lf 6051252709085342334988) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8117414157133615890572) (lf 1117012563684425818) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595480224) (lf 918836583665713204) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332690018385) (lf 1103473178908606496) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391773) (lf 7969786154746709934100) (lf 3391773) (lf 3391773))) (node (node (lf 30239724216359) (lf 8412553052910864777244) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012103) (lf 954875276826345526) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777095) (lf 127555697860712) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 7305676355290286866468) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548899) (lf 3473749) (lf 7305703377987562766374) (lf 548899)) (node (lf 57727112224777) (lf 9150503880653881835548) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175202411205714526218) (lf 1035953265466703926) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500754985) (lf 1044949471014486096) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7527046280383705464964) (lf 85771235524636) (lf 7969903271426765963326) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 900825483422728232) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 136352327729216) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657384043480219696) (lf 855785093397463048) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 12416360585) (lf 116553870131211) (lf 12416360585) (lf 12416360585)) (node (lf 855787295844221098) (lf 7822284272944942678060) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136904298930377) (lf 1103478674856214536) (lf 136904298930377) (lf 136904298930377)) (node (lf 1810621) (lf 7453250294686092181516) (lf 1810621) (lf 1810621))) (node (node (lf 12953329821) (lf 981870486713860124) (lf 12953329821) (lf 12953329821)) (node (lf 15369674947) (lf 13422362676) (lf 15369674947) (lf 15369674947)) (node (lf 8302034753247350751392) (lf 1103500666968145956) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457321) (lf 828753601236353050) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3277151) (lf 8560226090190170095654) (lf 9463472261)) (node (lf 102816082649251) (lf 8486529180390187106332) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495254455284244492) (lf 8043681238323460374586) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 1117020816129425608) (lf 7969624018563054534664) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187857) (lf 10470121500) (lf 8781695128555888640080) (lf 1187857)) (node (lf 26941189365801) (lf 954875276826345512) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569923) (lf 8265096220299510841420) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 8560226073697495678984) (lf 2023651) (lf 2023651))) (node (node (lf 119857237680266) (lf 1026922976333217803) (lf 119857237680266) (lf 119857237680266)) (node (lf 11732412989545260630046) (lf 112161729380396) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253867210) (lf 1103469879031496716) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3383707) (lf 7969903243938975268876) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 85765531271196) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276964864132) (lf 1035951066443415604) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 15504007331) (lf 1103512761730449446) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 8560262112390119358490) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605864921497911300) (lf 3309935) (lf 1044936280431722544) (lf 79791760605864921497911300)) (node (lf 11068532859376786292748) (lf 3624304680) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6376005711) (lf 119859250413626) (lf 6376005711) (lf 6376005711)) (node (lf 129757540335786) (lf 6493974564656153624584) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 11879456905) (lf 327691) (lf 11879456905) (lf 11879456905)) (node (lf 105564995960976) (lf 1035951066443415592) (lf 105564995960976) (lf 105564995960976)) (node (lf 1827033) (lf 8486511196778003169364) (lf 1827033) (lf 1827033)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914386186389) (lf 954875276826345483) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197744825) (lf 105557411676212) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826911) (lf 1103475377126588436) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 7010483405318030360596) (lf 3260687) (lf 3260687))) (node (node (lf 55528894275589) (lf 981870486713974812) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120453641) (lf 12482723894) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 1103512762401538096) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 8191210140623480274976) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155085) (lf 3539321) (lf 936857586492899398) (lf 1155085)) (node (lf 130304007577741) (lf 116553870131240) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 9150503900445091135552) (lf 16040714439) (lf 16040714439)) (node (lf 7449927727) (lf 6494001586253917896712) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537312389) (lf 105562444922932) (lf 10537312389) (lf 10537312389)) (node (lf 1396180759832092722) (lf 1035922479140732972) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1549291054346960968) (lf 8486529217773582450784) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 9445854497302812229816) (lf 7010483400919983849484) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 4228112411) (lf 15033524320) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1026922976333217844) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315920) (lf 1103490771094913056) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522845) (lf 972878684514615316) (lf 3522845) (lf 3522845))) (node (node (lf 88858040197222780681601030) (lf 7527136358968959959068) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906183) (lf 1117004865827602486) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805726941383) (lf 1103492972668338246) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457353) (lf 7305703376888051138596) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3227993) (lf 855785095410728998) (lf 1597573)) (node (lf 10920940892388331929608) (lf 8486457122796149047324) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13758980291) (lf 16643981366) (lf 13758980291) (lf 13758980291)) (node (lf 7047258153) (lf 1103512765085892696) (lf 7047258153) (lf 7047258153))) (node (node (lf 647185) (lf 837755296490422283) (lf 7969930297422576746566) (lf 647185)) (node (lf 11879702699) (lf 1008911876090232872) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 8265096218100487585864) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974899) (lf 1044936277747367944) (lf 974899) (lf 974899))) (node (node (lf 14563942537) (lf 125351036895243) (lf 14563942537) (lf 14563942537)) (node (lf 855786745484361882) (lf 105564659515436) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1794139) (lf 1103490769484300296) (lf 1794139) (lf 1794139)) (node (lf 17248821441) (lf 7010555458514021908492) (lf 17248821441) (lf 17248821441))) (node (node (lf 123708011454621) (lf 1116978477548240924) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369674953) (lf 1026932871938015284) (lf 15369674953) (lf 15369674953)) (node (lf 9445746396616225063072) (lf 1103512761596231716) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3244331) (lf 7674638252865355120666) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 7305703380186586021930) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 126454307012636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832738507) (lf 7822338323837052616762) (lf 14832738507) (lf 14832738507)) (node (lf 136355080093896) (lf 6124985639985762959368) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5435957261) (lf 3624206347) (lf 5435957261) (lf 5435957261)) (node (lf 4362477615) (lf 13690830888) (lf 4362477615) (lf 4362477615)) (node (lf 1531287650685304852) (lf 119860458373196) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 900825483422728199) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935583406) (lf 116559775957036) (lf 105565935583406) (lf 105565935583406)) (node (lf 999919527894007962) (lf 134702523580428) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260681) (lf 5903651739295679725588) (lf 3260681) (lf 3260681))) (node (node (lf 12013854883) (lf 918820090991247388) (lf 12013854883) (lf 12013854883)) (node (lf 12027736542807803314182) (lf 1117018059967332404) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59930430971941) (lf 101166881873968) (lf 59930430971941) (lf 59930430971941)) (node (lf 3473717) (lf 828753601639006240) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13490004101) (lf 3482023) (lf 8560145030894435418160) (lf 13490004101)) (node (lf 103915728511147) (lf 112155286732840) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731147) (lf 125356808634426) (lf 7449731147) (lf 7449731147)) (node (lf 893005) (lf 7969714090555602108424) (lf 893005) (lf 893005))) (node (node (lf 14027202705) (lf 94561624227851) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 15301640232) (lf 3959857203) (lf 3959857203)) (node (lf 1827027) (lf 9150611997831264501844) (lf 1827027) (lf 1827027)) (node (lf 2040055) (lf 6125012663782550487052) (lf 2040055) (lf 2040055))) (node (node (lf 103914654638221) (lf 13690830859) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171377) (lf 119852807667764) (lf 106115557171377) (lf 106115557171377)) (node (lf 1576312652513787934) (lf 101165002874900) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3195157) (lf 7969732111551181389844) (lf 3195157) (lf 3195157))) (node (node (lf 125905692565637) (lf 1116978477548355612) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 1026926274868150326) (lf 57730333810761) (lf 57730333810761)) (node (lf 65428391780423) (lf 134703731900490) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408193) (lf 8560226086891635212320) (lf 3408193) (lf 3408193)))) (node (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 936859785516154954) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 126450682740776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223439) (lf 9150539929242110165056) (lf 6510223439) (lf 6510223439)) (node (lf 131407076245678) (lf 7674593206973476683784) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1319061) (lf 116557561364532) (lf 1319061) (lf 1319061)) (node (lf 16644571321) (lf 900814488306368556) (lf 16644571321) (lf 16644571321)) (node (lf 16711885013) (lf 136354475212896) (lf 16711885013) (lf 16711885013)) (node (lf 1007675) (lf 7969714092754625363980) (lf 1007675) (lf 1007675))) (node (node (lf 35736342749213) (lf 15435874315) (lf 35736342749213) (lf 35736342749213)) (node (lf 1728707) (lf 954868679756480564) (lf 1728707) (lf 1728707)) (node (lf 123710025179345) (lf 1103503965234642976) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277089) (lf 7969930269934786052116) (lf 3277089) (lf 3277089))) (node (node (lf 126455515504802) (lf 8412580074508629049372) (lf 126455515504802) (lf 126455515504802)) (node (lf 15638077641) (lf 1026937269984591926) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 1103503967784779846) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391821) (lf 855785095276511268) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 7969885242734605287460) (lf 286725)) (node (lf 22542605918217) (lf 8265042150715703230492) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668971721) (lf 1026940568519524406) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 1103500669518282826) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 3539325) (lf 1071971072872398928) (lf 112711552868493)) (node (lf 1433647) (lf 918836583665713192) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 8412724209487914467392) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315726385) (lf 7969759126551875895304) (lf 7315726385) (lf 7315726385))) (node (node (lf 1515681) (lf 136348770959412) (lf 1515681) (lf 1515681)) (node (lf 11585104749883086422042) (lf 11543167020) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16711885001) (lf 134701181263908) (lf 16711885001) (lf 16711885001)) (node (lf 2105565) (lf 6494001588452941152268) (lf 2105565) (lf 2105565))) (node (node (lf 53330676293649) (lf 85765396955164) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 1116998268757737524) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961617) (lf 134702523777060) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162407) (lf 828750302701420570) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3440987) (lf 999900283486847014) (lf 1089541)) (node (lf 10994520702001000833034) (lf 8486484144393913319452) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8043708269824413548682) (lf 8265006138411358617658) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121032745) (lf 5903588682303826657288) (lf 8121032745) (lf 8121032745))) (node (node (lf 1187979) (lf 1008892084880637959) (lf 8560262136579375169606) (lf 1187979)) (node (lf 12819226795) (lf 918844280247222312) (lf 12819226795) (lf 12819226795)) (node (lf 5704933443) (lf 8486529204579442917448) (lf 5704933443) (lf 5704933443)) (node (lf 811059) (lf 8560145008904202862600) (lf 811059) (lf 811059))) (node (node (lf 50031738724379) (lf 864793387331960839) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 9150485875051465343020) (lf 12953559197) (lf 12953559197)) (node (lf 12765696388194831515674) (lf 1103503963624030216) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3252619) (lf 909828289194442764) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453062800) (lf 7527046286976412385308) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15369609349) (lf 1026937269984591924) (lf 15369609349) (lf 15369609349)) (node (lf 6913024035) (lf 101166210834470) (lf 6913024035) (lf 6913024035)) (node (lf 3457325) (lf 936849887898239002) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1351813) (lf 3457381) (lf 972878685991010346) (lf 1351813)) (node (lf 59926403964941) (lf 954857684640038952) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323533) (lf 8043735281518988918842) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040878283) (lf 5903651732698609958920) (lf 16040878283) (lf 16040878283))) (node (node (lf 5436088337) (lf 112159514787880) (lf 5436088337) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 1117009263874179112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564368533) (lf 126457528238156) (lf 14564368533) (lf 14564368533)) (node (lf 958565) (lf 6493920523659648335884) (lf 958565) (lf 958565))) (node (node (lf 1279039888305635340) (lf 12885426187) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028272) (lf 123156845821996) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305045) (lf 1103496267310956556) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 7305604288900155785236) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 1035913683047710748) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 900822184887795766) (lf 15503794375) (lf 15503794375)) (node (lf 13134604257418583777316) (lf 1103496269726875696) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3424567) (lf 8560081971703559094304) (lf 3424567) (lf 3424567)))) (node (node (node (lf 221195) (lf 3252619) (lf 891817192172601406) (lf 221195)) (node (lf 130303739125925) (lf 126450682724392) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448519) (lf 8265042170506912530496) (lf 14027448519) (lf 14027448519)) (node (lf 1941733) (lf 828752500516749320) (lf 1941733) (lf 1941733))) (node (node (lf 46731190509587) (lf 981879282806915083) (lf 46731190509587) (lf 46731190509587)) (node (lf 29140480991253) (lf 864785690750517292) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023623) (lf 8486511200076538052698) (lf 2023623) (lf 2023623)) (node (lf 1693419988264583256) (lf 7453178237092054122508) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8117414157133615939732) (lf 14227767307) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7121298999747529801888) (lf 442420) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 14967070927) (lf 1103496268250480666) (lf 14967070927) (lf 14967070927)) (node (lf 3244315) (lf 7969759133148945661972) (lf 3244315) (lf 3244315))) (node (node (lf 1026915284114751620) (lf 7822257242551085383708) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098593320968) (lf 1008916274136809526) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 128108608643271) (lf 118759604838488) (lf 128108608643271) (lf 128108608643271)) (node (lf 3547567) (lf 7969741127546529169444) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3375445) (lf 828755801064947750) (lf 548875)) (node (lf 57727112241161) (lf 109961632350236) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 1035951066443415606) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8121032807) (lf 1103503968455868496) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552966797) (lf 774704900767711243) (lf 1071984267011932264) (lf 112711552966797)) (node (lf 7449485359) (lf 1026922976333217832) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556937) (lf 125357211287616) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657385143260479536) (lf 7674638242969750470664) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1777849) (lf 109960491499574) (lf 1777849) (lf 1777849)) (node (lf 105015911276699) (lf 9150422824656682041388) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272277) (lf 1103469878763061256) (lf 15101272277) (lf 15101272277)) (node (lf 2007229) (lf 8560036924712169029644) (lf 2007229) (lf 2007229))) (node (node (lf 10625756967207516225552) (lf 900805692213231644) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15369576643) (lf 981894675969933364) (lf 15369576643) (lf 15369576643)) (node (lf 141302345441441) (lf 1103492970386636836) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309863) (lf 7969714100451206758426) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3162463) (lf 7674737338654227218470) (lf 1409392645)) (node (lf 102815948431523) (lf 8486511165991677591580) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495254455284244554) (lf 105565599039546) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 128108608659657) (lf 6493884492663606050824) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695883) (lf 1026906486276390940) (lf 8560262142076933308496) (lf 1695883)) (node (lf 16040583343) (lf 1035937872303685672) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 126457259802696) (lf 14295916739) (lf 14295916739)) (node (lf 2007267) (lf 8560181037701221892104) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897410068490) (lf 918836587893719098) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 8412634126500250615852) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066907) (lf 1103463281961631756) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 7969849200743446724620) (lf 3482023) (lf 3482023))) (node (node (lf 6644080675) (lf 8412490002516081475612) (lf 6644080675) (lf 6644080675)) (node (lf 1026932878649868420) (lf 1026940568519524404) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 15369789603) (lf 936839990213214246) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 7674755346455666966554) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3539303) (lf 891813893100847152) (lf 1122313)) (node (lf 59926403915789) (lf 1035922479140667432) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 116560715481146) (lf 1695823) (lf 1695823)) (node (lf 130857723248842) (lf 8559982879317617229832) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 11879456909) (lf 125353654517800) (lf 11879456909) (lf 11879456909)) (node (lf 105564995961004) (lf 1117012562409111592) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564352199) (lf 8486484175180238897236) (lf 14564352199) (lf 14564352199)) (node (lf 2007269) (lf 7453151215494289850380) (lf 2007269) (lf 2007269))) (node (node (lf 88521223397517) (lf 1117002668079775816) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421873) (lf 126455380754476) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832803997) (lf 1044912087619141644) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 6125039689778361270292) (lf 3162383) (lf 3162383))) (node (node (lf 55528357437477) (lf 900805692213346332) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 1008908577555300406) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 972874284790382640) (lf 15638241445) (lf 15638241445)) (node (lf 3440955) (lf 1044936279357980704) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1269899) (lf 3449251) (lf 999903583229689918) (lf 1269899)) (node (lf 97318390243469) (lf 105557411676200) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 7822338327135587500096) (lf 14966972619) (lf 14966972619)) (node (lf 15906676909) (lf 7969732104954111623176) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801122309) (lf 3624304651) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387172460461588500) (lf 981879282806980652) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769429) (lf 9150621008329054142554) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956185273) (lf 6125039685380314759180) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214846491) (lf 14630469643) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933327044768) (lf 954865381221548084) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332690018337) (lf 1103478676466827296) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440925) (lf 8560081965106489327636) (lf 3440925) (lf 3440925))) (node (node (lf 56628003282983) (lf 9150422815860589019164) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512009) (lf 981896874993221686) (lf 13490512009) (lf 13490512009)) (node (lf 131407277777063) (lf 1103490773108179006) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 7969759141945038684196) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 7674638259462424887334) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 112160655638556) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175256455500821782538) (lf 1117018059967332406) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 57731273269289) (lf 1103512764549021776) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7527046286980976582794) (lf 85765531074571) (lf 7969930293024530235454) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 918839882200645672) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 8265060189303468556360) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007735) (lf 891813890416492552) (lf 1007735) (lf 1007735))) (node (node (lf 14563844233) (lf 116557561364534) (lf 14563844233) (lf 14563844233)) (node (lf 855787295844221082) (lf 8265006130714777223212) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101272265) (lf 134702523547656) (lf 15101272265) (lf 15101272265)) (node (lf 1153055660864929980) (lf 7969759128750899150860) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 15100813469) (lf 1008892084880736284) (lf 15100813469) (lf 15100813469)) (node (lf 14295867593) (lf 954875276826345524) (lf 14295867593) (lf 14295867593)) (node (lf 9445746397716005191840) (lf 1103503965503078436) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522857) (lf 7969741122048971030554) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 8781587019075087368230) (lf 10000343173)) (node (lf 11745452195) (lf 9150611967044938924060) (lf 11745452195) (lf 11745452195)) (node (lf 14027432139) (lf 8265042167208377647162) (lf 14027432139) (lf 14027432139)) (node (lf 136355080093924) (lf 8559919828922833928200) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1140957193) (lf 3489988615) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 1008918473160097832) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 8486457149184428113996) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 8191327221019652587528) (lf 2023635) (lf 2023635))) (node (node (lf 981886983818403978) (lf 1026922978950807610) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 106115691405487) (lf 8265096202707324796972) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253867162) (lf 1103472078054785036) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178761) (lf 7969930265536739541004) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 837755296490618908) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1117015860944044084) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 1103478677137915946) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 6125057710773940551712) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205152082650513412) (lf 3408241) (lf 1071957878195994672) (lf 9740205152082650513412)) (node (lf 11068532857727317475340) (lf 102258474123304) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449747535) (lf 8412724206189379584058) (lf 7449747535) (lf 7449747535)) (node (lf 130857051963562) (lf 828750301493461000) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14026940553) (lf 1138728) (lf 14026940553) (lf 14026940553)) (node (lf 105564995944592) (lf 15033172008) (lf 105564995944592) (lf 105564995944592)) (node (lf 16577667271) (lf 9150593983432754987092) (lf 16577667271) (lf 16577667271)) (node (lf 8121147447) (lf 8559955859918876213260) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572230805) (lf 981896874993221643) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691323553) (lf 109955995058228) (lf 106115691323553) (lf 106115691323553)) (node (lf 1576312652513886286) (lf 1103478675661520916) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3293455) (lf 7305631310497920057364) (lf 3293455) (lf 3293455))) (node (node (lf 88253503491431971867082756) (lf 1008892084880850972) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333745223) (lf 900825483422728246) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616135) (lf 134702926594110) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162431) (lf 8560145022098342395936) (lf 3162431) (lf 3162431)))) (node (node (node (lf 42334217805837) (lf 3187075) (lf 972886383511928902) (lf 42334217805837)) (node (lf 103915460010125) (lf 119852807667752) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 112163071557696) (lf 16040845519) (lf 16040845519)) (node (lf 1648378493358686254) (lf 828753600028393480) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14295474325) (lf 112155286732811) (lf 14295474325) (lf 14295474325)) (node (lf 1396180759362289702) (lf 1116987273641361452) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1549304248956297288) (lf 9150612004428334268512) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 9187586568371679461560) (lf 7305631306099873546252) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6375596059) (lf 1117018061242564708) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 12482723892) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457315872) (lf 1103496268653133856) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178785) (lf 1044936278552674324) (lf 3178785) (lf 3178785))) (node (node (lf 88859811084653856798556166) (lf 7822284264148849655836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125705) (lf 13690830902) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143297191) (lf 1103496271203270726) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162443) (lf 7674638258362913259556) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335435) (lf 3277145) (lf 891813892429758502) (lf 1335435)) (node (lf 10920940892388331913224) (lf 9150539909450900865052) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14698520779) (lf 7379562422871689527354) (lf 14698520779) (lf 14698520779)) (node (lf 66527500738633) (lf 1103509466953613406) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647179) (lf 864776899690758172) (lf 8191291226307494019142) (lf 647179)) (node (lf 11879702695) (lf 1026926274868150312) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322158224) (lf 116561655005256) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007715) (lf 1071957875511640072) (lf 1007715) (lf 1007715))) (node (node (lf 14564139169) (lf 125353654517814) (lf 14564139169) (lf 14564139169)) (node (lf 12953559227) (lf 7527172396562072010796) (lf 12953559227) (lf 12953559227)) (node (lf 52232909840411) (lf 1103492968507588616) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303889002688) (lf 7305703363693911605260) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12953329809) (lf 10469310492) (lf 12953329809) (lf 12953329809)) (node (lf 14295834757) (lf 1035940071326974004) (lf 14295834757) (lf 14295834757)) (node (lf 1859683) (lf 1103478676869480486) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 7969786158045244817434) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 7969786166841337839658) (lf 11074117765)) (node (lf 1417261) (lf 136349911810076) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 8265060181606887161914) (lf 13758980237) (lf 13758980237)) (node (lf 136355080077512) (lf 6493920521460625080328) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 2214731785) (lf 102258474024971) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605737) (lf 981901273039798312) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531287650886656020) (lf 9150593979034708475980) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 1728691) (lf 5903624713299868942348) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 954868683447631936) (lf 18143888236557) (lf 18143888236557)) (node (lf 12886466734) (lf 8265123224305089069100) (lf 12886466734) (lf 12886466734)) (node (lf 15101305051) (lf 101164466003980) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 6051225691885624573972) (lf 3293449) (lf 3293449))) (node (node (lf 15235080355) (lf 954848888547082268) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347334) (lf 15301640244) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134604257418583777378) (lf 134702523875376) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3506485) (lf 8560036935707285307424) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13490069641) (lf 3506545) (lf 7969885249331675054128) (lf 13490069641)) (node (lf 97318390292621) (lf 116553870114856) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 126456320278586) (lf 6375989319) (lf 6375989319)) (node (lf 892973) (lf 8560009900915381501960) (lf 892973) (lf 892973))) (node (node (lf 7674638256168252833928) (lf 94567328563244) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187603) (lf 1117019159478976552) (lf 3557187603) (lf 3557187603)) (node (lf 1728711) (lf 125358553464916) (lf 1728711) (lf 1728711)) (node (lf 2023655) (lf 6272586616372495335436) (lf 2023655) (lf 2023655))) (node (node (lf 121506840682637) (lf 13691347020) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557105825) (lf 123151745204276) (lf 106115557105825) (lf 106115557105825)) (node (lf 1576312102422429726) (lf 1103490770289606676) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3227925) (lf 6494001592850987663380) (lf 3227925) (lf 3227925))) (node (node (lf 94569074278532) (lf 10469425180) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852041) (lf 1035933474257109046) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808136231) (lf 114361558278224) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 6494001601647080685604) (lf 3440961) (lf 3440961)))) (node (node (node (lf 81000834017453136398098442) (lf 3416479) (lf 972888582535184458) (lf 81000834017453136398098442)) (node (lf 8707655931444491223180) (lf 136347495350312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 116561118134336) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976913) (lf 7969741112153366380552) (lf 7449976913) (lf 7449976913))) (node (node (lf 1220745) (lf 119852807651339) (lf 1220745) (lf 1220745)) (node (lf 1531963) (lf 918828887084285996) (lf 1531963) (lf 1531963)) (node (lf 1777877) (lf 9150621013826612281444) (lf 1777877) (lf 1777877)) (node (lf 1007725) (lf 7305649320498383061004) (lf 1007725) (lf 1007725))) (node (node (lf 53328528793629) (lf 15436177510) (lf 53328528793629) (lf 53328528793629)) (node (lf 1859779) (lf 981890277923356724) (lf 1859779) (lf 1859779)) (node (lf 141302345490649) (lf 1103509462792863776) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326241) (lf 8560226080294565445652) (lf 3326241) (lf 3326241))) (node (node (lf 15436406946) (lf 9150449837458353291292) (lf 15436406946) (lf 15436406946)) (node (lf 14027399305) (lf 1035944469373550646) (lf 14027399305) (lf 14027399305)) (node (lf 8781695141208057757862) (lf 1103509465343000646) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457357) (lf 891813892295540772) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 7969930278730879074340) (lf 548869)) (node (lf 57727112241189) (lf 8412616103305648078876) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013001) (lf 1117012562409111606) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274597) (lf 1103509465611436106) (lf 7047274597) (lf 7047274597))) (node (node (lf 95118293049477) (lf 3383707) (lf 999917876880851032) (lf 95118293049477)) (node (lf 3288719403) (lf 954865381221548072) (lf 3288719403) (lf 3288719403)) (node (lf 114912858317001) (lf 9150593972437638709312) (lf 114912858317001) (lf 114912858317001)) (node (lf 7315529777) (lf 828759097586614280) (lf 7315529777) (lf 7315529777))) (node (node (lf 1777825) (lf 425995) (lf 1777825) (lf 1777825)) (node (lf 105016045559963) (lf 7527109346167288709164) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777865) (lf 134705744666728) (lf 1777865) (lf 1777865)) (node (lf 2105533) (lf 828753600296828940) (lf 2105533) (lf 2105533))) (node (node (lf 10625612834976808796176) (lf 85765531172892) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 12885426228) (lf 15235375299) (lf 15235375299)) (node (lf 123709890896033) (lf 101166076616740) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211559) (lf 7010483408616565243930) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3473755) (lf 1044936279760633894) (lf 872488965)) (node (lf 10994520702000933650442) (lf 9150566931048665137180) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1679437) (lf 8412580091001303466042) (lf 1679437) (lf 1679437)) (node (lf 7047028777) (lf 6051162634893771505672) (lf 7047028777) (lf 7047028777))) (node (node (lf 1433745) (lf 1008892084880637963) (lf 8191291228506517274698) (lf 1433745)) (node (lf 16040452267) (lf 954873077803057192) (lf 16040452267) (lf 16040452267)) (node (lf 5704933395) (lf 9150611991234194735176) (lf 5704933395) (lf 5704933395)) (node (lf 679987) (lf 7674737322161552801800) (lf 679987) (lf 679987))) (node (node (lf 50031738740763) (lf 864793387331960843) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 109962706092076) (lf 12684992669) (lf 12684992669)) (node (lf 122610379350219) (lf 1103509461182251016) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 936849886958714892) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 7822194192156302082076) (lf 1335331) (lf 1335331)) (node (lf 15369674885) (lf 1117009263874179124) (lf 15369674885) (lf 15369674885)) (node (lf 15504023779) (lf 1103490771497566246) (lf 15504023779) (lf 15504023779)) (node (lf 3506477) (lf 972878684917268506) (lf 3506477) (lf 3506477)))) (node (node (node (lf 73735) (lf 3506533) (lf 1044936280029069354) (lf 73735)) (node (lf 26941055082509) (lf 981879282806915112) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738445) (lf 8265096210403906191418) (lf 14832738445) (lf 14832738445)) (node (lf 16040878251) (lf 828747002958528520) (lf 16040878251) (lf 16040878251))) (node (node (lf 5436219409) (lf 116553870016523) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 14227767336) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832803989) (lf 136353133035596) (lf 14832803989) (lf 14832803989)) (node (lf 958549) (lf 828743704692031500) (lf 958549) (lf 958549))) (node (node (lf 1279038238836817932) (lf 12886040640) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028256) (lf 9150611975841031946284) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305037) (lf 936825696562053132) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 7674539170375017906196) (lf 3260685) (lf 3260685))) (node (node (lf 29139809902627) (lf 1116978477548339228) (lf 29139809902627) (lf 29139809902627)) (node (lf 15503777987) (lf 918836583665713206) (lf 15503777987) (lf 15503777987)) (node (lf 15638241507) (lf 936845487771353136) (lf 15638241507) (lf 15638241507)) (node (lf 3522871) (lf 855785095008075808) (lf 3522871) (lf 3522871)))) (node (node (node (lf 352267) (lf 3375481) (lf 909831590682116158) (lf 352267)) (node (lf 103915460059277) (lf 136347495333928) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966989007) (lf 8412616123096857378880) (lf 14966989007) (lf 14966989007)) (node (lf 1941709) (lf 7305649318299359805448) (lf 1941709) (lf 1941709))) (node (node (lf 46732801122323) (lf 1026915279751708683) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387172460461703204) (lf 900814488306352172) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1108007568621060294) (lf 9150593986731289870426) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1693419988130267224) (lf 7674539165976971395084) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 8117414157133615939724) (lf 14228217940) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933595545776) (lf 864793387331960884) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123160269373646) (lf 1103509462390210586) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277083) (lf 828759098391920660) (lf 3277083) (lf 3277083))) (node (node (lf 125355869642884) (lf 8043618171436002656284) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027399367) (lf 1117002666804314166) (lf 14027399367) (lf 14027399367)) (node (lf 128108608643239) (lf 134705074077790) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162439) (lf 8560036937906308562980) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 828759099599880230) (lf 286739)) (node (lf 26940786647049) (lf 7822338307344378200092) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 1117015860944044086) (lf 1663051) (lf 1663051)) (node (lf 7047274569) (lf 999913474740699216) (lf 7047274569) (lf 7047274569))) (node (node (lf 6346382602072256233604) (lf 774704907143184412) (lf 7674737351848366751806) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1116994970222805032) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 9150620994035402981440) (lf 114912724066449) (lf 114912724066449)) (node (lf 1657385143260282928) (lf 7969786148149640167432) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10805747849) (lf 112155286749195) (lf 10805747849) (lf 10805747849)) (node (lf 105015911211163) (lf 102266124582956) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 1103472077786349576) (lf 14564368585) (lf 14564368585)) (node (lf 1941725) (lf 828755799320117260) (lf 1941725) (lf 1941725))) (node (node (lf 10625756967207516209168) (lf 918820090991149084) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14295867587) (lf 1008916274136809524) (lf 14295867587) (lf 14295867587)) (node (lf 141302345375905) (lf 1103496268921569316) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326247) (lf 828752501724708890) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3211615) (lf 7969885243834116915238) (lf 2483134469)) (node (lf 11611234467) (lf 9150593952646429409308) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531386380) (lf 7527172404258653405242) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136904835915977) (lf 828739306377019400) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695919) (lf 1116978478823964700) (lf 8781623070961850581072) (lf 1695919)) (node (lf 8781505959783715651750) (lf 1117002666804314152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794259) (lf 136352864600136) (lf 1794259) (lf 1794259)) (node (lf 2007251) (lf 7969930263337716285448) (lf 2007251) (lf 2007251))) (node (node (lf 120409073885339) (lf 954865381221548043) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576148527) (lf 8486421102795223040044) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 666609718919331852) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 7453376395475658784780) (lf 3514795) (lf 3514795))) (node (node (lf 2886000675) (lf 9150359765465805717532) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276696379524) (lf 14630469684) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 1892579) (lf 1103509463195516966) (lf 1892579) (lf 1892579)) (node (lf 3244337) (lf 8560226083593100328986) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740061023700435124228) (lf 3162479) (lf 936849889374634032) (lf 9740061023700435124228)) (node (lf 11068262641749675245580) (lf 1116987273641295912) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465227) (lf 8265123232001670463546) (lf 5436465227) (lf 5436465227)) (node (lf 130857723248810) (lf 6051252706886319079432) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14026940557) (lf 126453166161960) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409680) (lf 14630469672) (lf 97318457409680) (lf 97318457409680)) (node (lf 1777875) (lf 119860995244116) (lf 1777875) (lf 1777875)) (node (lf 2007253) (lf 7674512144379207122956) (lf 2007253) (lf 2007253))) (node (node (lf 103914654638235) (lf 13422362635) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691421857) (lf 136350985551916) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832738461) (lf 1103472078591655956) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 6493974571253223391252) (lf 3211535) (lf 3211535))) (node (node (lf 55528894308389) (lf 918820090991263772) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852103) (lf 1026922976333217846) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 1103509463866605616) (lf 15906676901) (lf 15906676901)) (node (lf 3473723) (lf 7674701306558673305632) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1400971) (lf 3473785) (lf 1044939579503476798) (lf 1400971)) (node (lf 130304007577765) (lf 109955995058216) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 8265060184905422045248) (lf 16040714443) (lf 16040714443)) (node (lf 15906480301) (lf 8560027915313891016712) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182836931262867980292) (lf 9328574516) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1396149973036711974) (lf 1008900880973856812) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 66526426865737) (lf 126458467762266) (lf 66526426865737) (lf 66526426865737)) (node (lf 136904835801273) (lf 6493974566855176880140) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228128799) (lf 14630871130) (lf 4228128799) (lf 4228128799)) (node (lf 9445602263833815416992) (lf 981886979388424244) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332689952801) (lf 101165808181280) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473693) (lf 855785094202769428) (lf 3473693) (lf 3473693))) (node (node (lf 56628540153895) (lf 102265050841116) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035271) (lf 1008918473160097846) (lf 128107132035271) (lf 128107132035271)) (node (lf 135805324288199) (lf 936853184352747582) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293511) (lf 8560054952304818077732) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 7969786164642314584102) (lf 1138821)) (node (lf 10920940892388331929636) (lf 8265096193911231774748) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893214411) (lf 15301640246) (lf 13893214411) (lf 13893214411)) (node (lf 8121032805) (lf 1103503968992739416) (lf 8121032805) (lf 8121032805))) (node (node (lf 7527046286980775231620) (lf 85771235541020) (lf 8191291221909447508030) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 954868679756480552) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 9150503904843137646664) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974947) (lf 936849886690279432) (lf 974947) (lf 974947))) (node (node (lf 14564139157) (lf 119856096297014) (lf 14564139157) (lf 14564139157)) (node (lf 855787295844155546) (lf 8412580083304722071596) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16711950553) (lf 101164197568520) (lf 16711950553) (lf 16711950553)) (node (lf 17249018081) (lf 8560054939110678544396) (lf 17249018081) (lf 17249018081))) (node (node (lf 106113677893777) (lf 1026906483658653724) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369609417) (lf 981896874993221684) (lf 15369609417) (lf 15369609417)) (node (lf 9445746397716005126304) (lf 1103509463061299236) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162411) (lf 828755800259641370) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3342687) (lf 8560262118987189125158) (lf 11074084997)) (node (lf 12550791339) (lf 125354795368476) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301387) (lf 8412616119798322495546) (lf 121510062301387) (lf 121510062301387)) (node (lf 128108541542600) (lf 5682263782215928414216) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2214731789) (lf 3489988619) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622121) (lf 1026932871938015272) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531287650886656082) (lf 9150539935839179931724) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 2023603) (lf 8560262102494514708488) (lf 2023603) (lf 2023603))) (node (node (lf 119859250946186) (lf 12482723851) (lf 119859250946186) (lf 119859250946186)) (node (lf 105565935583406) (lf 8412670155297269645356) (lf 105565935583406) (lf 105565935583406)) (node (lf 999920078253801626) (lf 1103478675124649996) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211529) (lf 8560226075896518934540) (lf 3211529) (lf 3211529))) (node (node (lf 15235063971) (lf 864776894657495068) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 15033172020) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1859747) (lf 1103490771766001706) (lf 1859747) (lf 1859747)) (node (lf 3391797) (lf 6493992592248802672672) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205152083120300038) (lf 3441009) (lf 7305766433879904206896) (lf 9740205152083120300038)) (node (lf 11068532859376786243596) (lf 105557411659816) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302214727) (lf 9150593969139103825978) (lf 5302214727) (lf 5302214727)) (node (lf 1941613) (lf 7305631303900850290696) (lf 1941613) (lf 1941613))) (node (node (lf 11879587985) (lf 94561490010123) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 1035953265466703912) (lf 1466419) (lf 1466419)) (node (lf 1777863) (lf 123159530176596) (lf 1777863) (lf 1777863)) (node (lf 7986798647) (lf 8781316788803793485836) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506572230797) (lf 1026932871938015243) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744817) (lf 112155286749236) (lf 141300197744817) (lf 141300197744817)) (node (lf 12913153249393756454942) (lf 792714906532446228) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326223) (lf 7674566191972782178324) (lf 3326223) (lf 3326223))) (node (node (lf 88255274378863047984037892) (lf 1026906483658768412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 918839882200645686) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616103) (lf 104465953677374) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 7674737335355692335136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 1044943977549987910) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 123151745204264) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 8265096213702441074752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 7010510420318724866056) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408773) (lf 112159514787892) (lf 14295408773) (lf 14295408773)) (node (lf 1396180759832092710) (lf 11543150636) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 15101272277) (lf 125359358771296) (lf 15101272277) (lf 15101272277)) (node (lf 9445854496202495295672) (lf 7453205258689818394636) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6375858207) (lf 15301640203) (lf 6375858207) (lf 6375858207)) (node (lf 1630403) (lf 900825483422728244) (lf 1630403) (lf 1630403)) (node (lf 1585320401054597152) (lf 936836691678330912) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211553) (lf 7969849205141493235732) (lf 3211553) (lf 3211553))) (node (node (lf 88859811120682653817520134) (lf 8043645193033766928412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 981901273039798326) (lf 128106595147913) (lf 128106595147913)) (node (lf 135805189808295) (lf 936857582399258694) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195211) (lf 7969786163542802956324) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597579) (lf 3342681) (lf 909828290939273254) (lf 1597579)) (node (lf 1400875) (lf 116558702215196) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 7527136375461634375738) (lf 120410416439491) (lf 120410416439491)) (node (lf 66527500738601) (lf 1103512766159634536) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385055) (lf 918820090991050763) (lf 8560226107782356140102) (lf 385055)) (node (lf 12819243183) (lf 1035933474257109032) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229187940496) (lf 119860189937736) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007699) (lf 7305766411889671651336) (lf 1007699) (lf 1007699))) (node (node (lf 14564139145) (lf 136348770959414) (lf 14564139145) (lf 14564139145)) (node (lf 12685107373) (lf 7822320301741961707564) (lf 12685107373) (lf 12685107373)) (node (lf 12765696389844703002698) (lf 1103496267042521096) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3187075) (lf 7969786150348663422988) (lf 3187075) (lf 3187075))) (node (node (lf 15100813457) (lf 774704901304713244) (lf 15100813457) (lf 15100813457)) (node (lf 15369576581) (lf 1117004865827602484) (lf 15369576581) (lf 15369576581)) (node (lf 6913040483) (lf 792724802137096230) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 855785094605422618) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1155205) (lf 3514795) (lf 8560081977201117233194) (lf 1155205)) (node (lf 26941055131685) (lf 94561490010152) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832771277) (lf 8412634134196832010298) (lf 14832771277) (lf 14832771277)) (node (lf 16040960227) (lf 7674512142180183867400) (lf 16040960227) (lf 16040960227))) (node (node (lf 3288473609) (lf 105557411561483) (lf 3288473609) (lf 3288473609)) (node (lf 3288703017) (lf 1008922871206674472) (lf 3288703017) (lf 3288703017)) (node (lf 14832804051) (lf 123158993305676) (lf 14832804051) (lf 14832804051)) (node (lf 1108019663920054450) (lf 6051198665889813790732) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 15944730714125) (lf 1008911876090232839) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819316910) (lf 119858310889516) (lf 12819316910) (lf 12819316910)) (node (lf 14832853205) (lf 1103490769752735756) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 6125012668180596998164) (lf 3326217) (lf 3326217))) (node (node (lf 12013887651) (lf 981870486713958428) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 15435874356) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076773038304280612) (lf 101166881923120) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 828755800662294560) (lf 3522869) (lf 3522869)))) (node (node (node (lf 109960827576452) (lf 3539313) (lf 7969930285327948841008) (lf 109960827576452)) (node (lf 130304007577771) (lf 119852807651368) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 136351925076026) (lf 7449731143) (lf 7449731143)) (node (lf 7315693645) (lf 6125057697579801018376) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812111379) (lf 837764092583575563) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 15435874344) (lf 3959873587) (lf 3959873587)) (node (lf 16577716423) (lf 126458065109076) (lf 16577716423) (lf 16577716423)) (node (lf 2039929) (lf 828747003226963980) (lf 2039929) (lf 2039929))) (node (node (lf 103914386137229) (lf 1008922874092453972) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288670369) (lf 125351036895284) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321435) (lf 1103509461987557396) (lf 15101321435) (lf 15101321435)) (node (lf 3326229) (lf 828753600833699860) (lf 3326229) (lf 3326229))) (node (node (lf 125355869642914) (lf 7084387479601361141788) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874249) (lf 12885426230) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118798886) (lf 134704134553680) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473729) (lf 828753601907441700) (lf 3473729) (lf 3473729)))) (node (node (node (lf 95117487743109) (lf 3441021) (lf 972891881070067792) (lf 95117487743109)) (node (lf 8707709976289488486540) (lf 442408) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448841) (lf 8265123235300205346880) (lf 5436448841) (lf 5436448841)) (node (lf 7449944145) (lf 8560036922513145774088) (lf 7449944145) (lf 7449944145))) (node (node (lf 1515669) (lf 119856096297012) (lf 1515669) (lf 1515669)) (node (lf 34638576050203) (lf 954857684640120876) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272265) (lf 126459138850916) (lf 15101272265) (lf 15101272265)) (node (lf 208915397509228) (lf 7674584201973245181964) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 53330676293663) (lf 16643981323) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 1008911876090232884) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490641) (lf 1103473179177041956) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195173) (lf 6051252716781923729434) (lf 3195173) (lf 3195173))) (node (node (lf 15436464295) (lf 105563585773596) (lf 15436464295) (lf 15436464295)) (node (lf 15638143177) (lf 1117009263874179126) (lf 15638143177) (lf 15638143177)) (node (lf 9076843046387410583718) (lf 1103512763877933126) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490125) (lf 936849888569327652) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p40083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17a912c4710c05488e3a980a2a443140c2cd521f8a2a166a90ec0db08ca02c290dc0db24011e163c2807aa43300e402f521785420b4a90ac37700451fae1a181868ea3028c3a888650fd64792909c0b1019a035c0b552118fce1cd2907c04700d21c9c8f3520d855a466a42fc85f24171f943f18348a413174c87141f3851e07ca903c0db24091fde43b87f6a40b01bc14d80b0a407035c058474d808e028c3a688750e6a014c00281e6a3c3011c8f051fd808e47f2900c467016147fe051874d0ea221d443287350fd647f60288007076d47ee06691f9853a02c28fbc05723eb46540c651f3815247c605782cea303028c3a888650fd646028f7c02700f547b605482d2a3d71ce43cd51df817e115c8ef51e7889e011c1b991e6a3d3011c8f3c3d30771478e8f180a2a3cb011c1e983bca3c71d4439c8052a3c3001c02847578eae028a8efc21507b21c960238724a3bb0afc1608aa2a3b71d3405141e783ce07d2431c87d10c61aa23d7c7390f5d4766221859aa2bf028c8af818ca2cb005405191650e411e7e41a879ea3af02bc24e51d5836609fa3f8c7d70fe11e163c280a2a3a700f413191d1836607723a7c74f01451d6e0148047017a04ec028875b01dd473e8da8348a39b033416551cba32a061a8e4c047016a01dc02891c78e721d12110c2ff044147160338220a3871e4c43747cb90fa1f2a3cec8510f3947062e681e2a36703348d951bf81ae0b4a8dec80b0fae1d2a8ddc29f06751d263cf88350e9146e614e82d2a31b01ac066826d231946de0d0859aa36b21ac3ee51b384da0b3a8d8c29d03f146be37191ad8dfe21a443e887aa3571eec3c9c85b0f251cbe3978814a3530a748a751a7893e15d28d2c62b0bf5208e43e88228fb31b5437182f104160d123e4c7c9110e1f648d1c2c3068944ee89d87c890d721b443547558eaa028a407c87d101d443e36482db05d11e5e3cb910f05891cce1a287330f91468616d82e6a33f1824867475b8eb621dc39b519d8d860b6c18187c9110e219c371519b88d202c28ccc4750acd1ca60648728a3271b2416d9192a32f21d43cb4879806621e23c4c8650f1146563bc873990ca1ce28c9c2e7225a0c0a8c8c8870f91463e36482e722861b8a3a1c8770e85434e35486ff21a621828c6c03d011d460e0338049035e460c111918b8f0e45e643b87988f1b01248c147858e9a21d43a0472980d600cc04747278fe2028c39487568e3f1e143c6871f0e4e1cd43f79178a3131d44051472581461d343a8871f0e4a1cd43f59179a2f2014a8c3c8650fd546163c688350fdd460e0d781f4a30317741b983bea1db00dc876517f80ee0b143a187ad90ee1eb28bec07122f7118c05847b38e4e1eca8bcc007077145de0e78af6a2eb013c8aac0a322aa1cd28b9c2a903f145c64288766a2df1f9c3ba516d84f60a9419f516b853e0cfa8aed15d0f0945a643a87848ec721dc3b147e790ea1f9a8b3c0a30ea21c943f583b6a2cb21dc3a751638eea06228b0c0c3030e028c8afd1550ee904d60368134a2bb21d439a515b90ee1d6a8acc7270f19455e07f836e83cf1e3405187270ea9077e0ef801903cd07ce0d781f28f570b1405187ab22ab21d43a65153814e0cfa8a8c2a9229f06c40fc514d836207ea42cc68d0e5b1cb442c514b803600840ee50df8072437a43cc0c900bd1f1e43c86fe826f01b409b47318e621f1a896d12d0f91452636784fb0de5451e0dd81bd0d7d4456192854f22291cbe3978870a28b04940a1511fa23e1f228a1c8690f6f21f43db472b90d61cac3ee8344a2830ac41a2513f81b2069289ed0f700451cce39987d8a2771ccc3ec8346a2730d1c17991378fb21f0644387c0a26b07bc8185133901e21f441c513183060d1a897c6cf095213f42a680f509911ee63dc83470e561f72896c8870f6944ae17490f98dfe43e43dc46e58d861b92894c2d903de0bc2408c86d1021208641088870ed1449e414883f0fa144964069123910e2082890c821223f221c433511d8336166a88dc72b0f8a0bca88cc76d222f21b43dc5115832e020c0b35113864a1c52888c2a5047520ee2b9849f90d621b441d4495892a02a424f4ea9836a06cc18c458786fe161a753cea71d5e0f447544ea79d5a3acc1ea8ea6a21f21d43d5510d863e0c62885c0a90acd442636d86f48fab21d43ea510786461c52756c3db079e3ab2882c6dd0795440e1e585ef8bca17bc35f5101815a008a87fc65921fb1b142e290fb8dfe210c87cc86d10fd43de0da81b70d7d43d636d86f0a1e711d405850f18a8e112a877c6d90de920b643a882c98572c6418f8c2aa1db102402f46f78a261bda875c58108ce1272874c0d300bd439e201805ea1cb035c1af82d28b1f0a8433d458780e211ac212457f8b1e161c38a45798afe15e438a50dd80e20de486e50e388ca0f9c870c3770795437e06a83fd00bd437621a84630849436e37f834510f621f43ed50d98a9e0c9c38a50d78a9e1c5286ac6ff1042434e4438878a1a306e411d50cf8d861b8c2df90cd90d2210643e8840a1970944864c6ff0f4a216c44050c78a8e1c52862c48b092602c2861c6c30c5213c437350c18d861b5437244ad895a008a85fc65d05821a4a85ec6fb05be0cb418050bb83720a8c10050b98cb610b285bc2c10cba0942370c6c30dc142d623f84831979) (ReplayFast.packedGroup 6 0x1ff4413531385b60c12987c06900c64c3a988d1ad0dc94c3e240842ea61b0194031930b83060512984c4a30a494c1e152830f067d1dbe3fe876ea60b01243f7918722b2462400581f4a60701a422d883ea60301ac06580b0a22b153c88a8325016201ac0b352ff8a8214e297ec03f01214bee02081e2a5f31d0c3f452f7842a4bd61b983d925e70ee4978d21100a54bbe06c9200a5db050403b52eb8d9a078a974c5af0c994b9e2a4816aa5cb484402852e380660242970c565095e14ca96fc52d0265166605485af24c5164e2cc87050b254b7603b929303114b6e06990e78072439a96cc4af0a7a157c29952d789a6048296ac14b02611d2614781af0e914a36332928ca5a70b3c968c0af09314b3e06d82cea59b00ac029523f8b6e48fa965c2710e290e061c183810d7d4b268ae81f4a58f0a7c1a892bea58b0574962835d86c60d7438a52c582b615fc16982d5015e023424d52c388ca0f2a92cc27324b14b060898f2486ab0a7c06b835505954afe06d82d2a57b0fac1e552bb88a620fa95cc5cd0c794ade1ad8714a56b471c03c52b38cce194a958d13706894abe15082caa55b0a8416752ab81b61262954c355254f0a7c8df52a585264622951c04503b94a862a58714a53f0bfc0b98128a53b0d4414f82d2a5370a7c90d519d8356088c8ce81d6a53319ec94bc5af0ca54a562b88484a5271d0c3bb51cb804e04f48e5529188ea498a947c013076d43ce15690f2a51b16a4329528b8eba1d12944c5af0bfd4a1e1ee857100ae46540c4528585b60c02941c54b09914a061208748a4ff009c027527d8042078a93dc2e70f6e1f6c1a252798ae2062293bc465092d49d62e9863aa4e70ddc1d5527180420eb2936c83f0eae1cd43f8926ca4df0f7402b526d80a649ae00383b6a4d3216c0775163907e458a933cea903b9499609c80f8a4c70ab433d526185fa04a292fd0f703c9497639c8052a4b711cc8705259888a024a92bc66904f549563f186fe84fb11cc058427984fa1c4413c525383ba06dc329525186ee0fac1d7524f8cce1c5228fc7b52246147a926c2fd06820cda924c07724921d12925c73900ad492639c804ea48f033c2218092a48b0ddc1d7523b8f3e088a907c66904fd1d2603b874904451e5e033823f03561e5a8fbc6ff0fc60d1a8f7c37d06f61afa8f4c175107d477e01e82770892024a8edc2ad067947263e087b4a33b1e043cd519390fe20f42b94ead817200bc1238eaca30b036424b51838ffe21fa8bfc4a3096d442611e87aca1eb46141dc50b9808e47da3cbc2870f2d3ab6031917e8f0b018c3c241e78092079a753c6d52339221e03491de910b115c907471f80961c7a110c06704411d6e06f875a9107018c8e448818d9643d243ec6cb221121ee3028ea690ef035c0d2487588a247a2436c06323dd2196147918290b71bec8c9485387ba3ab237bc6cb0ded014e0238052809f011c0274055808e0152028c04700a1015e02380568a471be4291451f8df2147a2e0c6c50b81170e36285c282530194094407b80c601ea111c067044504ae032812a8777012c1dd43b980960ee203bc06300ed104e0348412876f012c1db43bf80960efa1dec04b077907de02481f683eb01240fa441180d2104220ac069082901e6031807880fb018c03e4851890242e2175c6c905d50ba636482e885db1b2417644bd8d8e12f225dc6c7097512e636384b885cf1b24173422780ce089a371c6c30dc50c0637d83008a4b1be429245218df21482182c6fb06090c0e37d83028dcf1b0c37344b78d8e12da112c0670449171636285c48b7b1b142de45bf8d8a16fa427c6cb24751f1643687c4908721b4421484b90fa21ea3fdc87d0ff51e8643e87a08ed721f43b5401590ca005240dc86510351e0643287808ebb21943ae483f90ea476a3fac875109d1f9643a87f48fc71f943f147d38fca1f4a3dfc7e50f7d1ea63f287a88f2b1f943ca47738fca1dca41ec83f107920a641f8828902b20fc40a47ff907e1ffa3b8c83f0ee1211642d884a8ffb216c3fe47f390b61fca41bc85b10891aa644386a88faf1f5c41b481f8fae207a405c7d7101520d641a88528f0720d43c1483390a220ca40ec85110391dee428877a8e4321dc390477f90ee1dfa37fc8850dfd21fe44186fe90f721ec37f486191021bfa391c87f0dfd1aa643086a8802b1c8c00a47218e4200528e5c0bd008e472a0f9c04903e549060b69240a3431b248d051498db64522888c06f222143be36590eea487011487350eb81b243aa212c0710849025e0358096812701ac04945d18d9a174211dc06f0475434603790d08de31b2c37844c98d9e1322048c06b0121023e035808e812b01ac04a46f58d961bd2379c6cb0de504ce0368132826301b409850e9806e43a2876c0d521d91e5e3cb8222a397472c027524180ca037c09d8128a3ef15c41ee91f6a47f16d4011523d8e3a1c523d2c7bb02c7216c3d2416182c61c4c0b0523b8a0a43d23d6c28b01860d0c16247998f5a1e623b3c0a70cf504b6032812d0ece089a91cc5670f3b12bc29c47678f3a1d9a91bc0d909310db6382871306cd0d961b6870706c91d8643a8760a46b018c05c8247005e01da919c28124630334169522f80da486a916c1b124570aac0fc522980420ec23a9c1b103c5028e051875310a220cc2ab5227806e)) (q (ReplayFast.packedGroup 6 0x1b47c28edf02823d0247bc06d1152257c480812501d63d02477c6d505be23dc47788a891ef0b7c47b86d5114213b448bc2f30dca24563988872920b43a41b748f78daa0b7c477c1250606446c3e648d980d601b425184ed097220367c681411dd10916055833f11fe25bc40689390d52225c092824501c223ba122c6a9120a03f407d80ff1272005c00e82e301f212a4122480d81f603fc354893911664f64092894701fe03ec49c82df101a1aa448280fd01c21b0c37d8017003a0c8c17180f909520914895806d00de3e5c0358edf002e007446c8075048623dc7c783a103c923ce24e844a848b02b400f806d12b2091472383cd07c20f5c7d491031f4120364798703101923ce354890501f603fc07089390e2a0da432b88ef11e6224c44e8911865a4722479c2df0d861bec9ec912b11e523be36186fb11de243616d912a920b005c36780f8901b203407d80ff0d52248c45993d9128e1c6c4b948ff80e201b43ce48fb914213b44ac480d921201c403686a9002e03e4254853901fa03ec07f80e112722564278896f05b61b0c37d806b00de203436a91c9065a0cc417487b50f7e1f0443986ff05ea1b8c12282ff1e1e3a0c7df820d23950916038806b00de01b47c28fa31dbe3e5c723842b016e091446ec02700a2471c436480d85b61bec035806f112e243409283950736244448e865f10fe1c8c3b89117028e0bac03a81c505022372354c93900d601b49fa8943120a25ac354893d0e0a1c1c4b146a992d62414361912f12721bec05680ab00e201ac037806d06560cdc1928193222a494c0b0816701c2150c35489151232244448b84a309da12e440a887f0cbe4a3448e46a98d861bec038806f05be1b548e488fb120223fc25184ed09722034354859d0ca5472636a82df05d24724179493d927a0c940c9836892d701ac036870f0e22258e0b380fb02d124f603886c3225e1bec035806f12b225ac193827f0502494c15881c512c624f479190671baa1c541a2854f0fb6436c3db842b234223da4a0c91509da246249ec93d09da2502929c06b00da15240ca816692d7248c4a386d505be01ac037806d065a247c8208f2305e605e43e187c502c21edc3ee80e1068a0ba412088d892c7258c276893d065a24524b1c941065a24624acc06f00da3e9c82282ff20d5247e36a82df065a44e2482c94327ea24e405589050e221c1c1938325066e247a4a1c06b00da041407f8160923f01c4035801700de4fdc48f894311d20cb48208f230486494c7fd4905a7ea44bc49c86fb015601c4035806d120a05e40c980fb020a0cdc0b487050a9e4fdc4ac891f12c6250c363832d1e46419c1a3842b24a924169fa912f00d601b40b0816701c203fc382854327ee25ac4b1890527fb128c88793fb8f7a205425d53f98e5e12e29fbc6db0de54fd6035806d0202041c0b053f3828204ec77353f18156029416753ef8e5a218299bd3370e454fb69ad84b6a7d701ac03693d6a7d32104425869d0b7d4f9e36d85090e321bca9f2c8730dc54f8e7a181411dc14f8609d813d1d914f7e09f8efaa7b73e7c791813f1edd4f6603593db27b24f76791813d1f8d4f6e0368f9f27b30cb449c53d79ee63e9c09f8f28a7ab0a748a653d3807e024a9e8c6c90f6e212c12682eca79f1c049e6c1bf03821afa9e5d363064e02429e4c37b09520ec431683aaa57b0ddc95e53c788b60dcc2ee83bea78b17741de53c380d2116441f53c1842a409a9dfc29502ee46229dec56b0ab54eee066825d01254ee61878130a76f0a6c16753b588ca12629d9c1b304754ec6795802d1ee94ebe32c9374a75b128c29053ab8c2e1714866d0cd0dc54ea616090daa74f1a349d2c72d10dd4e8e1b9845707ae4e8697283b6a73f03640658ecea5e311441e982f7a5e20ef2177c2ef0d360bda9cec027085201e29cdc83d10fd4e6603782a501614e5e333864ea72b15a42795393861a0ce29c8c29f06794e3e02291c0a71b0114011538b8356090c8e2408585920c8c337808504fd1e6614382c50f3247129c4c287035608fc111538788be17541dc5385815e02a40fd801900bd4d9e2359366a7070c3c888476f80ea10cc3b78146a70313dc27f83aa85ab033404942cd85aa029c166537fa22e1f729bec54f011a05aa9bdd37b14ce186c5dd537b8c4a185c531537988ea163a9bbc1a10a8a0eca9bac59f0b7d4dce38c8714a6e318c4427536f8cbe10c29b6c2a506794dae2859358a6d3033c24d536786fe0f2a1d9c59b0b2a0dbc94d836887530ea400d83b2a6cb21843968692a6c7033c0495361807e10f49afc37907554d7616c87bf05cd4d6e40a887ea6b314fc25584c8a6af1a942de5355901e21042de86a3096d4d4e25484f709914d4632d8722a61f196c987534f825e05a29a6c6b90ba201141bd83aaa69712a42645349883a4b629a3c5b700454d163e69117221d4d0e118910ca68316a4326533f8a821074299533d8a8604bc29a533b8b5a008a99cc81510e21b9299bc81109714cd63538304a6670a9419d533190d612e434c86e4885f120432d842ea65f16b42d58022a65b13b425b532b895614ca994c12f264f12bc29a5325863e1c52991d1b5068d4c860cc80b084a70b04129531f81d6051a98ec2310c9d4c6e37f86950dc94c663e382db23220c1298bd1ad0dc14c561188312904f) (q (ReplayFast.packedGroup 6 0x16f2410c6d30b3e208437154bd8b3e182437188691082218c37e85bca89b1774a2654bb8a9e05aaa5cc735009d52de3a2878103ad52d60a68090a96703848fa539ba73615da2c4c52f026516162c285890e2952c60a0813b1dd152be1a48577107a1f82a56d1b50dcd52ae21a90dd26b20eaaa54c2c10691056e0ad8714a94f196437f54a58a82112aa51c2051fe5528696c8132a93f050405b8078a93b15349a5549b805a04fc0784ef5805a02dc77a52b7848e01ea1b0c361256d1cbe39786e6a9331efc17651438dc6450c174549787a641faa4ac3dd20e5524e1eb83d307b242b2a48c1af03cd523e33081d1291b0bb4a45d2f50b891e36147878ca913157c86e548792864952a42c2431d01520e1028ffea9030f3431e547f8d360ba2a3ec8690f6e4952852d47d07ba0f7c852547da1360f8484f4e918b4e174273fce911cfd51ee29785668c031edc17645fd8c021acc2fe528b8a964d2a7c4c3d720ed3bd60a0928a9dc73b8c7c4813f1de93b8e0a0813b1dc54b2e22392caa8f3107432647278e4e0efaa3bc3a10c793916190833a88230dcc2084e3990d238de3db82e69c4b073c8d04e239c4638e4710813d1c6d388e7118e25027e3912711c1410276388aa3ac1d10cc21712945c079251603c2979c013000a4bcaa33c32128cd50163309404a8e71cd43f383b6a5f34be403c54718cda1c52a37c4b70cb24d6a93dc2d924f5404e16183489fc33f841079012a8db080c1028e8ea8d74ebca34d2f505cd3a461018e90a6fb0c9c9be54678a8604bc0b254658f6e0ba2a31ce510416394aa30c20d042a3ee27b6c5430e2938f67b68e3d041a3d72a2fc8b3221d517610482051fe1516e2d385fea8b3082482651fd8e761fb41e991fc8c97192432585f8a8af1c7c0fa513982e644e2a2ad137068d514e35c86bd038551462a1816aa89f06a4a26c29703e94976242925d100d512e88083caa89311cc1e54fc58b5e19527decfc504123ef2a23c2a304be0b3aa22c43d28870de4212452d8a5a04daa20d14703f1435e19090d6870f12c41c386bea87f02941bc80430045191632286bea87b13fc8628590a8770c9ca1cc13702cd50de0fd801d0161208643488410b7905164108144a86b0c7438a51078e36441aa19c6990d3625722cbc5490b2d50c632c84eb0c324d52a17c6a30b8550b642a8692a857059c0b2803b012550a63ff8846a6bf1744022935ea84f16a4115864ea84b198c03a942390c21ff42195357a22e210c9ab82e8a307460c4285421864e19bc046827ea83f0e341cf8022a83b19840e682bd04ad506e01f8096a83301c40379296a82f07148e4c6c9239150564218856a82707bc813497992f2184446854118c4a2352a07c5a7281b0f142ff540b838a50263648723222e0b9a964d2c900a5501e8238f2b0482414aa02c1cd0b89500e23f868aa1a7167c36290d2a80314149fb53ff803a07e29fad39b0ae94fae28093f6a7cb205425b53e380e201bc330928d11594f862a7844a9ea319ec32a4f419ea23d0409e8ec6a7bb21a43db910ea7b705e40a153d9872a12729a9c2e90f7e21cc372533980d601bc13f82790cda23ba998c5bf25eb20dc3dd525585b20ba2929c06b00da153407a81689e870c94035806d1e8547d62a29352a3973d2c09e8ebe9e37090c11f8f1aa39343e48d0511b90d244563db91a09f531b547d1c6c3235a3d4a7c3c4f70b353d4e31286e29e8715240cd81669e7718142e84ef38d8613b443f8723102a4cc2770c6f90dfd25ae30d85be92c7128c25c495f80e201b429f88a092bb12e449cc2e911671efc40b48a1895614e2414c017101b00740ee46a98c362342122c0ab0d52091441488b3067e20349f388af00d601b44508f9f01f64f72406c2f9101a22ba459c829048a1aa4055833712722034459494185a609e22f1c5e30d7d24e64c080ad015601c4037850927ee1c0c48b480d820a03fc4064829927220a4122895d128214244c0495d8e3226024a0c24512812566430872d0d15216642c88609283260449ec2f927ed247e43088370b7920a64148922848b0914387891980de02b40558071122f4a64328490184fe23fe05580a505a523de22b92f491df005c00e81e291b32454371468f90c21cb434748a98df6212a450c06b00da4f6a44ed3dd1f3d2036035806d06630cc445442458d5222cc49c824502020434406810712310916122880d91fe25ba198d3e11ea604fc7794245848a4d2c354893901560cc419b8923101a20a61968946901b2034092806b00da3d0c7708141123e251a406c6d505be1b0c37d807100de228444e84a3065a0bcc3e188631096167432b8652866309149a586a912720cc438d81a10b3616542a988b3024a2034414896691534f8c7c34829824a1b0c37d84a309de14844148951091a257444bc65b10fd0cc612286a912720cc49a58105112e23dc082934b27d613b44b34897912e22a445084ed11b20cac4ac48d98daa0b7c48b4331848a4d2c35489390662225c4a0812510190cc61a0934b00d601b44778109127a049440688d912be240427780eb1d7638dc8e48f3b004e02d4028833123e9236609286d5269623644b349438f7e4f92406c06b00da20347a448d989da4ce446c493d9152228425184ed218223ee434880f096d23be477832b11ee23ec48cc12500d6) (ReplayFast.packedGroup 6 0x57e60c195f7abde0522afac6710d19533601182e1299957ce12382ecaac712a4ab155f1851a1eaaa95d52b0d2a1a849a94e37a19e21a43528e36a8d31a6ca3455ef8d921db43b991170dfe1a8417455ed83a2073c524556389f6558aaf5c1d1039e293aa95c6c32a5557a63619310abcf11f42b955e5a042082474b4a938c3a2a4a98bc6c3262d578e35d8312a34f469c37255e1a6b2577e1bc95dd80860eb2aedc1cb15a954aeac287230d3654aaaecc1cb15a1575e36e94cca6bb1b249ae55d58d92212aae9c1d12b7d1cae39586e2aba3198442553e5839e49ea423d3e5108d29060e881cf148157361c295ccab9f064c0b54ef381d63bcaae6c50909cd57263df95c8ab97128c9f655c98d360b9aae3c4ed18155716065808eab871aac35685f8ab8304cc19e8316ab7f072c5604939927212f2adec1cf14a1467e2cf86d3233d56ee3698b60a67717441d2933aa2830cac8a055b9a5ea0bb2adbc509110114c629886bea7db1b1c9f64e399c724302ad4c321025e56a29edc77127b556d636e83c509cd5636369958cab6700f404b55b189da5612ad7c1d12b5b0b6417354ff8a860c84a7f5499a9321bfaad5d5a719ed56a629a86af0e294d769ae86feab4f13b4ad2c0eb2ab1568e01e8090ab430b64ac8559f830647daacec2b104f5566e27689d4ab3313b4aac559788c61642aacd4332ab1565635384baab27033c0485591838a0b9aac7c0730505563630486e2ab171ef43df88150dfe1a7c25d55898cbe2082ac3c0eb2a1212eaac2c6c926214d6e9ad84bcab0700e4206558182664432abfd0fb0b7d38e616c8e38aafb169cabdc6dd0d7d55e688782e905b22f3a2bac07106f2008a24fc575093e1b82890d1210a494d5e9ab8722aaef0c8c9b955758d861b145dd5573824a4c4aab8c1232625553e32c954eaadf0b64175448f891e02c2ab6c179068d55ae36587170e2955a62588022a39f473c372532d90d2203c99655678dba139aab2c6dd0c05558e36d84e6aac31bec486c6c91219435686a9308aabf07040d985d0aabb1ae435984e6aab7188c37055598dca542e43487b7101e542aaabc0d90939555671c86e6aaa7185c3465551891a1642aa7c6172359553643486e6a8ff212c3918869222e51fc371553f8c56169ca9f554b83060522aa4c59f0c0e196448f5125a24a12eaa88d5110971551e07582ecaa8b4d6c25d554390aa1a2aaa0c6db0a0a139aa9fc6d90bf154e688b82ec8c031804434487b81d654e2429c87b10a554f6a8884baaa774d544345539830654de92a937fa6fe0d228dac349236a1b8aa9ac01b03c554ce27684bca34b1b648d2553185920a0a9b9c6cb26e554be989912d234151f6a3e90c0aa5b4c8c860552ba22e0ba2a94c6c30d8e2e9aa93d11724a954960228282aa4713ac2768a0aaa4313ac2768ca6aa3f0b0c9b2551d8db61afaa8dc29b05a5546643486e0aa2f1b7431d551581d6544e25e951191660bb2a87c4830d2554360c181429af70fbc30186349af335e42b585711af5542e25c95098d4e0ba298cc6fb263146b68d686e69c2f1b545b24d799af215bc70b550789d613b45c8546b83064e6aa30c60728d54976060925ca8771524a1d52f788ae4bda96ec0b725b94a0605c9280a50f030494350b9818242e2753c6fb1d4d20863048820a3fb03048fe4fbda8c23ef2a09c61328254efe02493beaa0b02f40c4476f8cc61dba9dec45327794bc606092f0910b0304442496b8cb225aaa64c6692991526e06f949aa56f00bc95b53c588be4f12a80c0db276953ae14f9202a5db00b4976422185220882441c027110553462a19500a98f14fca75549f808a5342a13c02d293d4fae3349426a75f181c9d753cb819e4f2a994c54326514966067925890db02d443646f78e2e1bda9a0c6652681179e2f394c6a7cf1c5c9f542f985f24f9a868c2a321a1540e2ee9456aa0304bc29b54ff825e53f629a86bd063153ee0328067262553d623a8801854e02c23d1c4810ae510c648386570f4619a4332806900c610c440087a929e953e637c896ca9ef1b2437d8860a9eb018c03388eb29de25daa79c50329e306842ca54ef83a20952a76c6690cca239aa75c12f299d1e8e3d1866b12b51e8e4bb87a30cd253aa3d1c65700ce018c0e882550f46445c3d486c905ce1a8437f54eb8cce23824b5c1cf12d553a607d8594a9cf0a740ff53a190821e428ffd1ff000200349d054e5895e04caa71c1b103f9538632c85bca9bf16a433285d0a9bb1a4c9d286e6a9b702fca2b47ad847e1eb2a2bd2f328ad52c602080f8a7bf52c49ef8f8ca9b3151426454d781b6035c2c954d38c32534a852c6190c1e188c67e4aad8c1a1894556487ba14a21eaa49c0d305a5214e8528eb310a63ada852d49321495356a698ca70c4a2aaaa69c6270c462b62655c6070c32185c6554ca5994e18346525249804e4922971c0c925c5534612c85cd03c306cc0f054cf895614d2a66c6bf23de528e2d9802284cb17aca2442618b9a01140f0863d04c2099437585850e2a10fc24a5249816a49227f0cfe10412528aa3dc46d28f5267e33385b5083619324c1c983299a267c0e789aca99b072c0e689c29307260c4cb81d11309532e36e85f8a99308c413d54c78d661ab435c9147053a07eaa62c77f0f0d530e01f808ea983461c1db54bf8cbe)))) (q (q (ReplayFast.packedGroup 6 0x57cc1a455d18d8a57429adc6c726b54fa636293e8ae4f0b2416380b0ae4b140437857238586436ab90c0eb221d5c7e28b86f2ae3b010c1d5571b81b2466a88cd119221d536628694d8a6474c8c37157198542480aa78c50d29e15c5e12c8351062d54c60409530a1a3193c8688602ae2b5bcc167571380da01c429c57118106112a84bc32101560cf484b570f8192024ab86c11b02d55c1e2a197068b5717442d583aaae171d8c39b5709864a066c9735707a5c202c25ffc463092d2f8e5f18bfeae0b16b40ec85d097cf2f9c6495703a036081474955079d324004a83820520455c062af96ff029e1652b7fc55f264d5bf652c84f114c15bee25495d6adf308fc1a250458abe165281ec6f90df6314a7f6c06d00de0c6278fc70702d53c56822905104823ca2780cf01207a3c7c1218ff69e033c0411f82471e293c0678082411fd95bde1968b64adeb48e429b42cb815e0b2ab79c29b0542193ab69c5a92da55bc68258f23048e3feab69c5d1008a5b4ab77c2bd04390b2e05482caa54706d49514c31986230d42778c46986313b4618561f870a109282dc5a920b52f8eb0f84f117c51ee63dc82e6addb3a648288209204554a63649528add705340a88120add33e741a18f8cadcf11c41e54be798be0cb460d4be397c62f942768be6adcb198c55d56e380564bc2b70c02900a15b7e53f8a91065a2a8ab54c1cb2a5d5176b548e6528ba3f7ab6ec1cb042d30c62788c30adb7072c8d056d9958e45fc56756d787a20f7c74a56d5964613b458f56d38b52194c8e885d0a6231b0cb0c9310a48f00fc9234b25964a2d0c2758b38ad970bec09056c1895e5ad2b54d6cb2d81416eb54864ea057119c24b4ea5a0b63a94104902aada30aac0fd56cf88fa15dab66d0232002081474c56cb841e080c73a56c59d36414c104902698c7318cb6256c9989a46845d456c7811a4f82a83ce9924923ca298cc6c926312ffea838bfe97232e446348c7b09d6321a5c8cb9109de13b463256c5995e33842758cfaad8741ac82883431f955b06807945d1d0d5afe17191eea3ff012c8ff56bd9802313485e8c7cad771524ab556b98cb630eab5bc19101615a96b52900f041a3a1ab5ac5430a652f3616d82d917995ace16d84ed2aa95aae1618a68ad5319a4b5496aaad6302040b3543ba64202c4040943aad5f13bc5d456ad8cb64d92b55c327050209ec0409216ad5319a42d4865303b2076c2ba56a7865a49eab52c20b042a39d2b51c65b17415a8632d8fa2a9fb0c9c2d486690462193ca7e96a1025e476c18b56a18b5219a4118864f0ca611bca2185a90cd208c43298071064e02341d2841b05025a660ec8022a9fb16a433482310c9e194c03894fd2d3208c42d486690ca65a7e327969d88de510ab4cc2310b5219a4329864f08de5a54b4c8071074a106cb0854fdad2a0c9c097854329fa43cc18b569b8cd21524883569980e20c9c1899697866a02c2b4ac32701020b2413f5125a24a1482172c2e509755a4e36e85faa917522c1735691825e14e2b47c24724915a36053833cad17586437056898a921c5c28081950b355a1e31786f0a43f123490f56858922122405856838a9a1322b40c4ed19b9528e16c958509d259ac2645469a8d216fa2d8c5b1294559fe0978314aa9f1b14aa7567d864204bc9b648438e46210c88b82e70d4a170ab3dc4f9269559e636290daacef1aeca655675a2464eb2b39c21f216d59c6304861f15a559be0709664a9770224a5d566d90864ebab35c0e1225556f60e895bcacd3048c0b25667a5ea25aab32c4fb2695598e317884eab7b56f457b565f8586597ab30c5050de9597e30d868cacbb212c3ed94a88a230b0c241885e81eb03d428884c8acb71ea4424485f90be1a4ab2bd65706895056a0a8692aa8750c4aa1448f81fe04140b24487890e123a450c54d025e2282b2cc2ab2881595e39687deacab0b0415f8a98aca70afc3465651894255eab27c4810c4a593615f94dcac970b0442c564985821a3ab23c83d10b959160e58acea6db0c649b68314962b0b043464a49962a0b0c524564389da4fd2b20c481107558feb16963d807e05a2b1dc86f108a177ab1cc5a72c69503636e940cac6f0b648955635878a532ab19c8692c63203c8bf483b90761b92b17d12f175158b60b281690196024ab15c01900420eaab14c69927d95536278954cac4f4c6c3df82e70d421a6c98856258d420b9a395c2c10e55588e32e9316ac431b543698bfc98c7318c66b84f11939094615f8250aa0f303c2758be698c713b42778ca291f723ec3734b9198c631da5c5cb8b17222ed42758ba697175884a8384f1171558865c784ef1745318e2788c62ac3f2fe42778be491e701ac03880a5015a23ca84bc06d212d587659d82bf158d586eb0883128467070c11980b0ac331b543698c18ac2f12042418b88ac2b12043455517aa2e1afa8d6c6c32359425e18a831700de58427e9c06d00de0c5a7e7cfcf212e15c47e94fcf8ada15ac7e756139fa242542b79098ac230b84011560f80da01ac0b4512b8d9244aa98dc8732635583618986470d7d582e36682e10b5a1afab04c6230dcd581e070952aaa13542429056058c561bd2ae7c0f52b9d580e16b82e6ac031b3433590d68a33146487755ff839656b2ac2c6d52b09572e37c95caabfb212cafdc7db0691) (q (ReplayFast.packedGroup 6 0x40667f3820f20315e8602380bf050e488a756c34305163ab2bcfc021003a0064190961aaf3b39a410787aeaf2f1b3c29f8714af23050401680b700ee198ca13570f80665c3a9b1c03d26c55e0e07f934aae5b010c8fa45318a620c62a5bc6d51ea533f63348231062e0c4c35d85890ca52b76a5b8add19f95ca61238013000e1e1c3bf81d70cb2168448f571b80de0a9cb8d55038e1a1c2c0b254b7828233f276dc14102763b6aa44d0650bb2406aa42c45f2a054ffe05a80529f0b05bc06287569eab1b5c0f797288e6742f419687329e9b3d3480190530406409a7a6cf4d0422081c8074f4d9fe2082c7ef4d618b2203642ca4d338d8e212a698cd331ac205046984d33827e04ec6994f3f9e7e3b2a778cef11d813d26944867a9e8b3b447a4813d1eb13cfe7aa813d1e893bc679f813d1e9933f6778813b1dbd2b7609f8f8495af2b5c67e8ad90c0e2b729f1cad914ce074452753c7839607345dd52abae5a1a4a56bc6250c2e183456b4cfd8c36184467e5293816e0504a139293031d44460178247296e4ada786d3ff016139c61048f0c9cd300acbcb48ad842a015a451c02b00a11ec63bd87b09127007c1d6488f804e01da37bd0f725f51a3e33c82350c9d0d2e2a2871b02f247d426285950b360d2c05b9783068215a40c787790eee461c39c881b0e8603fca4492d90e361514262859b0b2a11e426080430ad21bdc1b48365064a0c8c15888ad0ce20a8490d88a31126223c37c86c927c61a3a456c36506d20c8c18e80db064a138423386cf09c60914b5f91f9004643dc7348499084e0e8403c8983004e22b2734c4b5079a0e6cbc484f3130639b237bc71b0a8a13142ca84e10982010c03986cf0dee0c8c18e834d09c64444122833f055a0aa4b5f802321ee39a4013804f1fc25e2403b83d71e0139a673888ad915a39a2738c02f246a521403b48ad9cbe39c49e38e668def1c6c2a284c50b36165423386cf0e2a0dbc220829f24364aac7a183cd07360fec37b9789115a22bc30b8e9aa8ef0c940b34fb3a79a08ea7d0c46d0a5e510a7c3c51b1c9b11b4a21434b869647d2724c51b02650d2e7268e49079a3e1c0bc871b0a8a1b3c262859508ce3ecc1a5831d22ad0d2e2a2871b1c925e0c09c813d1c9a05e42628595026251dc1a584e11f42391abb5c5cd2ed144469e691109f4304f4bb583d71f411ebe3d782c4a8ef151438d8179098a16543678f871c920f34726846722ae3ece1a697909c9b39241e68f87027a04e4bc181790e3615147d9836906ca0c748fa84c50b2a119c09893e728ee39342708fa0a8ef036ca3b8498af370a2c8af4fb381fe47d2726cfb307ae0f547264fb39c960f647d95797841e013abc8c71508824aaabc7c77b0319392672487110e3605e48fa978f22ad5e36bc6873aaf1f15a405b978323ea13147c38e490e22151438d81790b2a119c09e80db2f225e2439d97972f1d5e6610685d928ad5e3e07f978f1f4d5e5e03680ff06d25e5614f80b0af23151438d81790b2a119c06d9791053e0d44723979380da02c2bc8c17901fe0da2bc7c4b52f1b20742794e498e36151405b91f5098a1b3ca1a8569096a3924bc4873b103a03fc279976b82725daa724c71b0a8a02dcbc1813d23ea131409c86cf286a04c438a83410ad212d47258e4902de06343bc881b09e55e2e1b9845707713926724834b1c8d5e260138050ae635cc40c64f8782f21c6c2a28f86af0f0b7c1815785835608fc3cc47979d8a3afc3cb8ec2ad7f0084b5f578382f21c6c2a2850d2f03437c2cd577f827a00bc03c577d8e2e166a93cc0c524f1584e7e79612aef7169c31585d0aef306e415181f899b333cc66c84ed19f95dde006801303cd5dd615091ed0b1d4a561e79294aee7118422a8572ae931994ba4577180920bd2bb7c41d25fd5db615581feab2f1584acb8532aed704f40988fa6a8d35ce44d24e379c6e1a5ca344e379c6e1b8a0f2c04524520792bb4c04503c95c1638b9704acc31b6cb30576788da1092bb2c55702561d8c4175763884614cabb0c0450ae94da621c93688a271c5c28986f0a24f449c290575f8bba175c83b54db8512536abaed2ef08ca139a8bdc06d01b245ea0adc15d02b55d6e33782cca3c7011c8f15759a28e07f2babc5f125795d5601480df027602f4095970b00a15d4e03782a301615d4622b8373076d5d3e06f816d0255070611d81c10c995d362b681712a090d3e1ac834f0e295d2e06784630872024400d8424ae9316a4327573bae761f6aa67c53f299d550e24186592a855cce0b79732ae8f02fc0295745839e5182ba1c5af2639460e32d9182ae8304bc35e8314ae7f0cb4b9b573d88be06a487a573b8f965cdab9cc0eb24a95cde16d8302ae6b0b7c1785733817a061cb98d19500a15cbe2a69112a34f05e427691a6ae5b4e94371572b9cea177474a53f9a7f21b82b94c2df065a0bc298ac31f26295c9698e82312bc54c76334931ca3fb11448fe57058db65c92b48c5432d2103d62a680f4a9930c7ca6452b781724adaa80c3ef2a014bb605b92ecadff14f4b7f55f38cda5c12abac6c92ae909861fd82608fb31b0c3ec54bd8d8a52f289cc16d22714dde38d9376a58b033c96250f58bba43d4a26478b8f161cec027800503e94f4612595f2a6ff4dfc887424b8dfa092c9e895faabe7212c39187db222e) (ReplayFast.packedGroup 6 0x2aac36586cf17160f9c6bc8b5d176a1b543668bb1076a329c09082fb0e1a1c04be283c3078a5c9c5d9836b03de167c19585e1109a0bba6bcc4e11af1336e36686cf11b34df404383c10761123ebc684e901c25fc40908aab0e161c3436580eb01da0bec1a088d902d6540c2478cdb24264df40438d8986821b3438686cf0e120ec41d48021079a078c6c483512f7d484e36686cf03be343c6b48d97017a491c01f8d8f24a215c46c5818f0ef647f266dc4e92a061c34385816b194e1b2c09082fb0d9a1ab435587010d5e5ccc1b597f92bb213b466d95ed09ce5fbc90991fb0542559431a924708195fbe35687092fdd57b627095ecaff31c2c35586b10e1a1abcb93825d062604dc2b2853308d6139ab99c1c50d960bec27486ab0e1a1c2435783512e66139caf697bfa60e09eaaf6c6cd2bb213b46bc83e719b55766af695d916815cce3568709260e51ec329559b840a5212247cca70d960bec38587010b36165424780cf0ac64dee2af9697026d2366acd84e901c25fc465386cb02420becbc680eb15561c2c38088d92e6613bc9bd8595091e13841a897c714194dee07597bf26f6073cbe2573381d61b2cb9997d6af7f1b2c2b484ed26f65cce0e7899a91b31b2c07588d909da28f246cc2d901d613a407081212f7e1b54b9988d9132a0bcc195848eaf7f1b2c51e573389d2038416c86cb02420bec1a08ca701da03ac36686ad0d561c3438086af09de1b5446c82f305ea0cac0f481ef06d6123c6c48a2d140a077ca14c3c52aca5efcb9353ab8cb24eaa8ecc70b0e0247622e2c65f086650a42e2559baf1a5fc455586cb01c213a409082fb068203b4075870b0d9a1c3438086cf2ffa0dacc00848f17c6566c53b8c0b079a5cca247c7010e1a1b2c17d836b194e1c2c36686ad0d62166c2ca80db0ac6157c90d9727240a47e415097b906265fe409b848f1305600638586cd0e1a1b2c2b484eb09da566c53e8c152e6705ac0e78d8904da077a6c4cd0f1ad25ccc6c457fd8d965ff42768c1aafff1a9417357fd81c213a409080eb0d960bec1a88341194e03b438587011822165427097c72fea35f46938dfd017a0f5c0289195031d5f1e380870b0b2a166c23383cd2f765f1c87982851af60aa46be8d271bfa36bc70f8dcf017a0824a42485b839e216aacdd59b13b55e36bc686cf18015e363678ba92f1a1b2c3678ce0af1b0b6427480e12fe2329c365812105f62aacbc686ad0d561c3438087090d5e1b54371886910ce1edc3e082f306560dacad684e72ba65c9cbf7c46d08ea1932ae9d5d30d9a1b3cbf78a44aff71b343658634aba71b3436795d2aff31b34365972703be18d46cb578daf1a2aac36784e12ff2335a426c73110995fe636686cb1af25fe4bfb8d7caff335e436686cb0ada3874bfbc3ef0c795e3627487010e1616542b486cd0d961384bfb863d2fe22aac6be8d271bfa00a405e83d72f1a0142bfbc4e901c25fc465386cb02420bec380870b0b2a13842cd84670ad22aac1e697bb2f8e13cc40e873b1af635f46938029287b02f40284d7b8d9a1ab438687010d9618d46bd836b23f20a84ab24d7b8d9a1ab435586cb287a0aa46bd57f195565fc420197f4940b1b2c3678b8b01d6548c51784ef14095fd636686cb0c795fce3f38818afe304246f457ef839e2cdabf6c1cd15d55fae0e797e98cb2171442487bf2c4a43fabf3c70b0d561c0435784e707ce1642bf2d2112ea110e621c80cf08c61262a8cc6612a310666be381992f915f8e0cd8594af931c2c38097c9016150f6385870121e60ab4a1e57e1808a5f2abefc2970512374abeec1a919370a240fa4a05993603ac5024e0da42201526bcc4e91af235d42b685711c195f6e21e83b0af831034be097d988864bf29bdc6cd0d964dec51a52f981765d4421492f8afaf1b343658bbb01d628d2beac3eb1a4d5f4e32c97d18b3e247abe7c3eb1bd1548636a932299eb1aac357975d0161336e36586cf17161b3459281d119b6548467a57cd80724912be5c6cd0d9e4912be4c56328795f1e3858701218a166a9bdc6cd0d9e28642768a2a994f1ac43868fed04892b1632f9422955713a45628ca72f8e13bc5558ac50d9a1b2cbe480eb26f55f263668617132d5f1653080eb13292aae55580e10e161c34b0786050d9a1b2cbe28ad695571b3430b8aaaaf8f329c36686cb15ae1b2c2748ac514ce03ac4cd88d10c0a1b34be294d3155d5f16070870b0d5a1aac38686af078a5f142734ca78c36329abdfc47509cd484e385870d2425329e36686cb29a613a4562860501c21c2c36686ad0d561c3436586af0c4a2eec653897501d628d4bdf84e72f7a5f162fc85ff08ea0aac78697c12f875adc0b557c1819e032420657bf878a5ef636686cb15ad2b1636686cb0d9e2b1430d862519b52b1636686cb0d9e2b0430b8ac4af771c2c3808493033e166abdcd6932aca0f1431e57b78cd25b762d7864ea35746acb6e560d86224b7cb0657b5865a42f41a2821f2b395ece19686fb21b55ec61549440a5ff04c497f551983a238da9aad3552a314436116910caf5f19c43485271803249c2bd6c03b012d5eae021934aaf53073c71b57a78df21c8abd2c66d0ba15c6623a9718a82b50542e257a3883a5342b9ac47508da4ba280cc4af2c3d39fe0f797349cdf406473f8e6ea033406410482051ff1))) (q (ReplayFast.packedGroup 6 0x3c12737cf211ce238d2721d6a52d8938f67de94631cb926ae19889aa8d53159c35480b09c7738f471d8e4304123d8a71dd0d9041638ea72fce6f1ce6540c72f8e6f1ce6540c73156f5980231341968c7cacb7295c5208a9cabdb1b6c27d86f09ce739bc1088213040e39ca72fc20b1cbd095633182548a4f1bec61c443b8876149c72655d9875e574e0109768ab83006401083aeab2b03acaca912aaaf7060c8a25411895255ea289d4110a25566e191806d2e2e0912ac4c4810aed4f7e075912aa7530b04399511fa182447c85e4f45a7be3d127e2c657283124c616086f491a31be437d89308deb1b0cafe45138a262342354c0ad00e201b4b7a45138d5202ac00f801700de00743028fc52896141442787070e32144c9d486db0de93f16ac486050db21bd6284912f0de21bd438287071f8a583aac4c2f90db202ac038806f00da181428486f10e0a1c1c3ce93a9ab8209128e5c06b00de1c0c3838280a1b3083410a8f5c9f8b01ac00b806d01f204440b34f83863a3fb24bcc6692831253633790d891a325e435483c5129a189c4684f7f80e201bc7e249758cb238dc4ba4f4f8cba4ea27a5c07508653bbe7a78eef027e3e0a79ed1cb1e793bae7758f7f027e3d2aa81c20d042a084c7ee52898df6060cafe4f978e8a3cfe8c397509e1f19ac1cb88f29ddb04fc7764ee39f2e3c3c09e8fbe9c571edcad64e279dc63cfa466ce2b119a389c11f8e2c919b09041218e628d5338dc35480ad0156029478695030c0a4a244664513815a01c403686db0a261bc438296f4aaa714f429c55038db22336466897c9ea302b4055807100de3d42a4dc13d031152062e983bea75713141d7533b80de01b41228317021a1c1c37852ff80de01b47304e8180de01b418f83169cc30c7418b46a98d5225d2715ce2b1cc2091c74048cd8c0e1844466453b895e14ea949c66b267549f69b392c30895488601082e2a42712cc97f51d98c3e5ea28ebc31f004608b4b0d4e3780de01c49464de784620c7ca648ddb850235ee06680909af30c4435f4d7585ba038c17448598d86183442c45e7a176179c3274d6b8d9a1b3c9288dc09acb1c2c38092209ac71964aa948d99a4e23647084d3b8cc2095cb2d85c299eb0ab43274cdb88de498a5dad1c710d928161e98a049557154c99f4a05afc237f246cc3d31bf92136bbc97b88f5f197c71b447b818202fc6e241f7835208140fb43678d9a1b2c31e8de885df0bbc55581051bd2336c17781050206345401483671bbe030402887350fce2aac46c436785de21340c98aab020a37a423d836707f628121b3c2ef109a067408281031a2a00a427486cd0d9e329c67a836703be3614ae98a5d2fda2e921b3c28506821c34380823d058e0d9c6de82a9017e368c02882090f5d213665382ef020a040c68a8029155637a423d884d03222ed266dc6cd0d9652025dac6cd0d9652046f48bb51bbe030402887350fce23666f486cd0d96236431e4bb589d233d41fd91d6909b0bbc08281031a2a00a45558de908f61b3436581a50166032c06c8d3b1bbe0f7402887350e6e1cec3f3915b103a213450288d9af9e376422883bd0ba618d2426c2ef020a040c68a83dd293613cc6b1856b0266379c29784e11bb65d446ec45e1946e073c4ce448f8daa250cad6447b85de040c08281a11a2a13a40ca819f1556329c6f486b10e1a5fd41e697cf2f925f9c1fd8dd9050a157c6ef8451026603048ff8d6326da05cc19c8dd485df2aac27480e10e161b3438086cb0d9e5fc409085e105de15a42ca82fb194e0d04270847b2fea35f41d4842723b24a4c6a5447b8e161c042cd859508ce0f34bdd90c5109a0a1414e8d7b054235f46938dfd1b5e387c05e959a85df5e3424785e11af21b2c3678b8b038a13a407097f102421aac38687010e121abc17d8ca705de0f9c27384672e4e0dac13d8283019e4e62177c0e10d965e3424785e11af21b3c5c5870b0d9a1c3423d82ef11b205aa23dd78d091e11ec3adc4ed176d11ee27486cb091e1b3c5c597f1081a0384653812105f65e342f08d79079a07145da8a6719b60814107875b0ae235b46b582c703fe174c23d475b8d960bec38687091aea37146d5875b06a25de46b297f9050111ee2b880c108f635cc4518d89a4220ef26bcc6cd0d9635e42768bbb14ce073457a4d798d9a29845d881cd15dd178624784e92fe22aac36686cb0d9e17840ef8d0f1ad2365c01480bd1af22e2c1e683eb07f601446c58d8f0e6a1cfc2b884510fce202c5da8bb1077a562494a4d798e161c042cd83fb2fe9178627480e12fe20484555870b0e021b2c17d8ca70bc2166c2ca84672e4e138436686cf109a5fd46cb8d31808a49f41d7484d8e021c34be3836a8bc313a407097f10d960484247978d0d9a1b3c5c585e1109a34c45da8bb116ba1b549d54d31827213a40708ca70d96048417d86ab0e1a1c0438486af09da139c6bc8d3102661594b93836b260e09fa6bcc13909d25f0466d86cb14ce04e4366803f07f635e46b4918d03c635b40d882091ad535e609c86ad0e1204ec2b88d651b1e16248e9865299b734342b883fb1a3d2136365884d138213b44e3484d8d960bec070870b0d9a1c34367816b2a064df40438d890052343c93e83b08bc31b2c24786cf17160384385870d05de336c0b542ef891e13a407097f12f1a) (q (ReplayFast.packedGroup 6 0x5efc761939f0f5a3af2926c0a7229a3afc05982012176069c9268ec2aea700ac059943d00a63af410780d71d89492e104984d249534be1bb86891daa1a0cbf08ed69a570f5c7658465257920d6015984d00a61cd48cb828d2712521476197531d811d9e41a80d51c4261e47628ed508d23b1cc2c8ec104120a24c2687670ba634ac76884050dde18f42e68ebf035207d48b487351cd134ae76a883501aa3884c3c8ec508d23b1c08298591d8208241448ebd309a19c423c8d2b1a5e616c02b873d0f66615c1a0834323b63b223b3c83508d21d9ac2cc0a70bda19ea41ac4691daa61fcc3c8ec505123b5441a8ec7020a3af4c26846930fa3b4420286ef093a18ec2bd85d30bd63b4c765985902e24c12c3eced51d8e61e4762883521be38840828ebd309a11a4c2d80570e761dec1fd987cb0af615c162587db09a11a424e88c10ad202c41568ec902de61ba41ac46930fa3b0410488351c4161fe760987d855617b4a1b585b87ae616c765587b86ee5f82c3cced508d234b406d82a107f61264c3b8ec701b64afc1b0866f059d61de24c8547093961d671080bd304e3af2c35c047217645347618ebf00ce0a440159174a90319c4154986b1d86520476597578be25d5c0fd586b88b642ec3f385d30be261ac765548185520dcc3f3919708b661d49c48ebf29024532c3ac45b06e61f9c762948129cd61ce09b8ebaa70f0f649c353c382e24f0ac38c56d30df0d0c0c6585988ba3b2c1f79858a54f036c953544b803a005c00f80710a263b3476a84571d9617ac1f7944ab00f14bc86e57778bba601c982d3052eee0efac36d1e71d9961ae1b983bea58f4b1c7635855841a015ac02c3d3300a3882903c2971dae11a49035825a6ce6094762985507d63b52c2ac46b0cfe6152c12c46b257a6092babc1bd03725d5c2358654b0d3115414c9188b0cf012476180670e6a20fc76397ef9d9205bcbf758538536614ac32c2092e8d618e24284270b0e610628d8556a54f0a848cd48358406082c75f90ed1da91d463a8817702e23b2475e981f254d1d4622f829300ce20d43a885dd30b91d46033829308be012cc258750906b012cc2587570fe261023f7c45108da4de476691e70fde20d4bbc8ec3052619d2c30cec3034e617e1498222a6f3174c9bc985da9ce3b029bcc5d30bba4de476b585b8bd64af2c25c0c1018a612ac2cc45d1d96118422c8ed71d9a0dfc13258578cba2562c2ac58f1dad614e12c92ceb0a310d424c584f8e6a015ac26c0c3017e612e75e98131c41612605f8e68b08f117c2308ecb09a23b4ac22c1b1271d52e612c82ce800b079c41f8005297160e628980b1053e60e2706c5d507b238341de58438182478ac20c5d323c960fe2368ed2b07b0aac13e583b8cfe3b3ac1cc6811d8960de1e690e0a59317b476a80a9014e02949648e2101aa60bcc0b8ecea59317d476585ed1daa02cc01583d90426014c39a919725924e2476252c981b63b3c964845108aa3b2c2fa8ed6a593036c767802b0ba64b249788ecaa593035c75e80b3008e019c2fa8ed7052620fc0b892c8b06b06ac147820503e960ce06d8ecf08a2114c9648ecaa2bb457402957bf9a5a11442298ecb2f7e3b4a926c287047e5e7492691c4b02305c475e810330223882c18c3f70be24e141e5582f81a602c2c16c3d307ae3b3c2bd8ed0b05705bc145883eb053019c1489188b04f0414763520785120a3c76292071d854e368f7938cb04b1a2476a5805879e6012c08d8111d8a031c107802b00a61cd43f398231dae11bcba88eccb0471a0c7625821837206c418f86690501607e1a88ec6b03b0fb402f581b8d063b3ac0cc35f1d8d605e3448ec4b02b0304029581382323b1ac08c3d3079e388408d8ed0b01f117c1de580da29e3afac05c3ed243152460339490b0131a0476a58078416080c1048ed51d7e388434190ed1d9d6016768811f1d8d600e063829704121d361e994848017175c005874ca5931384769400b8002002c9645801a1ea3b1abfed18707795fe676397f18212043471083d71da143d687a97eea7271a0c76b50f582da05c40b78ebb1da63b2426d84e31a5a43d4bd88ec0a5cb0bf48e250f589c24c1c7618ecb021238840868ed107ae136c271806d1a5a43d476b82ad21e60cfc18685990d7d43d687a93c5000e4b9287ac45f0bba06bc0338297009234b487a83b9041208148c387f11d8a3afc39f97f1231204140288ebd004a05b40b8816f1d763b4c764806d09c6136c1a890f7272647bc01157f1817a5fbe0828ebcafdb042476357e784da491a2f1c5e90bc55f861f582649e8332142768c7895bb2b747a057db83962ef2be7cc9118ba0cb460c57c9982e32341968c5aaf8f135426686beaf8b2c6c582832d161d5efe26c84df228d43068608c16af772d3c5a284ed16755ea62768b7f09da03ac4fc578d98f627f40758b84aed31bec89557339f7a34726acc0fd1ab2378ab8bc6cd0ea55b1600d83caaa07364c1778d4ea8c701141d848dd816a23729eac03b01f13ef601f86cd0d9e3ef286cc04301f13ef61bc97da8e9b0a5c106874c9ab30bbc6ac4f6385de3572739cd2305de342a738d0bb27aa0a02737c6cb05f637a2716c03f2f95081e1039003204e081474d42079c5a08341038e649c5b3f7c1098e749c5339bc7388e2d041638a2738c20d042a) (ReplayFast.packedGroup 6 0x50da0f3cec505ee3b5412f81e71d8217c4a7341e78e3e3b3c762874d03ce11542278ed71d9a0a8403880b083cf3b140f38ec3051e1c7c767984b2fda3884023875500ce1d5c3eb8ec704be04342708ed1277a3b4a3aacec71d8a4a74bf7474d83ce3b0c0d7828f2fda3884763871f1d9e612c762825f008e02bc22684731dae43d403387550f3e604a0f3d7ed1c42079c102982e83cf1c7c767984b1d8a097c9bc8ec70f1248143a6844d08d611cc75f8ecd1dae06a4034829721ea079a3c4cec70e3e3b3cc258ec504be4de417b8ed52fda38840238ec300ce0a3c3c6878922b222143f780b1089a43d43aa47ef80e21fbc46748859d86019cc2597ed1c42011c150829f1dae3b24bf798688fdf17942f586548e9b52e4762471f9d8a0bdc76a825f08ca1d34760871f240a3b0c0d783ef093a61dc3b38ed72a024de4166975b047a1fbc3c3917930bd1fbe16697ed1c4260d475f826b1d8e55ac17d474d853a17c4a1b471f85ee3b5412f846507de61dc38f950084bf0bdc76a825f0e9a1fbc1fd849930ee1c7e220871e8fdf1fbc17b8ed50e9a097c4428ecd1e1b0fecc2848859d960bdc3a687671dae117c12f93792fda38841b98885017a3af475d83b90fd245e416982cd053608f476181af30bd3aeebf68e21079a0f5c24e858b1da1221603482f70e9a1d9c76b82971d96117cbf68e21008e4b1c16982cd1d8e0a6c11e97ef1d861d540d7923a8e9b097c3a692051d851d3676593792fda3884767874d1d9a612c75d8ec1051e60044424ebb84be0a7478647efa3723b023a6cecb1d9e1144bf68e2107a6612c12f9379008e1d349028ec305a63b1c14f8ec92fde5ff4c14474d84be01c48fc8ec11d961d3476b8751854202c23a6c4512fda38841e9984b26f2011c14b874d040a3afc763835f06a23af4764816f29723b0cc339829230e47841dc425f9d9602bc12f82d323e211349bc82f72fda38843f78ec130323af405e91811d9e1d4476b847508de3aec7698ecd230e01a49df981f1d911d46bf68e21052e1d341028ebf1d8e09641a88ec32fde1d444429810a3035fb471098191d7a02f422680af015a011c3b3921b08c6481c76b8ed31d9a05c403491808e9b5fb4710984b0e993aeebf68e210ece11bcc368ece8fdf47c4389870f08ef5de48d4828084bf02bc23b82cf089a02bcbf68e21008e08f43f7871105a6097c1378ec31d7e019c0d582051d823b1c87283511d7a05ac76480bd02de0a443aa91b10f3e60841108eba8fdf02bc169871f9a5a1fba23bd3791d965fb47108d2d298a3b3c23b92ad242e11bc76691e70fe21cfcb62802b1d7e09bc3f74477889a3b2cbf68e2126f25314767984b07a61c7c97980af1a5a3b5ca268ec108ee3b342368ed30ea23b0ca2382d30fdf0d847634477889a3b2c9bc97ed1c42531476783d330964bcc38f8ed7289a3b0420787ef08ed531617b9379089a02bc76a97ed1c421d9c95f84631dae0b3c7668323298a00ac75f83fb0b9a09bc9b9863ca98b08f495f98371d82531475f985310ca3b0aa62d44f298a5cf2c1bc373077e1fa48bc91b12ef26182b9ec373047a513c0d4973d0f0e075c1e691790b7218f4c2f957704be3b0ab62c3d330294de617b8ed526f2485c76b96c51d82177476585d3257a02bc1695379ad8a3b042e982f71daa4de495682cf1dae02bc2ee92bd1d954de617b8ed5306e4de41f58ecaa6f360dc1e682f72d8a3b04163983b1d9e612c11e97ed1c42177422893791dae6154761864904b23b3475f820530b300acc2bd7e500a56156769984b2fda38840238067051e06bcc0f8ec902ee48ec3aa583785ee5b1476082c730763b3c11e85d31daa5fb471086370b7260dc76585dd07a63b5c3c18ebf04b2163c237928c8f0708140d4802b302a075c3c1873cb06f0bdc76a85d30c6e4d9cc1b984708e63b5ac23c671268160dec1b80b0b077174c76a87671dae17747658465243a0fbcc1bc01f07955b162e994e685ef0bdc2e9985d05ee144c2eb85d91dae3b2c8aec2a104f907de0fb85fd8056457217bd7ed1c420bdc1068213307e3b0217bd6c51dae144c30297ed1c4260dc17b8ec10bfa60ec90280b11d8661d414f80670f1a3b243c491690e6a015cbf68e2107c23b442689847277e3b4a17bd8372d8a3b5c28997ed1c4247e41e48ecb07b20bdc76784631d9a0dcc9c387f10e7e46a475f802b00a90bdec2582f7307d60dec1b985c85ef5fb471083d90056113417b5837ad8a3b5cbf68e21052e60ec9028ec330ea1e348b48735306e3b2c22f9856b06f60dcbf680571c4160ee14b85132fda3884057844d30aa615c765921d3075615e1ec9456b0ab5fb4c3a56c58a260a840588513254e3b3cbf68e2108de3b342398ecb23ce1fc439f83df30965b1476080512fda3884015983fa3523afab62d7ed30aa38829c2c05f270a5b12c17cec51d7e52e614d94b8b0270b3c11e985eb02360fc766580588de0a84c174ebb82623aea8b3cecb1d820a24025984b089a1a0c76b846f08ea3b34769806906e660148b381711d7a604c71097510fe21cfc02b57e182e23af2bdfc2b11dae11bc76684751da660141b980690096612c22681b103723afc76182873022459a926d2d71da51eb6053914d1d7e1cf43d98735232e493476481050f5a05bc75e47ad8166029cc3582012176))))) (q (q (q (ReplayFast.packedGroup 6 0x595c3464ca58a8a166a4a5c07108da02c21ddc3bb1e423c0c11f8f16919f196467b48c1ada2193a443c5af0b5218ca442c66f093120d627e934a8fdf03aca2f84bc8f4b093c3d282e68f5b19c4ba4479fa1f257fa3cbc20f07c91e2e0e78ad48f1319a411886528ecf0e3c01185b704721d3620e92b28e4b19bcb63471f88a605dc41f455b855a02c2267c1411d591056192836a87770eec81f82431ff10eee12382411fdd0bde3828f1e855f031495d425f99563292113c03f0ae907c633d846f0ca507b6066825d276d079e20b866725d1049e21e93d2821b029c0fc401384b20b32005c56f0ab5001600580051d82539c36e810c800b001400580d71d7a049c76584e11da605c406d8ecf08a6135c76885712fda38841ee94d7002602cc02381e703e20f145548be5129607b20f8cad3181a25ec0f6c1eb107d079e002800b01ae3af406d8ecf024e3b2c26b8ed10ae21384a6b8ed3002602ccbf68e21008e174cc128ecd278607b40f88a76824f004c3f380050016035c75e80db1d9e02ccbf68e2107a611449e297511dae3b343248ec3051e47fc0b890f52499043600987e7000a002c06d8ecf014e5fb47108d2d29ce174ca2084dd1d9660cc8f24013801634b40098ec129ce1b740868ed1099e451c8d8410d800a5fb4710800b00263b0439a80db1d9e0f74ba9983e8027206439a80050016035c75e80db1d9e02ccbf68e21002608341028ed51d7e3b1c0868ed107ba15c4a1e84f3004a12d4a4f85cd1d8649441478ecb08a243d48ff4013800a002c06d8ecf01665fb4710926f1da2135c76583d300ad002e0058ecb09ae3b4476281271d820a24bf68e210412001405981e707ba0f847678ed5002634ac3bd85d30f15079e0058ecb2fda388476281271d82492c3bc80131a5e3b3a009c00b1d96138476984d71da23b1400280b301b23af40b8856d031a0d041a1968d1d91002e76281271d820a24bf68e210412079c39a87e722d2002c113872503ea004c1dd4227afda0014c1380dc8017079c39a8ec5024e3b0414497ed1c420f4c1eb8ecf1da21c94269800b1da5079ebf68e211d8a049c7608209000a02ccbfc8056824f00140538d2d024e3b2c26e84e52881049e76280050166029cbf68e21024e1cd4734980c824f3b1400280b3014e5fb471087e71d8e5fc48a797511d7e3b341078e690f5a174c1de845f1dae4b243248ec2801711743f3800501665fb47108047077a0efc1e9800d273e5f8441f4005800a3b3c17b8ecb1a5e079a002c71f05ee3b2c0f3825f1d820a24bf68e210412613423280050ece144c05882a71d86002c90494908017001417b8ecb08ca1d9c28980b1055a1d32002c2f71d9648240058ecd05ee3b2c23282af000a1d349cc8ec304be3b040d7871f03ce0a24bf68e2104121e343c391790fee089c17e8499084e105428d812730e500160058ecd00d2001417b92091d95001638f81e704be3b0414497ed1c420824c26804700091d363c48ec8855f3b5c17b8ecb03ce0fbcc04400b9dae1c7c17b8ecb03ce097c76082892fda3884104984d0e9a3b241579367079a0fbc76a800b0f1313840bb8ed2855f0bdc76583c504be0bdc765917d03ce0ac476b874d055e0dfc03884651a5a441426e93cd004600943a68ec905ee3b2c38f81e7309a097c760828909c23b4c0bb97ed1c4208243abc04711a645d23a6c2f71d961194c1c8f0d1da91c7e05082f71d965fb471081e704be3b04c2684d709c23b44769845308c23b3c76b876728960f84906924b1d921de4763810530e23af217bc71f04be3b0417b8ecf0e4a079c14497ed1c420824c26945707ae3b443a684d3020e5f84769475588c63c32392c5dd0e491d363a6871f88ae1174766871f1da51d3617b8ecf03ce097c76082892fda3884104984d260a5ddc392c5d90ece3b5a38fc2f71d9e119cbf68e2122fa1c7c1e6982d086a125a38fc2f71d9e079c12f8ec105125fb47108209309a521476b8767054e1764761878d0f1e45a43f887350776001cc3242f7876a079c12f8ec12fda3884104980322ce3b5c17b8ec300de200217bc25f1d82019c22897ed1c420f4c0f3828904126134023926d03ce6134c00425f83ce097c1558ed73036097c0f382f705563b5c34083fb1da90e0e015820f00a61cd48cb938885ef097c1558ed703ce602412f82a305560bdc76585f125864d9c1c1865485ef097c15182ab1dae0aa476480af03ce613415897ed1c420bdcc228ebf0f2e20d41a18ebb1d790bdebf68e21041e611475f425f83ce5fb4710825f1d9e45f4766871f1d960bdc107980c8e3f097c76784650162007c2898ed50be20fbc96142f784be3b3c0f397ed1c420bdc76984670162144c3b38ed70e3e0f3441a8ebf1efe453238fc4672fda388424e982d11810bde12f8ecf03ce5fb471082f707b20f5c3b38ed11dae1c7c0b881071d791c7e146837308ae01a4c2697ed1c42011c8c49187077e0a34c2697ed1c42011c98187350ba645347348ebe85ef115c034825f1d9e079cc2697ed1c420bdc76a87671dae0a3438f872523c6174c015914d1d7d1c7ebf68e2102ee3b24a40984e85ef079cc2697ed1c42144c05884691dae17541469801110d097e0f382b104be605c76a425f83ce097c2f6939284bf097c76581e70562608c0fd97bf286d097ebab85f108e6) (q (ReplayFast.packedGroup 6 0x27e2ae6c6c90df656dcae691c90f8e1f044ff85e1133a277431595fb9eaa28eaae6c2db0d921bec9ef86ff22561f8c9268f8f9f1e5bd41a34e83863e0c9c74155b9a0d2412c3419070921b03ac486425b8e22096c2c78650a4df56a45de519d997e2854ad38cb8a0830b0c24193aa9fd32ec44e1818317013efe30b8ada9f1f335c0c18a1e9dc703ac5184e47a23249ba617c9ef189a569c62f4003863e0c8c193865b000612bc7238c7480070c7c193865b000630bc741c4af1c8d39961f585d09cab04c4b7f4e4782625dba717c55f2b9930be65c8a151742310c5fa80eb05b20cb417487b50f6e46443ed973f068e048c0c196ff197d000e3898327063e000c20e8ec88007000c3bfc65b0cb2330a001c65b095e1c4c28d8327063e1c342dc839b07260e8427e88352bf63b240d381d92be657342c495b9045e5d24c3d84e301f603f48a3831f06460ce4193823d142a4104001877f2001000e096823d000651741388c2f0e82465c1118ee2985f30bc72a8e472b1638ba617c20510da3c1a3bfcffd1fd239947c783d705fe30ba096c29505224032001c77f000600ac72a8e471d0605bc17f812c8eff46740eb8fbf1d061dfc05e8737009d4106749901b20823fec102828f00564672afdc4af2e2657d6acb8834ab9b04c499355b98e265e0aad5c0ff22915606ac09298ab533374ad58a36ab2f03dc011547182da51c258ac65d16294ab62a292aca607151c981541182da5d52909c6cf2821106620c921299fb0c7c67e559380ce5e82ac5c0b72efd22b605f88acab0314f4acb5531864a54c2a4dc54929354f0610493c08823115c208544787be511a94ec71b25394c1638d9304a55f01c4c0251fb81b64aba347c06b23f516ce2d9868eaaa302d4bc453ff804e4ffa9b4c46326d1550e09d974ea12f007c84b532b8a7e4caa762c1591d8954ee0a58132aa03033cbec54f18d9e5bea130c1b304c108ce1708232a9df1b24b13531b8d864c6aa74c65d2c915316331964ea97b0dfcae654b58d8e562aa4fc6d329794dde2869376a9371c1cb8054918cc253ba97bc0bf25ed4a061439280a12f005c84b521f8a8e487aa45c5432b512006326865308e62002a40c0cb25f949de1f39276a8f3032ca5a513d808244f2a38c0b72935223e120888ea8af5a4c1e5544d807e0de421e83aca897118cc2854478056084cc0a434d869a0d5c38a5437855207faa18c6e710d2210443586c303914f1636193bf90c2212c41b88690dc61a5c2de535589da4d529ded53b0dcd4eae0c194aea74f13ec9cfd78322914e4e36c953f28b648b474853798cb658529bad3a70dc544762a4911ca66f0384b345307878a1b7425484e6a60b1524bf153038a2a5542956c50d25594bce277917ea59319bc99252c78cba1c8a95dc6cd28e14ab6a7491f4a53b1514a7845198c5e1462128c65d04a14a666b084990b2146be8d790bb062512f607584bca4df03ac0a1526d87520ebc01f90f085bb33c40928a3c83ab11a424e40e3840606a40248247005e018c3c397290e861dfc3909235256e075416e865b01c644aa926cc7d01d627fa925c65913f548eeb8384210161486e1908543025e58b2905c6cb0db6406435f52098ca61934153867aa30b162c8c2520780864eaa8f8c0fb0b25479611c81c2a3c356e49ba51c3ab724eba8dcc1cf2b7225aa8d7c2a90401459e161920aa1f30b0c8294fb98b3e52fa7dac6c7266d3c5e78b8fb91f6a43e48b35181a26e0bc28b3cb270c622d2287cc4e921f224f638c893ca1f30b34528860521f22bda8b2c66721ad456636a91578d8646ba8a6c4812d59217e0c1885ea24b4d9442585712bf543e62dc81cf21ea077c6c150f5839e43fa867c8552be93ee67dc8fb4a14b073c7224fb99f7240fe1618a509fdf12bc99f4fb985f22c6a7dac5692f753c5e2758b3a85cb203c36482e510c5391636488610dfe20dc3df8e449e1b19840e888410f6e3916bff85be9acb0e5460f48578a124fda2ccd5b705f5132e26587091e1a0ab478b8e4523b60c940b584750b3251ec98392988b331c046b280db22ad132e78682ad1e2e39148ed832502d6038409186710aa60cfc097830d23321c6c9488ed10dba195c2cc86bf28221284265859b08f2124c332885719ba4494675485781c20be47908fb50d16215442b882310d6148469686e29f6b33c48928ce09e43186430b8cae9e3f101424a4e4582ce51dc7224f178a8615248cc4f0d855a43cc036833d28ee3d0c2a191989daf0b6ca454ed58bda5db2769c0212c564a4c1d74ed18e3650d2767c45d0ada0edcbf984f281371fa439b83b701360142766c32d18d53b2e061834305fe5e12253c16700760592252c041007a05a20e9c0a503490726391869d0b79061611894fd2b0105fe27586c90906196430c94312a8643f49f6939b26ca20e4bb981c903a61294253818502fe0aec8b24ec982621e72763c03b2b253b16065809180760242761c653050211bca22425fa14a097a760c66728f1394e010823b054e267a697c1cf1a5e0bb2728c5b70e99393e7278e511ca608147dc4e51841e080c7284e4f9f6e393c1048fb49d7f1becaf44ebd8cd208c418f82809d771b2486d42198c4a3d4c8e182189d5b1a748674e69864e0592710cacf039e599c1734d2fa5ea1702696c6d5181134ae32c91d89957) (ReplayFast.packedGroup 6 0x18ac5c2cc7921ea2a5a12dc32318fa009472a84e90e261c1c2ca8e4106460c7c1938003004a395464184e90e261c1c2ca8179047a096c7648d6118562e14bc691450eda445cb904d6189de30745bb848b824a03ac723425b863e000c0128e5509d21c4c38385951ac2164438893030916041412281030162096cada961f07df19e4974425b8e0e1c4c01284e90b22122c6b0800321ba0c7c12280b104560c8c388920904b61944aae983d07de390c5514ecbabe6507a764c9fd09de27c272ac003063e154c19383231ca9396e09284a31c9539565ef89ff185a2e1c6418c7d249a128c09285212a4e2092725d1272f0d099e5e1973916cd009628187130e0e00942cd831f00060c9c19182671c8304149f34e3396ea27bc0758c4c921b2d94419c9dd01d63002138c0450b9a4942133c7070672140c389859b02f216442a9813504ce30b45e98b7518be27bc16c952d0daa4d4c070827084cf05e4281826710660cb4a9682dd1f5520ce0bc850318122d944ee81251f563e9c486811104e303ac8fa96f484cf140c133811123ea09ae6418b8718fa493436842679f4e41ac74181251905009618f8003064e04d428180251f4e0c7c0018327026a0094281826704e23ba41358f91005e15a4191823d06723eac0828f8d02de4b7407f8f4484cf140c18f8003064e04d40128f9d0ad20c8c19c8fab1f4e099c08296e884cf0a2c1918707047a099c2cc88330212392a419c32305f608f405f979d04123e447ca914f0556538c0d885f12a7e09d602281e284cf0a2c13381051f19099e0b787b0804b140c3898707004a1654133810520a21c1c2818713004a1654082810301f6048c19192bf04d609c411e829d27ae541a133c31f06460ce428187130e0e00942ca856900060c9c13a974b04ce20cc082810320fa0a2c0b98e99008e02fc84380650a3a11640514833a132424c82481750a3a11642ab88332b26040c75142758e0e140c38980250b2a09d4082906a84eb1c1c2818713004a16540918003064e0c7c19182751c6603ec84393d70a3a3a0c4f34e338a0609d400190dd20f909d638385030e260094094c1050b290096281802502523ca42818e550b0204a419387071d9209d23d8c0c3058a1ec40c64275a7aa0482094c0250b02140c19381292a023bea094c5690a06160401281291c660c7c19180ff067200147bb826704ea09c47b28f5b1ed6083c7654e33864e0c7c19183391c8204ec71987770ec6490474195011e59390677d83272a0138ce0b6813b2a0904a609485030b02009472080df063e0c8c3bb87631cb604ec08483391c663a8c133929f1d0904a62b485030b0200947208e5b02da04ec0c480c3021204a272dc1091cb53b26971921f10f104a671982711d1d00962c08e550a0615a4193831f064608f40128129027a05b496e802d004e390607f81091c8104a603985810246140c19c8fd102e603fc7a28f5901be00b40848e5b016a01dc3a0876102523a0e74189fe804b0c9c11e8fcb027a05b496e8025005a03e47b94e558a060c9c18f87130e1a1c1c11e84a923ea4ab409885812a025e0c07e84e3048a5afcacb913d228e3e9c7e58f29027a541a6b8c0b524fd2f36214844f0f0924360a1876d0ed2445c89195088bcb179495e48398c4646b2368d45f12c5000e18f8003064e3952001c323063e0c9c0018839179a243477986d11ae22edc7c78c589ae30c8c6b88ec9170d35c63898323063e0c9c2578003107224347798d711bae3b265e68323063e0c9c36e8713095e000c41c86d1121a3bcc6b897cf1f1e2f4c16c94a30d3e20d40708ec901ee450c2ba949f0c0a57ccbe44f8f8df60b6cb358ebe9baf5bdc5ba4d718d860ce46eb89c91ae22e1a6ebcf8f185a375c5ef4f8f8d860ce46b889ef13ba375e37d94a29ae3060cacf8dd71ae2044441a4ef3947a33ec5e08c9318be306c0c186c92d5530be0708834921b0c8c18f8327000620e45e686d10dba30bc4868bb6985f593ca948ef30df630bc5ba4ef39f1e27fc5c38ef318f93e3e7c789c92b62287a7c7c183262247dc27696f4979b20e4191831f064e000c25787132cae14d42a98bcd2c9e54a47c78bb713922e1c5ba8ba903061becb214f8f9f1e24365188c59121a335a7c7cc2f0df64fd442587db1de63e3c63e562984221b8a9fac9ef143e1bec27696292b612f36191831f064e000c41c87132cae1e74257853527ea1c3441a80f701c215d49e690f7179a2e1cab08c2c979b0c9c18f8bcd139255844f74bcd8d860c7c5e68bb71f722dd2b55c6fb065a47da5e6c31f2d5631645e69768ad570c8c19381832bde05240398279056221dc37a82fb1add4fd62a98a3d19f62f046498c5f03061b2416d86fb27ea59ae274966b26b159a61588278accf13f49ac5657864e0c7c098564f947a2f0462f8ce1121b1bec4865649a3b22a42b16c32d2f0d589e28393669d070cb44ee4839864e0c7c72a831f064e3a0c001832310722dd4191831f064e000c74188390e0e1c4c9d38c4d107227bcacad59501d6573635094b505d15656364935b90fe2054aca48398e0e1c4c9d395cd13921bec41c8ba90d8e2edc7dcd6ab251120e65bc8b7f16f61b1c430883710722ddc9b89663109e2e045c186051f7120e669988390d8e11f4275935b0aee0504a1155cda74e5732b0ac9f109d6))) (q (ReplayFast.packedGroup 6 0x39025c8d1450ee21f845c396f7068d224e19389c885bb0344913421b85ba086c5b247958e2630ba2cec01711250b760708713106a0b74193832324990b7616e80e10d86009400187130b3a59ec3ca80eb179a2e44771848d024a332c8ec8abc9dc71e54070821b0b3a1c4cb3d80eb179a392e32c8bfa97231bec6688b91157d2f363ca80eb004a1c4c070859d2cf6086c5fc87110b3a0b7437d80030e260384b3d8bcd2392071465987950d8622a443480eb251212340928ccd0da658a455e4bcd8f2a009438980e10b3a59ec16e821b179a07148d087b70fb6392a72dc6d30c261b8a725c0eb17f229cc65ac18320252f36388859d179a32ce3168e90979b1e5407580e10b3a2f34636c60529bd2f36389967b004a196c5e6839715652f3632d8bcd0fba21ac37186d3072e32d25e6d0130cb6060c1cb8cb29723187c87a4a97a00241441019022952728c42768a1e8f2b0c9c10d89dc8b3b000c193859d0f2a03ac5068a29152618a44ce4a93ac661b9a47dc63b29bd1e5638980e1106a0c9c50f80030e26038441a8ccf0b3a0b743ca818300060c9c38980e1106a049447d86231eb523ee0c182db0dce55544348873038a1dac3e587e326160c141a480731dd11e5601283271dc6009438980e1106a335a2cec6df004a1c4c070883518c5148605d8bcc8a3f5cec1a3448d8df64a248e486ff26320ac40e28773043e09e4039930a86071a1c2bb42e5890651aa16ec0e10e2620d418f8b75063e0c9c16e800305ca03ac4f384a31312189447d42e5863e0c9c389832304b60b7418f832713ca00946238183150e1894a56901285bb1c4c191831f064e096c001802501c213a49a582dd188e31144f281830df22a1c17282c30de90b9618f8327004a0b74070871309d24d2c172865918910b9618f832701c21c4c274934b004a0b74618831f072e5ae216ec4ed13d203ac5b8421b8e26038441a821b063e0c9c719425b81c2277c5b380eb106a308210dc323064e009410d825b2f52000c36a86e510d2203c16e80eb22fe2df216ec327064645fc4fb425b80060c8c193821b0df60384389825b106a09aa12dc71306461b7c01286c309d24d2c5c8825b10d252dc54b425b9096196c32c8c6d072e31e210dc2df0daa0cb410d86c30df6212c17987310f8a21cc3ee83030dc5086e19682df0daa050e3e182f2804b000c193831f064608f4012825b0436050c29082dd0e0e1c4c274903d01c247d4a94879515261b5419682df06721c4428f8a291de6287c25180ed026a392c89c848d0b3605e4a9083470f7247dc30287db038a0b942dd859d0ba228da246c56908f2123450a865b23ee4b74a114e4b9c963e7c2a981288a3f03848fa8a93065a0b7c28f80eb0f861f6c43487d9158d2a4e19684e90e261c1c4e48baf1752049472d97870aa61f2c2ca87db2ad9243623784248f2b03848fa8bc119c203ac51e42dd8286096c290832d05be086c00183270f2a2f0417487b523220b74bc347958286096c2908003063e40f419386c312221e5419689c9175e0494bc387d30f961bfc3ed83028f2b1b5419686e310d21f2cbc389c9024a2eba290c14300060c7c81e821b0a42317c36a879516ea0b648a1912b0f92188c61c47c987360e5461f479582860c7c29080030f29158e2b185948f2b314c5ba8c4d24aa178625193fa8a430c7c19380e123ea38ca0a1c31f06460c9c001802502862f4a181c6850689050e383871309d21c4437d8c0913ba2d944918795024a0b6c887912b0f6a1ef489191910ee20c0c9898143028e087c0bc85950aa6148429184a3081e10acb7a8bf52e5a194c1c79346843700942748003064e0c7c19187130e0e086c5e98c0913ba2d940928795221e17843de93db0b291e5607091f5121917862a98b6505b627746048125221e1ed489191910a420c0c251939f2de9086e12d8003064e086c19685e113922ebc53481250f925e1a2f0c2df0bc2267456781252e7e1f3488b82e92e4203848fa8ac68bc30cb4b828795058649ec1a285e10fba18ac3e295fa8f2b0cb428f87db2345147e16f87b70f960ba4bc380e1024a47d477d421bae0a181412d802500060c9c18f87070e223d942a98563207a314c5ba86c905b22a4c9b8862b1872317454881ef0586086c32d8c43074216a46268e332412128c174840f0a3d086e37f93650f2a0f7410d4a9398b61b2454881cf2b5a445c54987229ecb4f9c01284e90e261c1c0944a75858629d27adcc9d141a2e4c2458c9e9e5b0b0c4cd4efb999e03ac5d74ef3943e13bc5064ee9843e59a2764c685228527864f0937113d743d44f54e558c2e53526b2cb6d09de2da261fc6590cb630fa549c65918b5187671982ec84b70c8c18f825b1c822a4c3838713064e000c01284e9273e47d4070861d185a324c17487bd0ee21ed489189ff1906451409281790b2a154c290869922852a4e16c82db17851876720831f06462a4c30e82d91785187619187070e260c7c001802509d2096c9cf823d152630ac8fa80e11c8240f48958e55184e187432f8d6518392a4e191802509d2096c3838713273e324c12d91f501c20c8c18f80031c820b6c81e912b1caa2a4c1ca8ec90c3e197c54a4ec98cb631c2549ca930c3e18a46334a9395262a7272ac5130c0a096c8fa95f30726565a723c65b225539061918b869ac3) (q (ReplayFast.packedGroup 6 0x5f40c087ab851a5dcc3d5498b8c565decaf681c52a263082496c88b0a221be436e831f06461c1c27486f10c0a18ac4968c2721ea2a02496c7070dba13a4378862b0c0a222c28886f9004a0c7c4968935951643d462a492d8e0e1b7427486f10c5618149fb888b0a22598c18f87130df22a4427486c90586449432c8c3709d65e0c624488b82fe144437c86dd004a0c7c191870711162dc45b3892d09d21bc4302862b14aa2dcc16186c50cb24492496cb670306598c5b485bb14a9222e288817f024a1c1cb3180250646222c5c78b77030624a63ec8b54911714440bf802506461c1c494888b125a2e02445c323004a05fc28889290e0e222c5d8892d8c5656da445c323064e00940bf87070a220494494888b0dba13a4378862b1fd21f645af49298e261c1c494892d176e1b1432c8fb8925b13a45bf84eb273e2dea494cb870e0e1c4c9d386c50df2222c5d184a328dd234632c8722911741040928a610306294c3ecc32d227658b2288c003063e0c8c383851118462df454c86fb2b6e181431590f519011446383817f004a000c18f87131116598cadb86050c5614446278c031592338c19687d88a23060c2888c5115963014161887b26fe30bc66545118d92060c32c88d11512144461948d18df64a24acf8893865a29d2445c70716de2eac37d95b716b618ac1968bad0cb21b14acf417f8646000c193817f13ee26fc0a48a27063e279c38389932b6e274c315832d0fb2288a3efd6f3257d16ee1618483295d05fe3838323063e0c9c01281490b7605fc4f489c113aa28bc19695b70c56265451587d985864f920bfc70706460c7c19381490b761be40bf89c7136a26ccadb832d0c5626144e182c30cb259e20bfc70706460c7c19381490b761c440bf89db0fb227b44ed832d0d921be479690db24f619640e28e9114691f661938149133618143838323063e16ec4f6832d1e5a1f643998345146a087c3ef862d2f6e1cb4505867109061a420bfc7070e260c8c18f8327029216ec37c96632b6e1814315888b13120b6c0bf488b8df20c9c18f89eb1126222687a89d682ff26344458889132e19640bf912b2cde2642449c32d064e1f6450382c309061ccc1a2821f0fbe5edc39697ae8fb31be487a45bb8df226dc4fe95b70c0a18ac215c98b249642944fd4303a7ba430a10dc6d52285052618187d902920b6c10d802500061c4488787b5224646442dd842b1126450c34c86d31a5a04949898525043e103c94b8cf89127188c181442ba21e1efc439842a8f9313bc37345bb804a0c9c51887d90436052488787bf10e60c0c215c4f12c110c0e3ec814905b61bec10d8003064e0c0c21589110b761f244e6839b072a44ac4e7865f13ad1f2688787bd0ee20b6c37d957b2256327c1cd865919d516ee3ec821b029210ac88787bd0ee20c0c00187c92af616ea3e4c21b0fb20c0c21583272b32052448889d08b775664667442b86061f640a482db0df6086c19185bb225656643e4842b1043196463c47c98cb2319a215c7d904360524001832305b61bec89583950f92443c3de87710f6a448c16d86fb22560c9c19186d526a619644fd8c8118e204948a281470ada10ac29147c997b6197c5eb468589021a4a2ddc32306061f640a482db0df6086c89585bb07360e8432d8c608b77566463e43038fb2052410d802500060c8c18185bb18ca31fc1cd93fd18ed16ee01287d90292086c00185bb0d0a04944888c028d0b1f6410d8149004a0c9c48889d48b77009419386850b7628c2342c7d90436052488787b5232258b40128003180516ee3ec821b0292443c3da82db0f7a1dc489183030df60094895814719460e6c2dd842b2612335a2ddc7d9004a0c9c1cd839723390c0e0128cf70cb21f640a4821b2ac1052618187d9063e00940a48003189e1be410d85bb186a188c3428c550dea196c1d08c3c8deb1b0ca3f46858cb24f122ddc395073630fc62a861727890c0e3ec831f004a05240018c4f0df20c9c4f4821b188e556461883030cb2196c62a839718790c0e361935a8293000c18f83270fb2086c0a485bb060613b462289e50df2060c5e486d505b254dc764912a86070c9c18f955913ca060c18145bb82920c7c3ec821b06465664610414980060c7c3ec821b06461c4c0a48c230df216eca3e8bc28b7712a42788c1d072a0e6c60f8c270cbe528c5e14149863e0c9c4f787d90436060c0a4830386060d248e787db0d365192181d52b0d0a060ca9586e710e220f418141498306000c18f87d909e2052446889290f920e541cd82b1125a24d432f86f482930c7c27881830fb2086c3618149056254dc1a487db0fba1edc43582e905da1a8434d85bb10950526274831f09e2060c3ec821b0d86052489887db0fba1edc435925505d20bb4350869b2b3e16ee37185bb178a0e6cabc47c980060c7c037806b0a2623444948279072a0e6c0e2892d126a197c722414989521c4c9a58003063e1f6410d8323112605240398b910dba40f461c839b0f925f24a51882117a12e4618f870d2d7e44f4acb93cd04f11f2618f87c891271db4af7911710d6495417482ed178a1a6c1cd86e30b7655e23ecc31f16ea224c012800317222eac092832316fe2f3472087c30fb621a45ae82df0fb22982720c7cb2f0e2d725e6c32d16b92e460018baf0646086c4498b910306) (ReplayFast.packedGroup 6 0x2d2c3038b468a3f02b421085370a7243cc35c8654891b12340b04511805202f4027448da8a204da245c0450ea510ae033828723110bce06d849c85cb3c5c59a426b84625d2212dd4c3089505fe0e7861b1dad052632d87c681cf182c2e040258246147a00ac61b2149000e193831f0e2605240bf82e504b6005407389ed14720b6c0018a1d106a038488787b50f82276c36b832d05e5000e00a831f064e052407389ed0df605fc51c82e504d6000c51a899b0c164292001c26b002a0c7c193814901ce27b437d82e5282e005418f83270292039c4f686fb004a000c17286c904b628bc1358a272b96537c3028f2d224909ae0018015064e05240738a2709460094517826b102a196432d8a3514260e5ca9184b684d71ef41728015063e0c9c0a480e713da0b6c0bf86590cb628d450982e7038a099ea6f8143872e18ea073c0250292000c00a825b05ca0c7c0738c570e26050c3ca80e10919050e673812501d65c843de87710da1039e073831f002a052462f40e782fe005412d81830292000c17282db01ce33b45668c070dae07bc196842a81cf096c0928183029200543ec8c1a802b096c172831f0e261c1c9d3801501ce050c133826b189910ae8c0834684d71c1c191831f05ca096c38993a7002a039c0a1826703060494b7a851e84cf060c24580eb09464fec075818324aa0bb453581cf2af24dc44948bc48287039c37c825b064e1c1c389831f02fe4e9c17295b70c0a050c1358267130e27349b8888884d709ac4c8426785b21be4251842b0a22099c4f0451194124dc487a8a32885726344cc93710dae14444cb41438e0e096c1938713063e05fc9d382e5085626244c88999130e0b6c19685a30dae050a215c70704b60c9c389831f02fe4e9c21585a30fb627741618345065a27ba2d1c01509d658c4073442b9436279413389d084d7280c42793710c0a43d450c40e784b6000c193831f02fe039c4f38a251326274c133c32d1eaa1f143ee91a281cf00543838713063e05fc9d3825b0006039c6228ccd157a060c4108bf681cf005412d818300060c7c17280eb01ce4dfcb9087b70fb6224c1a340e797962a24161887a802b000c01283270e0e1c4c18f817f274e096c172801519ca313c5648a2119925c843da87c11eaa300a00ac7070e264e9c62c86f904ce285c51684a3002a275488789950f6a1f047aa4015914e229416d86c901da039c4ea86d7065a26547aa87c30f8a1edc3e588630fba56b485e85a50b4600543cd93890689099e092826719a62fe4b9f87cd157e1f147aa425b85ca05240128003064e0c7c19187130e0e096c6128c7f13f2321c9d38c7704cf5c8407585e084b7096c00183231905096e191814904d605fc64786f905ca1b2412d95491915096e383871306460c9c0a4817f04b6099c11e826b1856049463d8c8f0df20b94364839b18d2183c241842b263225643d6c21f0f5910ae32d83a118e509ae12d83230e0e1c4c493426793fa4e9c4fa425b89461be40128323064e0b940bf831f0e0e096c27484eb04ce1b6c3788605116609acb0a9371085522ce6148c1d26e22f0c61382d90dae1442135c12509165c842b696750f69099e0a483231925096e191832700060c7c389825b096a09aa12dc9df04b6099c445c8b312c50b9619182e5170d144632c90d285cb1c1c389831f064e05fc17293a7004a000c191888b0a22294c5308a5f14aa060c09287d88a231c1c28885bb8df21bec5b74511858624b428887db06920d140c18bcc8a231f2c492851117562d74092962c8a230b0c0c183490fba1f1449a93710a2216ec2758ba8926b2d7c7aa8bb88a232e340928510925b0b0c5b88b6d03060d243ed8d330cb22dcc9b88b69125313ac2dd49258d8a1964454488b863e0c9c4da817f138a261416189b310b70cb49588f5490430cb4a2a8f548a2326e40c18b6912522dda172c149178105fe0a482e517820c8c0a482e519260524172831f18be052400182e519e205fc001802502920b942888795223255ea3cacce7024a303c92a912d2c591b46a868cfa8a230524172817f01d61e54670448d906a3352172c17f0dba009419187130e0e144437c888b05ca1b4427486f10c0a18ac410885b01c203acb32848d19a243d455f448d8e260c8c012817f0a22222c17287070da213a4410885b01c2599407586dd0de218ac09286c9091a196466e485b824a2492410c6dd09d21bc43158605024a0b6c37c885b221e1ed43de91230ee245144108a9b21ea3212410c4e927ee1be42b6912b275a5e0c410485b81c203acb328b848da30b94445817f0a221be419187130e0e216c36880e101d65994adb86051ac11b463688927a74e31f242dc51102fe0b94092888b004a216c492c92522325432492c7072b6e049437c862b0d92443c3da9117232258b44688c0a90b714440bf82e5024a222c01287130e0e03840759665124a56dc5fc862b157e0cb442d8cd0924b1c4c0709665111605fc075851105ca04943648183124a18ac24687d91c95249638395b685cb222c0bf8511004a0c9c18f83230e261c1c388823d125a249417286f92b6e1814315893485cb1be4adb96630c0a18ac0c186c9124e0b942dd86591519249e54190f5186d249612d8c250df2598c60e8483124a249c364898b184e186432c90f510fe4e6c4ac9365107a)))) (q (q (ReplayFast.packedGroup 6 0xe944e94bb98a16199437c8c9f0a7a149c3668ed118d616a464e8c9917721c5c6019325141a43645938b9301d60b0403a8d57000a5bcc8e64bb98df2327c2578caf0b52199429386f9193e32743508695267a14cc506935f0c0a0d648a18b928a171be464f89510a4e32a4285841d0cce4cfc35c84b3256608dcb42926c8a171be464f85270d3a326428587171852300c18e831f141a31ac5938b93058201d40e88d3a8a17326434a869d195e3c8486694be86b303ac5c943078df2327c4a8852706b21b2c1838c2709561dbc28585a909f64d6402183932c2254723b7cbb9061e5dba285c6f9193e309c29f84ab0a16328c1ac89510a4e326424084fb2bc24d64450853901c2010c5068123247e1dbc6154c27860e142c37c8c9f0a4e30cc2d48c350a8210745dc8c271d8130de23a9238986b30cc2d4850b19460d6436586f9193e326424a8481095e1b6c17c97b11842476c8d24c33860e1be464f85270752150420e8bb9061e1e725dcc667083a1d3432885af25210c1e1ac86f9193e149c6028bb90a7e533c9958307061e13ecaf086652e924dcc8ed4bb98a16149c37c8c9f180a12546518c990902383c1ac83a9102615b46bb82f926525a340d248138b52327464c84810df2327c293869f0dfa382c5dc8543141a12dc40987fd10a210cc207807518571e245934c21956232b4365975917d207bc6d64bb98b52199464c84810df2327c5dc935f269a14ca5dcc6cb0df2327c29386050dd6300c9929435141a2c9c63581831771301699f97a30d723082285c6f9193e157c37c8c9f0a7a0d6438b8c2b0956142c6024c2b8df2327c1ac852718520c1cb7f4c298df2327c38b853d0d9655ac5e28c258cca0ea21acc6f9193e254429386a10d2a32bc1ac84e9184a318c255935901c2010c5c991431e4218346548cad07261b7450d4c25984a1be42af8c9e984b0d6427486f9193e25442938c2518c61b3c25594c7299e4cac9ac933f114a0c3c21095e10086575c9319748984b0d6427486f9193e149c6128c9d0956533c995933f061e5784ba4929d23b5309637c8c9f0a7a0d642748527096a4d24b7f92d9061e108494c871b23b65d241d44359995e0cac37c8c9f0a4e1bf46128ca317260d642a98c29193a1b3c29f8c2b141a30cc6548665186a31ac1a79435069a2fa41a98e391ade0714a95814107425324a0d8d3c986b1bf489887e3263530ce65786fd1e4250c2615c6f9193e328c2a98c29193a12ac2938695025e5dbcb208c9898531be464f85270d2a556407080eb141a469ca334359984a328c37c8c9f06b23274255933f1932125424084fd1c150d665c98c25195e1be464f85272ab203840758a0d1806519c1ac871c984f11d41879238984b32bc37c8c9f0dfa2e4c6128c9d0956581ca6c4c258df2327c293955901c203ac506819528cd308e1908f6c9843150420e874d277214da60fc63b0ba1301e4e697630045301699f958098075344a45864329fd2f46190934e979b48fc35f4bcb858632aa5e2c541249d2f0e30881ef1b612ee62bb9647217d2ec63348714975b01ac9ea838f00452eae334892d04624a9c3284b9181ae546a5c6d55b0c464e945104b8581b647e2444c29711112df632f97a696f7080c688432f9cf639ac1018e8c85e319a432741eb85be07ac19782f0831f1b54955418b831e02640c54b7385b2391a5b7ce3d028238a25b4c451076d2d9e28d842496b70cb4b7c90bc969721043db97ff12d5086e16c821a959b0c9c046866f05052b2e193866d2d752afe32f9354957b0cb41a34aa182e2062254dc59f2c752a661078e7c8b7b167c30385bc951b065cb584a8184720c6253dc0432c7929d61189343062e1aec8ed931c94731b14aa44a358d7e0c447d94a2d8da61b5453d4a2b8d761adc35e85ff2cb259da513c64d0ca60a9c7d94a259b8e4d92511d4b505d21a8435395449443196ca014a1bac16008a50bc6cf098244f2505c5ad0362174248ac32d1cfe245472d4a09885221b201ac03500bd280e5018f3c940f281c09f813d1ead281e002813b1df1280e775814102763b624fec9ab1bd127ee79581411f9926ae72a94d329aa186c557492788aa118422d90a68bef5f147e789aa84030fb42fb83ed00725f2c1bb83cb09ca13740579147040117de01c8927021a0ddc4e185f70bea5f2c25491471efe008a4e1c3af075619ac748410d806e06c44e1810c93ef1bec32d91c893df018c0348ee493d714ac236961e93d3189487c49e1863e0c4a4efc44f085212148de807a93a71afc4e6c4b30045270e20189c2938b293c1608aa0938748b40d894e307da00dc0f185c92995270601b81e285e74afc05782f2825314f438b93e70abe04a24dfc5a907df0fbc90449b98df25f4a4dbc44725f926d63c4846f263926ce01e81e2932b067c06e498d8df6317a4c5c1af051e088a288d5432e16144249ac6690b6e08bc327492d863e08c490749298c625982493c3f7306217c40109385014e07ea459c06f29e9229e03291e8914b0c34098489387a6536a444c0b52909218e74189ee86db1c4c1b6836f033a156a073c59f039e039a410c5b50b6e565a3ecd11b0dc11f3636792a08f8b0c7418947c389de13b4591410d821a017a3cacad50da233da3a9d5bd14d21b460e691768bc300e41d845c186721696b08936c8b47) (q (ReplayFast.packedGroup 6 0x21e496d82829f730cb4b16813b2a413eae09983189f4f073cad64f9d8b4e484a7cad37d1f232b345c885269f1f101431e4b8383de2e0a572c5750e492906520965b039a2b927c6c07508fe10ca7adc0af1eb51ad627686b4951b0c8c54641298a0204a248ac6d31229223e05a888e9d5b1a547564ed3803a3b4a005c453001528161e68a049df7031477d4f8187224a4a6d8c62d1b61257e38d911c8a1f257c2874c818e3632022dec6590b792f462a18bd086b30c7c1ac49ef80ca27ba7bfc6c911513dde187960c9ee71b249e84ec39d86193a0e4c6c503913dae02391749c1b117c7064f6580d65e527adc0ad2eb93d5e0ba9764846700741194f558c564e4a79ec3d92f313ab637e8eac9da700647694f2d818660aa157c171055d002e0b8800a83ef08140fb4a0587be28126f3c6691bcd066627f81989e4302fcbce4efb88a24a5277ccfd300453bc637d91c89ddb1994b694eeb8cd2416a592c7c316493ba636d94bc9d033a048eb4ee59fa6586a3e1d6d50f8613c459a4ee380860ec276dd32102c9130635f91ef09825c7276cc60d0c4a2932766c6251f7d392e27f8e4a9d9336c491596389d1b1c0c383827a9d0701cc21942d584da0b5273fc53d1da139ae30686251331145628a8e549ab703ac6ad93de9cab1c6c8db4e4b895e157cada4e478e36068490f4e41895e141cada4e13a4225e2a707d1a12b5a2f3a515c6b11455380e02e80dc99f33bc476d8eed1f01303636a95ba97fb337c2768cf895a330342768bfc8c131824560c6df158259c45684df798ea0cb46214def982213b46004db18dba503a655ccab04f524e607589388abb0e9c2ae4dad824a0c120a3c123028d35de33787cc9adf1b742548d61ae5a0e4c50d4d47adae3a5c1ec90729a7741d41ec8e989a7313f4639469999ca1a6267ec0eb000933ce53f8ced9c7229a2673cba91c723002672c69f096d17ee2d885fa99c70c9c95d4a658c4a299254fc625153d2cbe32e865b165d33662a4871b222533363369106999712b46664a658c1a2992569c02119952b0e312860d15862b4a54fc60d153d335605380af09352ab63118aac99a75b945284cd184b24a32666d59729b1230685d88c09997144ca0f4cc98df63132655d5a304fd329628986050ba20e9c9974c8f8d764a8c2e84c6981520692287c50f18d24d62642c53d0e292b062768ac119b11826304861f2ce22b0e2768ac29583184c5604ad1990a2b42645caf1166e569c5a04c87864a573a642c61319e507060e08650990314340d08ca498ff13e49834c7b8d9e12ac35f4c798df638ca63bc003050131ce2a583a3874613241c7959687470e8c25649b384f626cc13f41a3a18a068c0584c7188ea1d42498c65d126131a61c5959698cf196cbd34c65863e5c92258c4b12bad318615892aa98af152c41a4c558a8e166a628c4230c99313e1938c49811a153c0b34c4799522e4c32c91d9156130febbc9692882b1c6c0cd8414986b30d46574c3d81d6450a61ac30719522fa461a865922b130d67908ca8983b19dc33c80b097ab30d45ea8c351d9a307261acc39065a2fa2619c6c5123d0e061c0910298571b3cb974145828a1492614c0a725a1309e05381a48e933cac01380b50e91149e1938526984348cc13d41a38346166a04ac0cd0129039e97a80e6980748fc98e4abf8c3643d253ac1310a6d22861a2821f0562508243bc30722b120ee18391ac8d334fb434c95e8902719bcabb46b5957e1a5c34c8847297d14ee2d790d08a4f19bc0468280893f0c7c53a43598462578c3c4430786b2127c1d085270df2327c1838359093e0e9c4a8853b0d6a108c297961106361d9e11c80228d6b0e9c94682390abb0e4c011453b99320d6437c8c9f095614fc24f83a7060e25442938533298e301c2118a0d05c208e429d87c5164e025c635807505820b3469c453b874e475a24fc6f9193e0d644a88527093e0e8c3b3449f8df2327c1ac85271932127c6518495090214ec2ae88a10d6a13ecaf0455d99320c1c2ae85268d6b32a47908caf0df2327c1ac85270dfa2284af084e9286114ee24f84951932328c2408ca90df2327c1ac853f095614ccaf084fb1e4218f4709449f8df2327c2af86f9193e0d6429f84ab0a661434af043598df2327c4a88527093e16a41ac841d256608e4295c3a50a170e440114359893e142c65183070a4e326424a848106b214ec295855d99fa283459380752836351a295c5a90cca1be464f852706422ee4b3f852b26be1adc3158c208a77154c6518695195e318c41d4359860e142c24a8ca3193212046f7849f0df2327c2938e0f02ee0d64409856d1aee0be4994887718d62ac41618dc686b3328c64c84810b52199464e86f9193e149c34f8695195e318c7059329141a14ec9af860506b24fe229dce0f0b521b3437c928d1c0614ec18884592f8e15746fb8f3f1061127e37c8c9f095e32742858ca907521ad429383070df2327c20e8bb919fa2c9c5068553093e1a8437e869d180616bc6568607172603ac0e8933105d5300ebb786cb083a4acc7608237146a11d436c867a97730c84ba09690893f328c64e86f9193e149c34f8695195e318c790849f27f22e4c0bc80e101d6519c50646b58df23fbc64f450b8df2327c2af86f9193e2544293850b0d9a16a45dc841d267e4acc35a86bd0472) (ReplayFast.packedGroup 6 0x291ca2e9219007202a4a218a210e3a042c54b8c6329be4d042f486650b521b345898329144e12fc38a4b138726537c2d48e370d9a584464284ad0bc52886a6f88fb0c5a45dc36f82fb059a16a4523945d243202a4a2193410bd24a3405380392836199471b86cd1442067c9e48a27146a35bc07e8b12948f1b0c55882cd157629444ce8a4708fe5092510c6df11f6537c8bb941b059a0bec3168c6d0dce21bc435872d15da517490c80a9033e4f74a2190d9268204cc3388add144228529eec6df05f616a471b8393074e1434665824d190b0b846424aed8d86334cbd38ace945b28b409a8aec94bf45fc25e8a5e9323264c8bf8990a62f072c247527f9562345e2778ac696272b747794b0b956213c456a4aed95ba218cb784abd8d322b1a47dc6650b5231b498b88fb072e4fb468b93e4945b28b457f8abd162528b68bf8b0b13521fbc57648fb945a23ea68bd6191a2e455c6c3d27f1a7b13bc1834d17ac321b8c43487b70cba2cec27789a393462becb9c8ae6945b506ca6f8c6d0b721b7c1e683fb08060bec8bb82cd274a334c51691571b7e361c69e8da51a2e4f746f04a478df236fcb2a8a46a7eb2ca432e865b09de2c729f6c54104b54f96b458869101e4f948bf8b3f0cba1a629f2d68b10d2203c43586c316761974985425b883a3b04904924108d2096a9eec2470f0523ee36f88fa99cb33944255317a9be1b7c98b485190a24de49edc40f308d288632d8a211075093619c941b18da37948008f2920d65f1412691aca7af08bc7755139a2722f529e8c8730fc621a43e58a7f15225ed455153c590e61f8c43487cb1812314cbda8c82990b537c8bb91e49513285433189b0950f1c6c6424a83950e2a0c9798a88a75b197c3308a42a74b537c20182cd28b92ade5258663156d4e7eb818ffa960f197432d8b06a317083480b4b19845e3b0a4e2cb1913892d0632e92b1168219642768b36837b06f499780ab03f5262e33491cc928301bc03580a5015625020f9c1f32316262a9cdc1192f013a2e4cd8ab900ea293a73ccfe11cf2080c7454b1985862c6220bc41701614e4e32e934685ab00f416a4b298cba196c5944ad1a35a2b448ab4b19857e2c629c2c21f081e4a329bfc65d0cb2292a9b9c1cd2495217e161885ea6b71ae43265355865a5c8a9a9c66503fa45dc505534fa9be4c5e1cd863a93f30b0c6df49f38dc24c5c43486fb0d3e203c25b8a86934327cc4fc94c513414d3608e811f16dd4d1e15f93749663197432d8b30968319645a0533d8cba592a7d5c2311f554ca6b368722a23f0ac4ac7433b855a0cea65bc0390ae9287659c8cb700ea28724fac64f0ca216d421249e580565b124e8c9d113ca447c4fa4dad85be36b2729d23f1ca6008a628d12d00de48fc6288022a64b1a5c925532188ea482298dc60d18252b4636986d515a12d0632e8b40988b1bec62253198a9e1074b88923a955712bc55553118df233c2985c7230d3249fa983c4f116554c0e36297d0a5c30cf418952d3a6ce496c32652d1a48e15fc97352b18cba19645a34e3b828257f231fc5b70c7d165671d8594a54731a4aab463fa47e18fc037912ca54304bc2a184b3084614e294fc0af06794a66b87970ca52f4564843529590c24fb441b942e9ca7394c919529398b232241968c10a483029c054867a8c7f48fc323863f01564902944c65d167549fe37c8cce9bb7376c13d526da2b2305a89ccbe709de5bd285ac667256644e43264c97a16a325a660c65b0cb23302928d0951d460f4c848524b8d8a55fa0e0c3cb28924d9c05781c0a48316d489691010cf548ce20d92b2a45b1084970521f8df6316a596c65d0cb6196459651f9ac321b8a8f4c6690505475e92d8852a39f106c94651cda83212c28bad17517c1472608084e6a36f1b742d88602a34f036c71dc467093133e667c8e22900316a4332880096df2dbc71d44b18962008a8d2d36728924d028ced443241146062d792129943120c23f8ab4992f325c2408ca0a23b513c0fa828920c533e6501820519f138a67149088a0eb447483a5177aef23b54ba4517589022f928a2d1451ce945ce2a29106a2c3610c8f180b51e4d41e68b085d70bb241e28b0d01d0baa40a28afc575251941d683a94971d31451680e83d3204144ee0f8864ea2730a9c11d5131a25a163c0f885b5220144b6327865100e248fa7f2d1b122e60daa54cca9928da39b41048ff69533405c54c8fe497ff010c1d74437886e2ffa893c5cd2bb1449605b915ea05f3f7c783824320193e2673e902f07a640c2002c029004e001271ec0bd031938a67c48e9a869738f41a58e28a233036c9694d479a8e446288ed11d1d2e0f3c74a511d87ae525288dc3a109291f3633587cca2333a6c84183d320ed444e057833ea1f3036424d508da0f240a42ec908c920b043c48250f58f220872869c5432575434699084a68e4f012c1ba8726a19b30042778be8a14f13bcad2509985625372849cbe109e22fba843d5c717f50726371886910d621040e4507d80de24060358900a0b707149f44b35a5c65204b6546a38d4612ea584c4ed0aed1e8e240865b26f256243d186932ee60a340b89160957b269c59a8b0903062af2824c06f00d60a02820c8791ce93fa60e2848e9d9318b47644c3d85b230f27e8c06b00453f3e19691a29f972cecaff8ac69f7f))) (q (ReplayFast.packedGroup 6 0x21c441e88690f6e125425a86cd24aa196c552898f090635d42bb8ef525fa3cd42618f2681d331b436a86e310e220f4437872d10d21edc08c8a89092a02540c7866d02360c8c141827b00e621e410f830108662a944c788c309061a4c345925501d256142bb80c32ee60a34690817d1ed510ce63686d50dc621a43fd883b194210ca180c871107a21a43e587b705b2495432d8aa5131e120ca648577150a04ec182418f951231b43618a77156a1b543718869097e2a2c32d88a882332a2404a823d02360d0463696fd14c222d445b8a59130a294c52d86e70daa21c441e96cf02fa06043738871107a11f432d94dd0f562e3204aca89134a04641588c6d0d8602542788307031e2f848ba96ac831f13c4183830122b1025654484951592269408c8095056231b40c78a2516022fbc4ea8be5039611fc03a8efe944b13a436a86e310d21edcaff8de515f5063e3c08bb516ba050c0c749a5951231b44d28ac9144a2c1c5808afd092a196c7178aee960f31b45448b131592269427e8b06962731b436a86e110d21edc4d2925501c2195c08c86cd0dbe13f48f985a929be5bcc9ac83a70c76510c946864d0bd22c4c2548fb2944b2694564865d1bcd26965448d6f1591130e261836082332b245448c6d09fa04645128b07134a2bee59184f1060e456457d4b2396021b54a43915901c21be49ac8b3c934b2a2424a8c6d057e072c6c18ff5134a13c48ac9174934b360c4d2915917c926966c1847f13492c1e24a8de715df2bbc41d84831c1646b2577cb0116462cacac2847f1c15289624a8c6d0d8635bc3c08143144a0afc57384f115dd050e23f9617171d0466544830115922f1436f94df0c760e9ca0d917709fa31b454c86e7152e017c08c811310d202a49ac87b728864d045898137160e3d14b6d81429c5f13a4373886f0e5a20ec241869309d246b4a778de1041e047c6904de7839653ba6f2c65b0cba2caa6b7cc6d0dce2f1443787f3092a20ec8d68c510d2a31b4b0b92ab0f2e3642628caef173211fcb264bc58cb619745744bb58cb62e62564c4fd1512334c24a8c6d176a29bc37c86950d420c1c8a18ca101c2382c9ac84f1159129be8d6915914ee13c45374bb599a631b45308a592a9a2c763fd8a469617400474c820f20a12a261cd8a88957b19b41414a898236320494e8467093247d405280a701b603fc0d0937706ca0c7419f4a83972611fc5d04a758df62a42523ca5b147e29647c68984906720cc37a49e7a2b230024d2d15917dd1e065cc84f11711157640787fb0d86212c34f8307096e2cec50f8f8d197112c6594865b0cba269425e8ae88603196c32e93071639075e37d89e68287196c4d2411b8b721b7c2d494df0cca046c11e855d084e0e841cb82fb22ee000c7df83011442050c19c91391ff6406c749939f035200ac0eb87810e8a21b4791950120d20f743c1430180061b349a4871d1789050e36f811b0aba0beca6f8665072e000c7df91770b520e941d08e3718da1b345108ec316320ce410f814309620b5c3738869148e1f2c407939f06022a0a0a1d4df0dbe050a523c5a90cca046c5108869101e15741d096f522fe4f12522c41d1d8215043c4920908ea29d2510c31f04623b0a4e9cbb51ae11ec614583430f61157608d866529be16a471b86cd0dbe157400189d322ee28841cf8ddb045e507a510c2fb097e0ce411e962b21b244e4171863b0dba12c435f8039007e12bc9cf81351ede3c8c7cf8e93027e49222aec11b097e537c2d486cd0dbe09342ae84af13a627e6b1582e32a2d274e08d80030cca38dc1d3839313a3376c4d0c22f004509e643c92db04f12646832906907a63a4a2aec6df05f6046c25f824d0aba04d42d4866500062c6417190d91d86087ca6f8e3718da1b3431d86e709621b74434803f0d7e203c14184a1172212dc56e89d08abb199408d85a900062c6471b855c91f71c4c14144bf9bce00fc75e424d847a537c2dc83cd07fe0fec20182fb22ee4004811907f0f063a6208dc66529be16a436688fb097e046c1c883a5083a3b042f4824d095e289a126c5a91c6e1b34b088c8513a5046e47d94df22ee12fc16686df05f618b4126962b023649fca2e80390aea4b64631411ba9be23ec316824d21b258aca0d9177097e0b3436f82fb0cca16a471b8c6d0d9a2644a2e8a97243200e408d80a7139a15d48af8c510bd228d4aa98add13422a244fc91ac93231b9c434880f19a62af2126c4bf0dbe19942d48e37072614fc12684e926b2565c64283292f2e38bc38e424da9be45dc36f82fb059a093427e8a96849b12fc29f88fb29be18b471b824d16161ca66b78e2e849b537c47d862d0dbe31b46698ab105f609343948f1f194237848d64729849a0e9c1c99380849b31b436f88fb29be45dc1d3941b059a0bec2e986c320023794811824d20a23ca40d48b1301c6447225fc8fb29be0b348bb86df05f618b42d48e3718da12fc1d08391074a2644a2e92192d1a1ca45168a21227128b67fd901b0406412a394d4df11f645dc36f82fb059a31b431684bf07422644a2e921901a25a3439483a5072216a471b86e7152e21a44398115101e1f8c2818a2d1443321401149919322361c55884ef148a288453949918d861b9c434886b101e4c2c4c88a5f0cba2912510c65d22b112fe47d94df059a45dc36f82fb0c5a) (q (ReplayFast.packedGroup 6 0x2e545d1817d1ea5060633280950d9a336436a96a31ea621a4407843282fb21bc39688690ff6214208dc0eb2866542c37041198daa30f204ac0950302537c08c83ff0c5a100c1fd917718da05f408d81d70602261c4ea89cf09da120432d909915310c0607595a70606196c5f741d7ac4229cc5f58bf90cb6120456892ab1b22083c690411b82fa02540c094df023218b4332811b18da1b346008301064612fc543835d01d627644e786d303ad0d76181865b17da4ff45e3430186020c0c07589dc8607573437a43018cba196c57e417d812a0604a6f81190c5a1b0c5ac8a5316ae2d8432d86d31cb621a440788a916a212fc0be843283d703ac9fd9738830302546368301030212fc0f58c6d0daa1b8c43487b70cb612c465c41818daa31b43718301012a21a43db8303012a060463686d50dc621a440787b71f965ce45498698860302540c08c6d0daa1b8c434880f0f96537c08c83ff0c5a100c1cf91770cca046c361835d064612fc6ed84c308660c02261c21f176a196c5ca8a5b13762e745b584ed2a662a640f782df060a07b409f8f0a86bb02540c08c6d0daa1b8c434880f0ff62f141ae84338eb61a621aecaeb17462e544de84811e95060663686d50dc621a43db8119073e199404a811b0d9a06041ae8323097e376c543821f0866130cb9c81d78cb61b8c43586c322ae319c0eb44c38cb61b8c43586c322ae319c622443390d21f2c3db843309635ce450a4433996230ecab98a0e86bb060463686d50dc621a43db94df02320fec04a811b06061b5437188690f6e455c37c8fcb2e720d7429e851486bb26a4aff899286072ca432e865b28d1060663686d50dc621a43e58119073e199408d86cd0d8605f419184bf1bb62a1c10f85bb0302212a180c8a916d9060632d89bb16d636b45cb417d8cca046c63686cd178a455c37c86fb175e39fc5ba4119823205f404a86df17c631b4373886f0fe60604434880f096212fc180865b235a1a6437d8bc883031254a6f917718da294c5ae8b5716aa196c3c0417d82fa199404a8119023631b43668181064612fc543903d1066196c5f58be109de0c065f589cf0fde2f1a0c0d0cd0dce10cc434417d96ca046636f94df0c76025486c962b0cca16a408d86cd02320c0419184bf1f7e0b8c0be8181064658ac27486dd13161afc01f84af050615441b0835d0241060636a8c6d0dc612fc434880f0b521b340c081eb8daa1b8c43487b724aa31e48ab41818cb632e4b2884b682fb1b7c08c809517160c0425f849518da1b54371886f0fe6537c31d85d322ee05f40c08c6d10761e045db41819d7e29520bec6df17161b543718871107a219c3e0886f0fe621a44078bb50cb6585c5ca8a5b137623d45c48b6b16120f8c2b984b703d606040be845d0e4d0c0604a94df22ee31b436a86e310d221bc3f9811906021edc25887c327ea57fc18144b1812a10ce40784b10ab90c0636f8b8b18da2f1441d8495163a1e04628411998da0254332811b0d9a04641808323097e2a1c81e86d50dc621a421991570f6e196c65c973909de2802219d03d0daa1b8c4349157101e1edc32d8cb92e7245fc508430182361c6c63686d5012a0c0427493f506060684219853d208910ce6c38fa28607455c68b8306860331b436a86e310d2203c04a84b10daa1b8c2ae8868823331b436a86e310d2199404a811b0d9a1b0c08c8323097e2a1c1808d652d4622a2180c4bf0b7631b4b5191ac82331b3408d80950cca31b4371886902320c049fa8fa32d5e0c1a180cbc50ab9050e361930a8233203c3fd8a5d14b2261452d84ef14be196c5438003148d02561cd809481d3196c3424095812a19b4544811b18da0464074909306461b0c32d8c1109e21204183886126ca1ff40c740e982322a240748cbf09e23262074c09501d2196c63686d50dc621a43fd866d02360c8c3d5847f060e3e8a08cc0950cda046c19183a71bb65de45448495028603a463686e710d221bc43887b70fe620f408c830117de2f844e7848304622f1c181843323410c0608c80950cda046c19183a71bb65de4544814301d2130c180478189060f94a6e820f04123f8a261cc9918da1b9c43487b72b5a21bc3f9866d092a1b3424183e307ca0ed4026820f040a40847c484c3202910ce2bb83e50282083c1028f091af64052180c119151232fa08ccc6d0dce21a43fd80950cda046c1918a8908660c0432d883b0dce21bc39688690ff611f408c82b10d250c065f2847f060110ce32d814308660c1cac24433828631b437388690cb621bc3f987b701d21b54ad6847f0f2e4aaa0a1c0e9023602541918a8902862d5c5ae8b55218613c423e88690ff619b463683018cb60c020a1ca89023602541918c6d0daa1b8c43487fb08661e043368c6d0286196c3d54433974202542198c6d0daa046c32d883b0cda31b437188690ff60c8c23e87ab98c20462219cc6d0daa1b8c544809502360c8c5cc88690ff619b46368bb502860c06a6e818f85620466741828281d302540c7823d1512046c1a08c6d023213c465086e701d221bc4388a711176261c45c872d107a196cb6795e726f21a4c0be818108c257c208cc307154a196c53740e998da1b54371886f0e5a025408c818f0cda2a2408d80e905620b2418084332a1e2a92219cc6d0daa1b8c437872d0d090c0663686d50dc6) (ReplayFast.packedGroup 6 0x4504a64417f922a22a42d2861f0232261c36a86e310d221cc3db87e31f4e1e040bf8ebd29920334158921711860d120bfc61f15d222ec0bf4781812a1b0c45a8780930f34ac5ab49858a36161a48ac8a90b4a04645eb86d50c3e2de44a18fa69153197c2d2861f0391169630b891514e21b5436186e310d2169452d9519148612fc4548a848b4b245453886d502322a5437188690f96263c04a85a514b6521c25f8fb91509245630b8914923f5de4bdb49158cbe0722461c32b18c9072636181c90d2e1a5448f48b58cb222d245dc6610cbe2ba245cc0eb0deb1bd434a86a1228522d632d8b9a912f16dc8f248019c6e20022e2c2090b89147e332851e912716d491945f7867217da433c6c513710c261848f7690a3152476d47efac1e5f0a3b7c03b17591ad63638ac486db1c141b646858df628e22a8c551180d18b63b78c048b8b1144449451f815e26fa1c1c0a90a3d0d8605f8382860703347b2418fa52e46b20bfc1cd0e4d05f616c82db14d5046604a8ecd02fa1a1432c88510d0a05f408c862d06461964361817f0df6476456a889729ee1ffc396818e82ff1a140be81190c5a1fbc41d817f0d9e0c8c2a6866918b22a4424081cf06060d847ff900307f61252181c669050601cc2e2417f90ce0c0c55d817f18850c0e1818ac70d6a2b52433c65f157632fc6218cb9039e5aca3f7c68502fa19643f7964923b21bec8ac8a7e8fdf12fc31643038cbe476208cc68502fa18b43ad81190fde5a6c32c96490df64764563954f05de0c0a3f7c1190c5a1d6c342817d0cb21fba428d1d915751fbe3f786fb05b647644ce93df158d1fbe5488e33039e523208cc62d0eb61a140be80950fde1dfc8ec8a7f133a046456346858c5a02543bf868518b61bec9364685907612fa0c7c6690d0a12040c7483b8cd2532475e953100d6021c3cb9697247e26d23f7cf432d361ab43f748338f1226d421244158cbe57520ccc6d5180105f604a8bbd14d22e8430f87ab02fa2edc35a962e82fb1eac04a8bbd14d2187c316841517421c6c3348c2b17525a6c32f8909058e4ef4274819902f91fbe334953129923af44da8f650f2d1eae04a8bbd14d2187c3d5862c8eb71b3c3ad47ab974202545de865f0d8612fc5ba86fb277d0cfe053833f06d51e5e1ac8c6508de5c9a20ac66906461054a64916c8f0322a45b5475b8cd245ca393cead264a455a370cb2d109518b604a8ecd0c591a6630b8625149518b634c80950c591b4697a94748d331b8436880950e4e3ab4ae888690d311c9e3688ead165a456458246e1812a2ef460b931716911a6637195191c2d18b65288adb2a3229a22ddca5115b656bc5344493892601744ca45a5a75a2ada2aec2ad06d50e1e91083868aa301b403885368a2b1c6ca7944c38cb62cca258c0bb13bd10ce2b0842126550d764078ce4860b03ac4f84301a49a2e1a16fcfe11cf2399a126c4030ba1060607c812082fb257c8d39304828715346434095812a44bc0a1818118da37bc6088bf502fa1b9a0c0c143012a1b7c126818106ba29fa126c14314fe0c040c0c09502861b7c1268a7e828731b436a81430dc6060456a817d1575050e6368143012a152433686cd220e53f40c086d50dc60c9c9e8414398da050c0c086d50dc621ac5764143812a050c274949b18da060436a80950d9a199437188690f6e29a492a80e102864b440ca84e90abe164a0a1c1430cda1b3404a832718da1b54370818129fa33649e841d785be0c120a1c1d718da1b54370886b03021b0c0a18433207a334c3914433874e0dee1c98e37004616a4642414383ae06046698c6d0daa1b844358869101e050a0ebcc6d0daa1b8443487b706f6495407091f50cca02543668c6d0daa38dc0eb818119a627ca1bdc18114d1075e66c8549064204bc9508a7b0b4906060eb837b0302025436f94fd06ba10cc36a903d1f46196c65c84ed197d10ce63686d50dc221a4407837b012a0604a7e86d5207a3e8c32d8cbb22fe32e21aec66d064e16a4761822b29fa537c8bb86cd0a92441c17d835d096232cc201919d23da51721bdc09503020c9c86983010cda1b7c38e91cb2a62150c193922d24765c9c115827a8603025419390d32396150c33686cd0dbe441c17d835d27ae537c8bb94fd283e12c20c0c6df012a09340c08c6d0daa1b8c43487b72bfe2ccc36a86e310d21edcaff817d168909362d494df22ee38dc33286cd0a92336417d82cd06024e94a2e84e90c7658ac01c90df10f2486406885750046457c053859b26820dec38385e9146a059a0c0c18103af44bc04a41818dbe060417d94df22ee199436a809518da10cc0eb86e310d2203c12684ed17162dfc65993a5176653f448a8b70849b1b7c2d494df012a1b3425b84a10d3e130c12694fd13f1130e6368bc5235910ce36f82fb0b52537c8bb8665012a15241ae84e908660c9ca7e8eeb096232cc1fd840328ba5dd45c881ed0c9a164c7d0816689630ce47df9139273d10ce36f809506ba13a42a482fb29be45dc9d282cd28ba065486f88790b3603f417b435d8a920bec2d494df22ee19943668301064e0934a7e8fbf0c7658ac171945d1dd65bcc5c881ed05a64b9c260943f0bd24ba2180c2fb29be45dc9d282cd2c562a5ca2e8039022a486494c915f014e0c8411d41818cca1b5404a8c6d0d9a33640c0912f03af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40946ba8fdf246a091c0bd945d058935d606a80d925ae029427184db076e0dc489e4d2b808a009c9e085cd1a56574c11e807b25da109c7af84c517c9357e06c8fbb1abe35be0b88d6589a640926afcd21203a117c06d900f051a19c406a8e75019e3c1c013806301663dac1fc80d51cea036c80780a5278251742e68045236e18da695c3ad240e109ca138f5e9a43135c27080d51cea03647dd902301b6403c1468047019e3c1c03180b3204a15b4230817122c6028c68bc139027a146c672c1331f25332e505922a99631dd405f857105860632650cd5f0e29321e20e8b2a987b023420e866f1d8224d432886b90d761ab4359822b2ede30f49c691e8990b05a410f957098f304bc24f432d865a0092630c1c518d931460ef82cd1ff1311636c86f0987b153c392922f0a6530ee71b8a71074a38dc2e68527045e142a61bd7210f6a448c8c89309270a4c4a498c1830fc61dcc1a4911f2a952286b798caa82931b2437d865b029247dc37f919102f224c2012c02501c2443c3da87b723221f6c4509284804b153c046832726fa05a40bc802494471b1c51149318f7e24c2617d2410b1e32aa615c48707322b92602c669262a08c435d913a97ff20543514a5f8d9a297a5fcc43521ba512c24a9271075250fc9b54bef817a458a5f6d41918392fae15590bb22752f962e683a897c31c5c5f08592978b2f9c574d251178a2ba25f1d03120be08247574be1820a4fda5e4c52f2ecd2a6e3698a9b2b192f1e03392a4978b0f741eb908e976b037c5d9c51d1ead2eb6371886b0d86455c96384c29487290c57a4197832e02c25d2c9bd0a652e8e0ef8d9717374f8c5cd93c72bd62bd25cdcad9278e2d1a5ccc39101292e5e38b971e972b1b64b024b918cba594a5c7c6ff2b92455a042c5a9074a0c7c118931d0f12473c772961119b6021444b4a218cda16a4a7e823114421d3425f4b8d8c565c125c4c80f0f6e561a58bc611057e07bc8d595fe953b18949c94a7794ee2a7415f8b16818f031c5c6908920462e248284b8d8802390cb6f4b8984165b7a063d06b2096406c834906f2c4e100414480c720ca3a4c2288f3c9703076cb4c4b7f800a014218dd61106352de60da82e296e301149e995a303b215425b6d0f72ec12dae05e805696c33a945b08215041a40425b0ce89041639da5aec04b00d2115c8c44b59a3de44f25abc6052cc1038e0d480e30406326a4f9c9f32cb62e040e58b1696ab0a04141829b29252d4631597a4966f2cdcadf8ba4967b01ac038844a9113406c74990651e4622248384b3989b2440a4dfc659265126a62819304932b26544d4425b8a82199c522825a932b0c84333841d132a5e8c35786b90af226fa595d28d0a3e4eca589d0bf162642da50dc4a907260e9c50d40e781ce3892594c31f04d608c41d288931dca584415688ba96471c6c55b4b1d838a3bc2589c1c51e752ade3668ab696131b24a4c4b0789b6138c87b4277807a4f2c9b182770af12c0612c81de95fb02e42154afb8a1221f2577d12f25164bf2576c30d026d2bae115828095d33a7c1e78ea0959302bc8f64ac584163a3a55bc66b218d2ad67118a0707a6389a552c04700963a5254ac4690cf52a4e90e8602951711d49124a89a03a11748124a7785860b045254577830615da539c28117220a0a538c39114e1281e5038f8b140e4fcc7a34a71abe6008c0ed8f8094df0e5428784ab0032280687b8a00902715044094a6b8726332a530c41d1dd9297e3328cd8908f12bc4234a5d8b5244ea423c6cd0b52211a52dc3a10129090e121903a94b319749f7965294ab1be467548c183622302529ca37177a03ac66e4a47ade644c21b7c36f04fd290e59c80eb135d290637d8b0e8b871b142e14a258cce4c621b7c7030e220dba50ad2830759283e3308a0e94230c940c989a4941f07449254847883a289a2e1d2950d3a1a7c42385c294034f346ed49f98cce4cfc20e89bc93e716e452049f1983a4e5a4efc22d2f3d276601c83ae93ab0ebc5ff94ba939f16bc60e9634937f199c878864d2566020c45949bda64219324ddc08d0cce3e442938acd26fa08ac11792bf05a650fc9f049b9a38e4ffa4d4c9950d72264a2a8c5430aa11e5e3cb892c8ecf267c3b39396882f307420b49a581e652ea4cac41d2d21105e33393970c9a08dc20b49938a9e107476097a3025e30da4c5c0212a69261eb4a96969263443c99b97368f4721c441e886f0e5a21a43fd930f0f4522d645a8022922b077c08c43038cc24dca045c31f0462532475e889301163b9494f830291a31b1446848c3824a3a9a2d2cebd0b4a022cb0848bb84624b8245ccc2f043522d611c8ee48393185c0e444198b5e18b41cc841913421d320e4c659039118b620e878906b21ae4316408584624c544da80852d2d22a6338821f272d225e11897430cf24b823c0c6f9159d05fe3c0809502fe330a3d5c2e1112d1e0645488b50f56196c3c088b9097e05fc04a81190d8628dcbe4921f2b3e33da45cc78102fe025451b8b4900ea33dc0c184fd2bee03849ac8ceb0df224c245ac8a90cb61eac8fa80e102fe025436f86f5116a13dc37c86fb18b62b5c675918125b25784170850e916b47d407085450952528c895931b05ae4602454c65b012a05fc7668a3719ba22e45de4781812a04640bf8c8c8c3f000c19445a5a62a) (ReplayFast.packedGroup 6 0xfce050902108a203447dd8381204605ec1308efb100e20148c387f70e8649ac0648f0701a23eec05980791a2e0fca4f2d00f1fbe27948e392b697cb3e4c57ecfa1203d0fce059807908222fe21c0c4d302f7028481080a91b4640940bd856f0ad63eec81180d7201e0acc80e886d07e61354266838090db028481087f98d12409a159c0a12042409424082b3203e029c05480a1204215bc7dd93011e0e035c80787f9048235ba3fcc0a701520284810856f1f764c0478380d11cea035c807856b2046114c130886d0e8a461c39c8e3313ca0ef42e985cd07fe18da159c0a1204215bc7dd80d7201e029c05493011e0e034473a845304c20dcc1598f9714110ace05090210852098420987f90e720afc9ff417b81424084812845304c22f9480e8d211e0e05ec7dd80d101ae39d480780270446407c214894909620acc92e422395fa035c80780d11cea0984324900d0446361e717879a8447090414382232712069cbb08fde82f72bf4031804b014240842298261016605c46c382af23121d3c4018e7722f2121473a84270852034c80f900f00721a24813840302f5361e57e80a12042114c1308e791cea034c8078287201a39fc40391871b0d39fe13080a1204202cc24284291abd39e60b880a12042114c13080b3015239dc4038831090a109c214901f3082510a73bc2611c5f1ce4aa84afd81424084229826101662bf480f8dad86e610a424288050fee104a57ed02915fa403c06980d7009636b457e900f01ae3eec0b880a12042114c13080b3015219cc7178807106212142ac84271ccf146ca214e2f84c2461cc074dad9cea3eec03180a12042098415787352aa134865f2901d204a3484812901f06e6032c7dd8171019a403c02580a12042114c13080b31b5a4034a60842a9b5b00fc80f80cd019202848108dad13ca098c0f085cd1dd9279673a945d13ca3f7a6d6c37301424084229826128e534860658fbb02e20334807804b0142408422980b31a421ce42158d6f8d0635ba690c0cb1f7605c4066900f00960284810845301661a0c8148649201a10ac6d691871a4136b60658fbb019239d41308d91800e50f2690c2610142408422983b697cb36448128e2f17ca407c6908e7501a6403c14682871adf36b48144d2197ca407c04f80a12042114c13080b31a421cd439f882d1016618a690c2612aa12f96050902108a609846b78807100a1ce43a18be5201e03340698d211e0d2f960509021051a0a1c8068be51e0e10a495b8fdf0366011405292149c674f049ff4be584c2032473a8be5115a409a6b7c26101424084059848508523c1c066900f051a35ba717c3db1b233c1c0668d91201d385e26b90229b43011c40388030e720abc00080509b23028481086830d1240a481385eb24810f6e05090210152029c05283db1f76480c80786831adf1a24814987b204d2f96c3d9028929339d40138047201e018c050902108a6098405980a7085212c4242925d047a0904401945d201a229c38f93b31f260c3c80d43dba04a05c403180a12042114c13080b307b620fc05188030a361214213842917c90f6e0bc82610142011c73a805d1292135c2c9426181424084130902307ba0f3c1ed8e75203a409c069987b201e34ae341902897f3379c80f4be58b0e407a130c4d704c12bf605089c38d06408215ac683201d0986050810b228905ee1bc8649075a40342e693891fbd02860598da301b6033c06c80d5201e3c1c7dd8e7500c6009c023817b20520284c2480511ae23f7c1e68d6f1aea4f04b7682b5203a34ac2e682610e8618f48068bf9050e407c22b874e856b05ec81480db201e035473a80cf1e0e02846b893c1004e02cc0288d752dda0f342f585090c7502860bd902901aa39d406c8fbb019e3c1c06d900f08f202cc0528da30e6a1cdc39c874301420f346b78d7520460ad47af8d9115fa1314871837730f6010c2f989c3099a44f257ec3cd1cea011c0138063203a2a241ec84c500863cb457e9027203640345f28fdf1b4248d25f2cbe50b9a109c0f0823d00f5364673a8d752046009c2bd8d91203a0f6402190271e3e109c95b807b1fbe08f412085cd1bdf07848064d919aea13448114d7587c20f5c813987b203935be0b88d6f204a408c265c3d71b49028639a87e7232e05ec81480cf1e0e03647dd8da31b22027c050817102de05b4812901b1f26132c09893b905fa40349c58fdf1aea3696270901c9b2336946c84de7827204f42c48f929bcb23741208dad8c9240326d2c7370e861cd48cb817b2052035473a80d91f76033c78380db201e19248068287111e090409c813d044a3e4c17e81309b23407cbf2901d07ce407cbf2901d1b221cec3bd817b2052035473a80d91f76033c78380db201e36b46d2856928e254147c98139294136b6c3d93c09b4b03648118fbb155213842b690249b2303647dd8d6f09ae36426d0c139027a4ee47c942b58e761dec39b87430e6a011c6d08da502824bb4bc88189030e223c15a900d0c92464c9e1901e9b2340740bd902901aa39d402380cf1e0e036c8078d9109a62a226c8c7350fce1ce457e900d1b0f5d446afc649203d3486aa88e7488bf0c3c806417b81b6403c14680d51cea011c0678f07004e018c06c8fbb0166368c690901d08be357c81183d7287a1cd439b873d0fce20fc3a187b302e2)) (q (ReplayFast.packedGroup 6 0x13742728b95279e44f48178b248297052c86c403580f600d2005c0fd1cea13f4811826120420f741ed901d096a1384812856b09e603ec40c8fbb105a002a1edc4fd20460984810838109fa408c1309021079e12d427980fd103a47f473a43818ae20cee07d8fba85675d4480e426184c201ec159830d88c6126a159c2b307fa39d41e6826100f649dc80e84c5204612d480f830d204a119c24d430d86e63b3c11d8fbb1d8a3c1a159c49504c301ec130901d08ca4f62143c24713a5098627e9023088610d4783901f01fa39d411dc3d7033b0dcc22b94732aa105ee150846f016102ce11e84b08143115422990292e32409204fc429090901ee1438f07019239d402380cd201e0674812807b1f7605c405090210ade027c229817b04c202cc159900d047608f4131945d16d61ec439a873b20361dec576818d1f260aec45342b3808e05c42b784532b2610ac3bd8739031a0b0c5b5423b850e3c1c0648e75008e0334807819d204a01ec7dd8171014240842b7845302f61aec35b86bd0166029c6d181bf047628d41858f93203601941a1979a850f0674812807b1f7605c405090210ade114c13080b3050e1214404877b031201ec7dd809f027204f46724287813e028481080a9084e10a4a21901e80f70674812817b0152029c98080d71e0e403c1438f5f05661d9403d823d04820c348068f9302ea06fc11d813f01be498203dc2b30e8a029c05493011e0e034473a8027013e028481080b3141201ec80f842728850ace05380a926023c1c0688e771ce90a1e06880d7013e0674812817b2a763e4c0ba8043056606d414391c11c850a1e0bd82b3036a029c05493011e0e018c0688e75004e035c80780a120420674812845304c24ffc8b0873705160a341438743203640a4806830b0476192411e8a09203d0ace05380a926023c1c03180d11cea009c06b900f014240840ce902508a60984a2e8fdf27fe45841238737051a0a1c3a19029201a28246af409f8a36027c1598f9306763c1c09f8f5f0086146c04f82b31f260cec783813f1ebe0674a6792648677067428d82b3299e3e4c04f813901963eec09d93d51ebd0ace04f8139014240840ce902508a605ec452813120360c440bb900d05663c1c06480cd019639d48078fbb2b2615bc1a1877b1c790ace0bd809f0272229480d8131062240340ce902502ee0284810845301660acc80780d31cea011c73b9828856705ec04f813902620c448068067114a406c096819d204a05dc050902101660ac412082b31cea03447dd856f07e661ba159c0a120420674812845302f61adc35e82611b460134023802730861484a2e8b6d203d027e0509021033a409404f856b0566088e81184d72039027e19d8fbb01ae03441c08f07033a4094249809f07b6252480e8223203d124e05980a1204209840ce902508a60e04783833b1f76034473a80d7201e155c0138831105e1ce43a193ff057e01da19dc0a120420674812845301660cea1f9c19d204a05c405090210ade114c3ba882d0ab10e060509021033a409422980b301963eec19dc56f02e2155c3eb877d03110c360bd86bb0d6e1af40538da3047a0904186419d814240840ce84511b490c3651a900c833b124c19d819d01a23eec0648f07007205ec13080a120420294270901d01fa3d7c0a0802d25f2407c1bc961122a5067619d817b04c202848108e75033a3eec2b884e125ae407402191fd0ef6207427984b5070205b47c9830d22a50e069329278833b0674b46433b82f61adc35e82610142408405480a7014a368c80d833b1e0e0e047dd80d1240639d4807828b07e605cc7c984e1203a554439a87e716d25d441b8901f17922db421389e487e739d4013900f00c605ec13080b323c64f04a2e81b5271d0e0680d8179070239d4069836507e6124e269902287e70e0473a80d3201e0d0c145816f06763c1c13080a1204215c40319125127e124c49d438182de0cec783806302f6098405090210166011c01384d3204615c4a1e87350e7620fc3bd812d28e254147c98139062204c219dc2610142408405980c9019a032c73a900f1f760d0c0b784d3204642e40f08001067507862b8973082f709840509021016605ec1c0902307e639d40f08f07019a032c8078fbb0ae213642718641287a406c39d834302de5e3a26ccda308aa11442279029203a407c26c84df0c8919060f08f07007e0e0481183f31cea032c7dd80a1204215c4066900f02f609840598da309c650f439f86830d12202c8149027090a4a4421393c90bc5138e1f98e7502f602946d1802900563d7c7ef84e309b62d6219dc04702de3cb465841e18676029405480a70ff23eec901900f07e639d413088dd047a091c1208fdf201a01140f085cd10d90d3e227901e8677029405480a70ff23eec901900f01424084695842702f602848108429203e0de45e48f930876029405480a70ff23eec901900f07e639d413086490c82403414382410676361c112433b9b460bf417f901b069e0cea3fcc3f31cea009c1c0902302f6098405090210ae250f439b873b0e7e1d0c3bd880b28e23e4c3fc842708522bf23fcc261014240840598079090a113c5fc43f387e64074069900f02f6028481080a91b460ddc1f68b390ff10fce0648f0702f6028481080a51b4600e41f984270852407c4f584e31799) (q (ReplayFast.packedGroup 6 0x284403873902be407c0488f072aa200d2048c43d01210286003901d0142043c0809023079e114423c80430076002c2b480fd1cea03040a884851e0e109caa8971d07621cec206881d0b9a05fc27a410f8202408c1e78451007601ec1bc901f02be201c15c8e752432043c1c48fbb25fa045477d42b9801615a40608151022a12120afc10120460f3c79f40a1a03a040481183cf08a200ec005856900f602841bc838f203e4bf478380bb1b59028625a901d0202408c1e7845108f2002c2b484f31032206c3f388072ea2407c8f8855f08da5d9ca2284271e0e02ec2424007800e00d607e8e74800f00ec005800720420f9c9f390d901420e8401a40a187ce119403d8498800f001c78380430076002c05084270852407c038846b0aea161c0af90290cfe409c1f592bd21b21ca4938415f80f661ec81386890ea2403a050c10120460f74aa8873f10161cec3bd80b50076002c2b4848508a6115422790252052407c2c480711bca3e4c807947101423eea003c101204600ec03d80912a0210f42139021203e113c0af8e7501820f740a88807100a1ce43fb800700a1057e021807b3039054601d9501204201ec04881012046002c2b480c107ba0c320a5c43d203e113c1e683ed07d639d481380c1061a201c4018739107e015c14282ff2d490406281800a8077040478381591f7605447c9816d02be00ec09c800b00f6052c221842b05720cee86f8e74857340742b48da3017a06243bc877b0e720ae47ef88a330920f5c807902324b2161215cd2470886368cbf3826304ee403c8068a892b25052e0808f0702b23eec0a88f9302da019409c800b0ad2408406281890ef21df439c880b02964074025845122c603f473a914516d6228c18682b91fbe0b54807414b80f6052cc058e748297040478381591f7605447c9816d001615a409c9021018a06243be880b0ef21ce40af854900f601340a58b6b11463f7c8ef956b061a0b5472183eb25710c36213843d069e12120a5c04d06ee040478381591f7605447c9816d001615a409c9021018a06243bd815f007601ac1e6838107be0f748139023098a15f4b8e82711892052c0114101801604e42b480fd1cea0c347dd81012042054c1ee85032045054e05a955106761cec812877b154104060808f9302a60c347dd80fd1cea002c6d183f3204613141fc8585088230921f9c06d016a04e42b4807b07e610ac80e83d72aa21cdc39d87430ef60624ba6816f204a406c23393992536124e806888f201d10ae1f393b487e7009c05a8da3084e110403c85790e8e40943bd974c82030c347dd80fd1cea009c05a80730016152409c856900f6048ca3881670ef21ddc38387390e86554403c83cd084e0e040808594870315242cd859709a24512186c19500150abe8108e7507ba385c8a24261aaa202d495a409f850a02c2005c09f00f6002c21a830c8017002c04f83e7203a0ff473a83cd203e09841c08151055d098680f800b013e0f9c80e83fd1cea0f341308381aa020abe0ce8f0684c301ec005809f07f6409c28980fb1f763e4c0b683e7203a407c22b83fd1cea02f41fc9023079a04e4130902508ce02c414291fe84c30984ba6409fa0420fcc811838101f6027a08ac4291e0d027e07e90211f76031408a902500160f3473a82af08563c1caa8833b0e7e202c6f3901f089e027a215c0c500f60244213843d203e113c2428807100a1ce43fb943d000f001c20942af9cea40847dd8115204a002c1e6813906760abc783433b818a009caa887370e761d0c3bd8079273a51c42138be4855f04e473a8115204a0fcc811902102a23e4c0b692790ef613848fe901c822b0fcc81190210016045409c80fd1cea03ec7dd81e18ad60f340b8974d250e1de43bd881b23fa13d480e862503c1045608a833a83c30fac813411582e24084062845307e6408c2b5800b079a01ec07e8e75008e10ac242842725fa3c1c03180272aa2078439a8341022a0aba215c171018a201c4048da10e721decaa88057114638f478382b71fbe463480743f38a0e002a1edd027076a39d48c387392aa2014402b8f07000e390c103887520f20a848d942ffa366081a08ac28505760b4c80740358c7a26ac813400b8202045480e9023006a39d4005842705fe408419d845107ae3bec40391870e7236441db42ff888610d4783823b203d002e08a901d07ae002c03d971d06f2407c11d97511e0e1fb476292fd02a21dec7dd81391f265d340b6902524f240ac8104261a2de5d4208ac00b21b2002c0218377075649142a78f0f0016010c9228377075604547c9807b00464cbc080805f18760984769987b2052069c2dc83db1da63f7c811807b059e02bc14d829f04664af4806901b172a0bfc5928b8b1862072c54743db9fbe109c807945d22223c1c22189c284c3408c1bb807b04e2409c90c8e7507c209847218aa7155213b443e8aae84c30b3c05782a128ad052e39d8747017a011c032842700f63f7c769958b309261ec783900f2052110c9b082cf124e0a1491141158016010c9228377075619ac03d8da300da008c0a58fbb04c2408c2688115204a39d40b880f90272153c0a881531e0e49f438a8027099a13541e493cf227a40bc24e92dd0ade4082130c00b21b2002c021924506ee0eac335806d09d2008c6d1854f02a230ec0a9927d0e2a) (ReplayFast.packedGroup 6 0x207404c882d0fce114c2b5901f08d611bc80e90290cfe603c2ed8b6909ea19cc371855506ea229c8904099a046013c810856b1cea0f7422980071ebe00a4028873f1016121421394430a36024673a902320420f740038f5f0052014439a882d0ad6114c2aa404f80f6118c02784350935013e21a80071ebe39d40148091009e1cd441685691cea437428d855300e2001c7af802900f61d54a25902707ce40745448e0d0aae40a40bb920d2035024603d87552896390c10383e705aa4074783809901223e4a078c0071ebe00a42318465203e4e8c80e40b3afca0142008c23d1fbe091c8078073205e0a6c03d82ce8013004402280b31cea002480780f11c86492411e834e81e3002480780b31cea004402285cd055e220c11e82411bdd002605982af0166079411e8e75002201140038f5f01e2037c7c9806d0012408405d802d00f60984aa8842708521ce480f83790aea2f240d99025201a114c0a98fbb02f60d54814901b02ee2f1a059c011008a001c7af9021005a01ec921902700be040c1e684011f76408c2b8867f0d1240a480792af0542407c05982ce802301cc03d8fdf002208f48178247276e403a008d0210176001c7af802d00ee1d148c38227204e05d401c80f101be3e4c036801100f6017c08183cd08020fb47dd9023203a15c496e8451077205bc0b89079203643cc812422782ea01ec873417582ea079673a82af110503c60038f5f005a40841139023049a09dc15a8e752aa21cdc8ad80f1096a220c11e8261084e05d402281e50b920bfc807834f8482474480642ff8cca01ecb8a4175847a01cc03d8175276e40ba15ac07b301640841139023049a09dc0038f5f005a0ad421382ff01e21d643af8761103e0d3c812856b09e50d3e1bc80071ebe2f247268f930a36550c0818fba85ff40841268379056a109c01c84b50756100c813867f0d1240a4957900e856b408480e8451044e408c12682770176001c7af802d00f601e43a2874b230e1d7440580f1090a12d42b59025077a252c17f8403204e1a2483c82a1201d09de1e781512039093611390232042001c7af802d00f6407c214824d1cea09dc1e6921884ef001c7af802d2042408c80f8429049a39d403d92f930164072126c3dd04c1089e81080071ebe00b40858e75022a407c214826109ae45120f0c071000e3d7c016955104c2109c2c38bc90a3604ac7c941759cea3f7c807945d2d1d05760ba843d00f64bf4003949d1b4601ec003827720420d3c811843d25fa04e41bc93d3007e0ec4336822702ba150c21d8fbb2d3a40940f085a92e9239d48e9824c844f01ec003834f007e10f41bc83b100e24bf49e982b507025a7449a8226870319b400384af0a6a2e04997814d049a048215ac07b087a4f4c01f837907624bf4038800717923934734923b0456064c7754277869e10f401f837908c643741fd93590762537c24d827716e105d60ba84fd26c105d601f843d00f64f4c1bc83ff09f20ec4af98226822b01c403d8063022a0f341f4840107f20ffc80e8e75154a408481380c12aa2114439a87e7077a41e423784d30702409208ac4d702ea40842318435022a46147dd417582ea39d427e82fe82eb05d4269902502a60ad47dd4153800e3d7c0a0856f02a50ad680e81750176001c7af802d00a21cd426990250096018c038807b056a11bc1c0c0b10ab60a1438f901a856b40740038f5f005a02ec02887350096018c81482b520360a6438f42b5a5520ad21a7c43d25fa52749b042ffa6c23c1c1bc901d000e3d7c01c83ab084e042c81181031f76509c8de8efa82eb11e480e8173879e4514085902282a30f3403d8173243205420b9c3cd06f201ec0b985870a5205d4a25902082eb11e41e6800709ae0abc9a58039075505ce1e6807b086a486415741519cea05441e68173086a0aba0b9d36706f201ec2c396ff299e4c9c93b83ab07521c3c81080452ef6025464b4151879a01ec268902307ba408486e84350a5e5bfc815412b800e3d7c09f80df0e6a1cdc3b087430256001c7af813f00f605d40b99025203611b49cc94eb09250456231807b022a39d42038498822b001c7af80bd022a1cec3bd8151057304e40a0815faa023c1a0a8c46300f6126c2b4857b031205c48124115817a001c7af802908c601ec02883cd0931043e3bb8763021d028e0038f5f0276408c05181011ce9043e01d812a82030de401c83fd2955028e0038f5f02da49e4810974d204a138486e901d0a360f5ca0840a181861faa04cc45d08c615a403880071ebe01ec039802d01423eec2c5979320460a14051809902ee406c152855b29d640348078241020201dc09c813105fa040c73a83d716fe1cd48cb87e7251e4712080d00d000e1d048cb837921ba10d49ac97492712518c7ef40a380c6118c038800700f6028c05a80b91cea403c953920506f2437421a93592e921782051c45d009600ec05140a180c6117402580071ebe01ec0b880b70282458c142917c8123001c7af8569027e001c7af80df08ba3d5c01dc51b21b900d62138429075600fc783400b8a2601ec344867f201e45748144007800e131c01d90d8800f00d48108007203a040481190df1cea0f5c01a902121be39d401d95011e0e010caa8873b103a002c25a80f8801704048119395001500d6003901d0202408c01d807b079e)))) (q (q (ReplayFast.packedGroup 6 0x138426b80c30162409443e828508b200f480d8177009e4a9c8078e43017e3daa027d6930b4e30d201ed0270a2601ec90685af2d25002e813800b005900ce080802d801e3eec081800f1f76407473a802d07ae041c811402d800e3d7c0148033005a04e401d901f203a0dcc025800f1f7601a46d1819d2ea2026c78387f122b6053439f8f9300aa5b8406f80bf0e4203bc80781c7258a3f7c01e9258806700cc0078fbb02064512019c00f1f76408401980c1009d00ce01d901f203a5d443f8873f001e3eec0038f5f2dc2013a016d01d001e3eec01d901f000e3d7c0169021020639d48a28029018202ca016c00f1f7600ec80f901d020639d408390230476057a008c00f1f7600ec80f80071ebe00a406080510e7e202c242842708525204783400f8022028c783802d001e011c820400f801e0044810856f018a00ec80f845902e201a40038f5f006646243a7916322f204e409d8f93013e0ddc03d801101463c1c01f808f047a01ac09880231d020bf418781a7238a4032019c01101463c1c035807b050a024c04f827d20520a34019900e813f0044810901d02e600ec80f8373230e00445b49020812700440518f07007e01ac00790210ade03140b885530076001c7af807b0ef206240c6813902760aec04789b71f26403c12e826d0266301ca29853280670a1400880a31e0e00fc03d8da305320a4c80d900d277609742248447069a0b42016c093203a0f3400880a31e0e003c810856f02e200ec80f8069000e3d7c03d83ed1cea011c016814b0065024e1e6801101463c1c00790210ade03140b8803b203e01ec1b9809f20462da43f691870ef6201c0499278813f0f3400880a31e0e003c810856f018a05c403d840107fe0f6c3bc880701260622019c13925f9004601983cd002200ec80f800f08b205c40348da321be39d402380bd01423e4c03680c3204e027c81184d7021e407428d8373026604dc0788bef16ba15a48c383bf0ba618ec3759165092903c6036807b050a02c4234902905320a4c22f901a813f02f4023803b203e003c22c817100d201ec2b680f1013e2fba087c4d7203a437c0508f9302f2043c01d901f0066437c73a80bd008e0f34008800f08b205c40348bef0e9e15a43fb8411084e1252087c06d000e01ec14280b108d240a414682990526403c80d900d257e0c3c9dc832503da1232061c3e107b2088a050ce75017a001c7af8047002200ec80f800f08b205c4034851d0a22550c8b8876124461dd4142818706820adc95f900e806700cc81180c31f2601b4050803b203e003c0038f5f00f6011c01480bd00a21cd43f393c3050a02c423282b2818700cc811800f0076407c0038f5f0a3a5044050c10b1ce900ce008800f02e2001c7af856d067600b6014943d232a5412008c00705723d7a007d0250076407c00784571b49003e6b29025001e004408a9020802300448148d652046003c6ba833a801f0044814800f203605bc812803b203e01a40038f5f00f600b473a8029017a030c095402d802240a4007901b204a01ec01980a1005a030e459812c814340940258da48067031405b80c320423c1c807806b254d00b68128011205211d4007901b02de3594811803b203e01a403d874f107e1d0c3ba802d1e0e01ac01980b10542403c1a1818d0ae2017c1fe9020805b05bc0038f5f0282028c97680a1030e08f4807834123f50046007901b02de00ec80f8069000e3d7c14c810f1e0e00b405b80a300220cec095c04702a100466b29023204a00442658e748023043c78380a3000e3d7c05b800f20360a640b78d652046409401d901f00d2138480e804b07aa1d3c813874321da0044976410f9aca409403d8da3021e0f3408a902108ce491ca8084430255043e007901b053205bc01d901f00d2001c7af810f1cea011c01480bd02a34554a1e410f801e406c14c8d652046409403d8da309c24074025810f2042119c923950108860ff4095c327110a15e424b410f82de00ec80f806900f603142b88f8522c6202c049c139061a4bf2007c093067640946b29023099602f40038f5f0052409403d809308ce4e64806943d0e6e1d0c0078f07028201dc447823d201e0a7c967400f8e6e456c39a91970e7202f40038f5f0052011c03d846727324034195806b248e54048799201253608f409c9029050a403cc2f8bc7044a4e24007816d24d1024e6b29023204a001c7af807b2042028c06285711e0e01ac8799029021e39d401483dd287a1cd439f8683007e465c405900f061a024c9dd82d5047a40347ef81ab30bd043e810807b204a028c783806b21e640a433f90270806028c0874115a0460f3c6d2410f90f23c1a051c0071ebe050400440998a2601ec344867f201e31c4814403b8076057408a8f06809f040c73a403b80760574783403b800e3d7c01d8fbb028202640049025009e601c7c9404f80763eec0038f5f0282002406f816d021e028a01dd02300e2001c7af81031cea054480e83d72aa2013c7c9813f025600ec004404f8206103c02790250a5e43742078103009e05d48124151881e040c02790251cea05447c9815302eb002409c858882a71604a3d415186fe001c7af813f02a20782080c07b30150266207804f000e3d7c0a081010011013e73a80b52046407c0038f5f1cea00a4023804f20420f7402887350e76) (q (ReplayFast.packedGroup 6 0xcd6b32870522910c6e0e28a5a861b19746df872285ff1c0c53982f685ab222c92a416d9c6e05b20a6c7170299037e7c180de81370c9c04d42d19daa332a167c66915d50aee367917285732b4c4c542b78b4e2d420f3c67703cd0ad63348a4485671b0c8fb4117822e4d32157c6fb26a9068e38d81a285331b1c1ae42938cd22c62142c4031f7d09f6089890484f3181c4334277880609e2129c65d04a509862d7863e849b01148934249848e0924afc423b8cba20e211ac2b12299089eb3287052bd90896b39974884471b0c5c7420785da071449841e58cba2c9a0f0ccaf19462834ad38c9c838f1b2496381cb2a7106f62d497610f1106ae18f88ba833b19c452c418d8df24b1a0c4d0b70f5a2c520c3c32118462ee40978643062d05ee057842482eb5a543878a8c82e74b7c6bc416d814628820afc5a90e9a06ccbb58a6082bb46e434e8abe82a7196c37a41518c22414a0a7d3cf0501053638c929282970c8c5d84141ad7e5772004c631001104ee2a293a6825b18ac622412b8dfe4d943f18479069205e4bbe41258a8e4b2208ad6f32461043e02285d0821b41ac83283d71d25041e0928c3682031b34abe40f18ea62b6cbed8b4881df260c3ca818313e5037eb4b87c4818f3074ba140c58dbe099c04a40c3872e0252059c6cd1999028e2d4878903b2076c211802281430c741148335062d022620e8667294a1c945128089247e394c11a874c813f153c193808d190a149a04dc08704fd026674e820920a9024eb958e9c81231b243cf407b8cba1b240e58a590f5a432a00ac659039e0054350946080ab073c161865927d243d201ac08f00f6015401a86590e4d023e3a9807b806a0154aba807b011e18f404882fb14ee077c1668ff11f8227cc1a487db0fba1edc43586e30d3602640708092813336fc0ef8ff11ece02643ca84ed166e0e54370409983be065404d409385d22ef2048c08f0c7a0f3431a807b14ee015401a82cd0122024c17d8098813705fc1ca8a528133174c0ef8ff11d0e00ac05e943d03ee1cd400387e70bda17c482a980f2099024e0bc84e903be1b5417d86e31fe20484743886f10e627cc0708047005602f4a1e872d0fc6086c39c834514c62bc4481816f0cba4d1cc3490be8123023c201863c811f29dc02a82cd05f6414a03dca7700aa0b3417d905320a2141c31e405d8a8e15240bf4055806a55d417d8699059a185c53b8dbf0c2e189453c865d0dfe1efc2dd4035859a27140ef8b9b05f63fc2019c51300d601bc9f883bb11d1004600894de805b000c55e4011821a36c401b83ed0b9e004403780ab015a203433d800326722404acd803512f900462e785c9283e00440d9864e8023507c0d985cf0b9204346d88011055a07c2008c1090022507c086839b00120e34a94805d072e2e049e985cf0b920ff42838db1005a2cc40da81b30f8a07c44c680af2de6147c1b6840f1caa21fc3ff8cc7085a120467d402d836607c4b0c80af2de60db472a802d15863c5476c402d9bd62eb2008c10d00ba0e5c1c68b8127a6507c0d981a70b9e0e6c1f683fd0a0e36c401b80090d9a0b34776969d08de498c17d803300f61c1c38980551792157c18d80c7002200b45fe40119a062f9c0084055859a164407e81030122023c68189c500a902467ba93b11e56411c82989fb2501023e54f8ac32d8501ee17d846f24c60b341fe8ee5018e01ec07e8103091a164c09885f715ba501c7358a3c80f7157c21d923c80ab17648264035806a00ca027d0332166177484f403ba06a17648504035aebe4232016c33900224a4cb7a96df09da184c8444011a91241ba004c84f0e061b6c282887d0012282c00891512676507a008d77b0ba20e7c0de40098a0a21f408480090a0a5c1436d884f0e0600441cf8397081a1b34233849b014a507c99784db21ee1742008c0090a0a10346d89705072e335454a9541095e43749a0400f9cfa2b1475b40098012213c1e087070e321b6c1cf84dd2c16507c005cef901560cf2004c84f0e061b6c1cf83c10d9a1374122802321ee16b47324007800e023c8124007805a00241f390210076407c00384291e0e00fc213800f1f7651e47c980331cea030402a851d0121001e0198e7500120f340038f5f005200b41f390210182014439f880b0076407c22783eb204e015481184850ad602648124009805a135c03d8009009e408401d901f005a002cc3d902908b60ddc0198e7520460f7404790250ad63254008912f0069023e270802c80f700cc73a804f2042030401d901f005a002cc3d902908b6001c7af8029084e015481183dd00a21cfc40584850ad61384812405589ae00b2004c04f0076001c7af92d900aa3c1c0048139027e339202ac00723ea01542a38569009e408401d901f005a002cc3d902908b6003c7dd8f5f1b4600fc224924500f604e40ad814d0b063e4c5da902480f715a40198e75001e3eecae2801100060f7495d858d204501560279021005a002c1bb803b203e001c8fa93e7006a09c41d48095198d013e016807b08ca12646d1807b005a013c78384650076407c005987b2052116c0078fbb000e3d7c21f844109c213748128533093a15a42bf803d1f26053c099403d81be04fc5d9400b801600f4810404f88864ed201ec02d21c611948138513000e3d7c0198e75005200ec80f806900f6) (ReplayFast.packedGroup 6 0x9a43e88771054f4c7c483425d84ba4c343b4919104d109761d18944845324ac0b6895682d31b14a5340f38a7a10c4ab5400192fe0e8c22c8001128a03cca7c806300ce23ac48386c909b503ce0798001132a25144b888eb00d2018c03382530f4e1ffc2b6415780ce1e8412940f3800223ac49b806500ce241cb5488d2800303cc000806500d244bc27a40f382ae03cc193854f0452313c0b4806500c6044476f422981e608a41879391284108a64ef815701e60c9c365916504522b94022804305fd08a621a866700c22eac9f040f384ba00060ab832700c2019403180670a8600040978bd113de059c76e822d04525adc079841f220100068978000813b0e3c48340018002055c3378c3b064e0184034806300ce107461e93e11e260a9cb8d92a7045e30ac141898b13a900062a18157064e25c4000816712b627bc03280630902108487c8ee6800301a404e815700c6000477b92d50ab2155a000c17902ae000404ed47b0aad00062578543064e05ac03480630a663c940898e3100d2018c77b80671e2608bc3348000801b03cc0114001801a000404e806100d2018c0218261004626f41bb85d31e5e0efc3f8873f09a63ccc1eb943c8ab314bc031806900ce055c789822b0a8648b419387ee8aaf12bc897854302ae0c9c03096c10846155c91d8559059e4faca3145578a8648b4257815700c2029cb5a84230cd2150c19386cb0fde03cc2a88529045e24d42c7855705011566334806900c6019c5f685591e26191c5d245598cd21084324858f04fd155e36c913c89eb24dc4b68965261220ac3e98269a9f6241a0abc08d02ae097603280690aae25c20abc1570a8625c427a808d04ba12044ad425d864e1b2c032806900ce3eb47cc826904ba19247b68f9b1f621a047d286ed1f5d13d69b4879c82af055c38184f50ab2020404382610c9a194c11788b30aa115b6217895a8a4b25b48c8912300ca01a40338525266a24da2b5c2610f1115664b8808d00ca01a42abc06312b644bc4b68965085e209c98444f589ea055ca3d8703010e02342ab8551084209840da920a8aaf51ec0468511010e0184774802289ef0204043808d18f208c4a6480c70a22098452344f580c2055ca3d8703010e02341bc84f71d1a13d42a88ac9084913d6040808d09ea24d42108bed0b1d13de04389a082af055c19386cb08621c5222cc4f7064e116227bc3a309ee241a2aad62d11d913de22c832111d601940318067126e53eca9787cf0396058c12988be89c7018c03384db84a61974864445988625aea21bc50112790eb63348231130d0e8e17c897e871f4d14a7d437d8dbe00f21b7c6df0069038e2ee80e285274c34448410d800644bcb96810d07420e4c71b866d17022742086c10d00e200f41c793492e5a000c25486cf05261b748c0855709610a4e01e810d086a143ca26807109ee4d2433791f500064d9c3198c3510a6208469c852921d20a4a086c545007a44bc9a4972d09ee000c337810d04c20914329822f074504363c486bb1f5500f617d803d225e143c26295dd0242577c1be836f075a330421b810d186910de96c800326220384099936d05ae138a086c33917ce04321d6c1c90f1232a419c97c9021b03f4086436f807a131c00186cf09b50cc628881e282430ddcaee403d89fa143c8979359095215648fa857b02661324938800306de31a4198955d09ce1adc9b683ad007a32dc09043ad986a31a4054870f0212116421b84690c990cc694f8c6906ee161c23283ad008a05fc198835917cd0cc61989613145d0dbe17d836e88b30ce455a886315d10dbe9ac94430a1e12a4897855923ea15ec2ce803d227e309c08192030aaa15ac50a403d8a1e44bc9ac8133000612a456e8121007228541bb84e70d6e4db41b788631f3e41ac7e3906d20ce3dbc791856d08b200f22bdd35923ea159c238929f2332442c897850f026640ac25484c908761c3c001857b075a011401c817f0c9a1aec9b68bc5186915ee1be864c8ab3156407f912f1d8e4b8c28784fd2bba15ae1bb90751869156689792e300d6143c25491f509fa599c57792712a0200fc885802306ee559c61a863910a5155e87b85b70525155627e80032f561c3ca924529a3aa0a0a290cad72605144601084f58cd216dc27a450f8cd20e2c1ce839504c21444287802300de137a288c669071644bc1ca80030d9e08bc49a865309be108453786dd185d14160d9802289eb08bc26f44f380465844886436fa2a6444c19c916b25fa4e641b744e583922b6a271d12b1781074e92981d289bf193c486865289b71c745d844d98e3a35da26ac6ff22561efc16d82ed151e072c58643038b3e182c18144d1aef2539c13d44cd8da256ba265c045142912c6b0882e2892f073c30591e089270b6436b848d8f820bd2242d00b040a3ae2236c4952061117e84d90af0bba40c222dca3b01d6337a229c10d1111113e3008f528893185c98d442b932e26243428998885302b42d88a8a8823520c74b4401a34231621fecabf15610fce2d482f114ba490445043e98b3e283a1edc6d92d0d0f061938bb087731b541dc43bb858603a21dcd11710d656b463086e287031b0c2138c67012a0dfe88b95a086eb167c7d381cf0c164cc21b6c0eb039e0bb46978bff0f790d760e58ef086ab1974048434f860e2afa19dc3230f99))) (q (ReplayFast.packedGroup 6 0x3f342b890531e563dd407989fb25da1d1c3bd82c3031503ce8298f2b047a091ca0391d12005028e36e945a813f14a44e0409d93b6266c58b89ae810f10045db40698902196ca6f860523064f6c4ac406781c2027a032c5af0e99018e5cf89c700ea2bd2030d6af17250006469800100c221a4a5b892080c301840e2838f00c63af4a64800100ca05fc043809d068231e4288831f0462051415092e10d7615d43c44065813a0d0404540638f96027403280630aaa23c2031c061038a019c3e5800129f6242c36a86e318da13d2030c06900c20e3c3db8001013a0d0418f806311da243c12e82e712360b5c3d788970891018e3db806309c601841c780012b5a072448185a902da0e4c419406180d20e3c3db809d068200040308b2902ad01a63e587b7013a019412a962d29f623b2031c0f3071e1fec3b5809d0682018403280630526075c0348c790146076c2188903263e22aa0edc06500c623d498f889e80d3075c3fd87cb00d20fcc21882a680d303cc0eb806900ca208c984838f0cd21f2c04e834100c2018c36681db03b208a414c853d049e0c9c6718eeb0aa2096411582630ac2160c2bc80b102d6059c06e852f25810a663fd806900c610bc4b841d7871e075c291429380d20194411930912d903ce034806510464c241c7829301e601a4032882326120e3c3fd87cb013a0d04000817f074610c415e429380ce000463680c30f92253a12ac2cf11e1055e0e4841e80cf019c12a81570ed6027414c8bb7225e0a4a14cc09d0682000436f810c80cf09543d0809d00c6019c12988d684ab0ae412a81570f960a641d083f2853309541be87cb29f60a621bec7cb29f61edc16742b984aa1f2ca7d87b705720b3ead6890a85731f2ca7d82550002071404a83f30533073c45e4255859e0a6400087fb0f4201a4031806704aa025415c949126de238212ac7b70f420714ad6890f04aa236a167c299013a00040ab83410dbe0e8401a4299813a21cc3f187b700c208c414c88930b4a18b404e81c505da0b9c07082d726864c54195834702f24df409942998f6e055c04e800104ba0d041be425d9442071417382d7030b05b40c241578f96018412e81570532254c22c892f09b602144b0429984ba055c411800100ca01a49848299059e148c0e489688a4718b43e5800109eb07241f942cf80d2019441193090f961dac04e834100c6255447a94fb263e24ac63c889e857b255463c82a7925653ec47a40f381e6136c4b440f3813a0d0420e862d01e60a9c0468acd064e1c9416792be81e703cc481429980d20194411930902ae1f2c0eb8228849f0a9c48342298b7223d44aa94fb0451075e61d8061010a075a0abc52305320714127815709e9093e3d0809d00c6019c471824f057a231a291c7a1013a018c15c852311c65074463452385721e8404e806300ce13d4a48941d116d13d647088d700d20194411930911ca1f2c3b5806329f64c7c46f899511190a6641187cb0ed60004032806900c6025414c815780c6055c04e42b98f42027403180670a4509763d08001013a018c03384270572097427a80950a47094c47344f58f6e1e840e2825511ae56b446d425d80d2019441184f52612109c3e583a3038a09721d1c09d0682000404a817f12d231e41f9425d8f961edc3b5825d2b5a53ec1d1891b29fa242a12ec8230f9602740308067120623b412e90bd014623c227ac4270f6e00044b08095038a138e47c95ad12250956031806704a9051604e83410cd208c46328c7902890ae63fd8430813b000404e84f503923d4c4658001013a13d47a986e30c4618344bd88b70c0a138c03280670cca537c0e2952f0b5e181408794df15620ae445e839709be20cc8e844f589ea0002271c00109c613d636a892089c700044a281c9013a01940338f530dca1b8c46588b70c4631b43668665156207141cd952f118e22f4276831d150e232226dc1c900011166a7d88f8886301a4031936e854f1f2c3b5806500c653ec153441f923656b448143f3920653ec49943a380ca018c44a931f12250976032806904b9027604e894483af1f2c032806707e623b40eb88f0813b00040e48977120e00040e483a3047a21a4a7687fb0f9653ec20f94fd0139107e43483f30f6e018451080a3038a580c0c243f38f9653ec3db876b00020194031890b113656b498f81c514b624ba1dfc231010a0fca1d1c869071f1edc475890711a657fc49042a7a63e226a14cc8d711c653ec98f930911be22344ca88e484d31b0c4258d3d0531097647c930911f903ce49288f0813b1b3461d8cd912564c3c62c40018746251404e800111d50276469809d0396241a04ec9070d920b0403180670f4a1a842714001813a0004032806900c625b445880f312ca4c244158773054d03ce4bf80f312e204ee38b813a828b4a7c4fa40f3800222c41d1809d12fe0004030806500d2018c218896d128a241c98681830eda1da43b88145222e448c29287e10946148c18f89650aa6558c49081332b5a0d240e282b105060ddc01f84f2813b241c134897f0746251404e871712e24c340c187710fc2404c469409d813a24dc18f83a3128a09a40798971261a09743b68965222e2044ac340f3813a24dc18f80f312fd09a600088b084bb10c4bcb409d800222c44bf825d04d225c49b580e1013909a6032806312ca) (q (ReplayFast.packedGroup 6 0xff46d78d4b2872365c0248295005e02dc09a82bd1ace1d0c09e8076869f1b343658ba281771b2c3668ad71cdd01f61a797bd23f221bc39688690d5a1c24b79913b085e07b46a590bb1b5e341c15886591ac61a4c295807d069e2efa03ec0bb08aa0a5c7868b89082a01f43a087f50ce914ae3678cde885f0d3c3668cfe869f1b343658ad7069e1ab438496f3227642ec6d786cd182e07bc3668ada87fb1b34580434fab1a21a442085bc867701bc0388652860f0c1c0f0431b8d9a2ef2183d25b11b10c0e11596f3241d07962a4842e83c32ac45c981e5060607841839705195a18ac55f8ca883cb078417c8c6b17260c6c651833b141a07942978be905b20c6c1fe81e1060e502cbbd41e58cb2196c0f28ca91876326219dcbe905b21b244a8834107fa0784183818302ae2c9c19d86590cb632a464c977b010a07145ea87b886771b24183884b0fb632d4558431b995a0c0e5588b9306060d3c65443038606174c1fe81e1077e30e4295871917260c6c64c8c3b0676204c5068c9d020e046a18dcb9303c224f41838525063514ae1fe85d306060efc61c8ab118d60b0c42d8be8877f246418f94fd077d076e48c81da86070c0c2958b2705820c1c558861100f62e4a181c30719522ac41818ae719520054558452b98d60be40f043fd97260ff42954551825e046a295c66519510c6e2808ca2860b0c6c24741e1995e0784623425197221eb412841e183c232bc5f483050c4a2ac2182c65d10ed07865938caf03c22fa41828c6d0daa1b8c43987e3068228845ea91a315610c160e28ab10c4a123c5c941538daa054caf441e183c22ac20a9c6c302a62e2a0f0ccaf17d21894a5b852b03c22ddc588848f04360714070809514b63e541828c7c83c321a440787b7195e38dc5c9848f04360714070811914b6078458f89a3064a297c2a781930f8605ac8bf8083087a2c8428f970683c332bc52d80b318760782295c65d060e3ea2129c3210a9e05ac0398253043e5e7c29545258d921492297c3fd1951149632d8b1d00d10eb61d685af13690ff618383fc8a4702e412382c48a2f0b347f8444f8dae468c89b912881e71b7c17d8007089e03ca1f9c6650b521b7c062863b07e514160378071256513d61708a80831f07240c743a389de0e8a227cc7d153e123c4e58bdd14da03ac369844e831b2fdc0c68afe84ab196c12a404f938e55844f6403b8076013a051d2730145138e1cb8aac89b70a842ae44d180b2351a261c01b22960e4c1c885aa807700ec2eb85d52059005e0378017003e02ac19e8ee481e703cc52b44699c6e2ca222ccb6303de299a224d1a10c3910c633685a904624a34765935e885f0c84ab54425864222d20ebc1d103ad0d7632e835c84d725ac97a826a883f44ac3538fb481e72e0c5a9400f81e6003a200c3932b2e16b450b85d087e7043c8e840b38a8e02ca1f7c65d09850e8e2788cd6873f0e9404a438f958e0e3655f8ba8870f0724b4081c919ed0dfe0ef817e8447088c34a86a1231d0006000916286fb00048f142cf80021c8215ec0010e9d0ae63448dde855f17347ff42a7a3ba40fc58d4299ae9218f2149d241152a11a4a2583ee84d72afc0e7962484bb538c268422589021974a74886100d219c40b181c504490956391837f00d108a6283942883af19847224171814e02a4a1d415387721c8a08dc15319e2046c64f8171001233aa0c5d0130c3619640e793e90fb5054e5d7811b193e25bc0c58ceb02a6075c63686650b520e5c1c6839f0a0a137a0a9c1532c8a2cfa0ebc153167e34b437188690f6e21ac32e86c305ce1a84391415382a6189456741538236327c0b88ceb072e05c46758153199e02540e281d7145203ac1768d2d1285075e0b88ceb012a071465d81d713ee314a0ebc17129fa33aa0a9c11b0a1e327a08dc1d719e2046c0e48cea82372b3c0eb8cf10c52054c37388690f6e302408d81c52b5a2eba08dcc09159e075c678862902a61b9c43487b7012a2ebcaff8a5b167e333c61d811b1451075e28481d704aa1c5c096822884ab2b3c49e8c8303ae189c1618153175e0954830862b045109560eb8ce909062b3c313893d02a60f341798e0b215a2afc3158cea849f18dc57d41d784522b3c67786150d96054c0eb8ce90e2e145c49e8c09190607bc16186650b524d4c81b9017000e0b3456487df2eea5bcc37490e5241209ac62a83870849075e5678cef0c2a054c24181d7167e197415f869310aa0be428482cd1b9a372442541d7890633bc567815305f2142464182c303ae417c60494e72269075e641856902a60f3424a82f3187628a495181831f85054e56781d719e213bc31484f1199e33a48fa8baf01c2072467583a102a632ea0ebc1d7045305c467541d7959e13a449e8c83181225bc0eb8ccf09d633a438b812d19de0b0c5d78b1710b62cfc3328c531596076e00183be83af2b3c2748c09127a320c4b786db095244bc1d08a2919762ebc313865b08fe1b24157885f18a63584674418b8cb247645674171975e2b3c55f869d0d4238820abc65d030659720a2c241048e3faa079c0f30412085481b40f3a316418202cc0fd243201640a280d11f9a034c06a88791eea03cc4fd8f2b1eea4bb43a3877b2106042c844927902e213848454145a0ee486406a908301a2034c43c8059021642241e78ab101fa) (ReplayFast.packedGroup 6 0x3572114c6cd0d96113497b4213857a00bc03b86cd0d9637046c082130056113447b421182d602fc15e802f01720f9c1e68077084e110c29382111b82360410998588423149c10a82111b1634d40139856842300ac03787350e6e1f943a192b71a7e115c1b9841282d702fc05c83cd057a01dc0b58427086a110c6c68dc30a5635020b5c0bf057a00bc05c83e7008605dc1e6851300ee1b34367816b019e3ef401f8df31b1a370c1d8802b00de0dc439a87e7270e466c704416b8d9e02fc15e802f01720f9c0218177079a01dc38686cb0e120a0c0b590d902fe08446c08d371aaa287403182291485084615e817f0e1201dc38682830d9a1b2c1088b9b1a6908460178215057a05fc3658e8a8373181436686ab0d961b3c1b082471486168c3258d5282d7149c03b8139023a36346e18d4104224b348e39234823b1c2c366870d0d9e0de41fe8ee302d502fe15e802f01720f9c02181770e161b3438686cf017e34741bc8fbd086a0ff4771811d02d729ec8bd816a82ef181435686ab055617e4bde40bf805e02e404783e702ee144c05f80cf016102fe05f80b907ce346c15e8d0f00ee344c1e6802f0d9a1b2c684811d027248d43a29187089a5e2a08ecd0f00ee344c68482470e121c3414186cf0d9643640bf8a431a1502fe05c83e71a360dcc22b82bd1a1e01dc68984270886342495b87410fca104a05cc415005d023e01786cd0d96141c4d540538d9a1ab435586cb0bf22b5a025d7bd005d010e01786050d9a1ab435586cb053d00be04783f90d561abc0178465023900be047804b0172023c01782bd00860fec029406f841e5d1a029c3cd00ee373c6cb820f017e00ac02987350e6e45a43a197dd1b5e15541548d9700ee373c3868709037201bc06c80cf1afa0a0c6a59383246a04f46b3406f80de02c2021c08f07ce010a143cd9700ee373c366870d0d961c241418d4b006a2e6c48a8427256d010e05c808f079a0af403b870b0e1a1c0438482871b9e365c6fe820f017e00ac17798571942381c02183fc850f174cbfd41778d561abc08ec46709cd02e673980ff1a29023e15e86cd0d96023c31e8d9700ee373c10786cd0d9e0ea42218427050e352a047c6cd0d9618f4693402f805e023c69384052fe9023e01783f9017200bcbfa8de900ee373c6f8828b0d9a1c3438086cb023a0dac6be808f068608f479040b9805e0af436686cb1f1e365a017c2bd005e02e41fd8d96817300bc05c83fb1a4d02e601783cd06be0cec2e980770d9a1c3438086cb005602e46e08dfd1bda083c05f828b00a61cd439e91690f665f746d385ed1bfe0d842308db71bf601bc15192ef06d635cc884808e817300ac19d835f005e012c1e685d300ee1ab435583fb1b9e37c42ff95c3041e02fc14584770556014c05c80d90e6a38743f3894b2f16381a05cc17706f9012e1fd8e18805f0d7c15e86cd0d9607842ab802f0c7a3862017c0770d9a1b3c2ac8d131a32346c145804b075210d422184271a3a342422b802f0172091c3c2816f02ee34348758d248ab3078403b86cd0d9e0f5c6e083a90886083c21382871a7d155e6878d8b07ae364a1afc35f0d9a1b2cbfb435f9c321c2c38687010e120d7c02184cf85de328219dc2bd099e5fec6cb8df10676162c87184771bf90cee19d82bd2ff638746f881771a4e365c01580771b9e083c14580bf1c320df48718dfc8aab0d846dc437d87ae11741be452f80ee02fc2938ec505de3552267c33b057a133c24a8cd5079a2a54bfd852e899f0af403b870d0e12133c22182828a5f01dc6938dcf1b2e37c470e8e1f017e083c015828b08c305dc230837c8a57083c4dc92b68a4f01dc05f80b51a6d133e15e86cd0d9618d436680f11b2d0cee356870906761b3436590e3099e0fec31944cf857a01dc6938dcf1b2e37c46fe80bf041e00ac23b90eb25de16041e68cd500a6109c22187371a961d0c95b44779a4e00ac03b8dcf041e0a2c38586cd0e1a1c0436787091afa05bc23b84571c0e3ef41bc84351a963b8c2678ca088ef349c03b8dcf017e1d5a106c077041a082c689444d8ba62b5a217c9b303bd105636686cb13550ff636686cf06f210d41d8435f8d9a1b3c1f39244857b011403b86cd0e1a1b3c38481df13164bac1d884430a510a7e2ff8ad684530744beb40bb8a0e04246ac407d8d9a1ab43658605281a26aa03bc6cd045207247668bbd182e3fa405d8ca7053e01dc163822903921b3460b8adb296e21a43db9727177a1b3c66e9739146e1ab436581190a4e5de4bdc807d08de1c92114c29f194e1b343658bc115c2340430d81cf057a37a46c2863d235202ec03b86ad0d561abc11442bd8d961b34680865917822b840e7861b01760a7c16486b106a20af4a5c87c51dae317a15ec6cd0d96365c31e850701fe540a14fc6cb053e0af45e08ae118362d3c30d95af0f7620dca0242bd8d9a077c3658b9b1a0a4ac43608ad917762d1c3cf8c14853f1b340e48ecd182e03c414ac48f177902ee14a80bb0e121c3436580770d9a1ab414f923108ee476cbdc42958d960bec6ea80bb0d9a1ac498a8be703925f2205dc6cb05f61b340ef80f11b0901f635686ab254e2a4a03bc6cd0d9618d436686cb15ae02ec03e834f058e08f46f4835f1afa0d446f8816f194e1c2c35686b10e1a1c24b93844d22764c5491690bb03da))))) (q (q (q (ReplayFast.packedGroup 6 0xbc03b80570086012c70d40438052101c0178043005e00a41fa805280af00a408586cd0d9626ac70c404b9b961a0470c404380ee387c6e786831c2100be0148109005e00e605d8028805f00bc014804300521c2c36686cf0e1200e41d483af06f221e4225404381aa0752017c0290d9a1b3c0178ddf0086078402583d12f9a3762025c367008700a40218de908163564014404380ee36f415c802f80521b3435686ab0d9600ac20483f11bd20a7c014802b081237a428982ab218900ae36686cb0c7a1b2c36689fc805300bc01480770d9a1b2c02585d3005601bc0218d131b6a367423d878d22d21cd402b83cd29a618f46e740438d9601bc015804b0ba600bc01480770d9a1c34384804303be26cc0d3808f08f601f46d58c9b22d21cd402b83cd29a618f4708407d80ee11ec05c81e10d121c2403b870d0d9a077c4d981a7003209fc4c585d300ae1cd48b48c9b00f902e636686cb079a18f4502408f80561c2403b870d0d9a010c0ef89b3034e09fc365806f0096174c01780291a3e344434486831936349c694878f0c7a17ac3f883cd017901be015804b0ba600bc01480770d9a1c34365870900de077c13f808f0172347c6888d15041a349c31e83cd1a4e1b344c586cf2faa0ffc7de94631a36348c68e84272f16461c40381051df6343205cc70900ee1c3436681df1366006413f898b0d9611ec10a82091b5636bc31e807d879a36bc2e986cd0d9e09c47de94631b4e36a404691e701f21fc403e8d50811f00ac38480770e1a1b34017806f03be26cc00c827f1316012c2e980290d961b3c6e28d131b3a11ec1068dcf0c7a0f346b58fbd28c6370c04691e701f21fc46aa807d8e7e5b82015c02b03660114975402b809600bc03b8043005601f46e7402b80ee010c6c0802f1b3a06a4689802b005211ec6e286cb00de012c2e986cd0c7a0f34966873522d207d4bef85eb25e23702021c6cb005e01bc02585d3005201dc366870d0e12023c05c8d1f1a221a2434197dd1a4e34a43c7863d008617ac3f883cd050602f668d978b2e6502e602586cb005e01bc04785d3005201dc366870d0e1211ec05c8dab0d121a0c6d78db30c7a010c2f583cd0506369c96687350fce479c7de8da88173012c365802f00de023c01585d30d9a5f743c391690e861cd4c3283cd29a602fc31e8e2d050d023e2e9802f0052343c6bf8d8f0b8a1a243418d8b1b2e17ac6cd406f80de023c68782091afd023e1078b7a80df01dc6898d81040a3672021c04b0ba61b34365863d079a01bc302802f005201dc9bf80431a2636046ce847b03ee4b345cd86d50e6a4dd48b4944e8087174c34180431a1e35fc6cd85c50bd6362a037c02f005201dc68f8dab1b8a363c23d82090bfa5f72025c02f005201dc36686cb0d9e18d456b8d271b9e341c7088daf08f60a2410486830d0e387c18383cd00961924703806f1b2e4b3439e8e6f0f660d04162823d069e2454723818e80df1b340ef91d3047a352c9ff91c71411012e36586cd15ae18d470880771b9e0824343847b1b72012c0d7806f038a023c6818ad9275e21243df86cb14ce01dc6e78e6f068246843cc408f8d961b3431a8ad71b72012c43281f3233e123c18d406f809601dc366870d0d961c246cb827b0f0607245cd402f805201dc366870d0d961c240f4802f0c6a2b5c85d8d271b9e3844025806f1b2e09ec1078b9b149a292c3418a9a80df01dc366870d0e1206c4217404b8d9a08f40ef80771b9e365c11f8db8805f023c0178029017200bc05e80bf0096023c014806e817f00a436686cb079a18f446c406f8d9a077c2e9806f0bda38446fe8d97041e5b8a037c6cb0d9a00d41a081df0ba601bc3418d9b041e00ac9788dfe80df38546fa8d8f051a083c015806f0e6a1cf43f387b32f16148c7008fbd1a8902f6047802f005217c42fa8e110d06387a025c08f005e00a402580b99a4e17b469486831a3d012e047802f0052012c6fa8dfd0bda1a0c6ff404b811e00bc2e9802900ee1c3438480bd0bda384446c804b0506365c7de802b00de02e470340bd811e174c01486cd0d5a1aac36585f90c7a0f3403b870d0e12012c1418fbd017a363c700802b1c2601ba05ec6831b363824015806f017348448f3408f80ee1c34384804b011e5de413d408f80ee012c6c080438d9a03c2017c077005e344c0148dc50ba619fc6e985f51b820f7c03b804b1b02511c2288d88805f174c014802f0d021a2470a85f51bea010c025c0452e2d010e10a807708f61b3438686cb0e12363c01588f71c023ef46a28283048e1a645cd402f80521a2468f402981720f34047802f057a0f9c02181770052348c05e804b1c0902f603b8dcb1b261b3438686cf0e120de47de8435023a3b8c1418d4902fe06e2025c0b9011e00a469180771b960af46c9802b07ce37e401792f70ba6012a014c0b907ce01dc05f816b042200a410980bd0a5e35b2014c2bd051600bc30280b907ce023cbe0816b017e010c0bb83cd0a2600a4015806f04521cec3bd8f630272033c0ac8d732e9a48046fd40298272033c1f38177079a144c6c582290052353c0ac8d69115a1cec3bd92012e9a3652145c21102d602fc15e802f01720f9c29382130516362c69a802704510a2e38480770e1a0a0c36783cd0d9600ac03787370e8608a469f8247246a04e486c817f1486) (q (ReplayFast.packedGroup 6 0x19bc2a38208860b000c0c642ef933a07ac25181298252046a16ec70f11f5019e8d0910f038a019a16dc31f057500a60148a0082e700a40b941878052061a0a0c0290281052e014814a85a300a41e042c580524b2a15ec029160d0aee0148bb0857300a4b4d42a980522a1a151c02917990a7e01484c0853300a42f7428d80524732145c029249d0a260148cd8850f00a45134283805244f213fc02922c909a6014834c84cf00a476842538052575a11dc0290a6108a601486f6843700a41844215805225320adc02902b5084e0149758842300a4a66420d8052435a104c029220d08160149146839b00a4a2041b980524f320ccc02921ed0636014871482ef00a435f414397820b6c62f411f8052143c254925e8227044c030817702f5044e030817b022617348444113806e01840e28113033221a43db81cc8227078428186e710d2203c08984b703ea128408d811f09ae351a08fc495087e10d42698532822705ec2e6806080cb486c08d403780c2019401b805f10f243a40a181dd125a05ec0f086231c6e12b416e81770dbe0bec089811f064606e426441778b9a01620a1c061036605ec2d680210cca5d240a183a109bd050e0328061006e05ec02f80d50152078431181b50b5a008436f84ab18f644140a1810909a1050e01485e30c7501960bd83a109fa05ec71b8143092a01842e683930b92173c03281e110a64b4c0bb84a902b105de88285f308d64d020a1c02902f601842e683930b92173c03286df03c214340c68e37028629ac255843321ee188c17d910502ee42220c6c0290a1a15140bd80610b9e1c6c0d08c811da247d42b1849901b6454c0a9c0ff06c9050e71b84df036629aa032c3a702f501860bd8c6d14b607840c6811b03ea066443987e310d21f2c3db87a1012a018461d8e3700ca1b7c94481cd16762ea4600821b0daa054c0708a5f18fa2d6c0a194a9189a0cac0bc82528333066437141f589de1cbc979418d82f616a404a94df0e9a10740308c3b132a42d40df84af00523b042f189f880cb1be437e869502361b8c4ca886904d23322030c17b012a31b471b85a914b60e7c1c880610df21bf434a811b0dc63b040fa886910de19c4134872d2c3a1a32030c1e102f631b452d80951c6e01840428205012a38dc2d494df073e296c1c8961100ca046c0428c6d0dce21a4407823b22fe2cea032c02904b601947608239139a178a030c17b18da296c361806104121b9c434886b101e083408d917f031a1b54b118b3a841b16a4a6f80950cd6096c76085e9108d08260bd8a5b00c231b4102c1e109de4a244f3406183c205ec63685a914b602541c8839f1c6e07d408d820509de0e8c05996f500c23bcc60088c3189908160bd80950dbe099c0bd8c6d03c216a452d86e7012a38dca6f839f072207d443787f30dbe00ac8d682090532087c102867d07c60ed4ab242098b52296c63680951c6e537c1cf839103ea1b9c434880f023645fc36f867130f608140fb821f19ae4a3413b80b3086a0bec19c96f51321081663686e710d2203c08d917f0f9602540fb8cd701665af20fbc6e710d2203c08d917f10de1cb43f987b709065b6434883e5041e5b220fac25b134201920f9c541023507365d495ad180106a608d917f03525b6459d81cb175106a68bf8ce682ef078427481a902ed05ee0e48039807201760258c16807344bc02e81e10072012c4eb8b5f214e2fea01ccc8d177a00e41b741438c461caa01cc669064e00e4be481cd218221a443987b70f961f8c7078345038a0ac413d821f250a316a01cd097028613bc5fd86230072123a0a1d0c110d2337463c96310235017602e80430dbe26ac0e48c1701e2123a02ec0430392078402e814303e605fc0e281f509e2302c0bd848e83eb05fc0e281c91c72305a0f9c1430392017402181e103d2152c60b8adb0c5222e20f4c1c92b51050e02e80430392078460b8cf715b613c486188690f6e07a40468143032633749be8c4f2c62038408d910f025e316a0f4c1e115b633dc8618871107a21a440787b70c5213c436a811919860714b6787d92ade05e462d80e1225e519c66e92f302350176014969b00521c6c1918043039207843ad8bb100ba071451b8cdd09de54520eac529004507362778cdc83731c1419f41af85f601620d4c17b021201620bdc62303c105de7148d3b07aa0f8474a4011a9be19942d4810f14c2452c1d580090b52199408794df23a25d243388a6122960eac46081772eea00447218cd3054e2b7c6df885882ef16a4332810f29be4744ba48a6122960eac46080071a065dd44e290530bb22b8482683ed1c8505ae0158db082b300a435f90f7096100ae33282d1005504ce118866913c24b8494f82ad13e9049630d808f058650b208ec60f03c1015630d80548073071401c410b8b52199426f93b302f62caa05fc5a90cca5a7c94640bd88fe078205dc003156d01de03b8304817300a4092408f839e2d2a03bc62300ed01f633682ba80ef0e6c0f0406f839a5bba02bc5b7047213d43a6813280a75b742d7884c80973b34021848f038a05fc10d80e10392315c529404383922ef201cc66901163af427b817e805f16bc61f939680575de4b6e402980721b3436597f5135600ac0148113005e1c2c38687010e12133a017c6cd0d9600bc31e802f0052102c0848de2805f) (ReplayFast.packedGroup 6 0xbc0e480390cce04542d78993083a3b043a685411c821e7436e821a8097015c13f802f039200e42d785050712012c5088425082e121c1ab80831c05015e01781c900720e5452a8667022a0c7404485af00ee1b7c361805703f2016ca0697b90c0a067208ac54704cd022604482310b5e0c7c01786dd025e057c170827502320452097c5af01121e2418f8979005e072401c841b025e0e641049611112d04be044823112f21b7c0978215011a508438e83570f2d04be01781c90072143c9374089805e072401c807702e204bc1ca8209182e33dc66e94b709da21a4438883d032a15cc23c808902b6046a044c979011210620cac80f09da154c7f7831a825f05c409781190b5e1b742578b7902ed04be01781c9007205c42d7851103ee5034302812e82e306540b8851103aa07de2d7977903f219e417841d5805e0724be485af0dbe08acbdc4171832a00bc0e480390dbe017410a871d064e023408b89790cd20e641c4817105a607520cac979005e072401c85af03ee1d341cc819483ef00bc0e497c903ee08ae338807703923234766877f179507de36e85af05e25de401781c900720f1430141e981c20bfa0d4c4ed0f4506865c88b4882bf05dc4da87892c3e0c7c3c482310475045e2d78505014e08ac4f84113805e028e36f8915006901868a58b98805f07a401b802b0cca16bc14a810f0146044c03b81e903c218a401b83a30dce21a4407866500c200bc0af81a8805f07a40178671022601dc0f08629006e0e8c3738871107a21a43db866500c2071471b8085010e120c2b98aab03ed044e0f4866500c200ac2d7828b0b9a01660d0871b14be00dc03b81e10c521994087805902260aa48e884c303ba3bb41d58e5126c210d408d8c5503ea045c50f42a9806e297c0d08665021e0164089871b00ee07843148e370166052c191843126be436429e836b251a046c8a991d303ea48645b78a1e822719941ad8b2326be3344776405980ee0784314803700b206042748112851701dc0f481e10c5200ac33285af0dbe0bec145829500b2390c74d87df07ba420a14ac6650b9a0182145c6df05f601dc0f481e10c52199403085cd0a064222030ccb300c107a60618ec9036236c20bec395006d04be08c81c5052901de03b812f03c213c40be8060825f29fc27280c3038a01dc1cd8ac709da33b203ec543025e01f20bec1c519e505ae7f7811a80fb0c84252926680ef05ac03e82cb00fa05ac56a8a6902fa07a47238077023107a60f080610c460a2a0bec1c9056501f6186816b03d22b5427283230cda02cc15481190236071403e8a690d8605f4173911718ce263c5428107156507a609c81e8861b0c340b58ad5063a082408c8a69038a1394336807d0552046c53f8381091e23143028430861b05ac0e4830d15aa0acc18e8b23023229a403bcabb2b66294453f899d00ea01dca588cfd158d0c360b582cb95aa072452f82b38072391c48a428b838a123c53f41e982d6267415c8ad482d713940b581e909ca0a2c1938c3b29fa2b542a496df14d22aec0a48a90851726740f484e5051605b63c0816d14e90a2e3618a6914fe0ee403b9351158e2aec075846912222a420b5ca5714da05ac0f080610c463fa20b5c0c3038a123c0b58a9e83d3139436f82fb03d229fa13dc39b006d07a653482cd0d860ee452882a706190456334827b022a0a020cfcc4123422e720cac38913410646725811a830f23bc4a0415b89da58c2099c5330235040e66f81ef158d016e64589ac809705e402d8103033e06840e4804b123a2f6c0bd86df14f204cc60983c50b5e307401a891f2ac904ce72d916710e5040e02d810302f6143c1ca837e820707245de81e900b7016c0c981c9191a05ec0ca81c9225e0c840c997c9032205e41a387dd10d6430484395210a260cea02dc1930dbe065402d854f0e3a0a2a02dc33f02061aec35985af0b6e16d402d8195039244bc0c997c9032205e464682450685016e0c9817b0392141c84b967d026646bc0118a5500b63234082815b07863d6cac1804505961814661945d24da198c525415b82f25adc11b831306560ab4159865713e9040e0bd8195039244bc1a4921f03265f2419c8345067e141c0c8849b02b61b741e28177020a040c2068b79030e41aa0adc1930dbe065438e96191ea20d34b5b815b16590d261a281930dbe425cb5b823706910d36af48ac122ad056e334815b06050d2601a8c790cd21444b7989b2868b064c36f8195039244bc0c88179015a32341a197c9136a00d219fc1930dbe06548978191006a19a40bc86b9067e5bcc8df433f83921af419f8c8d26720d0e0bd81c9068e1f7443590c1210e0ceca90433f86564c54be4433b8c0a273c304431ba2fe046a0c3c1790c0a1b7c361831b067605fc0ca912f03260724843871d1e821b54371886926460cacbe494c9030e2954370433b8636181436f839500ba2b340ca81931682072438e827f243e4a5a02ec1c900b90c6e30286df0562035c19d817f0cce0c6c48c80b103ce18d219dc179032a44bc0c981c9210e3d0436a91b486370a6c15086df0cce5b7431a4295852a305a125cc4b2ac22e9a124c2491ee657e2124c24b2a961db43b891170fc20bb41248348861308c42b587890ca2026c2d79774860f1b243e34175825e150c1188c791cc205d41c196968413))) (q (ReplayFast.packedGroup 6 0x46a139c53f0235099e29e811a84c712bc08d425b8cca0efa128c9790759092e3628b7c83531964b2f401f803e06a2063c979018d092610197dc805700ac9a9424380da4802120c669123108ee36289be84571964a0a42238e360eca10ec2730589086e282876684334bfc3cb40859c6e02120edc6c900c6350a0a2c1db028a3c4411f8f1c828b051412141f98c3207820fbcac714fe0bbc53440c3899a030a0fac9d7132e07bc51941f1a3ae07820edcfeb1dfa09047f941d5ab4612fa0e4c47d03c106bea0480368353008469c41a383060922008c011049506860088d00828700440a1419f80221162027c011009d018e0088062813b004404e419d80221352019c011006506560088d02831f00445cd417f8022325a0bec011166105ee0088cc082eb00449584171802226320afc01117cd056e0088974825f004445741198022260208ac01117e5044e0088cbc821f0044509410b802228ba079c01115c103160088b428187004460740bf8022324a059c011198d028e0088c5e813f004467d409580223382044c011189501f600889ec80ef004451e406780222ae2030c011149d016600889c68097004453e40498022276a021c011183500e60088b4e806f00445e0402f861e4cca008c0490086004401b8c3b012a071401c802f00ee18948fc88690f6e44bcb6440498022010c025803714be0d040179619187602540e2813900ee18947a980490432011c02c8bb709da1e8c5d04059809600bcb0c80771ea6010c01b8011187602540e280490432011c31288690f6e297c1a080390272468462c84ed0f46310a024c02f2c3201dc7a988690f6e18940088043009600dc52f8341187602540e280390272012402c819f0cb601847bf81a918b101860178bbe80b307bc5e991a116c9012e0088043005e00dc61d809500ee1b7c77582fb04b20164025863b13d1012e1e6805900ee012c309802f0022010c01b8c3b012a1b7c17d91f910de1e4c775826304b2071411e8139058608744418f1880b3004433480430b5200bc01b8c3b012a230436f82fb000e01dc02581ef17bd015e1618bde8097004433480430b5200bc01b8c3b012a230436f82fb000e3bac12c8039067201dcbe7904b0416173483740438072072490f8037002200bc03b86c30c4a47e4434804b00861dfc4254043864e02344dd804304e9012e01780770c4a47e443487b700961f2c3db8011007200dc0e48c5b00ce2ef2025c039039204640e28c5b23422ef2021c6690b6e24d4117830303e1004601c803700ee072436f8011243e010c312865d006a028c333817d0512063a021c01103922d22008c037002200bc02184e323f221a441187b7018a00e4643811b0a9e2cac20781c5064a586403b804b2612048c25291d12e9219c454e8b0f23422bda025c02f0086138c8fc88690f6e031401c817d038a5b22021c27b006e004452f802f016647e4437872d10d21e8406281c5007201dc1288a4107de2b42008c039005e1b7c062827b0096452c17d804302161814008404b805e138c021c6df005e47e4437872d10d21edc3d080c5038a4d4c01c807705f6001c128804b15e607bc57140398072010c1cb80570072010c71b80bf0472507a02bc0390086030c01b94fd00f9010e017804300ae0b349f891f30b1e077c01b8321023209fc4cf835706c626942124057805e00dc02e86df0c6a010c01c807700b2077c051866704fe24647a6835300ad0176bbc81fd286e5e7a02cc6df006a010e1188669006e04e401780770dbe2b5c31a891902ea47e44378793008620ec02c942101360cc202cc1c5046208f415882c704da085c10e8c0506a21d2482340438dbe00bc0e486350cd200dc190825d00ee0bec67f9413182d00e60bd8037064200bc36f86650b5253f403083f30c762974ba4810f055a3b9201bc043006e01dc02181e10c5200e4334805d0b5200bc044817f11821b7c31d809f26be016428193410a3e06bc54a91d6808700e402e839b0cd2022401781db008601dc07987bf10e618948fc40f382fe0714224409f811205fc0e2805d008600e4334802f00ee076c04f80b323f221a443787b70e5a468462c95a709da22644f183bb0f4502ce3128076813f00e4334802f00ba076c044817f038a010c03b862523f2088c43491152d71022602e8397005e1b7c31d807703c218a402e85a9007219a401794df074207140ed825b23f2046c43481f50f6e5b2202dc87921d2027a021c1c9177a00bc0218c0d00ee016c5ba86fb2d422e8202dc0390cd200bc0ed40438392010c5de8039005e16a415a404382fa00e40178077008638dc9a9805b01662994062808523f2071443980f30fc6375c8d1405b976e00bc08d817d00ee2efc5d48e5b09464cb2025d5ad23422be201cc0770c4a00bc8fc886f0e5a21a43d0803902fa05fc05183ef038a09441118af6807301dc312802f23f221bc39688690f6e1e8401c80c5038a09444d88af72a8e2cea01cc1c9177a294c07882ec805f00bc0448112805f012c01781c90072079c33385af0a0a022436f86dd078a14ec33c805b0a8e13fc0d1803480b700bc0e48039072a0e1c025866701121b7401781c900720f1429d867100ee4304437872d1d9a068202bc39907121092025c089005e1b7c01a805b00ae012a02dc5af0a0a029c11b89f080af) (q (ReplayFast.packedGroup 6 0x3fc28c887d0426100ca2e96df026203ec44e842a815b1b6c27d893d015a04b431585a70e061c1c11384010ba241f441440ad895203d41d086db09f602c441a97ab072603fc9fb887d0e061c1c2e680ad09f624f40588143072612a407a88352f561b6c07f93f70e0e21f42e381770016084c2e680fd01f60e8416697ad02265174093400babea002c1714127803a582c2e096df1139044e27d893d059a02c40a18113024d050e1c984a901ea1b6c03695f52c1604c2093c0b1106a0e4c25484fb2f5603d436d893d0596084c03885750506582c19c886301fe28b44ce4113895202c41c986db0226582c71b95f4822702c41c9883509520e841cd86db0b5219940e082871f0e4722058c4a901ea0e841cd86db0e1e1c1438995ed074e0e4c2e385cd015a02c4b0581c1050e10ecab140cd9e8a388c1878a06816338dc01140ada09200a401140a58c7a4022029c17f092a3c9a006c00d0cca014a044c35b022501f603e80eb0111028613d870f00a6153c05180b3006e02840d0824b222e389407940a18a9e02cc32d85490a9a025413d870f00a6050c36380bf0a9e02cc37c81af038a03cca6f837d06e1023617f80bd0d25014e07980ad008600bc12180a10df2024401b400d811a0c840c9800d0aa209ec04d84f528ee129c7e8400d819a064c8978321001a029402987031fca00649144053aef21b742d780530ca619e433b901903990296bbc86f90b5e02b40d086610d8a153c33392b3014a0254207812321a90036017800d019a16bc0ef80ad0f5602c42a78667142214140528023051a0c4444940b18b5e0684058940d0c0a1be40eb8036816305fc4d580b081d3010c1ba80f2819b00bc02e8195031e077c0d080ad15ae18d46cc8fe707d2067a006c037034202b40e88661001a1be41b0400d8a920c842a880a1013613d40668fed062a0c64152864305ce0acc0068850819b0c842a884f50a92026c01786bd059601c401184a7033600d2058c63d092a063c0ef9008815b00bc01c40a18aa20282052c02f064213d405086f9123202940548193094e50ac0f3819500460e241c8825f034205d498140a5805e08dc19080a11232065c0b380a5024e020c73340a5846e0c8448c8197094e13d40529569046e245c1858321094e2464151923f0dba4822052c321123208dc0cb816702ca02940668152814b246411b80b0814309ec0508071014a02ac056909705ce0a2435440a1864209ec0c680e9014213d404d82190d7a0c5418c8023054a434210cc32104f6026c27a811b0b060862050c27b05660282074c32104f6063411b80e9058a0b9c165847526b508de190823706320c5c35d8cf481d309ec04d832109ea03a410cc4a7004503a60cb871c81370a2c15a82ca811b00bc01a40818606572a017c08105720234074802f0cd2425c9c891db013503a604082b9021a4c54040808d0aa2048c15c80e9104a19a4184840f26120252074d117010200dc16b82b92b2219a484b84f71d790286131811a811b020415c849e8103023413d80810e3a0b42040c08d04f60204050408d8df20204a7e81a1011a02cc32f80e9064219a41189343062e0b5c1958251035e00dc05f81c52b3a3aea040c08d01d253f42a882310b5e19a406389b50ca602045b3898b1d7903a6a7e81a1011a02cc32f81950b3e027c08c837d15ae03a442a884129c103a611886690d1603a433882b10137026c601408d846219a4046854f04fe508438e8269043102861b780a1151a0aa4354437d8902027a1a9c35320f50dc6302951e86df09ec2a8832105ce046c038838514f613ca173c55104f60b9a1b3c41f0d3e54421a5c17d069508261b7820906cd0dbe0d0817b01e6065400d8497006d0d9e00d81a1032a063c8e180368677221c327433182e202fc0af8f4e80eb01d40594325806e523c01c42438cba00e20f6c03701d601da00dc01b086e01dc21b81ed01d600da0f6d4b30129037e14a8514803726a407085030336152419281652e121c6c2b1895f019e090c26d833106d607b41449259088a006c5e48295026e037c35d865486635c244af80cf0e3615240cd8563064a05947a1937a83c307847eb8fdb066239620f0c33b0682078472e433b9cae0cec7ec42479e4e413c1238ffe86a7420428e8fa484b3181412c84fb10fa03fc113434b9612018a12cc36706a6437c1a5860529be147c9468eed229e09643ad836e8697437c1d0839b06a61814231944b087248dc06d802b06de0d2c079436f85f6390c07943678342186c079435386ae26ac1a9839d0716144c30284a90dba16c4011820528190d962a883212c7d0d8e059807700eb01d401c43618d8a210a1afc1a1039e00da1add42501890d5e1cd911a86a70d4c1cd835719fe184456d43578c36181c56f4353823a0bfc56f4351858e07cc1a7c13105950d361318132869307cc16382e680a30f340284347879a0eda1a2c3cd077907861e881e086870f3c0f0434187a6078219fc3d703c10cee1ef81e086630f640f0432387aa078218ec62103c10c6e24181e0861f0f740f0430d87c20782181c4eb03c10bfe31381e085df146c2b341378a3604da09ac51b0269046e29a811a85cf14dc08d42cb8a72046a163c41d02350b16210811a856b108c08d42b38ac2046a154c56502350a562af811a851712cc08d427b8a86) (ReplayFast.packedGroup 6 0xcc0bf854b003e199c94597ab167a20846398059001500f60148005007a000c08684d880930c6c024405380ce34e201ac053095200d42a584fd2f5610d42208069091224641308d390ca6482436e81b880d3152c41a803311e634e4034800300cd01a6019854b11e634e40028835005205d441086530472002a01ac0530066125401a8005005200f48fa80e1064a068201ac005006e1c6c95682950df200a48fa80e1006a00140d086c526ad019e3379049045e2084031c281087a194a02cc6672c22086c3d594f117d5002e0d081710015014e002802900a60d7c0794053805200cc00280a480932edc06180c4806b00a4002817a80530124a6f806700520e4c1d3883504e644bc0248005006647d41d0817f092a00d40ec8e4900a615d47d790b10a3a42a201ac06700b200a41d3883504e61c4c387912f0092001401991f5074205fc24a84a928363cdc64781dd00c6040401a8195026a027409f8fae80cf019c01488350e1e01240198005023a06546478f9c80cf144c1c98b8080b300a441a82730df2001427e8049006647d41d0817f092a3df402c8f7b06463de41008f6100d243a47b4820b006e019c5b9804a80d300a441a870f1949016671f8f7b061a3df2024c029106a173402483a1000a02ca024c06b0c0a012402c8005006600a413986f923ea0e840bf865b00d22edc364808926ca0ac416e4069800a00cc01482730df215348fa83a102fe1254034803705ba1b2411a40698df2076c034406b800a153403b40598e26153438283a1074e506ca4092fd1af60dac25f91528093001401482730a9a47d41d084fd00922cd403540498df20164087804902161b2412a406b800a00a48fa8033074212540bf806b0a9a01c404b81950dba286c0984097800a00cc93a4071805200148fa8033074205fc24a82fb1e4e3e9409f8f7080d71534389806d00d604bc0e98a0680a70af488082ee805300a4002839300a604645c04053895200cc01480410b9e17242e68c8f23a2014c91380a7020244ea029c0290b9a173c2548005006644bc1d08393191e56cc27e81c501c204040ca811d01de0d2c71a8f39061e0cfc79b92c31e61013eb1b8042805300a407b837a80530e8407f912f00520e9c03882450726008c25486dd040a03f400180fb01c200cc00281312f5a0ca40278c8122325174079404f82fa0d5c0bf8053009e3e9409e8fc880e300140148711048a00cc9978c1e80530014254802902024d3a014c4a907420e9c122839300461adc263912f0052001426280fd01fe06ec07d807104460ce40af939f01e500a6336802880e300141d08357225e5eb4019817f03b603f407f80fb00e203748a982b102fa0b341b4870302e232949b24071800a00cc12283a70726008c0df866529be0cec60e934e806b39247544033800a01c41cd80330412143c01a403380e20e6c2a2803301c213e42878395000a44bc0c897ad0df200d40c781df1caa0d2c1fd82591e0501c61cd80330952025c07b83c500e2181428980ac80e312a404b86dd006603dc63f850f000a063c08981a1012e00142878033095203dc63f86dd072a05f4177827300e20e2c108817121f9025e002850f072a05f40ca839b034218d456b859f012d03be1b18d4c812f00140d086c5031e077c2df8d9921f500ce27c934b04e61be42878395000a0e6c0be809703be00cc07781a10a420652077c39d09520f14056ca2b04a5025e27c934b04e61be4002839b0342143c1ca817d0c0a002e0c790fc800b12a427d893d0db602b400591f52cca089c19a9683251609cc37c80970a1e18bc1ce83eb07f6100c08f941b059a2cb410981051c9203d44c180ef19f2388c5038e271dde00149788a3914ed03d63028a0321fa0b3453b81f51fb9025e0058227015a18dc00584a909f6025cab391f52cca09cc387973505dd025e00584fb2516089cb3282730e1e61ec4c292e8802f3fd41878e62801704ec005800301ee12a407a8017015a1b6c27d893d012e061c088956701fe4fdc38182290226049c0908575289a053a093c5b100061b6c254813102e6084400f8dda82430bbc1399238822313ec49e80ad0016025c0c383c72b2e12a436d80ff27ee21f438193cf0bd65b72058d09508be5f3a04bc017015a1b6c27d86370222093a005c4fb127a0b3427d800b01fe21f2005c09701fa002a04bc7052b55002e05680f70952005c36d84fb127a18dc07f93f70e0e025c2738377079261ec2f281210532002c9e79396812f02b400b84a901ea18dc09d80f70db61384089807105de02c41298097087a1dbc170834e822702bc0e68428816312a427d80b101ea04ec05681df01ee005c36d807105de094c089821106f248e41888a511e02233419f814482270d440a0407180da01c491c40b1816203fc9f341118de21c14bc140b1822202b407880b101fe02b40ef82bf1fe1044627d893d059902c607e80ad03be005c36d84fb095204440588113039a08140558c731851044e07f945c822302b40ef801709f624f4089945d153204441878e4f1cc615c452441138952005c36d84fb0426073410280ab2b2e0f1c07f8ffd06862c2a058c0ff1ffd005ead580ff01621c141c587070a1e02b436d81df09f624f425485190426005c3d595f48163143c05686db03be13ec49e82cd072a12a407a97ad0672)))) (q (q (ReplayFast.packedGroup 6 0xe4534807301d604e425a86c9154600cc56a8a51054e0b340ab90d91aad01ce01c899d011229a43648aa3015a01cc001832114a25b7c7a7407381122674056803315aa29a4051807329fa30ec5488525157501ce5348adb0cb201cc0e2836080e700e40448659057600cc56a8a6913762aec24086b5144601cc0f440a394d2294432e80b301462b6a059c03900162a8c53486c900662b5432e884b10aa1bfc3d480090cca16a4112831b16262aec45494e8815b235437c8a750642154404d84f514f6008a052c03903be03c415382cd1b05025e01c81df01e20a9c1668ff68113022404b899c811300e400580950e0a02941ed8adf14d203ac389870f00662b5455186c926e22b6c8e1865901121d4c0e28abb12623b840f940a5807229a407587130e1e00cc56a8aa30606028455d81f30df2258c0d1881714a21efc10340a18606072425e91330aed025e0198ad50a9e09ec55d80970cb6020204bc00b04f6025438283db26e22b7c13c8ada812b1424005403381422b6c04b8abb014a1be41338a7514d200cc04a40a58016025c55d80a115b6197c38b8a69012a152416880a381e20d82050c00b001201fc0058039012e2aec3638717013a04b456f811d017a196c551809f081e10b43ff885d217e29440b6887e813f002c2d486650e2e04b49a0851f137a2a545f0409d8a02002a04bc00b007229fc5348717154600140fb96890882110c0f28a9106725b7c10a8a51054e0b349d48f1b2d4d02564ce807f0113197caca407f800a2b1a034c00500c700e4031807f0112335c6448bb70d92288c0708069197e02540088ad4812b1be437d827b18b253f41b2406992e6153c33580950df21bec62c83210aa2059411b806903ce5ada04ac039191230ec5a282c1084e022409c86c90dfe3d3c3f194a92bb60092044c65d0cb62d1461d8cbe80ff2edc67b81f90f165fa2031cbb71462001403080eb00c6233c511406381d6288c4b986570cba196c5a28cbf010a018a035c65b0119004617f865b00210186035806119b901f61a182de80c32b1c5d48c01001600e40048c7d00c201d466b8079171a1be40818cdf09260c1a03ac2ff00e901864b386570cb64a240308cb880d701ac66b80790df20e3a03cc129001501de00182ba80d700e463e818300d501d618d885e80e300e463e806b9752062c5634067962e2772027d3e70015012e18e940480730be4005403783f20bfc531403586423f4c3348ebd107613da017d4e526d900a600581e5041a125200dd45d08a5004605e951e801b4274855833f1d61002e002803700e2002c017807d0021002e01780290d92019c00686ff0f7e002c17482ed2c6e012c16b818506bd003600d8039012a1a8434f800d005e090404f8029006a071417587bd102a12e418180f30cd205740d0806b04b5006e11e8071005e1b24033801b00fa05c40ce401b847a002a006c00d00ea006c38d86f904ce052a00dc00d0036019c027407580e2002c051407185fa00bc0148010805f01c401780a301e601c40178171001a0ae40338ef106be30ec04f8525016500460338a23002101c6005803901e60d74051406b99660714a9e400d812a003401b806703da288a012c6c90dfe1efc8d0935d02de21840b18b092196095c0768291016e01e419987d50e810036006802480d30b1c333834905961ae44de4025806e009436483310071009605f815f014600dc050806900d6009408a406b864e02840a44069864e0cb40a480b2809316a4163816b251a42d402489bc80cf196c05982430cb206840ad865700c30e94285800300c101260df804880c7316402cc059020e07ca030c5a903b208bc03140598b520e94b9081070f6a0b1c8c88653043e08bc98981230136008a029c5a9030a01643c4403d936606c47464035807a1aec01a94c9136a5c9a024c263020100f601b8035063e08c40c2925703420b2432c80e9018e065201ac02f006a00f2021c6691232010c1188c6506b211bc18f83170cd2031c724858f058e32aa021c23113c20c7c18b806106b100f6118866912320c7c01e86bb0ca6012418b80530086018603f8e4900b30ad4b08405385c209d475e4049846200f435d82f1136a5a340639262808710f40ea403d846219a418f81ab262a029c9c882ad195624b421e8650806b00d40028094806b00bc25a803500ee061416b90d9006e0bec6ad40358cb60214059403384c60a542a8811a8017003401c80370016001432e80770066027c01480432bde58dc37c826304ce0a5409982c7023601d40a3403380ee010c05f8095058221ea005c00b006e1b2401a865d0e46445c0199255008500d6030800b006600dc0e38038801700dc0058195007203cc58b804280171be400582630dfa00cc01b86dd0b5e05dc01c82e1000a025407981cb02ba0d9c0d08ec918c500ce002802983da025200fc24d16dd002e13380de800b001401480331356007c01e803309fa002c01484a91316132c00580290066262c4778005003e18f427e80032b2e06dc0da81b3242600d4aee866f0c9e0a4c0f8403580b61c0c13e401f8052077c005c00b006a11e46408005006600d40bf84790a96007c3378b3d0006014c41a401f800a00cc01a802908f2002c64080490341002e0028029034200f400591f501c20c92005c005005205d427e803508f2) (q (ReplayFast.packedGroup 6 0xc3c1a18e94801b0034002962a801b055400c800d003a4cbc06580a9014e19ec10d400d804202a400d915301960f2c00b80a7003a0064002811f007e3b4cae08127057a06c40da81b7036606645c08f490e0e098c09b80b101f2003406780f300662d8400f815c801b03cc0f0800d007615bc019817116c1006e06b80a90036172c06c8019014e040400b80052c5601240bf8181026203e4091818d03e6111c17780cd02ba584c03440499876020c07980dc8037035c06c80cb0152029c33d8019003a4cbc0ff802102020f2c00b80db019e001408f80490e0a1c1c091818102ce04dc131815901a2006a024c0d701b21254335804902fe10fc0c6404981ae036409980ff092a19ac067801702c2085409b804881b30014090801701b21244b15414f835e2fd206ccc552c55035e065863681a3063c0b8814506062a62065c1bf023a049c3818707019608140dc8199014e06ec0798e5f0065032e08e801d003216c406584dd0bfd032e08e8127000a053a058c6bd024e1c1c382816502ce020c14f40178162008405480cb01b244140e08265003a00641e585b1016e1c0c06b80d1002e174426e8198839300cc5b0800f029b05341818144802f1c1c3818016838307040e441cd863601a200bc529002d072601080a90162001488283cb003a006405b85fb029f1c0c50595c08163070406c80cb0152029c00e8019029e1c0c058867b023a28ac151815b09525702058c0050e0a1c0cae08ed32c5602c422541c1837e0014ae085cd01a2035c05381ff020a5174019400d801a070475583431d6907061878341214506fe07b8155800a570203ec1bf00fa2a6207ec12125860552058c379008a172400283ab0aea06cc9cb403b807603f40b680b1029207041868ea08383427c19f8eb2837f2f8c16f833f065d0556b73859080af0e3466e4041863e01044c5826f296213cc0aa818c807300e402b402f807200ba0ddc039184102c601c80b0830f00e40c341af807237da045c0390115002e0f2800a83572e3400541a790ae002a0d2c03911fd04b6096800a83470f6c00541a180720a9a0a6c14d0015067e01c9390825704ac005419d856e002a0cdc03914ed065e01c8c50832b00e4564419390fa002a0c8c039237d063e01c96de83172e54005418580720bca0bfc0390c3d05f601c89ba82f700e41804175807241f20b9c039253d05c601c929282db00e4970416b9596002a0afc9290015057601c886282b73d540054153807216620a7d5b70015052e01c97c8829300e4be7414780725f120a2c0392de9050e01c9774828300e495f413facc2002a09ec0391dd504ee01c968c826b50040054133a7ee002a097c03923b504a6877800a824f1bc400541238dda002a090c7170015047e36d800a823b1b64005411b807231d208cc0391859045601c89fe822700e45eb4111807231f2087c03918dd043601c8338821700e40d2410780720b4a080c039066d03f601c833c81f700e45c340f78c56002a07ac62f001503ce01c82cc81df18c400540ed8dde002a074c6f30015038e01c8b1a81bf00e45ec40c780722f7a062c0391919030e01c8946817f00e464840b79102002a05ac5cd1a6102ce005837721ce02a495e862b000a2762004c009001502b6b44800a80ef09ec03b40a180c22862036d007041e417a02dc3210aa20c5a009c039002501466998854807f5c140054023801600e401f80510c6218bc0118fff006603c402d90850142073c67f806d19190286005803900b6421401f80510c62008c7ff80f1006618bc5df8b8700db0b0c82786690bce001c20885dd07ee41ca02dc00b007200cc01f80510c5e008c7ff9775209e080cbb6800680a3002cb30803e8047002c01f85190016008c036803f00a2420c31881df047a016c84080a120e60114aa0845d03c6098c0d381b3036204dc821800705fa022414791c50f36461c1a3834506e6177483d8cdb2109028601f805107d6420a02dc00b007e4f9c36d8631004651ec83d84e103be08f4011803f20e6011422b837303c60d1c0d381b3036206643f49043000e14b48bc828f25c901460058b57007d008e0058afb001600fc31880231ffe03c4011803f00660144003840308210146005803f0a3219a4013c00304b9008e005803f0c6223bc4c581df008a13cc01181a7036606c48218051004e00ca028c403007d009e01c823d007e3e9474b95e5209e09b48dd8f2720d202d4013822123d6014201fc00b0a12002c01c80a10db22e5437987030e0e00fc43c805b16aa002c01c80a1172a00fc36c86f30e061c1c02d8fff10f22e5c877907f059a1e541238303000a0b9202dc05b03bd00fe002800b014243bc83f8e97067e41cc2f8800730f642145ca85d304e249147ff8411007e513c79391690e6a35c2050c00b014200149b380ad21c202a423888570e0a0d341a9800b10ae1c143818e492dd6112c40083a8815b028490c80a921c1028e239867a814341fc839833f1d2e21e483f8323067e3a5c79392190072420c96d904f1bba37849208637210a0abc2e680e3000e42ec13b82a68113008403fd611045a2782039c039054e145a00bc03903be03c415382cd002e025a019c07f14d201cc0198adb010b1964aca40338072002c0448a6900e600cc56a8aa311aa002433680a11576021402c8a908113) (ReplayFast.packedGroup 6 0x16cc383816c805b00b401c802f00761bec019803d033e03ccaf991b1007e2f0c62e814318c900fe026802e807b00cc161803d1ba100b6002802f00761a7c37d86fd0df200e408880c30232537c02281eb1446014c08a80e1005a0192017c03b0d3a00cc01f802f04d6031201fc03b014a1bec34e86f900660484133826b05b6316a017c03b014a061c37d869d0df200e401982c3005e09ac67b8c5b10f608c40118a3700b604ec0b9855a805f001437c8cc919ba00bc038831f0aa209ec0bc809b094e13ca01dc005006600ec01f8abf19b900fe0198abf00ae00cc01f803b003600e41aa8cf7018a2d24161927b26ba21ec195814b0efe28dc024937d25f605f202bc033007e00ec01c81c501e2073c67b80c5058621ec51b817d0efe3aec01ac32b006a052a027c03303de184416c8e2b0f22085c1619745018900de0d08036807700fc019803d001200ea017c005005d00ee08f803b0072025402695f303fa013c33681270e0e05d4538404f800a018c0e68495215a40cc1818102809b19b404a812d033a056c383837702ea2e0201dc005007202543648033009a00fc027811d0b4e04b43818c8f1d2205dc0e284a12b5a1ef43df88150dfe4a2401d84b6809f0bfc0278091072e0fba027c6111699013601f80f303420254830803b8012001401c803300c600141818355167500e601d803300721bf437d8bd3009a029460b8023011e186c867404d800a1bec5e986fd0df2300449194df008a565402989dd03ba0c842a884f48077248c0198abf182e00ec32e865b160a29c45fa403b806600fc55f8c17182200e43648033007600f600482fe8077031c8a6951f17ea0e5c18d403781e2065a018c41f0d3e1a844ae402d858e3bb2013c31b017a043a011c9350cd20c7c1188c65033e26ca003d39b000d00860918006803f03b4003401d80c2269a00dc105000d006637c84a30032006c363816911a228e401b86590e62204487f8c3309761a5c35281ad0b4200c40728b65013a5dc417a82cf0f0e092409593650a8e2a0a00dcbbd0033021407584a30242288c0f593fd0cb62fc45e7865d01722c0a00bc2c1058628fa007c6f900f1001e04a8033001e005c013819501e604d409f815f00061c0c302801b000e00645df97eb19fd00660f7801880371a3c738401996ca005460b4017801e013c03481850031003e019800f023a062c09480f501d204840348005002e0b0c18d811100460c0c86f8020802f003c09480f5023a03a4090800500d2062c01990511b7e0c0c02b400f8066003c05f819300360b0c828801d209a02cc00b401d86860cfc01190df1d0d006e0c98605001e2efc05f803301de33fc16186591b7e4292007c193001e03bc019803d000e07bc00d804d0075006e00e800f01de00cc01e80070036517403682ad00be00cc0f780ab008a078c0448b65182e039c5e9401d87d6003e01e801b015e029c019802d003e0074011800f093900f600d82ab217601cc85d81330e0e1c0c077803d00bd01ceba48636803707fc019800703de006c01c81508037006c201802c80772d9460b8055018d00b6019863710f201cc54b8605000a013c01680630076068418d8f170cba36ec9b24073a1da008c02781cc803700cc721945d2dda01cc54a80a30046006c02280ef03c6017c0d981b70cd244ea039c0332dda390c003809900da01cc1f58017802e119487040738d06438c011406d800e026404985dd28b1017e0ef80f100e500ee07981a11b7d009e07a812880435bb42458b0a803f5bb49138a96803b0c3c1a190e11d29003e0908132801b003c010800d2349006618d8022801b003400c805f0b5a007408e80f7025a57cc381870701e6282c2e8955f0bf606d409783130391003e00f800f023a03dca2d401fac5619ac50580f7001f5704b15800f004e02dc2e6803b0172007a01dc0192b82003c010801d007601fc00fc0f30056003400c805f003d00ee00c800f2b8258ac0139601001a017c00e932f02e650dc085818102a6173411940278032007400795c12c5619ac997802702e6498c10d402f80c2287a013c00d0032017c010870702423b94024810b2abe048c0c0401780460c3c743400f801a0064ae0805f2c56043400b814500765704006801900be043400b818f2c5619ac01395f3141603cc0074027801a0064ae0805f021a005cb1585cd004e00ba00bc083002e0c3c1a18e9e804f539c335818f028a01b4013803b829a00ea013c18f29ce5de403e8e6d1d0a3a3c11f8027028d01f61a0905d041e4012036c023024600ec0368eae80770c0c0b880ad02fe2ada017d5c10b9a0434006801900be58ac335802f024601f401d80839d42423c19f909480fb043400680192b82017cb15866b0106005c006801900be0074997818f028a01f4083829b01e6070c61d82d702ba24e4054cdd701f5020e086830f06863a7c01dc18f00fa041c14d80f3043a31da017c02300360434b66818f002f3a8c1a09090801b029c00b800d019200ec00280830042006400e9611023e0424074870705ee00bc0dc816c8107006407c813b0093008400e8019084900ee0068109034e00ec002800d0042048c024818b13b1012600680d50076048c00280d3014e0404054867b03fe02d4024818f2b71012654b814d145900ee0c981090019007e03e80328037))) (q (ReplayFast.packedGroup 6 0x3dc0098b2f000a2d32003c015004603dc0098c18800b0054006803300060b0c01180f7002657fc66287bb0e5a0232001c01500660b0c008802301ee007c009866b0a8e000c079839101fa00140058149021a001a002c0030022005401180f7001a00cc0098b4d000a003c0e340078022008c00f905920ae0cfc0038e88800700442a38015000600a200bc015004603dc00980208023005401180f7003e003401986c9002602fc0108c1900d20b0c181831b10f628ec00b8027198a12547058010802f005401180f7002601a418d8021060602fc01982c3003e05240869059030a425200ac01700361be400a80a4803700ac0168033003a006c00b8139001a006436482c3002200d40ef80f301e22d247db865d004a3d3a01ac0e126fa330a015c02d0066005c00680190d9200440e38b490056330a016c00d157e00ca00ec017001a0064019801d0cb2049423c831b015a00b200ac01500ed00c600a81a2800b001422d402d800a335a015c0150429001e00a80068053005495d4027802a5802010c00519bd00760028cdc802f005c00280a1003a003451b80211985007600b8a37000a006400b80a1003a0c0c0158cf6803b00140068019002e028401b803301d6006c0188fc5003a060c00680eb00621974011801f004e025c00a80eb05aa00c432b81f30609009e00a8fc50046006c00f8b031816045cb428c54803b00540028019001a028407582c30046007c8098f591f861f6c07987b72af201040454019818a005e0118605001a5fac01940138032004c0628015002e007467180050066002400c8017003a30ec01381130222196c2a4827b0102037a013c023003e30ec3368009064e174c0f7825d02d6009c24a90310b9a171c1428e7b067e4b4c816401d800a00b401980230c0a005c3368009005207bc36b80190222174c0068115018605ecb9c87bb0f7a1ff4422881504b6007408c867100b24d0408d840f0cb602f4216402d8032004c06240298032031a010c65b2b29006600c802913ba00a400680170066006401085d3089e096c0ae4029802a003400b8033004219b42e9832718760974014816b257609ec37c800903de008c00f86c90022001424a8069039a32e418190308053003400b803300421b2400a8c3b00122fd400886f900ed008600c8013146e003401980170026305c027844f038a00d200cc00d0066006400482c300421f6c42a91a3196a01ac00a80170ba6096c0b880bb029d00860028b8900c1007635185de803304e40068033002e004c60b804f089e0714195814b00863af200bc0330032007400b8067001900760028019001a072c07980130d92018407582ed222e00740ef819b1b064b1a00ec005001a00640e5806101d60bb43dd872d02c600740e580230c0a062200ec00d00322c5c0634019802e26c45828005002e007400682d90dae07bcb9c848d0f69005e00a80f30066004c2e9800d0d92068400b800900322c1407181ef10b62c3cb00805d1666367c0084019802a00cc0068013002e00240d080230c0a03cc0e58b170cba3bc45e996010cca01ec5fa8029017a371a00bcb49162e305a00ac0210045004e006801500650036019800d004600f407b8bbe801b174c00b80fb0586008c00f8019007a03bc009800d2eda418a006c005004603bc00f8195034a2e1414e800d03f5004e011801f01f60b0c2e980170c6e004c80b81ef16c9004e00c8023003e174c00b814320725d240ca8023003e481400980d309090066011801f01f60b0c0168bb70242174c00b80190ce22ef407786650b52027cba49367217600e4b79810702820644a6b843b0b3500e680b85dd20b900b607d82c3005a03ec01d8b64805b00b401e80230042007c2b480fb0ba6005c161831b27562d944e481ef2c02017423640378c6e008a016c0090079005e00284e9003203ec0168023007a03bc07b801701e62ea457b8bbf00721b1c32e8bb7006e2d945ba81ef0cca027c9a9800b1b3e4d8486c89c91e0a38ec7ae403d80322ef2016c02300322ef407d80f7005a2efc5b2885b04b62dd201cc00517522ef40778302803316e40118019007203d405280f104762efa01cc0fb0032005c011801f0c0a16e404b80f115ee08ac18780388033008c00c80f501f62efc2de884910821f8c42a81a90ce2468c1958c650d0a2dd200cc0050046008436285b901f600b45d4865916ca00f44e497b300ea2dd45db831f0032099c15d403d8046008410a8005075100ee42d8b7480730c7402593a100dd00be07a8022805b0b0c07d402b803201e2011c005006600b407d82c317521b1c484802b00461994a6f8045005e452c8e88af7225a1974338803716ea00e45db90db02ae0cac21289c8807300145d486c701f600cc0d58bbf0c224cf201bc00517521b1c07d97b316c900bea6f81c5006603ec1618b652be606f45ba80a9021a1ccc7e7885b043e1f6c5df813d0f6e006c0d589c9010e060c00482ff1fa9008e0028033005a03ec1618ba90d8e2d945de865900465ecc5ba4023800a00b40198bbd0c3600dc32c802b01f62ea4011867100a206a2015c033005a03ec16186fd0df62dd401580a5177a008c18f82310cd2186c3388dd10d1a0a8442a905b037500ae01686fb16ea1be44848b650066025433294df005601145e18053177e323c0ee91d1025a) (q (ReplayFast.packedGroup 2 0x18141618659011e04943c887db10aa030410b91a3202606a414b816f0ae211541b68000800f02540028019000600140198031001a004c02a8cfe800b0024001c015004603dc00980bf002a008c07b80130006001432d8cc4800b004c00a802301ee0044002816b002e0034aca8a3a800b001c00180150046) (ReplayFast.packedGroup 1 0x3005e004c0068001000a008432c8033039e170a002c00519fd00060028cff000e00cc002800d039e008400c80470046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40083 : (runProg 6 (evenMask 217) (s40083,get4 s40083 0) p40083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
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
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h56 h63 h64 h75 h76 h84 h90 h98 h107 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u73 := (R u107 (R u76 (R u75 Z523 75) 76) 107)
  have u79 := (R u107 (R u76 (R u75 Z526 75) 76) 107)
  have u91 := (R u107 (R u76 (R u75 Z529 75) 76) 107)
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40083 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3679,(R Z7527 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z969 u67 67) u91 91),Z4991,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u98 Z1859 98),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2664,Z6654,Z2664,Z2664⟩⟩,⟨⟨Z287,Z3877,(R Z7760 u28 28),Z287⟩,⟨Z1127,(R Z5102 u84 84),Z1127,Z1127⟩,⟨(R u56 Z2044 56),Z5626,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2885 56),Z6818,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R Z4288 u90 90),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨(R Z1469 u30 30),(R Z5215 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2274 107),(R (R Z5862 u63 63) u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3200 126),Z6955,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z773,(R (R Z4732 u63 63) u127 127),Z773,Z773⟩,⟨(R u65 Z1700 65),(R Z5346 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,Z6358,Z2489,Z2489⟩,⟨Z3491,Z7294,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R Z7592 u28 28),(R u65 Z33 65)⟩,⟨Z1044,Z5029,Z1044,Z1044⟩,⟨(R u117 Z1911 117),Z5511,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2682,Z6713,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z315 7),Z4084,Z7826,(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z5125 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z5691,Z2083,Z2083⟩,⟨(R u57 Z2944 57),Z6851,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z598 76),(R (R (R Z4367 u63 63) u91 91) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1536 126),Z5250,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2318 u46 46),Z6011,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3319,Z6990,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z803 76),Z4924,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u98 Z1755 98),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u57 Z2515 57),(R Z6409 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3528,(R Z7355 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,(R Z7643 u28 28),(R u65 Z69 65)⟩,⟨Z1079,(R Z5060 u84 84),Z1079,Z1079⟩,⟨(R u98 Z1962 98),Z5537,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u117 Z2748 117),Z6744,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4144 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u56 Z1197 56),(R Z5151 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u98 Z2171 98),Z5741,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2965,Z6888,Z2965,Z2965⟩⟩,⟨⟨Z663,Z4444,Z663,Z663⟩,⟨Z1606,Z5292,Z1606,Z1606⟩,⟨(R u126 Z2382 126),Z6078,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,(R Z7058 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z856 65),(R Z4945 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1793 107),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2584 u34 34),Z6506,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3572,(R Z7434 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z194,Z3833,Z7728,Z194⟩,⟨Z1107,(R (R Z5081 u84 84) u90 90),Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z5587,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2790 62),Z6794,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z440,Z4211,Z440,Z440⟩,⟨(R u121 Z1279 121),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R (R Z5788 u63 63) u127 127),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R Z3092 u64 64),Z6923,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z699,Z4567,Z699,Z699⟩,⟨Z1650,(R (R Z5322 u90 90) u91 91),Z1650,Z1650⟩,⟨Z2429,Z6234,Z2429,Z2429⟩,⟨Z3441,Z7102,Z3441,Z3441⟩⟩,⟨⟨(R Z913 u84 84),Z4967,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1838,(R Z5443 u91 91),Z1838,Z1838⟩,⟨Z2637,(R Z6551 u28 28),Z2637,Z2637⟩,⟨Z3618,Z7494,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3692,Z7559,(R u1 Z9 1)⟩,⟨Z976,Z4997,Z976,Z976⟩,⟨Z1863,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1863,Z1863⟩,⟨Z2668,Z6670,Z2668,Z2668⟩⟩,⟨⟨Z291,(R Z4049 u84 84),(R Z7764 u28 28),Z291⟩,⟨(R u7 Z1135 7),(R Z5107 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,(R (R Z5637 u63 63) u127 127),Z2058,Z2058⟩,⟨(R u56 Z2897 56),Z6830,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,⟨Z1481,Z5225,Z1481,Z1481⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5954,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u126 Z3204 126),Z6966,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4907 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 Z1739 98),(R Z5352 u90 90),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2497,Z6366,Z2497,Z2497⟩,⟨Z3501,Z7300,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R Z7596 u28 28),(R u1 Z37 1)⟩,⟨Z1051,(R (R Z5035 u63 63) u127 127),Z1051,Z1051⟩,⟨Z1928,Z5516,Z1928,Z1928⟩,⟨Z2686,Z6718,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z322 71),Z4096,Z7835,(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5131 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5697 u63 63) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2948 57),Z6865,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z620,Z4376,Z620,Z620⟩,⟨(R Z1547 u90 90),Z5258,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2330,Z6026,Z2330,Z2330⟩,⟨Z3328,(R Z6997 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z814 1),Z4929,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1759 98),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6426,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3534,(R Z7360 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,Z7656,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1089,(R Z5066 u84 84),Z1089,Z1089⟩,⟨(R u98 Z1969 98),Z5545,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u117 Z2761 117),Z6770,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4163 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,(R Z5165 u84 84),Z1222,Z1222⟩,⟨Z2185,Z5761,Z2185,Z2185⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6892,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4485,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5302 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2390 126),Z6086,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3378,Z7064,Z3378,Z3378⟩⟩,⟨⟨Z873,(R (R (R Z4951 u63 63) u90 90) u127 127),Z873,Z873⟩,⟨(R u107 Z1808 107),(R Z5421 u91 91),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u98 Z2596 98),Z6517,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3589,(R Z7448 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R Z7736 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z1112,Z1112⟩,⟨(R u71 Z2013 71),Z5596,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6800,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z457,Z4248,Z457,Z457⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5197 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2242,(R (R Z5822 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3106,Z6928,Z3106,Z3106⟩⟩,⟨⟨Z703,Z4627,Z703,Z703⟩,⟨Z1655,(R Z5328 u90 90),Z1655,Z1655⟩,⟨Z2454,Z6294,Z2454,Z2454⟩,⟨Z3451,Z7123,Z3451,Z3451⟩⟩,⟨⟨Z917,Z4972,Z917,Z917⟩,⟨(R u98 Z1846 98),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2644,(R Z6562 u28 28),Z2644,Z2644⟩,⟨Z3644,(R Z7502 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,Z7579,(R u1 Z16 1)⟩,⟨Z983,Z5004,Z983,Z983⟩,⟨Z1893,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1893,Z1893⟩,⟨(R u56 Z2673 56),Z6682,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z295,(R Z4059 u90 90),Z7778,Z295⟩,⟨(R u7 Z1143 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,(R (R Z5646 u63 63) u127 127),Z2071,Z2071⟩,⟨(R (R u56 Z2903 56) u64 64),Z6837,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4328 u91 91),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1490,Z5235,Z1490,Z1490⟩,⟨(R u76 Z2284 76),Z5978,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3208 126),Z6975,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z795 76),(R Z4911 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u98 Z1744 98),(R Z5361 u90 90),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2501,Z6383,Z2501,Z2501⟩,⟨Z3509,Z7316,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3753,Z7623,(R u1 Z43 1)⟩,⟨(R u117 Z1058 117),(R (R Z5041 u63 63) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1949 u34 34) u46 46),Z5522,(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨Z2706,Z6725,Z2706,Z2706⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z4119 u63 63) u127 127),Z7846,(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1182,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5709,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2953 121),Z6875,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z646 u73 73) u79 79),Z4392,(R (R Z646 u73 73) u79 79),(R (R Z646 u73 73) u79 79)⟩,⟨Z1565,Z5266,Z1565,Z1565⟩,⟨Z2339,Z6038,Z2339,Z2339⟩,⟨Z3339,Z7020,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4936 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1763 98),(R Z5397 u90 90),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u121 Z2547 121),Z6443,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3548,Z7391,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3823,(R Z7693 u28 28),(R Z163 u12 12)⟩,⟨(R Z1098 u30 30),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1984 7),Z5560,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6780,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4184 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1232 u120 120),(R Z5172 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u107 Z2220 107),Z5768,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3018,Z6897,Z3018,Z3018⟩⟩,⟨⟨Z683,(R (R Z4512 u63 63) u127 127),Z683,Z683⟩,⟨Z1637,(R (R Z5313 u90 90) u91 91),Z1637,Z1637⟩,⟨Z2396,Z6118,Z2396,Z2396⟩,⟨Z3385,(R Z7072 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z882,(R Z4956 u91 91),Z882,Z882⟩,⟨Z1824,(R Z5426 u91 91),Z1824,Z1824⟩,⟨Z2608,Z6527,Z2608,Z2608⟩,⟨Z3595,Z7457,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R Z7740 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1116,(R (R Z5091 u84 84) u91 91),Z1116,Z1116⟩,⟨(R u71 Z2021 71),Z5602,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2825,Z6805,Z2825,Z2825⟩⟩,⟨⟨(R Z462 u12 12),(R Z4259 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5202 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,(R (R Z5837 u63 63) u127 127),Z2259,Z2259⟩,⟨Z3118,(R Z6936 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4671 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5333 u90 90),Z1659,Z1659⟩,⟨Z2472,Z6315,Z2472,Z2472⟩,⟨Z3456,(R Z7132 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z935,Z4979,Z935,Z935⟩,⟨Z1851,(R Z5458 u91 91),Z1851,Z1851⟩,⟨Z2649,Z6594,Z2649,Z2649⟩,⟨Z3651,(R Z7512 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,Z7586,(R u65 Z22 65)⟩,⟨(R Z994 u28 28),Z5015,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1902,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1902,Z1902⟩,⟨(R u56 Z2678 56),Z6694,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4065,Z7791,(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z5119 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),(R (R Z5662 u63 63) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2940 57),(R Z6844 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4344 u91 91),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1498 u125 125),Z5245,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u76 Z2288 76),Z5994,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3303 126),(R Z6982 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z799,(R Z4916 u84 84),Z799,Z799⟩,⟨(R u98 Z1751 98),(R Z5366 u90 90),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2505,Z6395,Z2505,Z2505⟩,⟨Z3519,Z7338,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3759,Z7629,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u117 Z1067 117),Z5049,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R (R Z5531 u63 63) u127 127),Z1954,Z1954⟩,⟨(R Z2716 u84 84),Z6733,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4129 u84 84) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1189 56),(R Z5146 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2159 u46 46),(R (R Z5716 u63 63) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2961 121),Z6880,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z652,(R (R Z4420 u63 63) u127 127),Z652,Z652⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),Z5275,(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨(R Z2346 u125 125),Z6059,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3353,Z7032,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z849 65),(R Z4940 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5403 u90 90),Z1788,Z1788⟩,⟨Z2560,Z6486,Z2560,Z2560⟩,⟨Z3566,Z7412,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3829,Z7701,(R u76 Z178 76)⟩,⟨Z1103,(R (R Z5076 u84 84) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R (R Z5571 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6788,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4192 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R Z5181 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2226 107),Z5774,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z3046 121),Z6918,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z689,Z4548,Z689,Z689⟩,⟨Z1642,(R (R Z5317 u90 90) u91 91),Z1642,Z1642⟩,⟨(R Z2425 u63 63),(R Z6130 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3412,Z7078,Z3412,Z3412⟩⟩,⟨⟨Z897,(R Z4961 u91 91),Z897,Z897⟩,⟨Z1828,(R Z5436 u91 91),Z1828,Z1828⟩,⟨Z2623,(R Z6542 u28 28),Z2623,Z2623⟩,⟨Z3614,Z7472,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z269,Z3873,(R Z7753 u28 28),Z269⟩,⟨Z1123,(R (R Z5096 u84 84) u91 91),Z1123,Z1123⟩,⟨Z2030,Z5611,Z2030,Z2030⟩,⟨(R u117 Z2864 117),Z6811,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R (R Z491 u73 73) u90 90),(R Z4275 u90 90),(R (R Z491 u73 73) u90 90),(R (R Z491 u73 73) u90 90)⟩,⟨(R u76 Z1439 76),(R Z5208 u91 91),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 Z2270 107),(R (R Z5846 u63 63) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6941,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z758,Z4704,Z758,Z758⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5341 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2482,Z6334,Z2482,Z2482⟩,⟨Z3471,Z7153,Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z4984,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u98 Z1855 98),(R Z5466 u91 91),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2660,Z6638,Z2660,Z2660⟩,⟨Z3665,Z7520,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R Z7529 u28 28),(R u1 Z5 1)⟩,⟨Z971,Z4992,Z971,Z971⟩,⟨(R u98 Z1860 98),(R Z5481 u91 91),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2665,Z6655,Z2665,Z2665⟩⟩,⟨⟨Z288,Z3878,(R Z7761 u28 28),Z288⟩,⟨Z1128,(R Z5103 u84 84),Z1128,Z1128⟩,⟨(R u56 Z2047 56),(R (R Z5631 u63 63) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2888 56),(R Z6819 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R Z4291 u90 90),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨(R Z1470 u30 30),(R Z5216 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z5868 u63 63) u127 127),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u126 Z3201 126),Z6957,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z774,(R Z4904 u84 84),Z774,Z774⟩,⟨(R u65 Z1701 65),(R Z5347 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2490,Z6359,Z2490,Z2490⟩,⟨Z3495,Z7296,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3735,(R Z7593 u28 28),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R Z1046 u53 53),Z5030,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1914 117),Z5513,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2683 56),Z6715,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4092,Z7827,(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R (R Z5692 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),Z6852,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,(R (R (R Z4368 u63 63) u91 91) u127 127),Z599,Z599⟩,⟨(R u126 Z1541 126),Z5251,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2319 u46 46),Z6014,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3321,(R Z6992 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z804,Z4925,Z804,Z804⟩,⟨(R u98 Z1756 98),(R Z5375 u90 90),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u57 Z2521 57),(R Z6410 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3530,(R Z7356 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3778,(R Z7647 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1082,(R Z5062 u84 84),Z1082,Z1082⟩,⟨(R u98 Z1963 98),(R (R Z5541 u63 63) u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u117 Z2755 117),Z6746,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4147 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1200 56),(R Z5152 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u98 Z2173 98),(R (R Z5742 u63 63) u127 127),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6889,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4464,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1614,Z5296,Z1614,Z1614⟩,⟨(R u126 Z2384 126),Z6081,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,Z7059,Z3373,Z3373⟩⟩,⟨⟨Z859,(R Z4946 u90 90),Z859,Z859⟩,⟨(R u107 Z1796 107),(R Z5418 u91 91),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2585 u34 34),Z6510,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3574,Z7440,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3835,Z7729,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5082 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z5588,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2792 62),Z6795,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z446,Z4215,Z446,Z446⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R Z5193 u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z5817,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6925,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z700,Z4584,Z700,Z700⟩,⟨Z1652,(R (R Z5325 u90 90) u91 91),Z1652,Z1652⟩,⟨(R u107 Z2432 107),(R Z6254 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3443,Z7105,Z3443,Z3443⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4968,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1839 u34 34),(R Z5444 u91 91),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2640,(R Z6554 u28 28),Z2640,Z2640⟩,⟨Z3619,Z7496,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,Z7563,(R u1 Z13 1)⟩,⟨Z977,Z5000,Z977,Z977⟩,⟨Z1864,(R Z5488 u91 91),Z1864,Z1864⟩,⟨Z2670,Z6675,Z2670,Z2670⟩⟩,⟨⟨Z292,(R Z4051 u84 84),(R Z7766 u28 28),Z292⟩,⟨(R u7 Z1137 7),(R Z5108 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2061,Z5641,Z2061,Z2061⟩,⟨(R (R u56 Z2899 56) u64 64),Z6832,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z4315 u91 91),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨Z1484,Z5227,Z1484,Z1484⟩,⟨Z2280,Z5958,Z2280,Z2280⟩,⟨(R u126 Z3205 126),Z6967,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z781 u12 12),(R Z4908 u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u98 Z1740 98),(R Z5353 u90 90),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2498,Z6374,Z2498,Z2498⟩,⟨Z3503,Z7302,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,Z7603,(R u1 Z38 1)⟩,⟨(R u117 Z1053 117),Z5036,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1934,Z5519,Z1934,Z1934⟩,⟨Z2694,Z6719,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z325 71),Z4099,Z7843,(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z5132 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),Z5700,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2949 121),Z6866,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z621,Z4379,Z621,Z621⟩,⟨Z1553,Z5261,Z1553,Z1553⟩,⟨Z2332,Z6029,Z2332,Z2332⟩,⟨Z3333,(R Z6999 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z817 1),Z4930,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1760 98),(R Z5390 u90 90),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u121 Z2541 121),Z6430,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,Z7366,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R Z7688 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1092,(R Z5067 u84 84),Z1092,Z1092⟩,⟨Z1974,Z5549,Z1974,Z1974⟩,⟨(R u117 Z2764 117),Z6775,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4167 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),(R Z5166 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2216 107),Z5762,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6894,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z679,Z4487,Z679,Z679⟩,⟨Z1633,Z5305,Z1633,Z1633⟩,⟨(R u126 Z2391 126),Z6094,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3380,Z7068,Z3380,Z3380⟩⟩,⟨⟨Z875,(R Z4953 u91 91),Z875,Z875⟩,⟨(R Z1814 u67 67),(R Z5423 u91 91),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u98 Z2598 98),Z6518,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3591,(R Z7449 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,(R Z7737 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,(R (R Z5088 u84 84) u91 91),Z1113,Z1113⟩,⟨(R u71 Z2016 71),(R (R Z5597 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2815 126),Z6801,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z459,(R (R Z4251 u63 63) u127 127),Z459,Z459⟩,⟨(R Z1312 u28 28),(R Z5198 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2253,(R (R Z5827 u63 63) u127 127),Z2253,Z2253⟩,⟨Z3114,Z6932,Z3114,Z3114⟩⟩,⟨⟨Z704,Z4644,Z704,Z704⟩,⟨Z1656,(R Z5329 u90 90),Z1656,Z1656⟩,⟨Z2459,Z6298,Z2459,Z2459⟩,⟨Z3452,Z7124,Z3452,Z3452⟩⟩,⟨⟨Z922,Z4973,Z922,Z922⟩,⟨(R u98 Z1847 98),(R Z5454 u91 91),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2645,(R Z6563 u28 28),Z2645,Z2645⟩,⟨Z3645,Z7505,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,Z7581,(R u1 Z17 1)⟩,⟨Z986,Z5010,Z986,Z986⟩,⟨(R Z1894 u53 53),(R Z5494 u91 91),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2675,Z6683,Z2675,Z2675⟩⟩,⟨⟨Z296,(R Z4060 u90 90),Z7783,Z296⟩,⟨(R u7 Z1145 7),(R Z5115 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,(R (R Z5652 u63 63) u127 127),Z2074,Z2074⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6839 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4331 u91 91),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1495 u125 125),Z5237,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2285,Z5986,Z2285,Z2285⟩,⟨(R u126 Z3209 126),Z6976,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z796 76),(R Z4913 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u98 Z1746 98),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2502,Z6386,Z2502,Z2502⟩,⟨Z3512,(R Z7322 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3754,Z7625,(R u65 Z62 65)⟩,⟨Z1060,Z5042,Z1060,Z1060⟩,⟨(R (R Z1950 u34 34) u46 46),Z5524,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R Z2713 u120 120),Z6727,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z334,(R (R Z4120 u63 63) u127 127),Z7848,Z334⟩,⟨Z1183,(R Z5138 u84 84),Z1183,Z1183⟩,⟨(R u121 Z2126 121),Z5710,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),Z6876,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z647 u73 73) u79 79),Z4399,(R (R Z647 u73 73) u79 79),(R (R Z647 u73 73) u79 79)⟩,⟨(R Z1579 u63 63),(R (R Z5267 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2342 u125 125),Z6042,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3341,Z7023,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4937 u90 90) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1764 98),(R Z5398 u90 90),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R u121 Z2548 121),Z6446,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,Z7393,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z164,Z3824,(R Z7695 u28 28),Z164⟩,⟨(R Z1100 u30 30),(R (R (R Z5073 u84 84) u90 90) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1986 7),(R (R Z5565 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6782,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5173 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 (R u75 Z2222 75) 107),Z5769,(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,⟨(R u57 Z3020 57),Z6898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z684,Z4515,Z684,Z684⟩,⟨Z1639,(R (R Z5314 u90 90) u91 91),Z1639,Z1639⟩,⟨Z2401,Z6122,Z2401,Z2401⟩,⟨Z3386,Z7073,Z3386,Z3386⟩⟩,⟨⟨Z884,(R Z4958 u91 91),Z884,Z884⟩,⟨Z1825,(R (R (R Z5430 u63 63) u91 91) u127 127),Z1825,Z1825⟩,⟨Z2613,Z6530,Z2613,Z2613⟩,⟨Z3596,Z7458,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z247,Z3864,(R Z7749 u28 28),Z247⟩,⟨Z1118,(R (R Z5092 u84 84) u91 91),Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z5606,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u56 Z2832 56),Z6807,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4264 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5203 u90 90),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R (R Z2264 u12 12) u43 43),Z5838,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3120,Z6937,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4672 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5334 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6322,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3458,(R Z7133 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z938,Z4980,Z938,Z938⟩,⟨Z1852,(R Z5462 u91 91),Z1852,Z1852⟩,⟨Z2656,Z6630,Z2656,Z2656⟩,⟨Z3656,Z7515,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3727,(R Z7588 u28 28),(R u65 Z23 65)⟩,⟨(R Z995 u28 28),Z5016,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u117 Z1903 117),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2679 56),Z6698,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4067,Z7823,(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5120 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u120 120),Z5665,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2941 57),(R Z6846 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4347 u91 91),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1499 u125 125),(R (R Z5246 u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2295,Z6002,Z2295,Z2295⟩,⟨(R u126 Z3306 126),Z6983,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z800,(R Z4919 u84 84),Z800,Z800⟩,⟨(R u98 Z1752 98),(R Z5367 u90 90),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2506,Z6398,Z2506,Z2506⟩,⟨Z3521,Z7348,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,Z7636,(R u65 Z66 65)⟩,⟨Z1070,(R (R Z5050 u63 63) u127 127),Z1070,Z1070⟩,⟨(R u98 Z1955 98),Z5532,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6735,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4131 u84 84) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2161 u34 34) u46 46),(R (R Z5731 u63 63) u127 127),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R u121 Z2962 121),Z6885,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z653,Z4421,Z653,Z653⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5276 u63 63) u127 127),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R Z2347 u125 125),(R Z6062 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3355,Z7053,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z851 65),(R Z4941 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u43 43),(R Z5406 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2573,(R Z6493 u28 28),Z2573,Z2573⟩,⟨Z3568,(R Z7413 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3830,Z7703,(R u76 Z182 76)⟩,⟨Z1104,(R (R Z5077 u84 84) u90 90),Z1104,Z1104⟩,⟨(R u7 Z1993 7),(R (R Z5576 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6789,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4195 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z5777,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6919,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z692,(R (R Z4551 u63 63) u127 127),Z692,Z692⟩,⟨Z1643,(R (R Z5319 u90 90) u91 91),Z1643,Z1643⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6131 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3413,Z7091,Z3413,Z3413⟩⟩,⟨⟨Z909,(R Z4964 u91 91),Z909,Z909⟩,⟨Z1835,(R Z5437 u91 91),Z1835,Z1835⟩,⟨Z2630,(R Z6546 u28 28),Z2630,Z2630⟩,⟨Z3615,Z7481,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z270,Z3874,(R Z7754 u28 28),Z270⟩,⟨Z1124,(R (R Z5097 u84 84) u91 91),Z1124,Z1124⟩,⟨(R u56 Z2038 56),Z5615,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6813,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R Z4276 u90 90),(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5210 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2271 107),(R (R Z5852 u63 63) u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6942,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z761,(R (R Z4707 u63 63) u127 127),Z761,Z761⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5342 u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2485,Z6338,Z2485,Z2485⟩,⟨Z3472,Z7163,Z3472,Z3472⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z4985,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u98 Z1856 98),(R Z5467 u91 91),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2661,Z6642,Z2661,Z2661⟩,⟨Z3672,(R Z7522 u28 28),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,Z7548,(R u1 Z6 1)⟩,⟨Z973,Z4995,Z973,Z973⟩,⟨Z1861,(R Z5482 u91 91),Z1861,Z1861⟩,⟨Z2666,Z6658,Z2666,Z2666⟩⟩,⟨⟨Z289,Z3879,(R Z7762 u28 28),Z289⟩,⟨Z1129,(R Z5104 u84 84),Z1129,Z1129⟩,⟨Z2052,Z5632,Z2052,Z2052⟩,⟨(R u56 Z2891 56),Z6825,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u76 (R u75 Z578 75) 76),(R Z4308 u90 90),(R u76 (R u75 Z578 75) 76),(R u76 (R u75 Z578 75) 76)⟩,⟨(R Z1472 u30 30),(R (R (R Z5221 u63 63) u91 91) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2276 107),Z5899,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3202 126),Z6960,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z778,(R (R Z4905 u84 84) u90 90),Z778,Z778⟩,⟨(R u65 Z1703 65),(R Z5350 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2491,(R Z6362 u28 28),Z2491,Z2491⟩,⟨Z3498,(R Z7297 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3737,(R Z7594 u28 28),Z35⟩,⟨(R Z1047 u53 53),Z5031,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1919,Z5514,Z1919,Z1919⟩,⟨(R u56 Z2684 56),Z6716,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4093,Z7828,(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R Z5127 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2091 57),Z5693,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2946 57),Z6854,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z609,Z4369,Z609,Z609⟩,⟨(R u126 Z1542 126),Z5256,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2320 u46 46),Z6018,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3322,(R Z6995 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z808 u79 79),Z4926,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u98 Z1757 98),(R Z5376 u90 90),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u57 Z2522 57),(R Z6411 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3531,(R Z7357 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3780,(R Z7648 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1086,(R Z5063 u84 84),Z1086,Z1086⟩,⟨Z1966,Z5543,Z1966,Z1966⟩,⟨(R u117 Z2757 117),Z6764,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4148 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1203,(R Z5155 u84 84),Z1203,Z1203⟩,⟨(R u98 Z2177 98),(R (R Z5746 u63 63) u127 127),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6890,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4467 u63 63) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5297 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2386 126),Z6082,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,Z7061,Z3375,Z3375⟩⟩,⟨⟨Z864,(R Z4947 u90 90),Z864,Z864⟩,⟨(R u107 Z1799 107),(R Z5419 u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2586 u34 34),Z6514,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3575,Z7442,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R Z7734 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R (R Z5083 u84 84) u90 90),Z1109,Z1109⟩,⟨(R u71 Z2010 71),Z5591,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6796 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z447,Z4223,Z447,Z447⟩,⟨Z1296,(R Z5195 u90 90),Z1296,Z1296⟩,⟨(R u107 (R u75 Z2235 75) 107),Z5818,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6926,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z701,(R (R Z4587 u63 63) u127 127),Z701,Z701⟩,⟨Z1653,(R (R (R (R Z5326 u63 63) u90 90) u91 91) u127 127),Z1653,Z1653⟩,⟨(R u107 Z2438 107),Z6274,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3445,Z7114,Z3445,Z3445⟩⟩,⟨⟨(R Z915 u90 90),Z4969,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1844 u34 34),(R Z5447 u91 91),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2642,(R Z6555 u28 28),Z2642,Z2642⟩,⟨Z3620,Z7497,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R Z7568 u28 28),(R u1 Z14 1)⟩,⟨Z980,(R (R Z5001 u63 63) u127 127),Z980,Z980⟩,⟨Z1869,(R Z5489 u91 91),Z1869,Z1869⟩,⟨(R u56 Z2671 56),Z6678,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z293,Z4055,(R Z7768 u28 28),Z293⟩,⟨(R u7 Z1139 7),(R Z5109 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2067,(R (R Z5642 u63 63) u127 127),Z2067,Z2067⟩,⟨(R (R u56 Z2900 56) u64 64),Z6834,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u76 (R u75 Z582 75) 76),(R Z4324 u91 91),(R u76 (R u75 Z582 75) 76),(R u76 (R u75 Z582 75) 76)⟩,⟨Z1485,Z5233,Z1485,Z1485⟩,⟨(R u76 Z2281 76),Z5970,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3206 126),Z6969,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4909 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u98 Z1741 98),(R Z5355 u90 90),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2499,Z6378,Z2499,Z2499⟩,⟨Z3505,Z7303,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3750,Z7613,(R u1 Z40 1)⟩,⟨Z1054,Z5037,Z1054,Z1054⟩,⟨(R (R Z1945 u34 34) u46 46),(R (R Z5520 u63 63) u127 127),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨Z2695,Z6720,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z326 71),Z4100,Z7844,(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R Z5133 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R (R Z5701 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2951 121),Z6867,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z625,Z4380,Z625,Z625⟩,⟨Z1554,Z5262,Z1554,Z1554⟩,⟨Z2334,Z6030,Z2334,Z2334⟩,⟨Z3335,Z7005,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z821 1),Z4931,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u98 Z1761 98),(R Z5391 u90 90),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u121 Z2542 121),Z6431,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,Z7383,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3792,(R Z7690 u28 28),Z141⟩,⟨Z1095,(R Z5068 u84 84),Z1095,Z1095⟩,⟨Z1977,(R (R Z5550 u63 63) u127 127),Z1977,Z1977⟩,⟨(R (R u117 Z2766 117) u125 125),Z6777,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4168 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5170 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2217 107),Z5763,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6895,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z680,Z4508,Z680,Z680⟩,⟨Z1634,(R (R Z5306 u63 63) u127 127),Z1634,Z1634⟩,⟨(R u126 Z2393 126),Z6095,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3382,Z7069,Z3382,Z3382⟩⟩,⟨⟨Z877,(R Z4954 u91 91),Z877,Z877⟩,⟨Z1818,(R Z5424 u91 91),Z1818,Z1818⟩,⟨(R u98 Z2602 98),Z6519,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3593,(R Z7451 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,(R Z7738 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R (R Z5089 u84 84) u91 91),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z5598,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2816 126),Z6802,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z460,(R (R Z4255 u90 90) u91 91),Z460,Z460⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5200 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2254,Z5830,Z2254,Z2254⟩,⟨Z3115,Z6933,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4647 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1657,(R Z5330 u90 90),Z1657,Z1657⟩,⟨Z2461,Z6306,Z2461,Z2461⟩,⟨Z3454,Z7126,Z3454,Z3454⟩⟩,⟨⟨Z924,Z4977,Z924,Z924⟩,⟨(R u98 Z1848 98),(R Z5456 u91 91),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2646,Z6574,Z2646,Z2646⟩,⟨Z3647,Z7508,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,Z7583,(R u1 Z18 1)⟩,⟨Z989,(R (R Z5011 u63 63) u127 127),Z989,Z989⟩,⟨(R Z1895 u53 53),(R Z5497 u91 91),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2676,Z6686,Z2676,Z2676⟩⟩,⟨⟨Z297,(R Z4063 u91 91),Z7787,Z297⟩,⟨(R u7 Z1146 7),(R Z5116 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),Z5656,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2938 57),(R Z6841 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4332 u91 91),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1496 u125 125),Z5240,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u76 Z2286 76),(R Z5990 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6978,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u76 Z797 76),(R Z4914 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u98 Z1749 98),(R Z5363 u90 90),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2503,Z6390,Z2503,Z2503⟩,⟨Z3515,Z7328,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7626,(R u65 Z63 65)⟩,⟨(R u117 Z1062 117),Z5045,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u98 Z1951 98),Z5525,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6729,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4125 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,(R Z5141 u84 84),Z1184,Z1184⟩,⟨Z2136,Z5712,Z2136,Z2136⟩,⟨(R u121 Z2956 121),Z6878,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z649 u79 79),Z4400,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1581,Z5270,Z1581,Z1581⟩,⟨(R Z2344 u125 125),Z6046,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3351,Z7027,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),(R Z4938 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5401 u90 90),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6450,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,Z7398,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3827,(R Z7696 u28 28),(R Z165 u12 12)⟩,⟨(R Z1101 u30 30),(R (R Z5074 u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1987 7),Z5566,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6783 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2223 107),Z5772,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z3022 57),Z6899,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z685,Z4523,Z685,Z685⟩,⟨Z1640,(R (R Z5315 u90 90) u91 91),Z1640,Z1640⟩,⟨(R (R Z2422 u43 43) u63 63),Z6126,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3388,Z7075,Z3388,Z3388⟩⟩,⟨⟨Z885,(R Z4959 u91 91),Z885,Z885⟩,⟨Z1826,(R Z5431 u91 91),Z1826,Z1826⟩,⟨Z2619,(R Z6534 u28 28),Z2619,Z2619⟩,⟨Z3606,Z7459,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z267,Z3866,(R Z7750 u28 28),Z267⟩,⟨Z1119,(R (R Z5094 u84 84) u91 91),Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R (R Z5607 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z6808 u28 28),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4271 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5206 u90 90),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R (R Z2267 u12 12) u43 43),Z5841,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3121,Z6939,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z720 7),Z4688,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6330,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3469,(R Z7135 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z940,Z4981,Z940,Z940⟩,⟨Z1853,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1853,Z1853⟩,⟨Z2658,Z6634,Z2658,Z2658⟩,⟨Z3661,Z7517,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3729,(R Z7590 u28 28),(R u65 Z29 65)⟩,⟨(R Z996 u28 28),Z5019,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u117 Z1905 117),Z5509,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2680,Z6702,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z310 7),Z4072,Z7824,(R u7 Z310 7)⟩,⟨(R u71 Z1161 71),(R Z5121 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u120 120),(R (R Z5671 u63 63) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2942 57),(R Z6847 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4348 u91 91),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1530 126),Z5247,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2310,Z6006,Z2310,Z2310⟩,⟨(R (R Z3315 u120 120) u127 127),Z6985,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z801 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u98 Z1753 98),(R Z5368 u90 90),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2507,Z6406,Z2507,Z2507⟩,⟨Z3522,Z7349,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,Z7639,(R u65 Z67 65)⟩,⟨Z1076,(R (R Z5056 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u98 Z1957 98),Z5535,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6737,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4135 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1193,(R Z5149 u84 84),Z1193,Z1193⟩,⟨(R (R Z2162 u34 34) u46 46),Z5736,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨(R u121 Z2963 121),Z6886,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z654,Z4432,Z654,Z654⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),Z5285,(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨(R u126 Z2377 126),(R Z6063 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3357,Z7054,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z853 65),(R Z4942 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u43 43),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2581 u34 34),(R Z6494 u28 28),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3569,Z7421,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3831,Z7714,(R u76 Z185 76)⟩,⟨Z1105,(R (R Z5078 u84 84) u90 90),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R (R Z5580 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6791,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z386,(R Z4196 u91 91),Z386,Z386⟩,⟨(R u57 Z1245 57),(R Z5185 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R (R Z5778 u63 63) u127 127),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6920,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z693,(R (R Z4552 u63 63) u127 127),Z693,Z693⟩,⟨Z1646,(R (R Z5320 u90 90) u91 91),Z1646,Z1646⟩,⟨(R (R Z2427 u43 43) u63 63),Z6142,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3415,Z7096,Z3415,Z3415⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4965 u63 63) u91 91) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1836,(R Z5438 u91 91),Z1836,Z1836⟩,⟨Z2632,(R Z6549 u28 28),Z2632,Z2632⟩,⟨Z3616,Z7490,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z271,Z3875,(R Z7755 u28 28),Z271⟩,⟨Z1125,(R (R Z5100 u84 84) u91 91),Z1125,Z1125⟩,⟨Z2041,(R (R Z5616 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u56 Z2881 56),Z6814,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R Z4283 u90 90),(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨Z1447,(R Z5211 u91 91),Z1447,Z1447⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5855,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u62 Z3181 62),Z6952,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z762,(R (R Z4708 u63 63) u127 127),Z762,Z762⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5344 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2486,Z6342,Z2486,Z2486⟩,⟨Z3475,Z7165,Z3475,Z3475⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z4989,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u98 Z1857 98),(R Z5468 u91 91),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2662,Z6646,Z2662,Z2662⟩,⟨Z3675,(R Z7524 u28 28),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,Z7557,(R u1 Z7 1)⟩,⟨Z974,Z4996,Z974,Z974⟩,⟨Z1862,(R Z5486 u91 91),Z1862,Z1862⟩,⟨(R u56 Z2667 56),Z6666,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z290,Z3881,(R Z7763 u28 28),Z290⟩,⟨(R u7 Z1132 7),(R Z5105 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2057,Z5636,Z2057,Z2057⟩,⟨(R u56 Z2894 56),(R Z6829 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨Z1476,Z5224,Z1476,Z1476⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5947,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u126 Z3203 126),(R Z6961 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4906 u84 84) u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2495,(R Z6363 u28 28),Z2495,Z2495⟩,⟨Z3500,Z7298,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,(R Z7595 u28 28),(R u1 Z36 1)⟩,⟨(R Z1049 u53 53),Z5034,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1924,Z5515,Z1924,Z1924⟩,⟨(R u56 Z2685 56),Z6717,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4095,Z7834,(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5128 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2093 57),Z5696,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2947 57),Z6864,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z615,Z4371,Z615,Z615⟩,⟨(R u126 Z1546 126),(R (R Z5257 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2323,Z6022,Z2323,Z2323⟩,⟨Z3326,(R Z6996 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z811,Z4927,Z811,Z811⟩,⟨(R u98 Z1758 98),(R Z5380 u90 90),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u121 Z2535 121),Z6422,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3533,(R Z7358 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,(R Z7650 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5065 u84 84),Z1088,Z1088⟩,⟨(R u98 Z1968 98),Z5544,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u117 Z2758 117),(R Z6769 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4151 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1210,Z1210⟩,⟨(R u98 Z2180 98),(R (R Z5752 u63 63) u127 127),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4468 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5301,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),Z6083,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,Z7063,Z3376,Z3376⟩⟩,⟨⟨Z866,(R Z4950 u90 90),Z866,Z866⟩,⟨(R u107 Z1805 107),(R Z5420 u91 91),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u98 Z2589 98),Z6515,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3579,(R Z7444 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R Z7735 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,(R (R Z5086 u84 84) u90 90),Z1110,Z1110⟩,⟨(R u71 Z2012 71),Z5592,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6799,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z450,Z4231,Z450,Z450⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5196 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2236 107),Z5821,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6927,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z702,(R (R Z4588 u63 63) u127 127),Z702,Z702⟩,⟨Z1654,(R Z5327 u90 90),Z1654,Z1654⟩,⟨(R (R Z2451 u79 79) u127 127),Z6286,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3446,(R Z7118 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4971,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z1845 98),(R Z5452 u91 91),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2643,(R Z6558 u28 28),Z2643,Z2643⟩,⟨Z3642,Z7499,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R Z7578 u28 28),(R u1 Z15 1)⟩,⟨Z982,Z5002,Z982,Z982⟩,⟨Z1871,(R Z5492 u91 91),Z1871,Z1871⟩,⟨(R u56 Z2672 56),Z6679,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z294,Z4056,Z7777,Z294⟩,⟨(R u7 Z1141 7),(R Z5113 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,Z5645,Z2069,Z2069⟩,⟨(R (R u56 Z2902 56) u64 64),Z6835,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4327 u91 91),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1487,(R (R Z5234 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u76 Z2283 76),Z5974,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3207 126),(R Z6972 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z784 u12 12),(R Z4910 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u98 Z1743 98),(R Z5356 u90 90),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2500,Z6382,Z2500,Z2500⟩,⟨Z3506,(R Z7310 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,Z7614,(R u1 Z41 1)⟩,⟨(R u117 Z1056 117),Z5040,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1948 u46 46),Z5521,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2700,(R Z6721 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z332 71),Z4116,Z7845,(R u71 Z332 71)⟩,⟨Z1177,(R Z5136 u84 84),Z1177,Z1177⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5707 u63 63) u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2952 121),Z6874,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z635,Z4383,Z635,Z635⟩,⟨Z1564,Z5263,Z1564,Z1564⟩,⟨Z2336,Z6031,Z2336,Z2336⟩,⟨Z3337,Z7016,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z823 1),Z4935,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1762 98),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6442,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3547,Z7390,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3818,(R Z7692 u28 28),(R Z162 u12 12)⟩,⟨(R Z1097 u30 30),(R Z5071 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1981 7),Z5559,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6779,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4172 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 (R u75 Z2219 75) 107),(R (R Z5767 u63 63) u127 127),(R u107 (R u75 Z2219 75) 107),(R u107 (R u75 Z2219 75) 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6896,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z681,(R (R Z4511 u63 63) u127 127),Z681,Z681⟩,⟨Z1635,(R (R Z5312 u63 63) u127 127),Z1635,Z1635⟩,⟨(R u126 Z2394 126),Z6114,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3384,Z7071,Z3384,Z3384⟩⟩,⟨⟨Z879,(R Z4955 u91 91),Z879,Z879⟩,⟨Z1823,(R Z5425 u91 91),Z1823,Z1823⟩,⟨(R u98 Z2605 98),Z6526,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3594,Z7456,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,(R Z7739 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R (R Z5090 u84 84) u91 91),Z1115,Z1115⟩,⟨(R u71 Z2019 71),Z5601,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2818 126),Z6804,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4256 u90 90) u91 91),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1362 u11 11) u28 28),(R Z5201 u90 90),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨Z2256,(R (R Z5831 u63 63) u127 127),Z2256,Z2256⟩,⟨Z3117,Z6935,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4648 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1658,(R Z5332 u90 90),Z1658,Z1658⟩,⟨Z2463,(R Z6311 u28 28),Z2463,Z2463⟩,⟨Z3455,(R Z7128 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z926,(R (R Z4978 u63 63) u127 127),Z926,Z926⟩,⟨Z1850,(R Z5457 u91 91),Z1850,Z1850⟩,⟨Z2647,Z6583,Z2647,Z2647⟩,⟨Z3649,Z7510,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,Z7584,(R u65 Z20 65)⟩,⟨(R Z992 u28 28),Z5014,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u117 Z1900 117),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2677 56),Z6690,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z298,(R Z4064 u91 91),Z7788,Z298⟩,⟨(R u7 Z1148 7),(R Z5117 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,Z5661,Z2078,Z2078⟩,⟨(R u57 Z2939 57),(R Z6843 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4340 u91 91),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1497 u125 125),Z5241,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u76 Z2287 76),(R Z5991 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3302 126),Z6980,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z798,(R Z4915 u84 84),Z798,Z798⟩,⟨(R u98 Z1750 98),(R Z5365 u90 90),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2504,Z6394,Z2504,Z2504⟩,⟨Z3517,(R Z7333 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,Z7628,(R u65 Z64 65)⟩,⟨(R u117 Z1064 117),(R (R Z5046 u63 63) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1952,Z5526,Z1952,Z1952⟩,⟨(R (R Z2715 u84 84) u120 120),Z6732,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4127 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1187,(R Z5142 u84 84),Z1187,Z1187⟩,⟨(R (R Z2157 u34 34) u46 46),Z5715,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨(R u121 Z2957 121),Z6879,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R (R Z4419 u63 63) u127 127),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨(R (R Z1600 u79 79) u91 91),Z5271,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R Z2345 u125 125),Z6058,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3352,Z7029,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z847 65),(R Z4939 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6466,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3564,Z7400,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3828,Z7698,(R Z166 u12 12)⟩,⟨(R Z1102 u30 30),(R (R Z5075 u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1990 7),Z5570,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2772,Z6786,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z368 71),(R Z4191 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z5178 u84 84),Z1235,Z1235⟩,⟨(R u107 (R u75 Z2224 75) 107),(R (R Z5773 u63 63) u127 127),(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,⟨(R u57 Z3033 57),Z6900,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z687,Z4531,Z687,Z687⟩,⟨Z1641,(R (R Z5316 u90 90) u91 91),Z1641,Z1641⟩,⟨(R Z2423 u43 43),Z6127,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3390,Z7077,Z3390,Z3390⟩⟩,⟨⟨Z887,(R Z4960 u91 91),Z887,Z887⟩,⟨Z1827,(R Z5432 u91 91),Z1827,Z1827⟩,⟨Z2620,(R Z6535 u28 28),Z2620,Z2620⟩,⟨Z3613,Z7469,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z268,Z3868,(R Z7752 u28 28),Z268⟩,⟨Z1121,(R (R Z5095 u84 84) u91 91),Z1121,Z1121⟩,⟨Z2024,Z5610,Z2024,Z2024⟩,⟨(R u117 Z2863 117),Z6809,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4272 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1366 u11 11) u28 28),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u107 Z2269 107),(R (R Z5842 u63 63) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3123,Z6940,Z3123,Z3123⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4691 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5340 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6331,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3470,Z7141,Z3470,Z3470⟩⟩,⟨⟨Z941,Z4983,Z941,Z941⟩,⟨Z1854,(R Z5465 u91 91),Z1854,Z1854⟩,⟨Z2659,Z6635,Z2659,Z2659⟩,⟨Z3663,Z7518,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3732,(R Z7591 u28 28),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z5020 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1908,Z5510,Z1908,Z1908⟩,⟨Z2681,Z6710,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z314 7),Z4079,Z7825,(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R Z5122 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u120 120),(R (R Z5686 u63 63) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2943 57),Z6849,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4364 u91 91),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1535 126),Z5248,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2316 u46 46),Z6010,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3318,Z6988,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z802 76),(R Z4921 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u98 Z1754 98),(R Z5371 u90 90),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u57 Z2509 57),Z6407,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z7353 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3763,Z7641,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1077,(R (R Z5057 u84 84) u90 90),Z1077,Z1077⟩,⟨(R u98 Z1961 98),Z5536,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u117 Z2746 117),Z6743,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4139 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1195 56),(R Z5150 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u98 Z2167 98),(R (R Z5737 u63 63) u127 127),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6887,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z657,Z4441,Z657,Z657⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R Z5291 u63 63) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R u126 Z2380 126),Z6074,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3359,Z7055,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z854 65),(R Z4944 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2582,(R Z6495 u28 28),Z2582,Z2582⟩,⟨Z3570,(R Z7424 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3832,Z7723,(R (R Z190 u67 67) u84 84)⟩,⟨Z1106,(R (R Z5080 u84 84) u90 90),Z1106,Z1106⟩,⟨(R u7 Z1996 7),(R (R Z5586 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2789 62),Z6793,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4199,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2232 107),(R (R Z5782 u63 63) u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3071,(R Z6922 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z695,Z4564,Z695,Z695⟩,⟨Z1649,(R (R Z5321 u90 90) u91 91),Z1649,Z1649⟩,⟨(R u107 Z2428 107),Z6162,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3420,(R Z7097 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4966,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1837,(R (R (R Z5442 u63 63) u91 91) u127 127),Z1837,Z1837⟩,⟨Z2635,(R Z6550 u28 28),Z2635,Z2635⟩,⟨Z3617,(R Z7491 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z285,Z3876,(R Z7759 u28 28),Z285⟩,⟨Z1126,(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),Z1126,Z1126⟩,⟨(R u56 Z2042 56),Z5625,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2884 56),Z6816,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u76 (R u75 Z575 75) 76),(R Z4284 u90 90),(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,⟨Z1461,(R Z5212 u91 91),Z1461,Z1461⟩,⟨(R u107 Z2273 107),(R (R Z5856 u63 63) u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6954,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z768,(R (R Z4731 u63 63) u127 127),Z768,Z768⟩,⟨(R u65 Z1698 65),(R Z5345 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2488,Z6350,Z2488,Z2488⟩,⟨Z3489,Z7293,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z4990 u63 63) u127 127),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u98 Z1858 98),(R Z5471 u91 91),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2663,Z6650,Z2663,Z2663⟩,⟨Z3677,(R Z7526 u28 28),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40083 ok40083)
