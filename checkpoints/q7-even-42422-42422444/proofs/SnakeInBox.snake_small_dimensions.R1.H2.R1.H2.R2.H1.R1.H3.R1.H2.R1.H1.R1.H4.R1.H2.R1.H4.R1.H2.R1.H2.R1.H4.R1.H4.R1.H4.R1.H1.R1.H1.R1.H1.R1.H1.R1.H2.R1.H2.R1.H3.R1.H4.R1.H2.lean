import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s35972 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 6125057710773940551712) (lf 90117)) (node (lf 6912663591) (lf 837755298235498524) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 900822185693216826) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 675616911396012040) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1207006482449645572) (lf 100064618266676) (lf 7674737338654227218470) (lf 1207006482449645572)) (node (lf 3557187603) (lf 837769597792239670) (lf 3557187603) (lf 3557187603)) (node (lf 123709085573325) (lf 1053968769527660646) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007269) (lf 936838887815544840) (lf 2007269) (lf 2007269))) (node (node (lf 10671546515) (lf 126456723202150) (lf 8781587035567761784900) (lf 10671546515)) (node (lf 12953559197) (lf 1053968768185483366) (lf 12953559197) (lf 12953559197)) (node (lf 794709) (lf 9150639015030982262860) (lf 794709) (lf 794709)) (node (lf 3260681) (lf 6051198665889813790732) (lf 3260681) (lf 3260681))) (node (node (lf 6375596055) (lf 126450683002891) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342661) (lf 1053968763756265524) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307766132933) (lf 134701583253512) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227975) (lf 7674737328758622568468) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 94568469200907) (lf 7674728328156437577760) (lf 1335431)) (node (lf 303113) (lf 900805693018800156) (lf 303113) (lf 303113)) (node (lf 5436448843) (lf 1053944574500307002) (lf 5436448843) (lf 5436448843)) (node (lf 1071986469458690250) (lf 738671705165299720) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187979) (lf 128652189450292) (lf 8781541985277836836906) (lf 1187979)) (node (lf 11437512784544503578662) (lf 1026922981165400122) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839151171) (lf 1035937872303784008) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 891806189405683720) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320429716) (lf 109956934729735) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 7084410014100092207262) (lf 102260219002932) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123160269275294) (lf 125352782102612) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162391) (lf 6272586616372495335436) (lf 3162391) (lf 3162391))) (node (node (lf 158336117121054) (lf 1117018060974129252) (lf 158336117121054) (lf 158336117121054)) (node (lf 98531217821735768226848774) (lf 1053947878135644214) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 1103490770289606676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359063) (lf 8191093041535610290198) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630618117) (lf 85771235803164) (lf 1044936279626416164) (lf 4630618117)) (node (lf 129204361715875) (lf 1008892084881096732) (lf 129204361715875) (lf 129204361715875)) (node (lf 936861435992506508) (lf 1117002671636545608) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523735143) (lf 882787994900283400) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940557) (lf 1116992772206690358) (lf 999907981276201030) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 109962706206792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 8634103157169387765832) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105589) (lf 972881979022753800) (lf 2105589) (lf 2105589))) (node (node (lf 6862900449933387776138) (lf 112159514869836) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153027620231119008) (lf 109956934729780) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345441441) (lf 1117019159478976598) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309863) (lf 1044936278015803404) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454609) (lf 105564660269084) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874311) (lf 100061330178102) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143297191) (lf 1103500666968145956) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359079) (lf 1071957876451164182) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 12886311051) (lf 8781415882289246978086) (lf 1237127)) (node (lf 1062952877763674276) (lf 1026906485403975708) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027448519) (lf 12885934164) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 765699900402040840) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 102263037575179) (lf 7305793463174249873470) (lf 12013756563)) (node (lf 11584834533905444192282) (lf 128654404042836) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12691900403601495457864) (lf 1008918473160179788) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3162371) (lf 936859778536783880) (lf 3162371) (lf 3162371))) (node (node (lf 88521223348365) (lf 125353386082388) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 126450682986548) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 9150621013826612281444) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 7305658332095684329492) (lf 3359035) (lf 3359035))) (node (node (lf 12013887651) (lf 85767678754844) (lf 12013887651) (lf 12013887651)) (node (lf 99135754527527676485861384) (lf 9150611981338590085174) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8121032807) (lf 1103490773510832196) (lf 8121032807) (lf 8121032807)) (node (lf 3482023) (lf 8560289131788860375062) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 3473791) (lf 7231871362397781671968) (lf 548871)) (node (lf 127005875298467) (lf 837755301054070812) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328513094792527882) (lf 8633977048683239768122) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136355080077512) (lf 747674506507681800) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 95118293049477) (lf 12885327883) (lf 8781541983078813581350) (lf 95118293049477)) (node (lf 12282388627) (lf 100067101540406) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 136352327778424) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147479) (lf 765703198936973320) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805764245) (lf 128655746220043) (lf 8560199086184591867974) (lf 10805764245)) (node (lf 69823216705591) (lf 136350985601144) (lf 69823216705591) (lf 69823216705591)) (node (lf 696349) (lf 125351037157460) (lf 696349) (lf 696349)) (node (lf 3244301) (lf 7010429357724455305228) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 1026943869403299936) (lf 12819112095) (lf 12819112095)) (node (lf 918844288368394372) (lf 864793395250806838) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229124) (lf 134703462531080) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162443) (lf 7969930269934786052116) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 819740897712504839) (lf 8781695102167609573408) (lf 1597579)) (node (lf 1400875) (lf 8486403079600620503068) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1035930175722405946) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071985919098699946) (lf 891794094777597960) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695889) (lf 105565331185718) (lf 972881985465417790) (lf 1695889)) (node (lf 101717107957927) (lf 102266125140026) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933445) (lf 1008916274136924232) (lf 5704933445) (lf 5704933445)) (node (lf 206716307046488) (lf 104465953177608) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1269787) (lf 1008916276754251848) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 109964048269364) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018337) (lf 1117021358502264916) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293463) (lf 7231871351402665394188) (lf 3293463) (lf 3293463))) (node (node (lf 123705863954589) (lf 1053968763756265483) (lf 123705863954589) (lf 123705863954589)) (node (lf 127007486189767) (lf 900819986804178998) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608643271) (lf 1103473178237517846) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277145) (lf 7305658333195195957270) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 1035913683047514123) (lf 7453367401470543560740) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 1116978477548601372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 1008918479602712652) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 972859988789870600) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1543675923) (lf 900822189115768890) (lf 972888582535184458) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 109962706534472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 9150620998433449492552) (lf 1777753) (lf 1777753)) (node (lf 2007229) (lf 909834881834975240) (lf 2007229) (lf 2007229))) (node (node (lf 15944730714125) (lf 1035940071326973963) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 1117002666804314164) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564909216) (lf 136347898544214) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244331) (lf 8560172032700990390284) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 94568469676060) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 1116992771199762486) (lf 57729259986953) (lf 57729259986953)) (node (lf 8781695141208057757862) (lf 134702523793446) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359083) (lf 7305793441184017317910) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1138699) (lf 11543830614) (lf 909828290939273254) (lf 1138699)) (node (lf 1062952877763625100) (lf 100067101294644) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966972619) (lf 128655746220118) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 891800691847462920) (lf 2023669) (lf 2023669))) (node (node (lf 46732801122323) (lf 12885590023) (lf 7969885257028256448574) (lf 46732801122323)) (node (lf 105015911276699) (lf 125355869110358) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272265) (lf 112158642454604) (lf 15101272265) (lf 15101272265)) (node (lf 3260675) (lf 972891874627551240) (lf 3260675) (lf 3260675))) (node (node (lf 846764701413228692) (lf 126450682986507) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 46734412161093) (lf 123151745466420) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 1117018060370149476) (lf 15504007331) (lf 15504007331)) (node (lf 3162431) (lf 8560036929110215540756) (lf 3162431) (lf 3162431))) (node (node (lf 6778298403) (lf 85770363109404) (lf 6778298403) (lf 6778298403)) (node (lf 119311039013063) (lf 9150639002936354357302) (lf 119311039013063) (lf 119311039013063)) (node (lf 860261) (lf 1103496271203270726) (lf 860261) (lf 860261)) (node (lf 3506547) (lf 828753601236353050) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618266635) (lf 8781397864592202580000) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 105563585953820) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206375243971) (lf 8265060181606887161914) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545429098538) (lf 891789696731021320) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6346382602072256233604) (lf 9060384820) (lf 8781587019075087368230) (lf 6346382602072256233604)) (node (lf 169328347856932) (lf 1053942379906416694) (lf 169328347856932) (lf 169328347856932)) (node (lf 941365585509941392) (lf 8412634141893413404744) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800631) (lf 909818389160312840) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563942551) (lf 12886007934) (lf 8560262136579375169606) (lf 14563942551)) (node (lf 11732696719070832541726) (lf 918834384642424884) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 53332690001951) (lf 1026943867054456916) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 7674512144379207122956) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 1035951066443415563) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878649892996) (lf 837769592020877366) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041038983332) (lf 134705073340424) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293515) (lf 8781695095570539806740) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7158066364012550996100) (lf 105563585478663) (lf 7969741127546529169444) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 918820091528314908) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912724082829) (lf 9150620990736868098106) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 999880487445102600) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302663) (lf 900819985864507403) (lf 909834889216999492) (lf 1302663)) (node (lf 135802102669463) (lf 12886310998) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 1117002666804428872) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956185305) (lf 114361557975048) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 102815008792731) (lf 1035937872303685643) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197744825) (lf 123158187999284) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025179345) (lf 1035951066443415638) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244315) (lf 7453250294686092181516) (lf 3244315) (lf 3244315))) (node (node (lf 12953329821) (lf 126452293746699) (lf 12953329821) (lf 12953329821)) (node (lf 1035941177416278150) (lf 9150485880549023481910) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407277777063) (lf 1103509462121775126) (lf 131407277777063) (lf 131407277777063)) (node (lf 3318163) (lf 8781397859094644441110) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 85771236130844) (lf 8560181053094384680996) (lf 13221666949)) (node (lf 103915460059301) (lf 85770363387932) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449747535) (lf 1117004870659801164) (lf 7449747535) (lf 7449747535)) (node (lf 131407344681134) (lf 101165404733448) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1812127763) (lf 102260219002891) (lf 999913478834339920) (lf 1812127763)) (node (lf 16711688377) (lf 1035940076024807500) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348809) (lf 1117002667207360584) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884563640414) (lf 1044942872669356040) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214830093) (lf 112159246762060) (lf 2214830093) (lf 2214830093)) (node (lf 13356277955) (lf 1026932871938015284) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 1026943868799320160) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 7305604288900155785236) (lf 3391797) (lf 3391797))) (node (node (lf 87650737709102135901454371) (lf 1053936881274535964) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 57730333745221) (lf 1053942375477067830) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1103496269055787046) (lf 1908841) (lf 1908841)) (node (lf 3539307) (lf 8560172038198548529174) (lf 3539307) (lf 3539307)))) (node (node (node (lf 614411) (lf 125355869110283) (lf 1044936279760633894) (lf 614411)) (node (lf 12819226791) (lf 112161729380404) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 1035951072483262560) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 1044923081459761160) (lf 2023651) (lf 2023651))) (node (node (lf 10537312403) (lf 12886007894) (lf 8191327250706466537534) (lf 10537312403)) (node (lf 855787295844221082) (lf 1026943871886327904) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967005387) (lf 1008918475173527628) (lf 14967005387) (lf 14967005387)) (node (lf 3350935) (lf 1044953867785797640) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 136348502523988) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021381) (lf 8456421428) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603338648727339076) (lf 1117021358905032810) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3350935) (lf 891813891221798932) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 7527091322972686172188) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035269) (lf 918839889582719034) (lf 128107132035269) (lf 128107132035269)) (node (lf 991337) (lf 1103512763877933126) (lf 991337) (lf 991337)) (node (lf 3424633) (lf 7969759136447480545306) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335429) (lf 9060384779) (lf 936849888300892192) (lf 1335429)) (node (lf 2617548809) (lf 1053947876390813724) (lf 2617548809) (lf 2617548809)) (node (lf 15772246211) (lf 918836587021303866) (lf 15772246211) (lf 15772246211)) (node (lf 131407411962059) (lf 999876089398525960) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980775231620) (lf 123154362794036) (lf 936849888971980842) (lf 7527046286980775231620)) (node (lf 1499191) (lf 900822191598796858) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 918844283602698312) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 1044926379994693640) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139157) (lf 918844280247222283) (lf 8560262142076933308496) (lf 14564139157)) (node (lf 106115691372719) (lf 1053942375476805684) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393488019486) (lf 123153758814292) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326223) (lf 8781316788803793485836) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 123154363039840) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 105565330784310) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 1103473177566429196) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 6125057705276382412822) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483101701) (lf 918820094950866972) (lf 891813892295540772) (lf 2483101701)) (node (lf 102815948431523) (lf 8633995046589074866204) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 1008916280579457096) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 738672804676943880) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 1026920779659116598) (lf 1044942878038360132) (lf 1695903)) (node (lf 105015642742935) (lf 128655746760810) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 8634085142770878251080) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445854497302812360888) (lf 130854232637448) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550643867) (lf 112159246417996) (lf 12550643867) (lf 12550643867)) (node (lf 869299194305118368) (lf 136352327729204) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123710025113761) (lf 1053967664244621398) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244321) (lf 909828289194442764) (lf 3244321) (lf 3244321))) (node (node (lf 123708011454621) (lf 136347898544139) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964805) (lf 8265060179407863906358) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526599) (lf 1103489671851704356) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391845) (lf 936849887629803542) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 100067101294603) (lf 8781623046772594769956) (lf 73735)) (node (lf 130303739125901) (lf 9150593952646429409308) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 125357211287636) (lf 6375989319) (lf 6375989319)) (node (lf 909417) (lf 936833390257324040) (lf 909417) (lf 909417))) (node (node (lf 14161191059) (lf 1026922976333217803) (lf 1044953873154637912) (lf 14161191059)) (node (lf 34638576050203) (lf 11543429204) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 1035940071327039564) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 972886377069330440) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914654638235) (lf 5772050443) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624729795) (lf 112158642372660) (lf 13624729795) (lf 13624729795)) (node (lf 7181459523) (lf 9150639026026098540640) (lf 7181459523) (lf 7181459523)) (node (lf 3359031) (lf 7674584206371291693076) (lf 3359031) (lf 3359031))) (node (node (lf 15235063971) (lf 105563585675292) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 8634085132875273601078) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121032807) (lf 134703329247300) (lf 8121032807) (lf 8121032807)) (node (lf 3375473) (lf 8560226081394077073430) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1663115) (lf 128654404042763) (lf 7969876236634862157862) (lf 1663115)) (node (lf 1466419) (lf 126455380754484) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 1035953271506518116) (lf 6510223437) (lf 6510223437)) (node (lf 1859763) (lf 855774093314916360) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856606773254) (lf 123158187999243) (lf 8781541999571487998020) (lf 10256632915856606773254)) (node (lf 12953559227) (lf 123156846067808) (lf 12953559227) (lf 12953559227)) (node (lf 14899888330) (lf 1026932873683042380) (lf 14899888330) (lf 14899888330)) (node (lf 3383707) (lf 1071984262045827080) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 8456405003) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342723) (lf 1117015860944044084) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603338648727093284) (lf 134700509380616) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3227973) (lf 7305793440084505690132) (lf 3227973) (lf 3227973))) (node (node (lf 125355399856260) (lf 8412535038512355262492) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044949476249747652) (lf 1026926280639807546) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108608659657) (lf 1103509466550960216) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539321) (lf 936849887898239002) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 7231862355198526914592) (lf 155653)) (node (lf 10847144912192639614982) (lf 8264979100320919928860) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175202411205714526218) (lf 900822185827434554) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108541542600) (lf 693631310173929480) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293082253) (lf 102263909990452) (lf 7969885243834116915238) (lf 95118293082253)) (node (lf 3959873587) (lf 105565331488822) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 1117019164310962278) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023543) (lf 972867685371379720) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 126456722931723) (lf 8191327254005001420868) (lf 12282159251)) (node (lf 12684992669) (lf 1117019162968784998) (lf 12684992669) (lf 12684992669)) (node (lf 794701) (lf 1053954471447314508) (lf 794701) (lf 794701)) (node (lf 3326217) (lf 6124985642184786214924) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 136348502523990) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 1117019159478976564) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307766132901) (lf 16443179016) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260743) (lf 7969885233938512265236) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 94568470110236) (lf 8560172043696106668064) (lf 1597575)) (node (lf 860197) (lf 900805693153017884) (lf 860197) (lf 860197)) (node (lf 44535388921869) (lf 1116994970223018042) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458690218) (lf 747678904554258440) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187975) (lf 136348502523956) (lf 882809992917844030) (lf 1187975)) (node (lf 11437512784544503578646) (lf 1035930180420157498) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839151123) (lf 1053952271081701448) (lf 5839151123) (lf 5839151123)) (node (lf 1693419988264484952) (lf 909820588183601160) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 118759605059732) (lf 109960223178824) (lf 118759605059732) (lf 118759605059732)) (node (lf 864796144299327662) (lf 102260353220660) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1843297) (lf 1053968763756265556) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 7231844329804901122060) (lf 3211543) (lf 3211543))) (node (node (lf 158336117121052) (lf 1117018059967332363) (lf 158336117121052) (lf 158336117121052)) (node (lf 98531217821735768159698950) (lf 105565331111990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214755541699262988326) (lf 1103503964429336596) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408215) (lf 8560027923010472411158) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483200005) (lf 1008892087498440732) (lf 1071957877390688292) (lf 2483200005)) (node (lf 129205167055019) (lf 1026906483659014172) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062963875027697804) (lf 109964048711752) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826438324327) (lf 891795194289242120) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027071633) (lf 1116992771199516683) (lf 1044943977549987910) (lf 14027071633)) (node (lf 9076653869361651925142) (lf 1026930677746794568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 9150611991234194735176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105581) (lf 999903577189629960) (lf 2105581) (lf 2105581))) (node (node (lf 1286173) (lf 1026932871938015239) (lf 1286173) (lf 1286173)) (node (lf 1153027620096901280) (lf 1026930672914726964) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 141302345375905) (lf 126452293746774) (lf 141302345375905) (lf 141302345375905)) (node (lf 3457321) (lf 1071957875780075532) (lf 3457321) (lf 3457321))) (node (node (lf 8265006124671624773776) (lf 900814493943660572) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453641) (lf 1008906378532257846) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805189808295) (lf 1103503965503078436) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408231) (lf 7305766419586253045782) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1368199) (lf 109962706608200) (lf 855785095410728998) (lf 1368199)) (node (lf 1062944631225090188) (lf 9150620974244193681436) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 123158187999318) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 101165807435784) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 109964048785480) (lf 7674728344649111994430) (lf 14161240211)) (node (lf 105016045559963) (lf 136350985551956) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691900407449987498056) (lf 1026932871938097228) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195139) (lf 972888576092618760) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638221) (lf 125351037141003) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 128649974677556) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 1035953267077333092) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 7674593213570546450452) (lf 3391803) (lf 3391803))) (node (node (lf 15235113123) (lf 1008892084880834588) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614661) (lf 1026920779055136822) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274569) (lf 1103496271069052996) (lf 7047274569) (lf 7047274569)) (node (lf 3359091) (lf 8781695096670051434518) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 3539327) (lf 7305658338692754096160) (lf 155659)) (node (lf 127005875364007) (lf 900825489059938332) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893214411) (lf 9150485882748046737466) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 765688905285599240) (lf 1925227) (lf 1925227))) (node (node (lf 112710479093893) (lf 109955995041799) (lf 8781559997477323096102) (lf 112710479093893)) (node (lf 12550824099) (lf 100067101556790) (lf 12550824099) (lf 12550824099)) (node (lf 123709085524113) (lf 918844280784126024) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147447) (lf 101166210138120) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416376981) (lf 136352327852152) (lf 8781560015069509140550) (lf 12416376981)) (node (lf 69823216705567) (lf 837769590141796404) (lf 69823216705567) (lf 69823216705567)) (node (lf 630813) (lf 128649974693972) (lf 630813) (lf 630813)) (node (lf 3260685) (lf 7231790286609372577804) (lf 3260685) (lf 3260685))) (node (node (lf 14966595743) (lf 1026943867054456843) (lf 14966595743) (lf 14966595743)) (node (lf 8412634141899923931268) (lf 7379535399074901999670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 134703730999304) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195211) (lf 8560226080294565445652) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 819740903148535836) (lf 828753601907441700) (lf 1335443)) (node (lf 1342104577679573002) (lf 8633977032190565351452) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 5167947789) (lf 9150593969139103825978) (lf 5167947789) (lf 5167947789)) (node (lf 15906726117) (lf 909808493555515400) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302667) (lf 105565330522123) (lf 1044939579503476798) (lf 1302667)) (node (lf 105015777091751) (lf 109964049088584) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734814781461) (lf 1026930672914841672) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456473) (lf 107764488110088) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85231410240267290920763402) (lf 1026930675263766600) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 860289795624386718) (lf 112163071557684) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332689952801) (lf 128651317035092) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 7305658327697637818380) (lf 3326231) (lf 3326231))) (node (node (lf 12953329823) (lf 1053968765970890854) (lf 12953329823) (lf 12953329823)) (node (lf 927851487757353094) (lf 8412616117599299239990) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108608643239) (lf 1103490770423824406) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162463) (lf 7674593214670058078230) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11074117765) (lf 1053928084040663068) (lf 8560172045895129923620) (lf 11074117765)) (node (lf 8633913991695816810634) (lf 85770363371548) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465227) (lf 1026932878112227404) (lf 5436465227) (lf 5436465227)) (node (lf 131407344877774) (lf 999881586956746760) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1812111379) (lf 918836583665713163) (lf 999910180299456586) (lf 1812111379)) (node (lf 12953526455) (lf 112161729445964) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 1035937873914544200) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941693) (lf 936856480001851400) (lf 1941693) (lf 1941693))) (node (node (lf 1946378261) (lf 1053954470104891403) (lf 1946378261) (lf 1946378261)) (node (lf 5033746499) (lf 109959619084340) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564843680) (lf 8486529217773582450784) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260715) (lf 6124994653782087483412) (lf 3260715) (lf 3260715))) (node (node (lf 2886000675) (lf 1008900885000749084) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 100064014532662) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076843046387410583718) (lf 1103489671985922086) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391851) (lf 7674728322658879438870) (lf 3391851) (lf 3391851)))) (node (node (node (lf 106507) (lf 123156846141536) (lf 936849888703545382) (lf 106507)) (node (lf 11745452199) (lf 102266124582964) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 136352327729238) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 909815090625380360) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 12886007892) (lf 8191246185913173721150) (lf 46732801187861)) (node (lf 105015911211163) (lf 126455380754518) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950553) (lf 8412724216084984234060) (lf 16711950553) (lf 16711950553)) (node (lf 3285391) (lf 999913472794427400) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413228684) (lf 128649974677511) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 55530505183301) (lf 126450683002932) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 9150639029324633423974) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 8781397857995132813332) (lf 3277119) (lf 3277119))) (node (node (lf 55528894275619) (lf 6863008536317934354460) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107132035271) (lf 1053942376819408950) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500738633) (lf 1103500669249847366) (lf 66527500738633) (lf 66527500738633)) (node (lf 3252619) (lf 7305658335394219212826) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 102263641554955) (lf 7453250305681208459296) (lf 1106053)) (node (lf 1035927981531652230) (lf 1008911880117026844) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15772262603) (lf 8412634134196832010298) (lf 15772262603) (lf 15772262603)) (node (lf 1630363545428901930) (lf 909804095508938760) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7526974222789667537028) (lf 5637570571) (lf 8191327237512327004198) (lf 7526974222789667537028)) (node (lf 169328347856916) (lf 1116992774689718326) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008921229322190992) (lf 8486421118188385828936) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798679) (lf 936839987327189000) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139159) (lf 12885934091) (lf 8781623065464292442182) (lf 14564139159)) (node (lf 106115691405495) (lf 100061195714612) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825364418639) (lf 1035951066443415636) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 7969660049559096819724) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 1053965467167572064) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 900825490804768822) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 134705744510984) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 6272586621870053474326) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1089541) (lf 105563585478667) (lf 8560036937906308562980) (lf 1089541)) (node (lf 96218878664867) (lf 8265060165114212745244) (lf 96218878664867) (lf 96218878664867)) (node (lf 112713566560397) (lf 918844288031883336) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 1044916484389896200) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 100064618512438) (lf 936856486981271620) (lf 1433735)) (node (lf 105015642841255) (lf 123158188621920) (lf 105015642841255) (lf 105015642841255)) (node (lf 5704818709) (lf 109959619199048) (lf 5704818709) (lf 5704818709)) (node (lf 141303956185273) (lf 118759604551688) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10671595675) (lf 1117002667811340360) (lf 10671595675) (lf 10671595675)) (node (lf 141300197744801) (lf 125357211287604) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490649) (lf 1117015860944044118) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277083) (lf 855785093665898508) (lf 3277083) (lf 3277083))) (node (node (lf 15100813469) (lf 1117021358502264843) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177349128326) (lf 900819989488533558) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805324288199) (lf 1103509462390210586) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342687) (lf 855785094336987158) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221798021) (lf 11543150599) (lf 7969930278730879074340) (lf 13221798021)) (node (lf 95119232770189) (lf 8412724189696705167388) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 112163071967308) (lf 5302214727) (lf 5302214727)) (node (lf 131407076245678) (lf 882790193923571720) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10134659219) (lf 102263910203450) (lf 1044949475108126800) (lf 10134659219)) (node (lf 136352328261814) (lf 1053954474534322252) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769431) (lf 112155958083660) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640382) (lf 1071964470836232200) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1946329101) (lf 112158642372619) (lf 1946329101) (lf 1946329101)) (node (lf 13624713411) (lf 1035940071326974004) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 8634112177562782056544) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 7305631310497920057364) (lf 3424565) (lf 3424565))) (node (node (lf 11208532131) (lf 1116987276057837596) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 1116992771199778870) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274597) (lf 1103500667102363686) (lf 7047274597) (lf 7047274597)) (node (lf 3162479) (lf 7674737329858134196246) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1155211) (lf 125355869429860) (lf 1071957877524906022) (lf 1155211)) (node (lf 16040452263) (lf 11543412788) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 1053965470992777312) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 747687700647411720) (lf 2023635) (lf 2023635))) (node (node (lf 10537312389) (lf 12885606411) (lf 7674737355146901635140) (lf 10537312389)) (node (lf 855787295844155546) (lf 1035951071141085280) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967005339) (lf 8486529206778466173004) (lf 14967005339) (lf 14967005339)) (node (lf 3482023) (lf 1071975465952673800) (lf 3482023) (lf 3482023))) (node (node (lf 2214846487) (lf 136347495596043) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 1026943867054456884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727339044) (lf 134699569741832) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3547567) (lf 936849887495585812) (lf 3547567) (lf 3547567))) (node (node (lf 94569074278532) (lf 819740899725983772) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906181) (lf 105565599203386) (lf 128107668906181) (lf 128107668906181)) (node (lf 860233) (lf 1103509466014089296) (lf 860233) (lf 860233)) (node (lf 3449251) (lf 8781415875692177211418) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 9060401163) (lf 999900283084193824) (lf 1597573)) (node (lf 319497) (lf 1116998271174115356) (lf 319497) (lf 319497)) (node (lf 8634004080183119200394) (lf 102260353433658) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962027) (lf 1044912086343319560) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253963) (lf 125351036878859) (lf 1044936280029069354) (lf 253963)) (node (lf 30239992635415) (lf 918836590108311610) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 109956934828104) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 1071947978161569800) (lf 16712130743) (lf 16712130743))) (node (node (lf 14564139169) (lf 109956800512007) (lf 8560289168072744091736) (lf 14564139169)) (node (lf 106115691372703) (lf 100064014286900) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658228184424395685918) (lf 1035953265466703956) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178773) (lf 6124994649384040972300) (lf 3178773) (lf 3178773))) (node (node (lf 158331889238044) (lf 123153758814219) (lf 158331889238044) (lf 158331889238044)) (node (lf 98530627489893313900199942) (lf 1008911881861857334) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808365639) (lf 1103512759985618956) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342673) (lf 828752501456273430) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 85770967351324) (lf 909828290805055524) (lf 4630585349)) (node (lf 129204227498147) (lf 9150503880653881835548) (lf 129204227498147) (lf 129204227498147)) (node (lf 130306155323533) (lf 1026930679088971848) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960551) (lf 747680004065902600) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695919) (lf 1026920777309929483) (lf 1071964475802632260) (lf 1695919)) (node (lf 135802505322663) (lf 136352328155256) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775720983) (lf 9150593976835685220424) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445854497302812229816) (lf 882809985133166600) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10671579283) (lf 112155823800331) (lf 10671579283) (lf 10671579283)) (node (lf 1153027620231151800) (lf 12885934132) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490593) (lf 1117018059967332438) (lf 141302345490593) (lf 141302345490593)) (node (lf 3277089) (lf 936849886958714892) (lf 3277089) (lf 3277089))) (node (node (lf 12953329809) (lf 94568469397532) (lf 12953329809) (lf 12953329809)) (node (lf 57729259987013) (lf 8412634131997808754742) (lf 57729259987013) (lf 57729259987013)) (node (lf 127008828350631) (lf 1103490771363348516) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424613) (lf 972878684648833046) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 102266124582923) (lf 8781695104366632828964) (lf 188423)) (node (lf 103915460010125) (lf 1008892086894460956) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 126456722931796) (lf 7449731143) (lf 7449731143)) (node (lf 909393) (lf 972862187813158920) (lf 909393) (lf 909393))) (node (node (lf 10403111059) (lf 1035930175722176523) (lf 1071975470918910040) (lf 10403111059)) (node (lf 1414164371814629418) (lf 123156845822036) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865737) (lf 1053954470104957004) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018049) (lf 999907975236206600) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 123154362794068) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 5772050484) (lf 14161600707) (lf 14161600707)) (node (lf 7181459491) (lf 1053965466563592288) (lf 7181459491) (lf 7181459491)) (node (lf 3408183) (lf 8191093040436098662420) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 900805692213329948) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 9150593966940080570422) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274569) (lf 134703463465030) (lf 7047274569) (lf 7047274569)) (node (lf 3408241) (lf 8781587010278994346006) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1155085) (lf 136350985674872) (lf 8191237165519779430438) (lf 1155085)) (node (lf 3691421747) (lf 128654404042804) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 1053967670016032868) (lf 6510223433) (lf 6510223433)) (node (lf 1728691) (lf 882795691481792520) (lf 1728691) (lf 1728691))) (node (node (lf 10256777031044682629126) (lf 125357211287559) (lf 8560199085085080240196) (lf 10256777031044682629126)) (node (lf 12685107373) (lf 1053967668673855588) (lf 12685107373) (lf 12685107373)) (node (lf 14899888282) (lf 8634112166567665778764) (lf 14899888282) (lf 14899888282)) (node (lf 3178761) (lf 5534689831825006821388) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 123154362794070) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 123153758814260) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307766132963) (lf 134700912082952) (lf 130307766132963) (lf 130307766132963)) (node (lf 3342661) (lf 7674728321559367811092) (lf 3342661) (lf 3342661))) (node (node (lf 1026915284114751620) (lf 864793393505976348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874296258756) (lf 1035933479894564922) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835915977) (lf 1103509466953613406) (lf 136904835915977) (lf 136904835915977)) (node (lf 3187075) (lf 999900282681540634) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 8560027928508030550048) (lf 286725)) (node (lf 100617059360931) (lf 8412553052910864777244) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291179273090748661770) (lf 8265042167208377647162) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425608) (lf 720652908340805640) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112710479126669) (lf 12885327879) (lf 8191246172719034187814) (lf 112710479126669)) (node (lf 12550856883) (lf 900819992575541302) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 126456723128422) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523817079) (lf 1044925280483049480) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282224791) (lf 126456723234918) (lf 8560262135479863541828) (lf 12282224791)) (node (lf 864795044787617948) (lf 1117021361992040554) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 794653) (lf 1117004866230616140) (lf 794653) (lf 794653)) (node (lf 3178765) (lf 6272559594774731063308) (lf 3178765) (lf 3178765))) (node (node (lf 10805829787) (lf 9060728918) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311429) (lf 1117021358502264884) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474179749) (lf 134702925594632) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342663) (lf 8191246162823429537812) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204363) (lf 85765396856843) (lf 7674737335355692335136) (lf 1204363)) (node (lf 860169) (lf 8265042150715703230492) (lf 860169) (lf 860169)) (node (lf 42336231399437) (lf 102263037788218) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458493610) (lf 101165002031112) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302673) (lf 136347495333899) (lf 891817192172601406) (lf 1302673)) (node (lf 11437512780695877238806) (lf 1053944578929672250) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728707) (lf 1117002666804412488) (lf 1728707) (lf 1728707)) (node (lf 206716307161192) (lf 936842186350477320) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 118759605141654) (lf 109956934729739) (lf 118759605141654) (lf 118759605141654)) (node (lf 864796144299327646) (lf 1053944574500094004) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510338129) (lf 1117019159478976596) (lf 6510338129) (lf 6510338129)) (node (lf 3227927) (lf 7453223273088327909388) (lf 3227927) (lf 3227927))) (node (node (lf 10805829789) (lf 1117018061242564708) (lf 10805829789) (lf 10805829789)) (node (lf 113812943986883) (lf 7527172402059630149686) (lf 113812943986883) (lf 113812943986883)) (node (lf 108203214782563847118569510) (lf 1103509461987557396) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424599) (lf 828753600967917590) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630683653) (lf 1026906483658555399) (lf 8560145024297365651492) (lf 4630683653)) (node (lf 129205167022243) (lf 1035913683047972892) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062962225558880396) (lf 112163071623244) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503584176538450182222) (lf 909809593067159560) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 114359947894924) (lf 100064618856502) (lf 1071965575314260038) (lf 114359947894924)) (node (lf 9076626847213796245654) (lf 1053952275511066696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 1026930674659786824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105533) (lf 1044939574134423560) (lf 2105533) (lf 2105533))) (node (node (lf 18143888236565) (lf 1026932874287022156) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1035937872303685684) (lf 1597507) (lf 1597507)) (node (lf 1153045214564909264) (lf 1117021358502264918) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162411) (lf 7305793435686459179020) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 918828892453175324) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 1026920777310175286) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266394310) (lf 1103509463061299236) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424615) (lf 7969849206241004863510) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1630343) (lf 11543412747) (lf 882806693175001126) (lf 1630343)) (node (lf 1062952877763674252) (lf 1035913684658733084) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040730831) (lf 125357211287638) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 855771894291628040) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 109964048269323) (lf 7969876249829001691198) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 11543756884) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900407449987481672) (lf 1035940071327055948) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3219847) (lf 999910174259494920) (lf 3219847) (lf 3219847))) (node (node (lf 103914386137229) (lf 126450682986503) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734143692867) (lf 136347495596084) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772475619) (lf 9150639028225121796196) (lf 15772475619) (lf 15772475619)) (node (lf 3440955) (lf 7969741118750436147220) (lf 3440955) (lf 3440955))) (node (node (lf 8338730055520019054755) (lf 1026906483658752028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125765) (lf 9150620988537844842550) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121032805) (lf 1103509465208782916) (lf 8121032805) (lf 8121032805)) (node (lf 3391859) (lf 7231862351899992031258) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 11543830539) (lf 8191102054232423186464) (lf 548875)) (node (lf 819750800901554310) (lf 918839887569453084) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509478091) (lf 900822188511789114) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 101164465094664) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 109960223064116) (lf 7969930279830390702118) (lf 112711552835717)) (node (lf 12550824083) (lf 1008906383632629814) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322191048) (lf 918844280918343752) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523800679) (lf 882796790993436680) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563860629) (lf 136352327729163) (lf 7969930297422576746566) (lf 14563860629)) (node (lf 69823216672799) (lf 105565330522164) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826911) (lf 136347495612500) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 7305577262904345001996) (lf 3326221) (lf 3326221))) (node (node (lf 10671579287) (lf 1026943869671735392) (lf 10671579287) (lf 10671579287)) (node (lf 1026930679425286276) (lf 7527109351664846848054) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003056068993060733092) (lf 134704133701640) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244363) (lf 8560262109091584475156) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 837755296490422283) (lf 7305658340891777351716) (lf 1597587)) (node (lf 1342130965958639626) (lf 9150485866255372320796) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912724082885) (lf 9150611983537613340730) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 936830091722391560) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433739) (lf 900819985864507399) (lf 1071961177267748926) (lf 1433739)) (node (lf 101717107859607) (lf 112163072344140) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385285) (lf 1035937872303800392) (lf 5973385285) (lf 5973385285)) (node (lf 136905775456441) (lf 108863999754248) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10404098780955983101962) (lf 1026930675532202056) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691421881) (lf 12885590068) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510223393) (lf 136347898544212) (lf 6510223393) (lf 6510223393)) (node (lf 3162395) (lf 7453232280287582666764) (lf 3162395) (lf 3162395))) (node (node (lf 15100813471) (lf 1117019159478976523) (lf 15100813471) (lf 15100813471)) (node (lf 8486430125394151096454) (lf 8486403093894271664182) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726957799) (lf 1103500666028621846) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211615) (lf 7969741119849947774998) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221601413) (lf 1116978477548142603) (lf 7674737337554715590692) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 1026906483659030556) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465223) (lf 1035940077366984780) (lf 5436465223) (lf 5436465223)) (node (lf 131407344877742) (lf 1044917583901540360) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3422724115) (lf 918836587893719098) (lf 1044946176573243466) (lf 3422724115)) (node (lf 136902151184567) (lf 1008918478260535372) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106603593) (lf 9150639012831959007304) (lf 48934106603593) (lf 48934106603593)) (node (lf 140753864851644) (lf 972885277557686280) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 18143888187405) (lf 1117004865827602443) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 112155823800372) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214162190496) (lf 8634103170363527299168) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3309867) (lf 7231799298206673846292) (lf 3309867) (lf 3309867))) (node (node (lf 6644097059) (lf 1026915283510263836) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874309) (lf 1008906378532274230) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 1103490771497566246) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3441003) (lf 7969876227838769135638) (lf 3441003) (lf 3441003)))) (node (node (node (lf 221195) (lf 123156846174304) (lf 972878685722574886) (lf 221195)) (node (lf 12819226795) (lf 12886310964) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 12885934166) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 936836688792256520) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122309) (lf 12885590027) (lf 7969930293024530235454) (lf 46732801122309)) (node (lf 102816351084699) (lf 128654404042838) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885001) (lf 8634085144969901506636) (lf 16711885001) (lf 16711885001)) (node (lf 3293443) (lf 1044949469739221000) (lf 3293443) (lf 3293443))) (node (node (lf 846763051944411276) (lf 128649974677515) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55531042054213) (lf 128649974693940) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 1053968765098475622) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 7453250299084138692628) (lf 3309887) (lf 3309887))) (node (node (lf 6778429477) (lf 864791194482688028) (lf 6778429477) (lf 6778429477)) (node (lf 128107668906183) (lf 1116992771602710582) (lf 128107668906183) (lf 128107668906183)) (node (lf 8121032805) (lf 1103503967784779846) (lf 8121032805) (lf 8121032805)) (node (lf 3375481) (lf 7305676349792728727578) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 12886007819) (lf 882806692772347936) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1026926278626541596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198019) (lf 8633995063081749282874) (lf 13893198019) (lf 13893198019)) (node (lf 1630361895557480490) (lf 936825693675814920) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046280383705464964) (lf 9328820276) (lf 8560262118987189125158) (lf 7527046280383705464964)) (node (lf 1387137825643986964) (lf 100067101884470) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229322158224) (lf 8633995070778330677320) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798647) (lf 972868784883023880) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458901) (lf 918844280247222279) (lf 8560289158177139441734) (lf 12416458901)) (node (lf 106115691405487) (lf 100061329932340) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364418591) (lf 1053965465221333076) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 1053965465221333003) (lf 14966579351) (lf 14966579351)) (node (lf 47833655337027) (lf 918839889314283574) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616135) (lf 134706147213320) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 6125039690877872898070) (lf 3178833) (lf 3178833)))) (node (node (node (lf 872488965) (lf 900805692213133319) (lf 828755800930730020) (lf 872488965)) (node (lf 102816082665643) (lf 8412634117704157593628) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871693) (lf 109964048367688) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 693636807732150280) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695879) (lf 100064618528822) (lf 972885284000301124) (lf 1695879)) (node (lf 105015642841239) (lf 125357211877476) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544182333624451366932) (lf 8412724213885960978504) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136904835801273) (lf 122058139484168) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 102814874558611) (lf 1117002668079775816) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557171361) (lf 126456722931764) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025179297) (lf 123153758814294) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178785) (lf 882806691430170636) (lf 3178785) (lf 3178785))) (node (node (lf 106113677893777) (lf 1117021359777448042) (lf 106113677893777) (lf 106113677893777)) (node (lf 1646665) (lf 918834385179476022) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 1103509462792863776) (lf 135805324288167) (lf 135805324288167)) (node (lf 3514795) (lf 882806692101259286) (lf 3514795) (lf 3514795)))) (node (node (node (lf 882795696851353733) (lf 11543150603) (lf 8191327236412815376420) (lf 882795696851353733)) (node (lf 130303739125925) (lf 8486511165991677591580) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989323) (lf 12885606484) (lf 6375989323) (lf 6375989323)) (node (lf 1076488969238724782) (lf 891797393312530440) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403094675) (lf 102263641784378) (lf 1071971072872398928) (lf 10403094675)) (node (lf 1531963) (lf 1117004869317623884) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 1008918473160163404) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563509310) (lf 909835981346619400) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88521223397525) (lf 5772050439) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 1053954470104891444) (lf 14161584323) (lf 14161584323)) (node (lf 6778806307) (lf 9150621011627589025888) (lf 6778806307) (lf 6778806307)) (node (lf 3473717) (lf 6125057704176870785044) (lf 3473717) (lf 3473717))) (node (node (lf 11476967587) (lf 94568470003740) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 100064014549046) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 1103509463195516966) (lf 66527500755045) (lf 66527500755045)) (node (lf 3285391) (lf 8191246163922941165590) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1269899) (lf 126455380754443) (lf 7305793449980110340134) (lf 1269899)) (node (lf 16040583343) (lf 123156845822004) (lf 16040583343) (lf 16040583343)) (node (lf 5436465225) (lf 1117015865776078944) (lf 5436465225) (lf 5436465225)) (node (lf 2023603) (lf 765702099425329160) (lf 2023603) (lf 2023603))) (node (node (lf 85771907383428) (lf 12886040662) (lf 7969885260326791331908) (lf 85771907383428)) (node (lf 846779546229620890) (lf 1053965469650600032) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14966939803) (lf 8634103159368411021388) (lf 14966939803) (lf 14966939803)) (node (lf 3514795) (lf 1044957166320730120) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 136348770959444) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 1035951066443415604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134550210374361710628) (lf 134700106678280) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178821) (lf 1044936278552674324) (lf 3178821) (lf 3178821))) (node (node (lf 125355869642914) (lf 819740899860201500) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107668971721) (lf 105565599219770) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121032777) (lf 1103512764549021776) (lf 8121032777) (lf 8121032777)) (node (lf 3473785) (lf 882806692369694746) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138823) (lf 123154362793995) (lf 1044936279357980704) (lf 1138823)) (node (lf 860199) (lf 105563586281500) (lf 860199) (lf 860199)) (node (lf 1679437) (lf 1008908577555513402) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 675621309442588680) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647199) (lf 126450682724363) (lf 8560172049193664806954) (lf 647199)) (node (lf 34638307581975) (lf 102266124795962) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933443) (lf 1008916274136907848) (lf 5704933443) (lf 5704933443)) (node (lf 16577781943) (lf 101166478606344) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165808402580) (lf 109960223162440) (lf 8781695132953935151192) (lf 101165808402580)) (node (lf 105015911309487) (lf 105565598990388) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321423) (lf 1053967664244621396) (lf 15101321423) (lf 15101321423)) (node (lf 3195157) (lf 6051225687487578062860) (lf 3195157) (lf 3195157))) (node (node (lf 1297089471455674396) (lf 1035953265466703883) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 98531217785703672605851654) (lf 1026926280371372086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 1103464382010146836) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 7674584207470803320854) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 85771235786780) (lf 936849888569327652) (lf 1409392645)) (node (lf 129205167038635) (lf 918820094346887196) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886822541) (lf 1035937878343729224) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735147) (lf 765694402843820040) (lf 8523735147) (lf 8523735147))) (node (node (lf 7600842271574581133446) (lf 1035927978913873974) (lf 936857586492899398) (lf 7600842271574581133446)) (node (lf 135802505322647) (lf 12886311038) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 1008916276150272072) (lf 48934106488855) (lf 48934106488855)) (node (lf 9187586568371679461560) (lf 891817184522125320) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550660251) (lf 112159246434380) (lf 12550660251) (lf 12550660251)) (node (lf 9445602264933595545760) (lf 918844280247222324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345441489) (lf 125352782102614) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359011) (lf 972878683977744396) (lf 3359011) (lf 3359011))) (node (node (lf 15100813457) (lf 819749700650844188) (lf 15100813457) (lf 15100813457)) (node (lf 40136939708425) (lf 8633995060882726027318) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 1103492970386636836) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457381) (lf 999900282413105174) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 12886311047) (lf 828755801064947750) (lf 319495)) (node (lf 130303739076749) (lf 8634103132980131954716) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 128655746220116) (lf 7449862223) (lf 7449862223)) (node (lf 860241) (lf 738678302235164680) (lf 860241) (lf 860241))) (node (node (lf 12013723795) (lf 1053944574500093963) (lf 1071978769453793374) (lf 12013723795)) (node (lf 1414164371814629402) (lf 125355869110356) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769417) (lf 1117004865827668044) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248821441) (lf 1044943972181000200) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386186389) (lf 123151745449995) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235342531) (lf 123151745450036) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 1117015861346893920) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 828753600833699860) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 918820090991247388) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745161) (lf 1008906380545622070) (lf 57730333745161) (lf 57730333745161)) (node (lf 860263) (lf 134705745166440) (lf 860263) (lf 860263)) (node (lf 3441009) (lf 8560262110191096102934) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1206980094170578948) (lf 136350985551883) (lf 8560172046994641551398) (lf 1206980094170578948)) (node (lf 3959857203) (lf 136350985551924) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632502292552) (lf 1117018064799334500) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1108019663920054450) (lf 891802890870751240) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256777044239291965446) (lf 125357211574372) (lf 7969930296323065118788) (lf 10256777044239291965446)) (node (lf 12685107357) (lf 1117018063457157220) (lf 12685107357) (lf 12685107357)) (node (lf 14899822746) (lf 9150621000632472748108) (lf 14899822746) (lf 14899822746)) (node (lf 3211529) (lf 5682263784414951669772) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 125353386082390) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 1117018059967332404) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425541) (lf 134701180551176) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162439) (lf 8191237155624174780436) (lf 3162439) (lf 3162439))) (node (node (lf 125355869642884) (lf 7379535384781250838556) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044953874766045382) (lf 1116998273187381306) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136904835899593) (lf 1103512766159634536) (lf 136904835899593) (lf 136904835899593)) (node (lf 3219847) (lf 1044936278955327514) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 828753601639006240) (lf 548869)) (node (lf 127005338427555) (lf 8633913981795782049820) (lf 127005338427555) (lf 127005338427555)) (node (lf 12175328513094859710474) (lf 8412616119798322495546) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 136355080093896) (lf 738667307118723080) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552868493) (lf 12886007860) (lf 8560181054193896308774) (lf 112711552868493)) (node (lf 12282388643) (lf 918834391085056054) (lf 12282388643) (lf 12282388643)) (node (lf 114912724066449) (lf 1117021363334217834) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147495) (lf 1071946878649925640) (lf 8121147495) (lf 8121147495))) (node (node (lf 819742003734659206) (lf 128655746457706) (lf 8781695121958818873412) (lf 819742003734659206)) (node (lf 1564735) (lf 128654404206698) (lf 1564735) (lf 1564735)) (node (lf 696397) (lf 123151745466452) (lf 696397) (lf 696397)) (node (lf 3195149) (lf 828743704692031500) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 8456421387) (lf 10805829783) (lf 10805829783)) (node (lf 1026932878649893058) (lf 128651317035060) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 130307497435301) (lf 134703328296968) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457353) (lf 8560181044298291658772) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335435) (lf 85771235524636) (lf 8191246169420499304480) (lf 1335435)) (node (lf 1333122666856742920) (lf 8412616103305648078876) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 5436448837) (lf 1008908577555529786) (lf 5436448837) (lf 5436448837)) (node (lf 1062978719843958954) (lf 882786895388639240) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433745) (lf 8456142859) (lf 936853188446388286) (lf 1433745)) (node (lf 105015777091763) (lf 1116994973712973882) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 109959619182664) (lf 1728659) (lf 1728659)) (node (lf 206716307161176) (lf 1044928579017981960) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118759605141652) (lf 109960491614280) (lf 118759605141652) (lf 118759605141652)) (node (lf 864796144299262110) (lf 102263037575220) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018385) (lf 126452293746772) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 828753600296828940) (lf 3277079) (lf 3277079))) (node (node (lf 106113677910173) (lf 125352782102539) (lf 106113677910173) (lf 106113677910173)) (node (lf 127007083520195) (lf 900819986669961270) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777123) (lf 1103512760522489876) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490135) (lf 7231871356900223533078) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630814725) (lf 1026906483658555403) (lf 7305793448880598712356) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 1053928081825890332) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062963875027648652) (lf 112163071639628) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 131407411994831) (lf 936831191234035720) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1204243) (lf 105565598990347) (lf 936859785516154954) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1117002670294368328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511405016791359471638) (lf 8634112164368642523208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007277) (lf 891820483057057800) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236557) (lf 1026932871938015243) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1053952271081603124) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976446263456) (lf 128651317035094) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195179) (lf 7453367388276404027404) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 94568469659676) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 1053942375477051446) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266394278) (lf 1103512761596231716) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457383) (lf 8191210135125922136086) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1188989884648439812) (lf 11543863380) (lf 891813892429758502) (lf 1188989884648439812)) (node (lf 8707709974640019669132) (lf 9150638988642703196188) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 126456722931798) (lf 13893198023) (lf 13893198023)) (node (lf 1666396739890462770) (lf 882793492458504200) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1220629) (lf 112163072041036) (lf 7674737351848366751806) (lf 1220629)) (node (lf 105015911276715) (lf 123156845822038) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904298930377) (lf 1053954470104973388) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 1044946171204288520) (lf 3227907) (lf 3227907))) (node (node (lf 720662262378037388) (lf 126452897726548) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042021443) (lf 8456405044) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 1053967665586847844) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 8191102047635353419796) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 1053928081825628188) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 1035927978309894198) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 1103512763743715396) (lf 7047258185) (lf 7047258185)) (node (lf 3424627) (lf 7305649328194964455450) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548883) (lf 9060122635) (lf 8560036935707285307424) (lf 548883)) (node (lf 1035923583015338118) (lf 105563585937436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 918836584202731578) (lf 13758980291) (lf 13758980291)) (node (lf 1630363545429098570) (lf 882782497342062600) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552966797) (lf 112155286732811) (lf 8560226090190170095654) (lf 112711552966797)) (node (lf 837769598262853778) (lf 1026920782142144566) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8265082710607389065360) (lf 8265060189303468556360) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800663) (lf 891803990382395400) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416458903) (lf 136352327884920) (lf 8560226107782356140102) (lf 12416458903)) (node (lf 1432179320012849182) (lf 900819985864507444) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 69825498701911) (lf 8456421460) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 7453151215494289850380) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 1035951068658057312) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878448541828) (lf 837769591886659638) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 134704670638088) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260747) (lf 8560289130689348747284) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597603) (lf 837755301926486044) (lf 7674593222366639472676) (lf 1597603)) (node (lf 1342130966965346314) (lf 900805695837372444) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 130306155323595) (lf 1026922978078392378) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726061) (lf 972858889278226440) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695883) (lf 900819990092513334) (lf 891820490707484740) (lf 1695883)) (node (lf 135802102669479) (lf 12886310996) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385237) (lf 1053952271081717832) (lf 5973385237) (lf 5973385237)) (node (lf 136905775325369) (lf 111063023042568) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10404224882845061103626) (lf 1035937874518523976) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691389089) (lf 12885606452) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332287299617) (lf 1026943867054456918) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 8191102043237306908684) (lf 3195163) (lf 3195163))) (node (node (lf 10805813393) (lf 1117019160754192486) (lf 10805813393) (lf 10805813393)) (node (lf 1035937878814244998) (lf 8633977046484216512566) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407277777095) (lf 1103503964563554326) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277151) (lf 8191102048734865047574) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074183301) (lf 85770362912779) (lf 7969885242734605287460) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 1053928081825906716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 1053954475876499532) (lf 6376005711) (lf 6376005711)) (node (lf 1076488969238724782) (lf 720660604922314760) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570207763) (lf 102263641767994) (lf 972891881070067792) (lf 5570207763)) (node (lf 16711622839) (lf 1026932876770050124) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882133) (lf 1053952272424058952) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826438225983) (lf 999906875724562440) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214830101) (lf 112158642372615) (lf 2214830101) (lf 2214830101)) (node (lf 6644359235) (lf 1008918473160097844) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 9150612004428334268512) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 7305586274501646270484) (lf 3375413) (lf 3375413))) (node (node (lf 3422904355) (lf 1035922482765021212) (lf 3422904355) (lf 3422904355)) (node (lf 44535120437257) (lf 1026920777310191670) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 1103492970520854566) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457387) (lf 8191237156723686408214) (lf 3457387) (lf 3457387)))) (node (node (node (lf 352267) (lf 125355869110279) (lf 999900283486847014) (lf 352267)) (node (lf 16040452267) (lf 109962706092084) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 1026943873228505184) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 999887084514967560) (lf 2007219) (lf 2007219))) (node (node (lf 10182981046450943836164) (lf 12886040660) (lf 8781587032269226901566) (lf 10182981046450943836164)) (node (lf 855787295844221098) (lf 11543756886) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136354476007624) (lf 9150593979034708475980) (lf 136354476007624) (lf 136354476007624)) (node (lf 3318163) (lf 999917870841004040) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413179532) (lf 128652189450324) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 55531042086981) (lf 136347495612468) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1117019159881777254) (lf 1876069) (lf 1876069)) (node (lf 3326271) (lf 882806691967041556) (lf 3326271) (lf 3326271))) (node (node (lf 125905692565667) (lf 7379517370382741323804) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311039013061) (lf 900825491073204282) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121032777) (lf 1103509465343000646) (lf 8121032777) (lf 8121032777)) (node (lf 3408249) (lf 7453250302382673575962) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 112159246352395) (lf 891813892027105312) (lf 1204357)) (node (lf 319525) (lf 1035933477881298972) (lf 319525) (lf 319525)) (node (lf 15772278987) (lf 9150503897146556252218) (lf 15772278987) (lf 15772278987)) (node (lf 131407546245323) (lf 972854491231649800) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 7527046286980976582794) (lf 9060401204) (lf 8781623047872106397734) (lf 7527046286980976582794)) (node (lf 169328347742228) (lf 105565599924282) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008921229187940496) (lf 9150503904843137646664) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986667575) (lf 999890383049900040) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942549) (lf 918844284206678088) (lf 8781695123058330501190) (lf 14563942549)) (node (lf 106115691405471) (lf 1008906378532012084) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913288357932668993614) (lf 1117015860944044116) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3293455) (lf 8559955859918876213260) (lf 3293455) (lf 3293455))) (node (node (lf 14966841503) (lf 1117015861950873696) (lf 14966841503) (lf 14966841503)) (node (lf 47834058006599) (lf 105565330767926) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029942616103) (lf 1103463281961631756) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 7674566193072293806102) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409359877) (lf 900805696441352220) (lf 855785095276511268) (lf 1409359877)) (node (lf 129204361732267) (lf 8486421093999130017820) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323589) (lf 109964048384072) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 720658405899026440) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1433759) (lf 1008906381149601846) (lf 999906881764573252) (lf 1433759)) (node (lf 100617327796375) (lf 126456723505254) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587159) (lf 8486511190180933402696) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812360920) (lf 127555697704968) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537361555) (lf 109960223506504) (lf 10537361555) (lf 10537361555)) (node (lf 141300197695649) (lf 128655746220084) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490641) (lf 1035953265466703958) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211553) (lf 891813890684928012) (lf 3211553) (lf 3211553))) (node (node (lf 123705863938193) (lf 136348502573176) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453701) (lf 918834385313693750) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608413863) (lf 1103473179177041956) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375461) (lf 891813891356016662) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1105927) (lf 100067101958198) (lf 8560262117887677497380) (lf 1105927)) (node (lf 103915460059277) (lf 8634085118581622439964) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 123158187999316) (lf 7449731147) (lf 7449731147)) (node (lf 7449944145) (lf 909811792090447880) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013707411) (lf 1008908580172857402) (lf 999917876880851032) (lf 12013707411)) (node (lf 34638576115755) (lf 112161729790028) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332287332425) (lf 1026932871938080844) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884026638398) (lf 936857579513495560) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 88521223397517) (lf 9060401236) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 1117004865827602484) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 1035951068054077536) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 7305649324896429572116) (lf 3522869) (lf 3522869))) (node (node (lf 12013838499) (lf 819740897712701468) (lf 12013838499) (lf 12013838499)) (node (lf 57730333810761) (lf 8412724203990356328502) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274597) (lf 1103512761730449446) (lf 7047274597) (lf 7047274597)) (node (lf 3309935) (lf 8781541974282720559126) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1400971) (lf 126455381057638) (lf 7674728331454972461094) (lf 1400971)) (node (lf 1071961176664260774) (lf 125355869110324) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436448841) (lf 123158188245088) (lf 5436448841) (lf 5436448841)) (node (lf 1859795) (lf 101166075904008) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 123158188318816) (lf 8560181070686570725444) (lf 1237015)) (node (lf 855786745484361882) (lf 1117015864433901664) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14161633435) (lf 9150611993433217990732) (lf 14161633435) (lf 14161633435)) (node (lf 3547567) (lf 1071978764487606280) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 9060728916) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115943859833552900) (lf 1053965465221333044) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1603336999258325028) (lf 134700240912392) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195205) (lf 7305766418486741418004) (lf 3195205) (lf 3195205))) (node (node (lf 1026915284114751620) (lf 8264961085922410414108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882211819716) (lf 1008911882130292794) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136904835916005) (lf 1103503968992739416) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506553) (lf 891813891624452122) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204359) (lf 136348502523915) (lf 7305793446681575456800) (lf 1204359)) (node (lf 7046750217) (lf 7527172387765978988572) (lf 7046750217) (lf 7046750217)) (node (lf 44535388921925) (lf 1026922976333430842) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 720657306387382280) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1216014782356865030) (lf 128651921014836) (lf 8560181056392919564330) (lf 1216014782356865030)) (node (lf 65424633159703) (lf 1008908582655885370) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933395) (lf 1026930672914825288) (lf 5704933395) (lf 5704933395)) (node (lf 136356019617974) (lf 882798990016725000) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 118757994446996) (lf 109956800512011) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015911309471) (lf 900822184887795764) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321375) (lf 1117018059967332436) (lf 15101321375) (lf 15101321375)) (node (lf 3227925) (lf 6125012663782550487052) (lf 3227925) (lf 3227925))) (node (node (lf 1297089471455674396) (lf 1053967664244621323) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 98531217821732469624815622) (lf 1035933479626129462) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 1103473178103300116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 7969732112650693017622) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 85770967367708) (lf 972878685588357156) (lf 2483134469)) (node (lf 102816082649251) (lf 85767679016988) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062963875027697860) (lf 1053952276853243976) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449960527) (lf 101165136265224) (lf 7449960527) (lf 7449960527))) (node (node (lf 10805715085) (lf 1053942377423388726) (lf 972886383511928902) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 109962706190408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 8486529204579442917448) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854496202495295672) (lf 936853181466918920) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550627475) (lf 112155958018059) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231151776) (lf 109956800512052) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123709622460577) (lf 1053968763756265558) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211559) (lf 999900281742016524) (lf 3211559) (lf 3211559))) (node (node (lf 15101075617) (lf 837764099160358940) (lf 15101075617) (lf 15101075617)) (node (lf 48933703852103) (lf 918834387998048310) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941351) (lf 1103496268921569316) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539301) (lf 1044936278686892054) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 12886310923) (lf 7305676356389798494246) (lf 581639)) (node (lf 846771849111306380) (lf 9150611967044938924060) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448523) (lf 136352327729236) (lf 14027448523) (lf 14027448523)) (node (lf 202317522337872) (lf 747685501624123400) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 14161207443) (lf 1116994970222805003) (lf 1071984267011932264) (lf 14161207443)) (node (lf 1414162721943142426) (lf 126455380754516) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691792317210438565960) (lf 112158642438220) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141303889002688) (lf 1071965570347876360) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 103914386186381) (lf 125351037140999) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161633475) (lf 125351037141044) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 8634112179761805312100) (lf 15772459235) (lf 15772459235)) (node (lf 3522871) (lf 7231871355800711905300) (lf 3522871) (lf 3522871))) (node (node (lf 15235080355) (lf 85767544537116) (lf 15235080355) (lf 15235080355)) (node (lf 99135754527527676485877768) (lf 8634103147273783115830) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500755017) (lf 134706147819630) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457393) (lf 8781623039076013375510) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9887797112474035109892) (lf 136350985707640) (lf 7453376409769309945894) (lf 9887797112474035109892)) (node (lf 3557187619) (lf 11543756852) (lf 3557187619) (lf 3557187619)) (node (lf 114912858317001) (lf 125357211500644) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040053) (lf 909817289648668680) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546408279781031942) (lf 125357211287563) (lf 8560226106682844512324) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 125355869323364) (lf 12953559213) (lf 12953559213)) (node (lf 14094516378) (lf 1035940072937799756) (lf 14094516378) (lf 14094516378)) (node (lf 3227913) (lf 5903624713299868942348) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 126452897726550) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 125352782102580) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909316706469) (lf 134701314785288) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211591) (lf 7453376399873705295892) (lf 3211591) (lf 3211591))) (node (node (lf 1368103) (lf 7527109337371195686940) (lf 1368103) (lf 1368103)) (node (lf 1044953874766045380) (lf 7527172404258653405242) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1117020816129425608) (lf 666609712007053320) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3416479) (lf 1071957876719599642) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p35972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b863708010a4c30b640bd830ea4bf03443c7c05b0f1d496e0b8925aa47b118491e517b80ee45ea8bec07722f91afe33f86bea2a719fc8a9517180ee45c28aac67f22a9452e061914a813301cc04c409580e602522c5c6810b150836031820c883701e420d421580c60852108c0630421083e031820e8427018c109424f80ee093a123c077048d092603b8248849701dc125513980ee44e2126c07704991ade33f86b6875b01941d6410780c2041a049c073012502460398090812f01cc04b45898d0216222c8c6810b211636340858c8b1f1a042c746b98cfe1ae235ec67f0d791aee33f86ba828301d40a043af80ca0eba1d8c065076145661ac9158a23f018c88f525d8c621b3292dc06d0196051409552598ad600c292bc4390921495636f86cc876701941d9520183161482399d2010e651db6061849086831ec43b6433986821b1419c52538be20c923c9c7710f251cb63fd872ca4a301ac01f807ca49f032407c524d83da44da925c02f071d49260e981f8a27701dc89d52478a4606823ffc0b90ffd4916274854ca44b118c05e4725a3920202389c1b10685027e02c809f00b21c4c3f58725244a03e2921c29d0dd5490638886faa47f016403886f1245d48f603183eb0b6e0ec291dc41d0921480e90181a088130d2c204478b8ffa1e2a91cc059247146e604f91b901f548e60338007073548de1e7847ca46b11c41398650a46700d4040522f889601641a5922ea4630164917c3c3073948b62358650a45709d4328522984de1942913c53f09291c6638c809e88131834204522585320832911c6ff0f311c3e387809e8fff02dc32847e58ffe1f94333522187d2125290fc35107111c5638a809ea43b472403e521b80b200ec1ea80668ed71f543b55219a3761cc2372c011013e1b94371474d8f621d323bcc7eb0ef1485e0fc921583aa09923c2c7710f09484e8f99211a33a47aa8e4d1c9013d483e0258253241b07540f95147813e11f48a3870e8e4f074c39351df809e477a905c05900fa019c904c6ff0e1108ae16c822aa40f01bc11547518ffe1d423b1c7ff0ec5481602c8173033603e4901d1bb0e7148063ea874aa3ff47cc13e919ea3fb1e6c3b8870c875701942308351075547ee0758c5ca3f306c40b451f7837e15328fac307067d1d0e3f087428f3f46cc0cf46f58dea1e7a503ca0701d630828f9c6850d4947c61f584908fe31fcc3f847178e2e027a3cec7ff0f3947be13e8292a3db1a3c28786d4a3d709f414851e9831e0caa8f3c5d5226d4796141830905b9478e23286509003200c40091a08e3b1c743fe86fc8ec309f416e876110061fb435251e188ca02f28efc1d303e5464613e91908e8b1fec3a251dd8e721bfe3f586fea3b7016c04f91b901fd4646148919105b947664018760a3af02e419551d58522474e8ce86a48ea31d4414847078ffa1c1a8e8d1230f6d1d0633387410f6d473e39f87478ffa1d1a8e6c1b90685472e04f807f23931c3c3fd87048de31e1404f86f10e31471e389809e8f031fac3c051c5869613041d151c381a21baa8e0c079237f117c05e51bda372027a375c6eb013d46ee3f58724a3731c943f587128dd71bac38a47218ff61c828d6c09f235a1bea393c27100c60aac10646eb8dd61c9c07c478f82f203e23bec2cb06851cbe3fe872e8e231fec3be46e58ffa1c42004c12d0e5e1ccc37286eb0e221e3c04f8009080546de39987d50f1d46d639a819ca367027c8d68734a3631c843fd86faa35f1ff438e474190061f8a377c6ef0e811f2e40281fd8ffe1f2a0fac1f5003207f28d6c7fb0e1d46ae388809e8fbf018c13881d304191bce37987dea35314342a551a78d0a1b4c892d1250d4544a60328351075d1d7e00d802f03e50c96342912886470c9405b83228def1bdc3af5191a3221d828d2c1dd03be19f28c0c30123011bd637a87f6a347464c37cc6f91001468634286d4a33f0a4c8cec7ef23371ffc3a846f98df21fb435351998d260e6426151978d3619fc36d82cd0d7546568ad8030a3271a4436a475990061d628c8c8030e9d463e578918d8a022b728c5c4d10732444a8c4c27b04020a823f3c7e70ccd461e0dc854c8f43200c3d0518585e20bcc14582488ea71fcc3a95183810a06dc0b55181836a02140b5517f8cd644f28bec26d048d45ee13582488eeb0dcc00887750ff61b828bcc62d082610fa24bc6d10cbe200440187d8891b12340548496a2ef005c0168388a2eb075c0ea82f4a2e70bc417a807703aa09b4124517183aa0944123516f8ba6179467e516da2da3ba41e08ed88d7f1b6435f516da2ce3bb41e28ed6a2d70bec17a47698ff61da28b4c2ff0d99459e1eb83bf1db9459603283aaa2c71e0c8b0c7d50e4d457e1d685a98b5216cc33e515d815e02d4018515b83ae076433e515980ca119c1d5515788e202f28aac6db0d7d454e34c86bca2a300b407a47ab8ff61eaa8a7c0a30162070a8a6c4e70d7d452e29c914988c612528a3c7fb0f29150e2a186cca28b14dc36651438dba1b328a0c3030d9944fe336913d86021b3289dc26f049544e60ed8246a26f1a942b991358fde1ee63ff87b8a26719b431a86cca26301440b7512f81b2038c0b4512d8906122c05e512b8d0a172c2e785d10c7244a635291278da644963f6912390062002890c68b0d4d447e0ed826b0429) (ReplayFast.packedGroup 6 0x3c429acc035084601fa9abc17901a204aa203c7050ee6101a9aac44b23714d4e03b826d01794d463168622a69f09c4106471d87a612c4033871d01dd46e602d91b8a69b014c9a5c58503f14d260298030a68f072490353458ace4d0e34e867ca68302a40538650a67f0bfc31a808704c94cf62c786310c66026299dc1c904594ce60c680db020d25a62338968a37b05cc8de80fca66f0bac8be5335864e0ba4952532586260a1417751a38612468a98fc08f02dd4c562a4854b09d21242986c5f10bd22df2983c641260311ec24b52fd837e0d0a97bc5510ae545c62d089b18f621eda4d6c4eb0a91260636d86cc90eb18f436942dfa5fa0b7c4d693070cfe21d44c086cc929309b4194487590ea18d44a449a984de45c24cec0c10925264616886ba93031b64986496986b20eb2498c57107231ed43e64387870e006c1c849038182025246dc04d086622761a9838890931adc338858a85bf0b7c3f7931485bf22744ce81fd05be4bd44d442dfa61a25244b4889d133a07f497b841305be0d8c1b6893085bf22744ce85e513621a140368981099e1a8c3f691230ec61ee403785710a12153c33288490c420b7c31c88db263e1b4a44ed3150fde1d8c0fe930113224c9434089030d9a227497ec8490a1225a244ec89d25f94c964d8807100de18ac9925333811e04e40b6532f8d0a157c20984f9265e1882998c6390da14cbe31c850d0da14cb633b858b0b12014c1aa8388926324c42429178a65714348d05315a62a25a42678980a6531d943a991eea64f08f48b553259352184e31e8612a647021c22153218abe188298fc30705fa04e4178866f0d9a240e36e8902913b01b4037889ca63b06e419e531b882613e298cc13909f54c5e2b18030a62b26c434286a6a6271fbc35353118d024972987c5630ac200c2986d30113214c2e038806f0c254c2617d86cca60b06dc0d480bc92934c144a453078602240a982c50712d14c0e11e8622a60314044b452ff823205a297ec2fd11b54bee11e82ee913b227497cc27d05bd4bde31686311352267497ac07100de4bc2979c7f10f994bc62a9861485c30a0c18482e0a3d309b417591e8a5df01cc05f80bca5db005c0f952eb86a20f948b252e9809a024a973c04f03f148960c580c324494b9601e805b25c61f843908704a5c7053403e52e18d0207e296fc5650c414b7638b8341061d4b6e212804101014b6621280410e494b5e01d83bd25ab0e749208066a5a7063406d8140a5a318d422252cf8152029c93692cd8aca1942965c4e90a8d4b260bf829d01f14b1e2c2838ea58b03540c2815502814b0e020842901014a3e315928ea583050407184f8a4b315b492c45bd88c614822dcc02d01ae03641d985b90b7a19f21aec35d06b619f295fc53f09194af61ab8388a57711841d652b987d2459295bc3e707594ad60a3819aa567113c38752b180c2064c05e52af8b0a18228e2c04f238a1f4a956c035079e10a4955c067241201fa954c62d0c4d46d639091b4a54f157c2c452a5864e0ca417e828505e94a8e18b80bca2af065c8ab52a18ca6194494fc5650c4d4a76297847ca5370d1c1cd529981a6041a94bc19d00fe1c1c39b529588e249b2949c46d0765455e13a9156a52311b41d8528f8abe189a946c71f0e114a2e2b285caa5130d44943c46d22c9454637f871f2376454403352858a060672941c27d05b54a06214807ea4ff0e343188442a4fb00bc0fc527b88c24592927c585249d1ba68b086e8a4f3097412d86cca4ef164c303527586621b32939c35122c903fe26080fea4e314c424a526fa2ea07ca936c2750ca5486607d9219025949ae1a883b2a4d30d441d65267868e0e72932c4610765098e317826084bf098c365825ea4c709d4193524f86a20f9c1c6523f809602fc12d8163012148ce31686cca46316141c646678f4e199a905c52309dd471601580f4a2db030421c8094a2cf0d441c6515f8c5e09928a8c0ef099a03ea1abc35706aa19f28a6c04b04ba10f404a480382fa1c3a3fec27506510b1e061848e857f0afc33a82c68e971d2c3b5830e813f018c04f400980e200223fdc01b22a11c9603587248ec31a2c3b047f380ca457a3f5c453247d08ae037822a881301c420447e988aa47123f3c06b24151f8e2e8916c8fc305cc92747d7889a48c23eac06b24651f4e02781f28f9f0f648b347c98cfe4532033c05900cd04ae036812a810301ac040422d80de08b2096c06d025904be036812e873f017c1cf439d80be0e7203ec06b00f9101603884048737017c1cd43a380be0e8a1d0c05f0741080e02e820281ff016c07f40fb80b603ea07ec05b01f903e602d80f8880701c4201440780e2101a03fc06b00fd08c60378230845f01bc11747c58fe61f9a3ddc7f30f891e963f987a48ebb1fcc3ae47b58fe61eea373c7eb0dcd1c7e3f5871e8e1f1fec38746e18ff61b823c4c7fb0fa51dce3fd87888ecf1dcc3b347578ee61d5a3d3c7b50f4d1f1e3f087ce8f831f843e347878fc21e1a3dec7e10f791bb640186ec83a3200c0e847b390061f223d8c8030f811dc63b887b28f371dc43cd477b8ee21dea3d7c7b10fad1ea63ea87ae8eef1f543d4473b8faa1cea371c7fd0dc51cf63fe87768ccf1fa433346ed8fc6199a0e8c73d03a1004637680108dd31ba400846e78dce0042371c6e30021)) (q (ReplayFast.packedGroup 6 0xbf419354578696100aa2ac7510fdd5086a108e050292393aa10c14d028a380a946c07f251a03ba966c06b00e2205c70684331d5d138640d91b8843f4b3410f84e10d6a5084032806328aa5056a0a9066a8ab0ed4031802300260f0c1db8e8b1d560e342c2942aa8a73bd4756544f80ca3ab41e08eb6a893019471983c11c5150f603280611c9a0f04721543380ca39c41e08e68a83f263ca21941e89c34b34a10941109c15086a10821ea84b0bf4a1951998936466288ac065222a446e1e183cf1ef144560328f999c520edc71348918a02224277ac3c3079e42ba497c69b059a49fa270c06509c244541ed8eda89c30f0c1e08ef4843f504427092cd00c6004c0108eef2126086410f90d720aa446c1678f9903f11386032806300c2138436d919705a2504483786bb21823ef434c942489c3138434d80b30162018c03082cf024a0afc162914f064e0b9c99a44e1a59a11cc03284e1125e0ff42fd9448a84b12f4a1e492f89c24b340328013004224bc0fc88e3077e0f6491cc2171cf924be0328f990f9e22bc100892f0d32506a7ccc5f7284a11eca2144e1a59a019403184e124723e64a0890849f3311cc032944b07fa17f4009802103f2018c030822111e212f47cc52d7868e4b5a91cc06328223a5a270d2cd08e61a84032806300c2004c010944f07fa17f40fc945109c238ec25e88f089c35144226944d00c601841108f99097a13843bb9238a8a301940318e8f205b0884816544fa59a2474a26c06500c60efc1ec8e8ea59b5044966502f80c63a4c110902ea897512c49484cd12f5512e26584d7124550eea25944d0bee50eaa26d44309a250f2a25d4252877086ca1d54258bee17f4a12543b802600840fc82171d0250eca24c8a904022402a23d2f728834e94148543b816a028c2fd8494a59b4b34a208063212650ec10d943ea8834b34a1d9441287e0184031821b1f5d511639e8372a88722dc100898ea88350ec25e92cd287e018c032821b210950fe03280611dde392c25e8edaa87750ec16888f0a8774b34a08806100ca018c86b90c11f7a41bc25e943b0d321a6ca1ec97f040222d2a1dd0d700ca43040308fbd097a1aec36d88f0a82302d405885209d870184725829d1d854376860859d21b94b3696686b5016a02c4276852128214b3696682d1285950e64cc941d8a0225da966d2cd016202d429084ed2872507448088e30732508a966c0b50166019403186990b964b342e6541d816202d4290943924fe1a64a11942107325072a10c4ed284150e603290c0a86f1904368543580260084318863503f54c7e181931ea86704e40b45431a3360a4aa17c2f9067d50b647b850111d550ae10b8e76a853018c7459427844240aaa12c8af040224baa11c97b0a02255aa10c9290a022472a0fc06500c6178c1cc9086a83b263c2808966a837019403194198aba172aa0bc0651d5a086481c541580ca086c7565413802600840fc5411a1a2503e05a80a30929503600c820ca4731c043c183c32471502e0ba830ea813038406b8168a80f0bec1785405868e0ee41cd54038896107c201837328031de43c643ad88de0eb29ffc5b726ed4ff68d2820ca7f702449fcc2fd0d994fde037806d1d4a0bac72c53f5817e055c04853f386c219f29f8c0a301420d4c0288030a7df01441c753ed81be041a9f5c1c10912152a30cc46b0c320d8420d532585f24c929f4c06127cf06fc08f53e58fde1ee42b853e385f21b328b4c6dd22d149961fd926507fd4f861b693df8aa615c29eec36b0bd615c29edc5e527b61ef42b986610cca1a948ce8294a7b71d543fa82950cc61a929ecc18926a54f5e34286a2a7ab1b2c0b58169009202524d4c55f251e26a431053d3882611129ddc55d277522762c5858900a622729e8c6c3081a110a498c5531262183a9e7c5530f6e1ecc30753cd8c76155c30753cb860618d40478264a7930dec1c18030a53f01e403b929ea17742ec75c83bd21894f1e7459065077a419a9e2d05d20d2183483953c383ce15ca9e0c7b50fb94efe2ee89aea77b1a6493fc6db0d71110693f8440a77717e42c453b988ee197a9dbc07900ea13f29dac4eb0d754ece89186d2a76301e403b928f00e600a400a862d276121b631c86d29047219c4368509104521b69c9850110d94ec62228443090a0e329d7c2930eae1fe435353ad85fe4eae34093a98c661b329d3c07300ee099412f863327154e963de8754a74709ec14953a180e601d40b65393860201cc03a9392a73f0c24192539da54218929cdc0af015601e403a852109f94e668f587570ff24e529cbc5530ae54e562f886a4a72706e40b553918bd215ca9c7c07300ee097a9c6c015004e07ca2d3c5a70cf94e262a99388a717005401381f8a71317942b946f78d160a8c35386f70ff14e1e24a8442a41300d403392090fa94e160398075270706cc0b5488381d6220a9c0c7c5100d4dfe13581db041d4df60268094a6f707840f1867ca6f301bc38b537783a6083a9bac9030606024a9b9c521014a124a95bc351256d4dc606891b8a6df01c422a870ea6db063c1758140a6d71a343695369831202f29b3c18b01794d9623783b0a6c70754123480190021fb29b0c5e50af2251689a86a48aef154c2bb4917a6c2245c1b68944a6c30dbc1b4892aa6bf4bcc308535d8de61fd29adc0c3017e) (q (ReplayFast.packedGroup 6 0x3cfc29b83b500ca48e487b8def20421b340328063210e086442e9050a04302d40519020a92b086c84352398b9a0f4c91c806500c6514610d9074a47338842e6802128f63a028d9c01f002603d2740c21b28a114de0318e8107860f1c10d90930a6e4232740c06500c6086c84285371f19173679f8e2100ca00842e687e31d023b647c68ed71dba0f2c763947b24713a0603287e300423a047748ef1076e3b34a3d91b29d0301943f1806300420efc1dc8e931dda3b2ca3d82171d01524e40091f2a92304542a6548f80ca3ab475983bf1d6117361da80b501461734248548d9caa522e17d8140a8ff0194a1acedd07723b423e9c69d05a517367c58e211e7e51fc2e687d2901b01946c78d890772361a3e9c7d3101a46ce7418063042e3a52406c7d300ca203473e80631cf7085c747480d877239ec03182171d191f4e00f8013004250d43e992e1101a451242ec01f002600843e9880d860603d22e6c5cd1c423e2c79f947f083a10b421c8437076a521c42e8539101a00848b487d2901b203417f8268901b01940308057101a522ca478e7d1c72397473f8173291a114c8d9548f80c6018401f80810e161cec10b8e5f1c7652360b981a0a917018c70382171c1152268e993a290bb451400f801301ea0c0c42e54878046004c340838ca8ff3ad4a1f942b28d71b74478542b822a1522810c43709213cfe7c58e211e7e408429881191d6940867108f3f204251fca358119076e3aac1da80631d163adc918942aa90b113402b94851d3e01bc3878705290e182405a80a30046004c3188633012a106c7078ec908460202a42c0b30042521412494878c561822a42c6330c1151ae79f946b1c4124e609c828505e1245e48b893906d62582a3fc3c128d7046475850219e7e388403281191d593cfe7c58e2120423cfa865c0b5014610bc2485021877a0f3c1b18065204214c4865502180ca0464a354f3f9f1638841da806500c63cfc29881192042505c85e9449a0d60f24869923120a5505e1da806500c60f0ca0b50219dea42ca80fc02300260e343188388a037407c1e190209e7f3cfc08c811720353cfe0328f3f219704648604f3f876a0f0ca3f853d1e7e046485b4ffb892218c43044f3f80c2015c0118013071a0e243408631083a10b421c86cd0232519c7fd8fbd21963cfc0bc9448a8ff04648684f8ba8ba3e2aa3cc1ed113151c61da84eea0a7086481e4f8b9f16173410f8997076a02d4051895b09b6414ca388ecd076e51faa38c5cd043e265c4ad84db20a601847248f8b076a01941b1940f0fc61aa43f7879d096a12fc4bd50538b9a087c4cb895b09b63e2c1da80b501460f0c1e4947928e202d405180632462414aa3cc3bd07860ed405a80a3092a43f27c5c5cd043e265c1da80b5014601947c5895b09b6517476c90f5079e51e2a37c30310d53e3e1da86089f1717347108f8b08e6087c4cb80650042256c26d946f1f1e3e32a37c3b500ca018c08c8ead282f419c1ed90c32462505a7c5ce21016a028c1da84951f1551363f7904da3364e8a7c5c06500c6008485e90811dae04647c54f8f9db23e2e7ad947b04323e2a7c6c06500c6420ca2690809f17413c1ec904c9eb73d6c1ec83db22213d6e88683dd221d388671080651c523d6c7c083db1f0e44540318f61076a3d5e91882191ead3d8e011801307113d6e0328e211f0a0184a428f59876a503a710c3b5016a028c71083c307920f1c7ac8f8d1f1649c47c74f599c420ed47ad940f077a0f0c7bd8f6328263d627b1c06304323d8a7adc3b51c420ef41e180631eb6521c7b1946f1ef5521e03094858a6214e408f4f5b80c63d9c7be923104323d6aa40c0b501461242a24c4532397051c8e5434d8b3a471c3c083a3001e0d3c1a691db053e0a6c35186ed0fd938c671783bf1c59388671880611c3a38942e68e211c3e046c71783bf097a38b429c897a9c4338c40308199023e51740308199023e14c47169115076a512491887439c42018c10b8e228b9b0ed405a80a30a4611ec2e68743092a38b2a30c7830f0245848e3800b01f51d0e291821f28c25202113c7550e86089aa41c3bb1d95520623d85cd076a02d40519481092a3ac2a40c1190b9a02d405183b508f651fe24a8ee8a8fb15742c55475842e3a62a36c6090c0e15742c745cd8b9a51d408c946ca8ef15442b85053892a414c8465475a8ee0f1c1de94750b9a11ec1da80b50146018c0108495211a43f4a3d90538432414aa3dc58525cd51de10f946108f60ed405a80a300ca51e2a3ac5cd28da11ec1da80b501460194a3a947707ba0464a3cc495221951de10f946100ca04648885475878e0f242e6946d08f60ed405a80a3023251c624a91188b9b11ec1da80b5014651c42e683c9092a3e2aa39d19b052d173623d83b5016a028c03294728b93173433885c8a8e311ec1da80b501460194a389473892a3e02a38c47b076a0ef4a078f7b00c63d8ca37d23104323d62a36c47b076a02d4051946d092a3dcaa36d46f022e11ec1da80b5014651b410f9460a8df0184a2e8124a8db1254867546ba17a51a61de90b2a463008c0099230a853086ca145467803e004c0ae80f4a8271614a0951cb80d600d48e5528d829a4a32a32c6850da1518e2098620a37b0a748de546189ba13444c1545f8c6a023c223545d876a516e10f84eea8b3) (ReplayFast.packedGroup 6 0x265a1a6c3b5016a028c29b84950e860d340328e1f1d5a3aac1db8eb09c3f0d343a18e1e9ebf01947a9ce671cda0edc7344e2980ca38a47638ed7079a3b72714cffb1da20edc7764e1f9ea63e3a49ec3b71d25203670a83b71c1d14de3a1834d101a14dc49e8fad0a7e046470f4e278a1a3d7a49ec5370e860d3440680651d5a3aac73183b70a7e3ac229bcf7f0e860d344068537076a01940bb893d1b0638947568eab08b20edc1a38eb11c4e38a47068e1d02ca46ca714c05700d61c62713c0651d5a018471f84c108b202d405987850746164c2ce86531d7124f63a1880d00ca24f408c8e289c3b14f470e86cc885f02d4051806500ae124420e842f1daa11543924e1d816a028c21d8490927b14dc2868199101a0d343a18f8d1ed20ed40308f531c4e38741dd84c11c6624f47af511580ae1c622ffc4590332143405a80b30f0a0e8c2c9859d0bfe194c77c508d80c2390483cc3b71c8d3fee1e09482922f0ed448b4f8d869a1d0c4068f8d0a6e3da4366853d1f5b04647c7d1151c593e3608c8d749ebf1b0c7af854a9f0f1aa44bed35d0cbd24f633f86b50db23b444ab836d06d225f492e893c8bff02d405186c30a96124431885fe9eef0ed40308d771c820edc1dd8e471c9a14f435a8f769ed301847c38f69023238727c3c3bb0232389a7b4c4c108b205dc7b48f8d1f0e1b2436580570026008435a81191bfe07cc03591690e2a0b4c8b0829901f93e36009802104b607ca7b4c6cb076a3da47c3c1191c653dfe3a1880d00c63a2c08c8e229ec3018c6bf8f768e87203403280630e86086c83381191ec13dde7af86cc9ed31ad4a364f5f816a028c7fd4f558aba16227a7c7f50d511d0e1de834d0e86018c7a5c21b20c91d0e406834d077a018c08c821b1ebd0f8628c87710e550d361da802300260e241a6880d02320f82378c06102ee060471b43e18a6e3d3c03187431e960f8437883c91c57086c7b446f18302116403180571c5a388c7bb8e33085a166471586f10fd10f8629b8f4f101a0d343a18f4b09820d8c26485d10d6a3d541f087870fea1aa44c14f55901a3d541a64f5784363c0a7aac6b5076a18242c28063043608847aa4f4b80c23874031821b1e951d0e7a783c3078238cc7ab85850e853dde03580711bfe10cc7154f579e9e0f0c1a683c11c66203435a8f8e9e9f01947a78f771f02019471483db1f0e0ed40328e2900c63d5c7b04f77869a3d4e08c880c9ea319042cf46f58dea1aa27a7c34d101a14dc1da8f5902320194a4390210a7a1b3429f802300263d4c1c480651c5201847a781810a4614340588057083a10b421c8f7f1e1a01c422a803523963d447bb92c102864a5a7bbc06500c23d3c0318f6100ae0b541718f77053a4b721a6cf8d069a0ed440685370a1a503c0118013071210b481094870a7a1b34a3384fc9f1b0d341da880d016a028c03084950a7e04721a6c3b500c63e341a694491d610d3629b8f8d08b20ed4011801307121074406850d00c601841e183c1289e38947458e3f259a045c0c084c11cc614ac7d6854b0d62132402b91bd13060d344c24fad80c23cfc71f4f8d80ca42f403294171d593e267c48ead07a642ba7c4c3c707723aaa718c6890d4d203629b806300422034a478e311f1a3eb47108f891dd23a541db8ecd28f6085c7414f899f5a14341df84b91f1225ec08a94a09f5b019428680611dae3b64721852709763e244bd4f8d9eca086c7c64f89822a151a7b2c063078e0f0c434c21b2119203629b949f076a20344348f59077a0f241e3821b0a1a02d4051806300c23d947d69079212a3e24260942aa93f14dc40688691eb214341da80b5014601940318061293e420c7b08fa907a60f7425d8f8920ea421ca15d42b0921527e10d880ca8ff467c3525415816602c436e832890d3203403188691f07086c836486980ca018c1e39414901b14dc0328061101a3ab475984b91eb204940df88f0901b3d6429b850d076a02d4051806500c2203476c8e49098212444348d8f1f050d361a691a69c5f3a5410e8ef0901b14dc2868e2f1f120ed4406947f290e4084a4f84b91f073e0c478549f876a51fca43806500c2390c76e86cd09761b64a4f547f80ca51fca35c3c507a23b1a406c50d1f120ed405a80a300ca0184248880d1b12390c25d946a901b028c1da80b5092214347c484b928562034a35d46b0d9a21a631a8868a8570084810947b087209a44344f898d8a50aa717c5370a1a0ed403280611c5238946ba8e1d1c5e13041dc8e27204223c405a80a3092a3e0e36e86cd066a1522718c0651c623e247c183d91f013e261e383c31f1138c60328e311c5152862948e6ca91f0194a4794a1078e0f0c86754a1a17e0f6485e4e2180ca17343f18e21077e3bb2a4fc5ef13055276a4e90f507ba43daa4ec3d307aa4442a4dc3bd07920f1c88245cd878e173279fc4c112f5388603287e31de117361e183c9223114de79f85cd0a6e0f1c1de80631c42524610d90789c433cfc2e68537078e0f240318e2104364252a40c21b1f5938867108f3f0b9a14dc1e3806300425204a3d82212061520610d85cc9f174e942bc485d876a520229bce211f163cfc2e6853700ca2174a4d83d9292242f2a4dc065292242fa42ec5cd1e7e019442e949980c6525e10d9082a4731cec0d0485d8b9a0f741e98f8b1c42)))) (q (q (ReplayFast.packedGroup 6 0x10bc1a680c9089a0cbc0318e9501620a6414e8ec10ffa196c779481b885e07343a18ee9069a0324226832f08f623da3b8c29d02fe1baa197c0631d2a015c1978ec1053a05fc37582cb10211d0e0e6834d076a02d405184950192148c29c8eef0302116426083e1045514d680f81cd1dd2113403287e31c42363c0318e95069a032421786cd0d6614ec77781810982206c4c189850cb6476c14e8324885f07341a680610ee238fc06487431d6211342178181098201842708e3e885f10bc3b881cd0e863ac41e0948f00c6018475a853508f6087c4cb8e11116e0afc1838de09c23087c4cb80611c7e018c745829d1bc3524c4cc481d807a01ac0b991c906211fde05a80a324ad1dc60e683bd00c63d2c3b8941328511e9e21684908ee307341e480630e8f086c8384743885e0ed405a80a3244e0d340738061024508ae0c084c101f507360e680650456018c10d9066845708ac3a181cd00ca018c3b8874707ba52523d1c023002610b41c44771a8263a02115c11b04551d0e0e6874304551d1e03294988e870194031811b292e019403183d328a11bbe37783cf07aa443a377d0f307b643da19ac3d51bc108ae0e6822b00c6019410d900a845708ac0e6806500c60cd40e683b500ca018c1e783db1d02086c83a9231210d14de23d8842885f0d34073806102390cd610d908082bf02c4051801f0026057ca458090845708ac0b9806100ca05dc7ea834d01ce3d64118c531023d08ae1da80b5014612540e6834d01ce028c00992470e720cd411593750462024412d8e808463004c010931f03e63a02115c22b006e01941da806300c208c47d48dcd0192454470e90828463039c1da8061043208c4032801300424b846dd4335839a0d3401b87370e0e0ed405a80a3085e0cd491d807e866b01940318334885f0194031814d066b086c795422b8286019407383b5014601840098093087208ac19a8de104610cd60518013012610c403283d3066a19b46f5853109f10cd607383b500c208c670e811e8457028c0a1801301220514058806500c6007c12d82fb02823f9c10c8fea839b01941a683b500c23ab472180c9039a08ac76c82311cd205cc07d91bb0e720cd42178ed70a4601940308e4302e636240ce8f7f029a3874708442f8a4601940308e4302e6032407d91bb0e721cac3b88d890146004c0ce8f7f028605347088093012218d436685331db6113c28c433580ca0d3475681cd046239a41da940f1dae01940308e4302e6032407d916100ae11ec23a881d0e290c460a6807e853f01bc0e586e2853700f403f423180ca08ac08d8ed8845701941da89570962136c763822b0462018426480e7023d08c680f80651b1208c43668337229e1b644c1423180ca018472180c900c63a3c05a80b30162007c3a180fb0e461ca43a383410dde0a6c72a814102b20b541728ebd1d420a7418881cb0462080c321860b0b26195476f429b80ca018472180c901f61c8c383802300260e2420e806d0536384446d84391daa3b5c2259370853700f40a4807e84570ed44ab806509623b1c26b80611c860324115829b00ca039c7348f7f02dd0a6e0d9944a84570ed40118013071201940308e4311b610e40478ed51dae01c422591b902e605e473493f51ca907361a6806500c2390c06480631d1e3ab46c480e7076a02c40518023003e004c29b842f1dae073476c84bb099a0f2c76d8ec7053e153414d86cb066a3af49648723235e1e8c1158e55028213d417d93fb08860e22115c06500c2390c06480631d1e4b2439191af0f461d1c05180130f4e384491f809104ae39f475081c704551e9e01e814901dd1e8e03280611c8603240a1816301de00f47084335866a019405980b102b2395419386cb00ca018472180c91b12028c00982d505f64fec708803d02924d5c077871f0e610566058801f02b11d0e03280611c8602c400f817f02f23af472a815982b20b8c0a0429b80ca362414d429f80c214ec08f429ba03e1b320e6c4c900ca14dc75684eb023607341a680651d5a14dc08d8e6900c2390c0b985230192018c7478057053e067439c91bb0fc24b2414c829a853f053c1a6429ba82a3af20e6c34d00ca3ab429b85231cd210bc7bf8d89076a028c009854b0d9a14343a1901f0ba23b1c0e68143029a38440498635012107361a6804500ca018472181730a6e148c06480631d1e015c0ce87390e3e46ec07787e109360d9414d829f09861e8c3d387e50fee0734354881f0dcd3dfe03280611c8605cc06480631d1e02cc05880571efe067439c873723761cbc3f092c905323af4196832105aa0b8c92d8e549eff01940a68e110162028c032801f0026050c0a2948d01213da60a692969c3f004c010927903e510be217874380ca17cc76e46af80c2047a217c34d00ca018429b86af1cd2039c08f85d1069a01942398ead076a132435a83df0f0e1fd4354842f0596242a217c0650a623b6c35a853d00c2390c0b980631d1e3624460829d1d7a1d0c70e86cd1c2200f42174743816602c4196832105f621ea357c06500c2390c29c853f1db612ec76c4537876a02d4051849500ca3ab40308e430a6e3b6408d8e69076a008c0098ed70e8614ac70f86b50d5e0b3c714838d2836507a70fc06500c2390c29b94711db11d0e03280611c8614dca2e8ed88a6f12ec26884d5043e) (ReplayFast.packedGroup 6 0x8c009815905c60e241a681cd085e206c14d829f08e6407c2218523089a521c0648331098214f4038806d1dca395c299815f0d9914f60b980c900ae260c270c14f03390cc60b984e086431ad427742e3869a073421781591036002414d829f076a11ec4bd84c128b50a7e08d83b500ae008c0098321053e39b4171841d07110a7e19083b502363d8c20e803d0192018c14f8e5f02e63da4280928c853f0ed402b82e31cd6114c1a5829f030239bc298945a853f015c171803d00f601ac064801f0dd61c6c14e8707053e399403f8e6102864db4a1042e3807a01ac064817305c60c42190c11b01920ed402b83210fee3d8c7098e05083a01c4229834b02e61abc38d4321823639b41da81731dc2114c03880c900ae17fc4c184c1248e516a14dc009076a008c0098389001210cc1da87a310360734031829b00d6385470483c11c3648c410b8e0685370024219841d076a05643d1881b085e046c0e6834d053639b4702844d064206040bc8e6f09ea393a190c03d00ae1c9214dc009086610741da81590f46206c217811b069a03240e6805702e60a6c70a844d08f617fc4c184c1033a386427a9420853705cc1a680c9039a015c0a6829b05c71c1c38d400990360564217834d039a0cc40048f590236204419080c90a4614c4171804510ba05cc20e84310a7a11647b48e188a7b05cc0648f69102a3862171c17305c63b3a190c0c9076a503c2988e6f03020b8e22c8812801307340ac881b06622044217811b069a0324031805700120b8c22983211d1a399c75d817324850c86064806300ae0c8472f87711cc90c860b983bb01920ed4031805706423a6435a898324160682190c173019202d405180570dd617fc26092711d850b8e1da80571cd605cc4c181a10a46503a004c1cd02b2206c1988811085e046c1a680c90166018c02b8021001239ac7488ec902e60d1c022871b0e5e1c1c371829f038e3a8c73f82e3266e091c72b82d5028a4d5a171c25325c6384a004c42f039a056440d83311022046c1a680c9016602c405180570026114c1a5853d0d8a1b2419682e302be4dd420e8009008a205c19082991c3e206439187e124be393a40cc06300ae1e2c37184050c16206440e81cb039239ca40ec0631d12071c73a48198166008412b8248902f1b2436286cb0146004c17d93fa8013114c0648e671ca605cc0a2800885c71b2c408811b01920ed405a80a3088a123c29882e31d9e130473385ff82e646e2171c6cb088a02c400f80130042245c2ff82e309f2050433b830303e6163a2ffc0e72842059c41d8369107114f60e6842f02b2206c1988811069a0ed440b940f1022046c298853d09d617fc0b981811cdd17fe40c86cd08a60ed442e841d103e0eec2ff8e711c4e39ba2ffc0630bfe3d8474c45ff8696114c02b881d222a386426085fe903f015c733881d1c1d206636386811b0e111448b481788a603241da8f590a6238746c888158302204e26091b8902320444068071076a02d405188130862362c70e8494902720341da80b50146123c40b8e1d10320da46c34811901a01c403583b5016a028c6b98e1321961254407c53d0d992036036806b00de02cc058801f004220347018e0b05ca091c1818140901b01b403880a30026057c9ba84311cad1c6e391893d23550cc60e6881b02b210bc08d8f5f1c521ad40b9834d01920ed402b871b101a0cc41db847b0342260c03780011d3e5214907946c8663225c08d8f5f02e60324058801f06624b2414e872923760d0439c940b03360b540a1814502823962198cecb008a0d1c71486b502363d7c0b988971ff603241da80571d7e205416583310c12181c2ae8de10336260c75f806d103e4fdc408880f0ec2204a6f0cd8d0146004c0a1809124f24cf240ac1730192015c40a89830342066c2918e111bc23a9414f91aa9c2f481c3a693789c23007c0a1814526da396238dc1cd10360564217811b1ebe05cc1a680c900ae01ac01e814d13060674291847b1d963784387881d0e360da40774de1816a02c422c85211dd5260e39c873523761c3c49ec39701f5225e031893d1d1921a634091689037206c0e683c9077a0564217811b00c6086c807900928260884800481b843605cc19781cd07920ef41a6803702b203241da8063281e14c429e84eb103621a411587f720f521a629180a300c6004c8dd8739033a050c0498091087610e483e8dcb24f251b240dc1590a62148c0b9834d01920734031881b1e5241ec0a691b50455206e0ac85310a4605cc1a680c9039a0ed4031802300260e2420e842d1ed23cb47978453069608ac39186af8f16100a197c1cd07920f0c1de83b500c6086c847902f246241da0acc1cd00c605641e383c310d20d340738061023e0d34073832f27d214e40e681590d5e07341e380630e87086c84946af898223c2197c3b5016a028c24a81cd1eca05660e6806302b20efc25e832f1c423a4c357897b09ba07341df842f13060b44167943a8d5f07340ac834d097a039c9f488f0865f0d340ac81cd097a0cbc7ac81b3107e12f444b853581d6255a197c0e70d5d05661a680e700c2047c0e6834d076a1d0c77483b7089a3b34197853502fe056476045358192015c375806b00e2385c77184331ec505661da81cd0e863ba41db8ecd103605e472d81590a690cbe0e687431dd2)) (q (ReplayFast.packedGroup 6 0x1252804c6990b9d400632686a69ff702e41944feb8bca179c6664fe785fe26023dac7cd0f6a4f7a499c0091265238e00488e29fc351b42c84fd982524be27e7c47b0be6197a7d6c27b05293eae24380bc9f530c1c36a4fa78cfe1b643664fa189a634227cec1a501793e5e098816a9f2b11cc32f4f8f86c20d4c2c44f8d83c607542c54f7f8bb23d2c72dce5b100d3dde26784db195d3da62f786a29ecb0dfc9dd4f638c8217648d34f61818612527afd4550d513c6e2fb855d1e353d6e07582969eab17dc7aa4f5983fa3d463ed865e9e971a34a1b4f2f8aa6207a796ce0f1e53085c2d04f1b8d321712777c64119013bae3208d229dcb1d3c14844dd89a6137464d464da8e61fba1c8c55307224f822e6c5cd0c993b8e18394929dc3014c0fc4ed58bda4932767c01b03f13b0e4068124930319fc4c0439187221852752c63b1a4d3a8640086a69d0307542c74e7f8b9e171c2fd91649cfb121427385449ceb0dfc2c74e6f8c7a469a736c053088d39ae3ab82928df31be48f64e65899e3992734d44d2241399613d80eb233e4482730c6130c7a397e3e388090da539761c281f10b1d396e3f891f29cb319049b54e57830a02f272ac599085d393e16582be911b00244464837801220da726d2f30c252476004891c9c930fd47244e4b83b609ac1274e4987d21722723c0d501e9391626b84d9099632c271ec1d503f138ee321918a96371a143458b1a96df13642658b6e9c73174ca234e378d22468a71ac053258d1756316932e838f174c0e340438baa010a713c68d1ea138861a494029c3f01ac8e34e1d88c64dca2dcc46f0b71131e34484c68dcb11cc37242578c5e095a70dc03f010138661e48ffa9c2b526ca4e49a98d9626a24d6c1b3135900f601e92e29c230bf4999440988a610223f4c05f0fd11f9e01a87e69037077440d43c588960f12188c03d0621383e2e992f69c17065c3fe4e0981824dd23f0c05b0fc11f2636c87c89c0f18ac9904e0584d644e24adc95b1c020252701c41b005e0d7c98c824c9c03006400d8de1849202ec20d4ccf827213f2665c139198f13ec33d82f4930701b403792f892b7029c0548249005e106a4abc47104de02f249ec46d25d5245e48b88710c5621e248bc6330c5e267a44bc0e7052d21760dc854a9087074c1064839850a0b0240fc1ed27212076015801703f1206e15482109033074c10848178abe18ac2c548158cf60b12408d1b100cd203694c81268fef030404b47e388d609bc30e864e8f9f072c10147a3809e03d23b8d0cd21be183484d44c7899e126c263471b8d261a243478d6e8de3179c2ed85ef1ac11b961e186ee8dc71b8c665863b199d1b8e320863d198d1abe34e855d0b8917362e687e28c9b173477687cf1de1192e5a18c9f01d6289a2e6c5cd1eb517fe2f985f1198514f62e985e70bca332229bccc30bb232fa0fbc1d503ed10be34291250da10f161a4841f08050eb6195832905f20bd21c5c5af07590d360ed917a8663086c816432f8c5a15ac208862085c726ec0f689cc853f192c05d864c84af08f413041cd8c821b4c403875d0f760a8433285a0838f154497b864122e1058e026809080871a1c2a893e50d49008e011895b09a6255a011c4d9099e25ea004c02300120734030806300860f1ca40404380c2018c7248e3b07720f147208e4d2826071a011c061001210bc0e682570046010c08d8e3680870ed405a80a3092a0f0c030811b1f2d008e12b8061001207341da806300460f0ca07821b1f55008e1a6800900c2008c700814d0332010c12b80e7076a02d4051816f0a6e125472340238012018412b81cd069a3d6414f8e4708f6008c0b1814f1085008ea1e806100c638ec1da802300260e2c2c281c7842e38e20b1c00900c2095c7ac8e4708f6023c435404384ae00240e683b5016a028c0218363077a12548464043885e095c08d8061001207341a683b5016a028c1718e371c82010c723848f0fee10742168e011c8a00f4229834b06221c140afc7730805010e004806100c638ec0e6834d089a50f423d94131c72010c0e3832f1c02057c0b18e3506060514421432f88f60d340a6946f0a6d0b8e030806307860f247ac829f1fb23eaca0982e284af00240e6834d065e095c1e483bd0a6214fc0318061066214f40bb8fe11f9e3ebca0982191f4114f603080630a790cc629f806100c60cc429ec21b1f290cc61de83b500c60184198853d04363e9a29ec06100c61fdc10d8f1a866300dc2918f69083a217212bc32f0a6214fc0308009085e07341a683b51aee38dc72586f104ae203c29e880d0662380229ec45900c2028c00987f726ea057c720841d086238d41a38e450196051420191b702590cc60308009065e073429f85311c961bc422c8e37069a00f40a680572439095e1da86cb20423dda0b1c2570146018402b801302be02540488e350866058c0658e451c6e0d2c0b886e484af02cc030802100de01ac0368e3d1c0238d412b82e5048d0cbe0308009065e391c0e6829f287a0ed403092311c72018403182171c750b8e10c8f9c853f018484683bd07863f2a14dc1570125056637c86d0801307341a6842f02b2206c004829b053e018c1718e9108f601c4031811b0a7a397a171c34d039a10bc0ac881b00120a6c14f83b502360b8ca199231042e3972171c3b50012) (q (ReplayFast.packedGroup 6 0x397ca4cc5530c2139fe9148e7ea92f18f4308533d83da4cf2a4ac13905fa50cc339867b25c60bd400c834d289e256c8d18521129202a41678095058a04240b5495b8272256c27e543382720bf498c84ff234650ca8c6c1172319523e2808aaea8a314045af541781e6022c0b641a582720bf46998949034a4dcca0b544b82720bf427f93190816468c290541789fa4f5621a816aa67b453c9d29396a60f51049cb53018a022d8a93fc5570d2a18ec7d5c2010b4111fe23f8faaa33f07b413d8e38a2eb162402981f2a24f140453a4f8da24e1a9a722c401087d2b362008363087d045e17e8f8d022e2b3436d9371027245d48aa8e44a2eb19d4168927ea2ab13b41689154959b3e3408b86db26e2472456685d10bfa17dc99e850d0a0645d42808c9d19be4c045da51759a06325467d8bbd0d224c1a816c04d02d9045e7c682fd022e04e499e850d2346087c8ba902d129219ec33a84ff00f2467a816c13905fa3e3499e850d043e45d4142869b25c6505c00c86c327aa513c08a86b89c8b40b49719173003200bc1c4858c8d634f242c4411785fa1ac409c933d022e468c4a4867b15bf50cc27f46b1a91e3e3456686b11c89252617a894905e11ac69b886b10bee0a7c2fe92910a022b7a08bcf8d059e0bf409c933d1f1a17f4142869b28961b0c9ea86bb022e5142a47cacd291b140462e54718706163297fc11b25fd51be2ab92470f8a100424c84fe959b3e3455986db26e22b32678cd190a0e33c28cfd19f0d864f5435c811b0d6d467e816946f28e1355e31d8d56a2eb18c417e919f06fe0e1465d9174a9170b3c35e54878a02521a9eac2fd23464f540548520a90f140c5a6548396ba141c5a74cefa90633baa42c63d0d221b42a41c501290546161949184a907140c66e4cef9a2e141c677548188d2106aa25c2f505e209b4a254f8d9f1a51ee56685010a062b2a566cadb0a0e2b3299ec139267a13f2a38c89d265a13faa37d417233e0a2c14693c8a8cf09cc106545d83921b9c3a49206a8b71b0c2c854558aba1632a28c2fd28a133862678ce0a8a34b8c00c944f82d205b405f8094a89b18f432f544b9d020924a24c019005e0e22a0bd02d22e6162a9a1c6810aba4d0a64ecc8b0a0632728bac2fd205a18c42c4858b06fa45d4a0b535fa6be1a92a23c6910da5073634881cca70f18f419246f58dea12d2816c6790ac64b8a7c6c2fd027239148d186310a4202bc05a840b08da11c481684ff06fa0dfc1c286730cee19ec253803105ea0d347c685cf0c0d468e0559372a05b118c205843e9c8b18c48d18cce997701cc03c80a1015e4e1a26ec91d0a0240b200ec075003a5082268ccbb1c8a1374268543da82a0bba8c5c02103ca08fc05e4cbba87a462c65d543d9a0e345c26a8c9c9a6701d401392e2997732ec2668d3289a334342688ca4a8771a14345868717cd50de2ab863b0c2150ce2348520a60318f43489300a8570bf4971816902da00640da8094a85318f4217542185e20bcc03b9414a83f01d403b82f2a82f0bf4a0a8031026a4b8aa0ac28b051a00c29aac07126a9504e34586891731500e1a9841aa387016c8e153f78c7a51924bec97d27ad4fce2fb86bca7cb06d419f519f8b12467c2c853db8c82176432f53918b96171c9bac46f22c94dce05b819723093d963188f64a6e31a0431893f8a6af2bd42808ae0a68b13b48a94a5794ae14042828a4694af34542848a56a67b332c4ad8631234545c6992831322e14c863429320a66717942f78cc0a65f039c9ed5321a3e61d4689b87ef0cca1d4298bc66328814c4e02480908c9b193435452f3869a0bba963c6770ce64b1a971c2f505e209b412452cda0d6086c758508f8d0a423a964c6870d12350a963c2090b9d4a6633c82eea52f44d4351528d81ce4e8a2efc5570bbd49c6142831d05dd495e92b8b4f0a16278a92bc5030a0a277271dc64314661f2c9b54adf95ca2b6c55f8adf1c762b62740ce810491493614282f6928b25149ef524794661f2c90e52438cea08342e74e818ac63a0291fc20d0b9548c62a981ed0ae54876321868d0da1482e13d87e52625479e2678d34a39719a433585c4a3930a1499283130d360b341a682c0a37b0c7c9a945df8732177c26a91bc93ef14044fb51bda37a1a9a3d8c7b10fd946f63fa91b78f82167a8dac5510d0e479a8d9c27b0d2a1bb28d8c5910b160e1498b4fa19f4234428d7d3a5052d468e17e840b0272332c27d86770cf645cc178858f04da10cc124816b22f600849ec519f8cf245ca8cec69d0589462e26784db1951448627b867ca0434084890517b810a06bc0b55171869a20e28a8c5eb27c102660258098a29f09ec1484ccb85fa332a701c35f27e5380626784d91a5d28ce2ab86430c1d256e5198e0112b60d3403c8e0305fa04e40b580bb017210548ae84fb02da46140f08673021204540d882c5065144e63ab82949bc30be4142831305e1290633984fa946700ac0168de0946328cc89c8a310a06290289cc5050a163352519c5070a02142451951258096024a88aca490a163372865cc450a16283a669c4d319a5424e22f854a96d3133c5b4508f8d1231b2846d3a3233a1a8a843c4a7027e13ea841c1ed25ed41f622f841aa0f70a149a2502f86b2119c20d502d801224a2810c27b28a9403e04682648723179c1c8500b88be) (ReplayFast.packedGroup 6 0x1a048d193faa5470c5495153fb8f9a0c0c09c8cc705e650448ab51bd82620bca8d1c62f22d11f36181808304c91be60d284c90df21f32699c63d092d1be608b86dd0372153424482fd02721be40b5866f011610ec9fd47cd834a132469987cca30711b41fe4d33850a045c17e81391a66460c17a92e305e2120401091bc9a670bf409c82f525c6468c11f8d328f9b1f340d2542b8d0a50aa3e6c4c9022e06cc08b82fd027205ac3e6843b08624f54667866d228950ae256894495b32b6426d84cf15812b6656c84d5157d3dde7bb8ca309aa342aa0bcc3509aa31523e6c2fd0272468c4a4867b0f9a4f528d1c11705fa468c0d485469f973e2c1484fc99f9639041e18fc8a7bb154c9ee537384524dca9eac13909fd4dce2008614a393029c0528328a30b18242e24f518aa6183a0d2c117034a1b7417e91850cde1b3433d81b91ea218da8c2c6f90349353608b898d8dba06e417e920a8df304e46a686f8834b069433782fd131a46120d2c2fd034a04e4178830723922ae298bc69d0b8d47262f28e6f157934be1b78d2e834b069433782fd2392461631b86cd022e1b74142867b05fa04e498c84ff0a3e147429d8079083605ac8c2801b014e02528e4c66f0cf6045c17e898d03721b743668f5185fa04e49ea84fe931b0a1433d811705fa04e498c84ff0a3e1f3603c918501661f324adc7b91ea11be608b86dd03720bf4971942b02d60064481898d068506960d286f92392256c2838d0092b70bf409c82f504520bc418391c912b61434a5285071a0947266948d2d1a1a1a3c17e813905e20bd41838229293506960d28d4d2391482e189833ea393321c584811705fa04e417882f5060e08a41368d330a3e0c7c667840125e21f1c4048875231b1a3c3488bd2834b353408b82fd034a3e9a8c5c78b0f2d45ee34c917a834b0bf409c81a505e2460618e831f1a6545ee36c84e70bf61ada4c8c6d909d626426a6c2fd02720bc418a83171a670bf4699811702724b8c8c18021017a102c28e8cce8e831d047074d2f86da325a57ac1b30a99263608c854c8df30bf408b86371f4d1b5e242924483c7122424080bc822f460437c811715ea26244c68d110a0e33ac09c81e30cf61f3427f41e38df22bd408b8d110272141c6758d510dae353c17e917325c60bd41a6917b1a5e04e417e82f503c60bc41838685131a0c7c8e4918a9a5f1be457a81171a222dcc2838ceb0dae353c6a886851a9a2f5c697920aa3031be408b8af50dae353c7008d1095eb463437cd1810df11f2e98b85728df31be457a85530f96505c37c82fd02720bc417a830704524dcca1986851da950ce8f38d18a6e72be43429372a82f1be453a53b38bca396c9fb4ea18d0a3a8273fce7f0ae54dce35387ef0fda07f489192f123421004995c50d09f91be6a5387cb05fa04e417883070a024bcc34286f915b14bce26984d915b1482e36b82fd027250cc17882f5129219b48d1818909fa256c0b5843524a915dea208576a3931a9c20587ed199e448c99547cb8dae045c80486d715ee14043e551818cf650ca3e5c6d71a2e47245b287cb179225d609c8de08f9734a4696855305fa04e44ba82f105e619ec11493190a1a1f2a4bac13912e225d41838317062a140c66e9181017a102c27f8d0d093252ac40391ec8f9718f4a4287cb0c21472636b8c5ea013353c2808d1e9e9f47f423e4e7f8f7a3d3a5bdcb7b0d51355e0e58e169a971a2c9054d358d462dee89a93968f8b4f9405e46d78dae1f1408b8d1116f634d43e281170dae2dec8e48bd71a9a35445b986911a5f18f413d811705fa04e46a891811a9a2624697944b093619cc33b867b05e20bd41838317069a4d4c369840b100a333c3f2846d08e2155c2e78d4a8fb34ecc3ec4d358db619fc08b863727c51b5e3e286d715e9346e38a87a90a312f7614292f310712dee3e28ab295e7022c0b747cd82720bf4207941728291b5e09c85530f8a19fc08b82fd15e61b6c8e493e3286618dc24c86770cf6460469982f105ea4b8c1838317062a08a41a68021017a102c667850d08e211b48048bcf0dae52645ee8d3516f652ac3e64af382721f1417e9433292a19dc33d8d3305e20bd49719173060e08a41a6826d22f62bcc8c2918b0816333c286847108da4b1c5e786d715f12f3e31e8d5695e704e417e94330cf60bd41a682f1060e34cc25286770ce61f1405c93731cfe13f42008af91c762bca3e2c7c5291e472436d867f022e0bf409c943327c619dc33d86371a660bc48b982f525c646041838317069a462c2058ccf0a1a11c4236900929422f3c28086d516be34745e28d1b100e09eca3754a18a0234823e2d4a72942523c8e486db0cfe045c17e813928664f8c24c86770cf634cc178917305ea4b8c1838317069a140431b94ad2302342c5e3918b0d1e47b413d840b100e1f14667855108e211b48048d22a95b04e417e82f5069a08a41788317060e4b8c8b98d330cfe1b6c9f186372302462c2058ccf0a1a5292a55c27b0d2e1f12a54c5011a55529e2808ae4a943523ca50811705fa04e4a19867b05e20bd4971802104520c5c183867f0db64f8c09c863723024d4c2058ccf0a1a14045b194a58c7a1b5aa51c12902d152862808b66a93f18f42f486d123a347449cb549d83da29fa36bd4990f961b5a5e7c68f0d222f3aa4dc63d1cbf))))) (q (q (q (ReplayFast.packedGroup 6 0x23de00489228d5b1a6c058801f002645541688ec311ee1ab2491c9230a1e24da4c4c0b1003e4f8c36683010281231645a850f118924a63b182da91ef06c407a48d784fa1bb245bce8b0b3a3ab244cc06500c601847db82bf0b3a53ba435c6411fad18463dc81fd25ee07a6a4c81e70452098202bc89903d20024494805711ee17e44c481ed0c22265c2f893211331015e30889970be207a402b8639016a02cc33a869d116e19444cc939f064a235c183886b12f70bec97d48f78c22265c2f8889903d2019403185cb2836153c4c481ed004639fa308c009125222640f4806500c2004c010821f0c2217ec4c481f90bd207b47d18f3f20a118462ae806500c63e720f4c057016a02cc329405791ee00244948057132e07a44c785dd043e2664004892903d2263c320806500c218444c485fd1fc63cfc88b46119332002449481e9131e1a3432082a31cb20c1c308944328f2071a308c06300c20b3415f42a38aa2201440387b90f763cb20f4c06500c617ec2e4405791ee07a44c789990d0e4e543f691230fea1f043f781fd0be2018c0308f4b1cb2060c18380570612393c45b405790d6015c46b82f90546264c981823d25310a8e3208687279a155c30884551aae16820f4c5f1001224a4032806300ae17242fc8989133247cc34287ed22461d64a9385cf12f61a7445b81e90546264a981c62f26050a8e45b8999016602c4032886b0c5e188c11e832b11ae0a0c18482a10daa0a8c10d84c11d7907a62f891f30fda448c3f781fd0f721a142a9863d10ea4fdc9cb8611273e060c28981e91c2d549e34280091252018c03285c90bf226242f8854f0aca44dc4c9863d0442085c74d5525804625c42658996838f1a340e35523811e4b4242ec6dd10b9397631a8e5c84af0bec12b53d38c5a4f4a4d6c6d9135953fe31994feaa431a6c36c82cf27691bae02d86eaaa3f05d496e546180b65182a8ec3cf2a3700ec033551980a24af25decbbd0a0e2f1aa8bc0eb23dd545631c865eaa2701441c451e181864782a88c23505e5200640093d6aa1f020c134550d8c4638142e7550b80e601e4222550980ea01e427f54dd9c2a3b34a6e8ef0803b0bf403a8077015602b4952801caa0f16442c585610711541639786fcaa070c040dc816e993b32742808507191d540634e85caa9ff158c0f7858aa9fb03640b654fb826e03c40b64219a0c6086475454ab806204d4a10471b8e3652aaa7cc1891291505ea0b84cf09b630daa60c07500ee0bd2678d4c119e153ae03c94eaa9ef065c17854f5955e140455954f38a0253c62818c44a95b04dca56464d81ce1932a77c307064953362af858b299a53b60298588a503010494051758cf2075c8ba52ed80564bb2a75c353006153a606480faa9cf09b412748af8abe22ba7c1cf831d65539616081130591538e138820ea9c3103c21f54df8832381aa6ec3bb1db1536e1698122a1af42a486b86cf21b55366253813729b2520427f54d989f213ec20d813722b9535e09984faa9ab1a74a63867ca9a700dc0334e77a97a39dc10d902aa987530c86854d187820f6c75654cf89de049aa66c55f0c4e48342c554c7850e531a8b6c04d22d9532e0ca8124a993040c08f48af915e188aa63c28900615316139820e9f1b1a147c641598d0a0562a61d0d50d9e429aa60c501297f140c66f54bd8442085c74554bb85a64362a5cc50d1cb552de61291eb16cd52d60478442a96319ec16054af8366151aa52c4db18051ab635686ab020e048aa4dc28f06ad51be5f98309172d4fee09984fe8ebb1d74403525581ae036433e518d8d0a46327cec5f70d32172a0d7c1af1f39235646b850f11a922be317855f24aa162c0f7858900a6189c1a988af08d601e4181868128de1b3436f93fb0abe1a0434c8649283619f401880d7281203840b684fb03164bba9fdc8af0c5e157c31392550b12162c02981ef06a651bc23580790ca602cc05b8031026e526a92ac62f27f622bc31783030d021614a528f5524a952962af862f0c4e11ac32981f103de22bc2af862f0c4e11ac03c80b3016e10640188137094e526e29084fa915f157c317862708d601e418186810d9a4fec0f781f1115e52942c4835329361a74324941b295d526e2c4835308d651bc03c8653016600c409b949aa94b18bc2af862708d64fec0f881ef0b0a529432993bb296152be1819305006252bc09b94b3810605aaa58c62f060601e413280830832238ca57c0bd0266147c01894ad894e13eaa52c62f0abe189c34083030d9a4fec0f881ef01665292964c6a523e64b22a55c6871a85529603c8419006204dc253949b89f614ec0788168a92b06cc7ca92caa7f70c0c13048af998e1a0431783030d9a3e9c2af862703de07c4457858906a64feca37c46b00f219cc25380310166506c32953fb860618bc2af8627198e3e9c34086cd03de07c4457858906a60b4c9fd8649041a512ea199441843a08947455433a0e2086c75b48c9961a0c2458e48af88d601e42af8419286619cc253803100c6019405980090ca617e44998937115e2324184912aa867106423580790abe1a049fd86490b5a19f41479409003e4c129fdc46b00f2194c0598031026e13ec29d869f281219f2663c3030abe18bc11e862327f604e466382f304ea065c9524e5b9cb651929fdc55f0c5e08f4311862700f2) (ReplayFast.packedGroup 6 0x55563328290aa87019c8ee81a29a1b550caaa8b5b0d02342433f87511a19556619f82d2aaaf1a0433f8608aaab1a0468481ed16b5554e3408d1103da2d72920d24111654f0621880c1278155460dc8548aa9f10cc1c7554d88724ba2aa5c3e307d63792aa4cd9307ce361aaa3c6c1035a065c2a455458bca327aaa1c6810cfe17c42f48d3aaa83122ca9fc1bd0a990dce02283729bdb12f425d8deca3a3474443a553d8c5e54ee2b28622aa7307b49094fab8d2a3eaa7c7cf8f08354d7e2ab863b0bb24d7aa9ac67d0b9e4694a9a5537847245aaa9ac27105660832a99c1ed0ea154c6319858aa9ef104c667547588e211a496f5089832253da819cf2b28ea3a12795c21b044240ca002d08121120014795419f8a56067aa97c0590e2954b6365816aaa5700bc013802100320bf4a1e552983a64b9aa00c349080a50041ba55278096240a8a8d15109b64a5a16dc30905060b6a890d12105e954963459394aa0b11c491554ef8c621642a58c4310092240a8f0c07704de4782a4dc67329612e7e6428bfb06122e7aa3cc26f049d442e23083b0a117422c820821720e1422e111821d205541fe885907f0b2a422a885c5990b2e442a945c6512516194a441c88311a5510e0ca841b005a041aa1cc5f1287150fe54781ed14d150e62f485dd1ac150b601c8066a84700d403e541d81a203eaa0dc0d10259090632482410c455046180816aa81f4dec1235405831e0bac96054038b0a07ea9e0c45f09214ebe2d5867ca7030f8c1d553218696114c1ce530b806a019a97dc45f28054b7620084f885bb0a0c16e529d83220502944c2b9055a0ce2790c06f00da3c82901c72f0e6d47b6017802d293546fe0b9920301f11dee3bd870ca2ab18cc2c45085860618bc7d350278db2153280fc55d0bee162a806c1db04d608327ebc46706b20eca7eac3bf25393ef61a99480897f18ac25f4faf88ba19127d1c05b00ba0a92374c2a51db6016c3744f9d882613fa7c2c27304251f2e17c84fb09fe11a41a992a328411d463a886610f951d463a886a483f7014c0fd4f67841207ca7acc6c30b153cfe34386430da13bde33b84fb09fe0d84a404edb85420a940bf80fa9dab4e0436a47ad8a3204b439787ac9d2f19042ec939e930318b44c04e558c7a256c9cb4e4f88ee0dac718c65f278215c2714c183089e4b726abc1ab14830c6c19c499d8f8220224ccc41909f1265e2ec91f293270b2c0d883388f8f13a4a57474b8c7a1a142ab91f3064a396c3f787f5030607f43e086f326164f342cf93db08aa017c1a587190f26108420141cf85ae073c3a5920683d3154c3de87c703d215ca4c7c63d29de0cfa4c4cf590c1d261602994ea92ff10c44ce49678db2139c35b4747a8821d1a4b0c59d0b2e430a47bc243046a045a3c8c18500ea030c8df4407830a0502002c60d08ae108c2038007000a1014116874d0f21101e211860d08ae101c04048d58b6e4ada45fc03701960514096950500cd22f60c084bb29d122d622c94049167114c1a5839a91230f8c94445298a5220460bb819c8e3b00dc38e40ff830203fa1b9c347077212c41b947438c3a48a225fc55f0c45087e836829d215105660f6857680af07b471c40239122008c3a1821f2846015c25f941d0992143c0ac8639117912fe25f80230e86087ca1188b3099202d4058852100ae046408d94390a1e264c004806300c2143c0ac88111f5e403474b87e11ecd204603280610b3a22d48138fd51f0a1f863f08037102112fe0118743043e508c26480571c621fb48918689016a02c4290806500c209eca1c850f23da056431c88bd097e0a742ce8fd4897f01940318061210a3ebc2cd84bf0dd922f6344850100ca018c4b385cf0aba153c76a89609167132402b8e310fda448c05a80b10a4222f44599438917b132402b80b501621484a1c8e310fda448c032806300c2143c8f68159218241bc1838639131e0afc45e85cf0aca18f445f48b380c6143c45991ec919f159498146ad85960b1210fc0570d5a1d0c02b821f09da23da3a1c7432871231609c867b05e11d0e05a80b10a42015c03194230a1e50fc10f95250e8522ce4c4906e898b04e417e92fe8047008ca1644a38192128c26246aba15a1674852453582720bf417840238d56008c29a483b8c3a106a29ac8d5025202d405885210a6a224402b86ab0d06507441d88c5060e0c4c36a88050ec620fc28088ce907719cc28088b31d420c2446793191075235605a80b10a422902462c06300c2393a41dc505107522d60328edb0b3a3bda44cc0eb274520fe13e82dc8a6b22640c088910d5625fc4c288c511aa09f4341806100461a9c9d787ef01ce0324a7485350ec61c8c41f872f036204b408e91e5059622d2462c05712fe143444886ab0d0619cc98c883f132e231413d853500464eba4cbc06300c20c4c7274899913225fe02b850f287122663558891132e22d434e897f130a0b2c032806300c23edc7d285991131265e4c2850d0d0619cc13d80230d4e1bdc3f783092336235498c883f0a6a4e8a261c49b098522464488056932718e40ac498f8b3a39524c4c061053a3ef24b8c19b1247477403346ad8a0225c2355c6ab12e2140402b46ab80ae087ca0886db0d5a1aac27686690ce6015c032892309f62624a07901f1c521bbc3728e19126f0ef487f46ad8d5a)) (q (ReplayFast.packedGroup 6 0x4bc77e80e301c2031c0158d9701fe1cac3c291db00de01c40068f051e1e0e8c17585931c96085430f82bb0cf9083678491631e1a031c2da8efb041a03fc8dd95991e060604260805b23b656bc782826b049e3c643678986841b566478182990b6a3bec0c091631e1a130401582110c8a0832127c12f1dfa00ac03780711e0a3c3c30e813f049d04beaea8129025e570401585c305b157068b18f0d0b6a00ac22d8f1904e6085414493af894e0392097c02b025e09c4375d5a1041904be78495c11e2e16c409791631e1a3c6422d82d98b6a3bec0368179018e1baa097d1631e1a3c6422d85b51df605e4036805b018e0a6480691ab1e0a1cbc16c812e8b77038407185baa2c757549d785c10b6e458a7abc20d1ead4ebe01683b30b6a3bec063844908da119c78a8f0f030201c48dc84611e2216d477d805b089211b478a818108ce3c3c038870f0df600b425d83af1e260f94785951d1bfd170e14c82108b6b56647818dff0056037406f8d97044a3c5c78382ad042216d49d745bb8b76170c33e55d987d649eaaebc5af1fad5756acc8f02a5ab00ec1a3845b0772164c96a55c3ab8637faae9c79b08f9574603380070739573e1db929aab9b1164786845d08aa3c6478783590715570eae18f56ab974dec1275163ab363c623d4d16301f9146e25c88b50a361ea43c155c987d24562ae3c4c10741570e6ff95c32b8b088478055c3ab823c5c6ff80b703a64ffc9bb8f0d0b2616c478c845b25ae4d3478555c1844a37faadfc2990419565e0c98106a6f3112c3d7c349080919162c995bf1e2209ac782806f04e63c6402d80bb014e4de4ad7870f0f5e1e0439a95c10c8a19643068f171e1e16dc78683a107460ed41a395970921570605d80b70d9e3c5429085230a72068477f55bf84e65692adec70f0e6a1c5c1a08299055a502c9308efb05aa3bf4375819b018e56caaddc17302ea3bec15c8f08ab7308846ff55b787860f1c78885311e2556d616a95b382860502ad8c1750e1d56be03791c6ab5756ac0878f06ab5b044c783559f88ca567aacad35b089a112c22784511e1a3c3c78a8f192b2a3f5aad5cdff024e0ab47ab534986ae4d22ad4c65d1e2d569e05380a90ca5569632d8f18ab47196c78855a185563c1aacfc5310a41567606d936cab37196478b5599843637fa97dc42d25f5565e2168f0aab2b16bc78b818b08da148429c865d1e214ca6994883e8b4f16b42d3559387ce0e2aac8c303010605baac7d58f1d9a0f0c87e558f876e0ef4774558d973a0c245fc558b95062a5c1848abc97372e6c1848bf6a8032c2457c84d915c925be20f94009097212c4b780eb114149263409248ab130584aa7557f9bfa37bc2ce8dd4aabb12f4686555380a60e3aaa7c04901e9492e02686812495518602880f4a4970d4caa74ded8d0200649254deb9a1a353e33f8d4f1bd6132c2698b649bd7353c33f94612aa5353e340867f1bd6554c26781ed1a9d37ae340867f0996134caae4daf897a12e46d74da19b5637ac6d08ded1a1955f623783b2aaf755ec2cb85991be155ee6eb85951b99542e2678caaa8c3133c5bc53bf8cfe0b4c6ee529fa372518491fc00f0735450627586b69c67079c12b4e2ba73602f2711ce231c5638ca819c0e10281388e112821d1c4526ae8199141044a26aa8a0c2232065428655f8509138541fe1e183b71da107ee1c6802f03f54186284850b19b1210646985071199110603a807909fa01cc01480152296110241ec83d099e210282fc07900ee01d417b867b09fd00162f8800490ef01cc03b86c30d8a099a002d39b000a02bc014887722ca45ec1d9490f85f2530243bc87f121e0bfc03b86dd00e60054013887704ce4b843664edf8c5e4a7a65dc63522811bbe2e883c90ddd0016112800490ef18ccabf48738d0219563199168800b21dc32a8873277e54842e8892f015e02b4ab3864f000a24163188cba800b009c056820f015e02842498905000a3a2474d4cbb99760dfca854e91850a5302002c0771d2201e483f80730b2e16540024e919d22165c2ca905e9d2342842cc90609d13166476f4e7380ee01d4142916a90ef195443985d10d5e559cabd465590e639cc48788731ce6174443b8655120921de05680270aba1a6491f4655815a21ccab380af0caa009c10a957d0b3221da739c07300ee208c31982ff04c921ce00a802703f221ca4d5c21d1ce521de05680af0ca602b4013821500f23a4403b8e891d3616544d586250c5e21da744ce890c1a3a6aac3c1470339561605780ab0a41560e03b807505f60bcaac0c2f905e521ce039807704be17a4439557f8bd22692abecedf0b2e3a3aabdc0af015a19428d8c6312361089e1138294aaf300bc016828eaaef18c42c44e6ba7be25143df86631cd5280eabb8a030a022802abbc5050a123072abac02d094a4a7627f929d09f155ce50e8e59142d55c662b8505141d454694b93de94b317ac8a84a499492140452c55338bda54caab7c5050a02290a3e2c3030f8955b617d9421047250f2a10c031027e5082ab5c40b0a3a13e2ab4c23d051a04fc8b5556780ee01e49474e4f8bce393aab2c36f27bd55866c995611be5558e13a862296af2d5c5b25561878637baaafc11105852d5e1b78b56aabb07b468f555b8d16474c8a7527d80a649f41c64af183da2bc2686c4af1a19) (q (ReplayFast.packedGroup 6 0x2e1437b889f867e0bfc53d46f78d1e3da43f6875922461fd43c385ef113e228418392a30daa2c9414186f70542130410d83de93cf44345aa889f11422cdc0df82cb0a962d8cad48eff13cd56a618d831903c5569631a9308ab4715447d555a188e6152c0d9959b96c6279e28489e6a21b141c5b14ed99db244329a2c5fb26894e962fb892ea69b15cc9d2934cab3318f43208d6a9ae335bc31d8d70ab2b18c4207837d0889564e2ab86430b41535e0bb8175100152d663080eb143951d617e8139289d51c606e828e92b718f44ad93dea8c7189c310826f0ca51f663ec865e858f14fc163545980a20e329ffd57906b94da63208e59133a168293fc5dd24fd4d9e12281e4a6b719fc36d93e2a69b09f414a52e385fa04e497151af83da46bc40f531d85860b1413885b4a59f18b49fc52b98a0a271a10ac62b04294a7e14187e48ef71dec03f486d8a9e19844368622a4cf19143bec6771f390a9e15386c1257209d40cb929f0602065c13a81390efa0caa153c275032e4a7c15392d48d5b179c2f28cd0854f1ab49338275032e4a7c95c830108e213cc3d386dd252a1a74967867d054e0d0a945c3f509191ab60cb84710a424a5413a8197253e4ae4945806300c216b498e866f02721ab4195531da5721b74180834304ea065c94f928b032e09d427981390b4e0a9c19552d582720caa945d29500ca018c0cb827508e204e4195869d25154ae613a8197253e04e419352a582e6067294fc16b28225162933c19704ea11c48ab935300ea50449524fcb84fa3f2a124c55f0c8a18c410a93d303aa012c1298248a4c316c47c2525f86ba459291ecb3d06de2cfa90cc6dd27c5481631e949892470c24621452987a6248c29451db81961c728d2c16b009205a28b1c04f009605b28a4c62f1fcd3e5605f86f18092024a217c5cf0b9618e42e8842e83371bc40cd4f578a3e535a78cc62d28c50cbe0178247049a09bc1974f178ada191278ad30f0b193c4e23c865e82b30dbc0ac46bd89da1a6c35e4f118aba17e4a384f0f860605a22bad3a50ae93c3602781229e1706f49654f0988e6151a783c07908d24d9a782c6c30d960cea781c485088d0cf617c833c9e03531431145a58732169277fc6dd06024c7276cd58f079e3b6277ec635092138c62e985511c611bae03186ea9df718cc2c74dff8c7212fa6cbc5071821345e31e8f94977318ac12293c9254d1cce16d91e5045a1ccc0964a4981a2486246acbb90a0e2f0a3f4c62d0ce63e7498d813328ea14823d3c1970a411ca6317823d0c4d191620992a88493024405380c122f209222e1ca490a12141468b453d8182024229bc6352969103633c86710581102622781830e1d0abe13a9368840f0c0419f419b8a7a14da07cc04d29d5031614f865308d6189a051c07305fa022ca55409f881a003631692de8017081c00595950016081c06285c3013e3bea005c00b2b323c0cad08dff0fbe5712005c00b1bfe088410d800d1e02074c781400d840e029c7ab8dfe80173c24acc8f03014601b477e806f1e0a002c14c85c31df605fc1038dff001a570c0cd935b1dfe03e4902872902860d04204419b9bfe089478b864526fd028e14c85c31df605fc10380a71bfe016438791c70e6a1e048dd819b01463c2c11282211e2e3c049ff93771e1a164c224419b8b863bec0bf82071bfe016400695c326b63bfc92f951f1dfa56d40cd40a39bfe081c05180a1001a365c78382a9055e5714375c1d32691170ead6800d2b8656ac083432189a6136462a42d9876a4562127c45f0b8508c62989148840f575416c82731e32568c16c82731e32566c103923d1e19081e6ff820704622064ae242319bfe081c16c82731e3209ac78282711e12093c77f82211e023c1c08d8230840f0b641398f1904d63c1403782711e1202ec10386eb1e1e170c785834706411bae78c8f0500de0d2c190c59308b637fc02c82211e023c1c9a68f0b077a4b541ce8f130f02044c8e3817f1df50b660318dff00b2570c16c8f1123823c3c03886eb1e1a114c1a5822504423c5c7808f0726ee1c9c42182ad0b263c2477d817f238e1e041ce87e9076a0f1c78a8f132b6e0c82375c2d91e22018cae18461017a00a40028f170b6e0fac95d42d9ab520b64322c5b12b490b6616c820e8b870fc43d345b5a34a083a204c4090281112622683b724cd0b660e995b91e01093e03795bb0532018c02c800d2b8608941108f071e2e3c04ade81d30892093c2e1806705b23c2c02985b48b871124031800d006600ec78585b5a9d6235478784531e19093e37d824f0ed2102616a940a85b30ed41de95cd1e1a3c542db9290849f0034ae186fb0e021da439d9261033656cc77e423188b608c4782806f2baa3c4c1e3872710323c241568efb097a05fc94f4231a6fe575210ac55f0b1d08360ba81a0825f0d44ac940ff82ee4dba04fc09f1e2a116478684551e1e0d6422492b901ee047a04fc4492b86148407b8230801b458c786812f1dfa003422c845301fe3c52006d5d5001a3c542da8efb00b6027c135827104e63c147848f1900de05fc38c8793025e3bf48b18f0d09ea1024787409f9bfe16d477d80c70056083404f817f1e1200ac375420d801a3c540978efd00e203fe27a8f0e801b00acacc8f03041a09c4adf95991e06083413885b51df606048b18f0d0982) (ReplayFast.packedGroup 6 0x2d603080b50249087e10f8fba816b06ccadf406591c601940318013004202d448582bf0bfa17260fc8e76857f1f2401140b5816a2404032806300c2571473b87ef0fda079c8cd91230b9222a415f83071cb224422e4d14f110d02d605a806500c6512a05ac013004217e40fc806500c639da059c63b0cbd0196032891081633c6433b931a80cb008c47888e309d221acb09890b016a02cc03280610b92239c05885930c82194c88984c11fbd02c6342890111fa18e405848e791c61744585848511ce141c47548fd80ca018447e8fdd0982444247ec9010d4e1fd437988e300ca018c2fc88fd0cbe11cc1fb836326c2085c3e9c2211d2902c603180b11de6086c84b40b18a1a02cc058806500c6018431e86cf120e15942e7869d06521b468758fc48b9321acb09890b0d0a1a9c3f6912300ca018c7a586d1120218e42e485d10fa5584e47180b501660194031806122f6139c48086530d1a190447891131fbe425c26085992c264472435c8e3016a02cc032806111e2585c485917b2c2a240432984b9097621aab0bc8f1099e23aa3e9c6a100ca018c72d8f4b27ee18e448089070aca1f4c2e7561591e2238c05a80b322f6240432985dd0c821a3c03280612c26445c25e8fe2ac2717f459288fca96706d4a5956118cf65804a07c24505e940b6028902ca0ff08f499382f30cf20a140cb87fd260524de33e82ed281d1b963728eed126e443a372c6e520fe3b72b07c37f2aed18fe071944e88eb18fc23a865ea8b717f4a2d85fd0d6e19c42c655e9abd2197a979c56303a6162a573d2f315ce133c56d533389b229ca578c4230fa929d65788a749fd74ccc7f58d649caf01d472b560d8bd217fab05c38d071218c4a3e552fa82e31ac2668c5e8f53060426087a92a5d470e03691c2a3fb0bec1774bd58d122f52878c44b084611f48fe80809e6301bc03580711e6143ae87584c1097643a2875d0eb097a43c2b04c0bb016e1482b03c4b91f6d581633e9601894e5802b01c1b31e1d580625280309e0718d478155ff897a42f2afec55f2bf73094a3155f98f4651842c7535f8d0e4d7aafbc72908d64c0aafac04b03f1072e0e5822cabe714ccaf8c0a9014a14821f0c4c107c157be317856d0476188aaf6c531091940ce17d823d22bd20ee235883a92af01dc4ab480380da200a679c4bb24d50ba60c782e92065336605380bb2629324e6498cd906da33caaf5c0a501721252af4c41f0c1d484690886a2a20f0be4177509da20e427430690faa22b142c2838a2092c3437c4b090709477445428485071475579e5b884cf16cd56f630295bcabcb0c8ca0a89488c5302bc20b84fd09fe455c33b8628abc7147427e55e188b64b5a57ac6c315e935c6acc8d709f8712e425d8fc2abbf19d433c85c6abbb110c0b1843e9f9707b42f48fcaabb7104c00655d5a4be173aae7c23b0ada0792ae6c81706fe181aae3c68b28fd50c63319430ab8b1a1c2f086a4ab8717e4a3e55c186fe0852090c2d3024156fe009801f2b7d56ee0878548984b192496f46b1a9fe1ac2593d5bb0e712c2e03283fd11c527ae58589eb01d62e3a504cb27141203ac612524f80a6493aadbd5b713f556fe07a8122ab7b066c86c55bba37649aaadbd5b7143956e68bb9460ab6f0c244f655b58846112c39255b3963a479458655ad8bca1d42ad5ca4b0a0a34624f1c50113c54c7633c931cab53429c32d90acab4309f4ab8c1ed260d284eab885090a02284aacfc67905121ac2acdd4c50591281e5038496983f307c44c8a04ab2734842848a60ab1b563463f558f81ba565aac3c6790cea19ec9bd8e4b28f2171a5eac68b0d0a2f52abad18d0d2e2fb2aa8c1712b0d55363469592970b4b3c5c248bf82e222fa294c03b0a5154e60cb959eaa5f1164ae3507f878241faa74c40f2ae94f9618093e4a9b317b4a9c4f2b844a3caaa55c06f2a5d482e015920aa9470c04a8746f98ade1be20d2c56f0349515e2299456a6f3107c9bc54538dba5542785c48b1e151af616786bc9aaf1134ae742418ad209024bfc45f12fd1d0e2358742916b12e445a40298596355a00ac02900291c6e350871a9cfb1b6473e4f9582c23e52953c62b254d3c860358f20a83b0304aa653f985fa52aa905c01729b1007617f920a802b005400e471b8d0a1c6a9f5c6dd27d50f861f094e8875745641d58442a60302fc974429b817e0a6a8cac04f232949ae0bc941ca46b018403a818d225944360c79352902b19cc40a4ed99db2563c1e383bf07723b2a76cced9221a0f4c1e58ed6a21b43cc1ec8ec69db33b6487a500fa8a642f27b1c631090a0dfc21f4b8784e2084a5c2c1170c6a4fe25c0c56f0c012dde1848f6296db18d4176900f28292d8e0ea947896ab1a6478d941928fa2d1e1398842966f0ffc93583fc892f125c9808b7693231574a0c92350b891e9610481e4892f566c44f8b85092e2e0434c8991166d1bde0d984eb204d125e5c381b3113e2e1437b850d1e96201c3d2849708e6409c26484e716c62db48cc8b46892f1bdc2868b870d1a19042ee8496964b19041518f4a963354840834a7b8802121421f489f970e17c444f49e781ce528a44fc6f70a1a524c1838b370dba227c0dc959a9143190419246f78dee1b7459b46f796da2cdc4f38b19170e44345aa95a127d606fc2a585490dae120426484eb168e)))) (q (q (ReplayFast.packedGroup 6 0x3cba5d7c13905fa1a2c8f987ef03fa2aac5d78307118a0bcc2008229047a4bc461f4bafa3e61fb489183251cb221d431c8c3d119e30fa356c9770e661ab486387ef2336329c5a593a30a0e2b240738e11193125de4bb8b0f93de14245d34977975625dc5d38a85161e1d4428381e70f922e925d6c6390c8218f45d688cf175d2ffea858c9e971753645a04b7788321882585c303145b023c0b54a21aa662d2a4fec0e702523c3a3b0c6dd0372081a399c73318162ec466883090d22330c6528c970ece50f2399c9fd0e6628b46538ba71442551459f83090ec2052c8ff4a2d8e663f7c2f68733145a2dda4d0c6dd25f91cce4fe81431342329c64f8ba72a8a2cfc18491f30ec21d448ff939f29261fbc0be81eb019618f43b18732934327f45858b8b0bca26841418bff099e1a14257947f16812ffe184868527ae141c40087ef0a1a1d8c8f282db025208a427d8499253e154ca6c8b3d24ce125a5c5cb0b13fa2684a6c8b0e961727f44d08bab06123a5c65f8b0b2a163e3431c863d0a0e32447f54b0b97562d0c18491ff0ec230ec0738129060247e24d0cbb30d5a2d2c345828328fe039c2808507159232f44d08c9893fb30045c58b1f181a2c2c348827b0a1251fc54c85010a0e27f40738c0513422ffa64bc80b0da6396443a85070c72332466695db192d50f6184869123ca0b6c09482290a0e325c9338cb1199a126c43a8553253e2012516c50914592ddea1e94990d0a4f5c3f787ed0ec6448ca638ba706120b6c5bb88750452328465191150aca191464554c7a98e0c248d3863927ae1fb4891868516ee21d42848a291456576c49c54d59fbe327aa63c50913dd52666538509145d50f6600850913f932462b28f19192107a631e81e8a843201443a406380c6524a356c6ad1989431e35291f30d162eca516ca2d14413f7632386490179248e5c9892317dd323e7ee92de849b4dec12647b38f6e1ecca4c4c39aa7e02f250fca1f0a1614146474a25986611e461c4a1f944a140c50f50b18aa246ba79cd0c71e72108c20f8f349e7342c42148f38a18f3cec863842521653e6e7cd82211c7d505686d914e96f756b45bd849693330c0c4cc4b0b9616302aa02d57924bd4fe65a491b516894fa633b867b2ba928b651684cf14450026004961092af00244ab4e578012395a9f1c0092c094f660049600a32b00248ca4629801218a29e4c0092bc91ac600486b0a6bb0024acf510d801244325b6c00916d92ee60048bb89e2b002478a4f0780123c1a051c0090145470600491c081f3002407c534980124d224c2c00913090abe00482ae8f8b00243e25353801255b2997c00929a94c5e0049420a61f00249874e2b801238aa8f0c00923c14c16004943c8f9700243e552ef80124fe20d7c009035d4b4600494eaa547002495141e38012078a967c009298d11fe004847ea5330024a0a51b1801246c292cc0092791489600493d8a3eb00249a951cd80124bba8abc009260944b600492249efb00248ab40bd801202f27bcc009225900c600480309e9b3de47be84c11e993eae3e18faaa22707f43e150eba72e436e0f387c8a0ff1044a2c5025ab4a4b3c37c4fdf8a12289a7eed1590b9d3f1e2838c329273142449c47418aa21a4c3a04fc58a12288a7ddd2c109f91e46004808f263e517ca91879102d93da62848a2c9dcb08a49e54ee39802141c5ff4e9583da154413d91b31dc938c62b2950c93030c044c04dff8452188a697c6351fcd2c2e2f28c06936f09f44a284b328fd26860d9931e933318d4047826692ef17945d849518182124249cc507143d24ce17d907e925708f494c8728918b0bf446293d4923b24441758f9c922318b420986450c4a159494a4901a63653dc33b8900921732cc2678ca6920f11c4290490188261914a0284fc91e30dbc71848c1994a34bc66148b9801258044cc80309153002492c48a39682133c59f488d8c5a4f8a440c2291bfd21ee209862d263613f489f84a70281218e31786cc90af08e4047885706aa0d7c968485780120bf49fc803105d653f241bc00919964c6411c9600816b0aac806406584124c5a011cf690bde4d749dc4009801201941688023016a0022415c3bd20ed172613d80e728fd13762868ee2839b42fc836859d21b5004e36e83012399002600980091265018e28694528013018c009891d0012019436e888d0a1220dc4318301275622a2031c01309b9018610b8d7e804308042ee81cc8027004c011401f8c5e188a009c065003e0b2c00f80650dba018c009802100c220ac17f86cd0c661722415c063002600840f98e7680c3018c030866f0cd20b1200fc87b003e20ac42b88b91182220445181ed265d215e03283010dba1a04366863310ad007e0a1801f002603d4451c06509d24fa243dc4e910f61434032945311e121ee03284e927d206fc36e801f002603d4180887b0fde2014a928065136e47d48c9487b80ca13a49f48013003e03d418080e70dba466c48088a304f60a540f6887b27562682480c06527d2004c00f80f500ca0c0436e81bf0be224048fa94929203019436e81bf0dae25dc283895091fb0ef481240b589d602d2478c065003e004c07a93e891d70bf449c48e7889a0e6a471c7b92336555440f48a9aa6624aa443d0eb1f8d21ae13d95c68f930c0c047863504d10afe18186331f4d) (ReplayFast.packedGroup 6 0x561e0f68a6caaf32cac2838b2c9a2b562c7374a8d8a022a3266dccdb0a063452abac283163902ce9e68421016555be1de8eb6a2a334d42a991512adb079c1b193729777126c34485f10d521fbcab68507177555b62a98507034a1f94588827d171920de9db8836a9670bfca5954438d1255d298bc66f2b0d2c963468b24a3634b748d851878dba461a032c56900c924ae17d892aa41700b490552dd8ac24b728a0c2b52b1d1f2ea8487ca8f5b1b648a042a38bd20a8a0bec17d0f592d562fb8b54964b17a45924bb980ee2ee2959c1772565146e22c851aa0bf417c98b4fd588d2510a3a5c44d1fa9067e0bb819e8bc317843a554cd8c565332457c62f115d4d4eac19352a60b507c982537393324dcca9155558c62162aaa2c67327d152a62a9894509521bb2485c90b09aa136c6874d5ba952356aa9fcd210a0235425ebcbc50a022f5a4fccbc50a1227e2a86cc550a122842a85ca890a1226f231fc67d24aa18fa3aec75d10e953f61848874997b029465e54eb8a0e33825bacb750a022d82a68cb530a0e2d82a41c6c30d8a09828fbc4e91a25418611c81e49a271b748fb4bcd8dba06fc36b4bc39a262f345e14d1389b2134c5e04b17899e34fa52acb1709b22c4a51bca370a02142452a4a379a26141452249dfa906418451b49dda9a2277c28389dca9a314242858b4ca9935324523850714715326284850b19b5531e0df812696d313645b454879776142c4fc4d638c7a358a8f3c12701a604923fec18f0ff93e8633d867527fa577a5e6c4cf1799346668c84d923cd38061fe83ff074e0e3a675c13d19d613f433d908899d704f427f4cc198de140462c4a35946a330265fce011f4124b64968cbf19d5521681792fb07f533066608a42a9074184522547d94ca142469350cba90e520a67ccbbf0a0e2f2a5eccb970a0e2e525daccf90a0e348246acbb511a92f1e5ec8501178d2ed628185011769337e63b850118c1292e66f8a4b0a0e28f266fc5090a16337a714d0cb0a12141c50649f793da14245cb49f393ee2f0c28289f2946b14242838a349a230c244de41bd837a02f25d7c2f9175d27c64f88bb50a1627ca4f8c5090a0e27c2356d56f0d5a344270cce2904c1137635084dc8ddf1bbc70c8ec7079a3b5aa1ed4d11d620f2485e4929925220129fcc50d08e652ba9ebc5071679296e284850114b527de28489f6a75f4f6409d84fea607135426d8d08a5fb0c0c9d552dd86fa55da958d37f04c14a86025804f02dd06be0d7816ea4eb1574a0c83512721278e4f189df0a0a2d7249cc10301e224e289ec6dd227945d69ec84f8a1d7031425f4a339466143496e4991a8aa26441f7947d0d86515440b854d21d6152a4c8d47d0d86515440b854d0a920f8c4c850a1805e4282358c6330d61449605d83b2a14300b400d875f0c664282875c93d13210cb619692748ca3082c32850c7835a0472670c4d919c13c069bf8f00a14300142e89259261e16227f5cc1b09a630727efc0f12991346668c84d31a1d0c861908c63099e315a784d255024538a689282649c4319e48ba858a99af02a405c81c2946f141c51b4cc18a16335a65fc5071a2132f60d383010266469404a941099730c040b74cb7809a05ba64ec11b02220b1264ac31d063e02f2645c2c1058a0c749584c39894a129c20d8407880e13f25d6c521032213fa5b6c2612bea0992562d2b10249278e28489e294a73de461c433d86260cf2515c54d0a92147c7bc4a298596004a510c51d09f255ac42e8415082e41f250fc2092a0124e609b93ae925b140c2808cd691630c6c05e46adaade142452944ddac1a1372324c50d1e111376324892d14421ab439990c70fde1fd43dc81fd0de6137445889c30a1232e456248b1822e0694264889e89bb288432486ad0e664284458841329ee137446248b1993a227c17c813925fe004a456c939222a322a44fc97700c5192644f8a21218e1fb489187f50de61fbc0fe87b9125a1ccc35682f905aa22b432488b10c6a07a448aca2b0a12328a458c915192a142c51546498c5e2eb450f8649116228a490c8505196d287e3178a1f0dba45a465e88b0922b1a1431e93b3128a4e5c90288751ea2197c22781c9061a107c48a8e168c9308f499f862f05f2233c76f86470c924a849518411220e2db4ac04cbd847a0be446782630c720c9418390332b020cfc025829a975b1fbc3dc8e331c1d22c611e82f90cde19ac17795f726060c54329489f9442431c3f787b9125a1ccc356889f11622eb265cc685192f18f44a293970cbe3d440238e20992332e42818c94975b32748758cb90a02328a458c7330d5a2884496889f1162327411e899903ce1d449fc489f85f206e436e898f175a54cc44f4bada7260be4317823d24321f34337866b05de57dc9514ac38c7a3c4a458cedf158522b616a88ad11622eb41928e5b1c52197a496d60d12592ebe9519304958718bc11e88cf0f9a3242496ca210e661ab45618b43218e2eac13d868528fe192c3f691230fea1bcc342892d198218f443a94850cbe0c1c2928761196924b6496862f047a1f345d78cbf119e32463238649254602f40989580975f1fb48918f4b0a1a332a510ca21198925de18387608d5b25dc3569499175e1794a6a4bafa3e61fbc8cd8a0b1652226461a46ad9876179461d86ad12ee2ebc3994c058f72)) (q (ReplayFast.packedGroup 6 0x3332377c6ef105516ce2d9925e86bb16cc1ae482b90563a4a609d3cf272d20ae74683b71d1d1bbe37783cf078641d2377c82b2101002e01b803500151b9637786e48c1b3a7c769860d1d912f661e783bd1fa52f167738ea70c1a3be25e0ce1528692eee2318548976f445c884860d213d29ee53d8bb707b60f347554bb79d6e0f3c85c4ba1a87a2e823ecc63d0fb12dce8078b7328d23ac25d0ceb721a60f0c8614a8b951642d25b9cef5076e3aaa588c0bb23ad2b361e7901495173acc1de90be94f7434c75883d521651ec63d886a494ab271c2858aca949b04e417e93d52bc64f648ab91a4943b304c2858a0493ef00b40a049e993d214245b349f5943a142463049ef8f7207f49ef8acd1ea126de68485091499251614294e9259d177e34485de8fcb1f249e5945f0a6e0754a568984802300443f28ba0905318f45b993f68fcb00444fb87e514aa00442f88829128a004454149458366023c98f830302d6039c07880f3270a4c3c5ea86a50fde466c4a289b7162a47bc09c8b90936f133c24d86f506c63bec0f390011619251658991ef02722e3a414c01117b11f963f2801117391f9600885f10fca2a2c3f787b9287e4e5a3f2c7e5002217c44db88290d122f0428489f4905300442f88a550fca26dc31a85530d4a251489b87ef0fda0d8c023919b03fa577c28484b306da0d9ca5489d7105247bc4f7828114f6228a4dbcbd5189107a631a81e88fcb295400885f10fca2a2c3f787b927be27c45e28507095a2eec5db47e58aa627c40d98303178a141c5888bb70d12126c35289b70fde1fd45c687e5027209e417a816b19f209640f44a558022335452a8a8d13e60c0c04789052b2a336c676c1f103de53ec0184cdb8f9227ca52aca5500222a365468a8894ab335400885f119b62f5ca998a5499b71aa43f781fd0f7227cc5eb85531cfe55b49ef4cd580222352545c6a50d122a2a569cad30a0e2b82669c9d101d62b82638ccdb0a0e31c22e4c9d10a122b82008c0110b922ae2639c07700e609922e4c5c900222864345849704f617c48fd947e98e3140467645c980221a2c2f88c7118e606cc66985c9263d334e0088c4f0a0e3172638c0112919315e0f3955a98931a943f781fd0f722ffa60dc3631e052ffe2a989452ada4e5a5b9d3f90cbd2da62869494969f2d3426c8b4e96bf2d7c622850318ad2d7e280850718912bbe57284cf15dd2d6e69084cf1a79228e97a945d25e1135645184db09aa2d6a567cc0109aa306a508ccd319a920c62748f6506fe3d8c24283208f1b1a8430347759d5e3ae43068e9c8e9b2d9c2838b588ab7449c53945598a06303a269cb6916b6134c5ae4475a6062ffa0f5c9e50a122d7a090c507159d008ea288b72802307ac01185f10d161a943f7919b0eea1a8434586a50fde466c3fa87c1024231c4a0b855d002238a42848e5d165a4e8c81081e718c60df4a5a8e6f060e4d4ca3740118d161a943f7919b0fea1f040908c71282e1bcc0fe8a0b142220cc4188a0f13b2141c24d8d4b08ea15642ad93a301da03a400886e70e9a1e342018a1d0c7a184c9cf920698e33d947144121824231c444c948e9a2b18f49dc477594da12864e08899155d0c867eb83f683d7008c2f8868b0d4a1fbc3dc919b064207ac250929716591286a0b923086432ccc50a889918b107ae1da868b0d4a1fbc4a2832103d612cc59641eb8d16251435287ef0f724e5c02381fd25ea154c3f6875904f607ac7d187e52a1a38a4a5480cf094210743ba4321a09a567a090d27f142d008e2f883211f8e008c0d9868b0242505c35187ef211a4544a128d15157945463b181b32c064c7c094850718a650948f28bf0a11b1a2c35187ef2336039c07993a3167639bca1483090a1a29b441b8b1c8243008c34586a102421a9407387ef0fea466c3e093a30a0e2cac7b28c71a4fe2cd2011c68b18e2423455781b3263e3114a0b8c3518c218f4011508d8d16039c5969417211931c634586a118e204827e3d1b30be20c840d991510d42048434594170d461fbc3dc8fc7263e563a7e3d60127c23f1a8a8c0e722a14a5e9f08b28a2a31a2c2f886a50fde466c8a893a315622ccc267849b0aa60694aba87e4a2a31a2c8cd81fd27462ccc5979579099e45428d9c5f1064246cc34586a102424a5c558929f09aa137294fc68b23661a8409092970d461fbc3dc958ea52f06cc98f9417252e4f7462c4121836613a4090933902d2059c36286d70a9215340ca8e09002e041a8d9c68b18e3039ca448b2c98c718c4a3694ee95670c24737432186421a8463184ef18e2315c559850718921a84181808f236605b499c94daa367039c7348b3098e3140419085f10d161a8c3f7919b29e22cb48a781e70f922aba631d29f0be21a2c19086a30fda53cc62b8c630936141c6248f6518e2155c8d98b30a9e74a7c2f8868b06421a8c3fa87c129e614047b2948fa4fe316a94fd48f253d580662c95e58a0e312a9eecc4527ba30d294fc5f10d160c8435187ef03fa1ee462b8c6318de141c24d855327be4e5c624929f06c6079c5fb93730349523e19094f30be2330434586a30fde07f48a8948e8b93172424b4bc5978a577ea998b12aaeb09ecaba55d583da453aae3c60721b156fe1fa8608ab5b303c23c8c1cab3f27642848b2ca4631a2c35187ef0f7248c2ac7cab5272e) (q (ReplayFast.packedGroup 6 0x157c41c869d2ace00a409381bb1fba1884a6f8e31082e459241cc69d050a0c4c6f088390cfa16c427b862093fb28c44e2c991138a13243158681227a085440b89fd0bf256e4a6349fd8d42181c1f891f690d318ac43449c58c561a048b48991042a205c4e283f31f45271631589c505f2264440b83370d42181c34e8d4b1c6216c473b49c58c561a048a1499185960cda32ac3f31f010cde19b865511a92206114935e90ef2a444c78a948f9717e44c84655866e19543e5801106021b740dc85f119f2263c5de47cb866e235432a86a115951a7e44082da875b1a84303829f19ee0fcc779822120b10cde34f85f10caa2a1c4e2833700221a841d681b10d161a943f787632912039c78781290f96479467847cb8d4a1fb489187f50de631c467893f70c7a197cad685251b2d0eb631994a306064eac43b8139075a3f84a24902d27b21f2a19bca870caa0c0c9d589c50d3e1a8440b8e4315a61b7c66385f10d160c0c9d586a50fde1d8c19b8d1909b247fc4fe91e495a7085454388171c86271435091830fa50cde19b8e76938b18cc34086a122d227140084a87a8f619548fd92070d3e1a2c2f886a50fde466c3b1801103720c049d180e702d204a45438ad30a0e427c57252078d0219548fd8011022e44f408b81b9060204e4a9691a51206004c2629186a3f71a8432a947b159718ac340913d13891a7e32a869f00222b2c5b390ca875b482c9cd81391dee3bec1c1837b24b220dc9a992990472065c18a83ac96cf18cc340913c9597432c34f86550be200440dc86dd092e0c04538850713e3263c5b3469f8d3e1a844e2c2d3102e390c73b469f8c561954340913d219519564f8869f14621b7432a89c50a164eb456549c58caa1a7c51886dd0d02271c17f93a88cab28c42f8868b0d4a1fbc8cd89dd0d3e226434085070caa271284fc6dd037e263a52aca550a12427a8ebc5f928a93e8e81f82211d651a7e00888170d420854714837d0abe3e8c72e95670d02104c78c8645047600c49ec84ff01c24f8c2d3869ea39f104c78c872928c611c405c8fba9d3b45dca24838927b23a7288cc78d102d3e8e0088215102e157c35091cf05a6390c714837d070a3c642d6911906463e8c10c51198abe559c340929927c60a2c88c51cf802218ac2af91a91c5146ce4e18a85113229ba8d4c4131e32518cad384652bb9460e1f984ee99cb11cc8d446f59cb633dc37a850709363dfc67251518dea141c24d8ce8a24f08ec4574a2b810602247ee8a2aa2371b340b781b30dbd2f4e40b936717a5446640b8e4326cd2a1e5438ad723ca2a6a875c55f102e18ac1f987d326fe3c0410290ea8433086481b4a018a162802889c9df14961784a64510988fe111a882d30f27c543f677b929d028202e420d4e7ba39e072a198c3311cf5438e2b28c8ea13f271c28389c48f671ecc9cb508d86fa318a840c5e91a3d41e65408aa32b462a826a5cd4b0c1141d62fc8d4aa09b4f34889927e9f57175c2a986111f5540c67bc854ca03719dc3105019ab9a08525e9d2590c0d1a5e34b8bd30d262f9234bc6950d2e350280bc62b0422390c97943e183020f8280ac107023d26a620989a8a01f078c2214a679a521424533500b890e51627ccc3850b1d33768c18b36835b1b142748f990359230666e88c096ef1b142a583f50a910cbe454832f006128ae684807711522ddc01841ad817a06b45154ffb8aa216827f5c47128c5296e52d95aa984f197c4f7c47313dd0c86190843e89b33fac26784d9184d3f4e2858c0e97ef2fdc2808bf2983b141c60e4b9b973631da7a9c2290252499a47ecf5320360f3c47e4fc98a1a3f1e31c80b086533d5c05e418f85de0ca4177818f05e93e8eadb85091e053e6627486c52a813e061f8854c9d5f3e647c08eae9f33438475d83c721c93e26a658ec29f030f4c1dc8ebc9ef7159461293630c4d3d865ca830917e1335e66b8f609eef402c2224eeba76e4f6427d4ee99cc63ba480a4ea58272356e252841909fd354e05d8ffa979f33dc2808bcf1aa6356a67bccf70c7a3baa208c56b065f0cbc2084b9998da2e641848bf499ef3a946954cdd99ba33dc68f4f03a8de3182753cea71a51351631692a91a8a188267bc36906da33da66ec36b06da337277ac6d90d753bc62db8b729dd30ef480b4acd959a398a757cec1077a43a2311c5b10c453a9e1b78d009aa719046a94247848e3a0a74ec4192539104620892a89ac718ec6b14adf95be13ea70ac25f04d218bcae547758eea4f1266dcfb9214e0a7483543d788c612421e8ce9d19b60f741e883d71d952f06a6e8e1528d62f02747cea71d1e0ef41e790e69d4f438c75d83c321c13a7e88d8f7b077a3e02716cf991c593a7666d8e9d07a60f2c7764e9d9da20f6487f4e9b805a0e3266dccdb1d360f341e78ef09d373ba41ea91189d1f3af41db8ebe9d1345649b28e069c87403493084be97b33a247454a8b9f922f6483c8e428b2f3e2454545958b2a165c2cc90c48b2b419c2ca90729893312474785951d353a4e10a92d1251d3a2683383c320d53a0e06286229a9745642d78e069a8b09bc1234d098c46189403c88a899b7441487e83db1d9933569a7833e8fa71f4c10b821b1d051f4e3e990309893165c744435da2160d74aec4acd959a40620fdc58503f51dd610d877490573ddc6a28d29099a) (ReplayFast.packedGroup 6 0x41f241bcb870c02422a37ac1ed2ab515f65dd89dc856f17c415b43ad8a0e34aa15bcb53056e01545da42b7938a54cc15b805512590ade8f987ef0f72271441b82b70dea0eb42838bbc875b53640f6939718410ade58b81b90dba0adc17f80550dea15f428383ac86534e4c51083288deb0adc37a8b16906f0adc58b93930372509409c80f3296620dc3b0851d25452ef6a6c81ed272e30525ddc0552a6628d258bcb1716a754cc4e24b1780aa28d256bd1e92a592b3e3458bca938b27143a64a8785960cf253ad0890a41271602a86a1261a432c15b89dd03721b7417f898f092e1bd651491a30c5e0bfc009876104ae098413691e906564bfcaa345df8c7a57a22bec98f19e90eb64c78d1c866f2d4c1b78b60863f19049dc42b780aa04860909533056b29cc2838a708243048456e42b1aa662772119ca7503da4cca0decb871355015602a855d17763bec31995c3056a0cdc34081bd046609a40268a8704c10aa656784cf29490796607850913fd06f65dd82b50d4206f436f92fd146106f60f28055177618ccae1855d1df651248bb938f066e0ac433d81bd1eae0c0c5158268837b1a7433d91771d3a518494e804d082e097c11b861d191e0aa415b90c7037a0472158c2b500aa15745dd8efb0c66570c19b869d0d024af4026826904670c0c71441e580aa15745dd8efb0c66570c19b869d0d020a1417d92bd009a09a20edc0a926824fa2072d2d122e901564e282b501ca0c0c35080550dbe4eaa072d47b00ab27142be83030c66177c0ed8337270a039402a82b1066e27142ef857d06064e140d984c907060eb44e2857d06064e142ef837b066e0e0c96782b1036618cc264831f1fbe4ac492c81e50466147428f950f017915f615a81db056213242ef89c5066e17c40d9857d0a1a52bc2a486c30dea163c33b856120fa13e237ac1b307060c7c7ef8cb68afb1c6c35287ed224615f4630850715ad15f672d8f4b27ee2c5c67b431f836652bc2a483f11eb10ac60ed89c5066e0c7c5dd863306060ac49c78055a5623bec2b186710cf20c0c3198055261e040c5de4055811203cc02a42b18bbe0e0c4e28bbb06060cdc0d9938509d20ac4a9883ad9fbe4c3a158c337138a076c2ef8bbb07060dec1819385259e13a40d983630c6617c4340857d07e23f7ca5792590a1a4ac40f283ad0dea039cb01811f024e13cc158937a996f19dca84930e97770ad4568caaf0a0e2ab237ac6f522a10c7e2ef81db138a0ad419b85f1002a0c7c072c2fd036603945688efb261e03cc5dd4ad18c660a141c19259261e4ac483040e585fa0a1409a80f1020644bc072431f802a0bf414288eb02724b8c183831f063a0bd400c8f7928ea039c27494af15ea14347408ea106c6454463045df8bbe18cc3508fe1138a1a842ef8303036618cc5e986072a0d177e15a81db155e141c56b8ad10c82311c62785df18652f4e0798cb697770bf4787816f026a02249874aa3977615320edc9c50366157c10a9567102e18ac15a83370be21c6c5e986a509921fb489181db22320fc432a837b07061f1c7ef86c50062449c577850d1cb63d2c31c94d10c4213d4a2780e723fe2a8a0edc4c90d42271410a9567066e331c56c837b07063f7c018855f042a559c315828503b52f4e3508337042a205c875860683b72f4c0ed8204977b2ef41644cbd81d6282a5ded4e704c1271615a8e288e270c0416587128f4b082416442b5866e2ef418989c50c661e941658301056a09847258e76977b0cdc4c987a4938b0cdc3d28a29056a17c457389c48f9719dc98e47a59462164419b87a50d3a06fc3e545918b220cdc3508bbd145213425dec6a10b2213443508337056a16445de84c9059627f40df86cb024a4b4c0818ef72bf2531a5dec2f913fa1342569c2cb0362533a4f8c9f1092d2b2e92a95f8932313fc7de84fa8f4b0ad48894591856a0cdc34085910aba1e9418089910c6609841348efb01122a1e34e944907120d541a8907b1c9651e42e749918f4a0c043508a871fc21b0c4c88712950f164415a87a5066e1574340899103621a7419c8a8726fa01349a0838906aa0d44a9a4a87a2ee5124180869d02de504407995192a2601d496893d905660d4427c95050b9d1e965188337150e16442ae858f2b720cdc4c881bf10720cdc08e82b91ced093614387a484971a741a6824b2276093405d93e8938b264c1838c711cde33c23c6c31329cd16464c886a10b2213bc2f895c68b230cdc54389c50f1a16424e2c33714520cdc4e28a878d9627f616589a0938b0ad48bb86810d42450c17c86072a0e162c996801b21f920e60df82cb06710ad619b82b513fa13240d882cb024a4a2473b42b590720bfc10a82b5102e18acae183f304c24dfc3e9483993fa085415a837b0706205c31595c307e627142af9567066e32f45438839070649649ec813715bd2a1e17c8313264a091482f48398fa63814102c2051d050ad640b83370d42264441c8607056a18aca5182ff042a559c13488db1c0e3f740d38a40856b0cdc40b86a11072181c34e8991042a56e419b82ff0c561a041349301009a0ce495e82b5023920e640b86a1042a27148c18acb066e205c4c886a10c0e08548bb94490d0218ac40b855f1072264c543917d01e63a4a565c991042a271419b86a12b72446410a881723062a1e340862b102e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8cc02180110c5a1a842b781b309d215ac051889f0bca377440749018086240411986a10ade208c24286090bca52ea411c1e9008600441198901036615349d885470d8a04cc41149018466010c350856f09d218242f282d303ea41041108eb6913f18b4221844720fe05ba042c62d08861884954808512ad21de09a82f4906f0a748df48238c5a104c28e851f0886021405e95fb0cee22a409b8f9c8efb3fac31042338bca07a4119877d106e208c352477d83d208cc04786a100860b4c008856f0146436420993d30a6e0fbc27740a3811e107430480a3076a3cf49048eb2846708cc3be48378d162f0a411c7ef2336134ca0a8bc28efb010c0f480110c3e0cb4250946f0a022e6a30fc2fd10f619dc43b456b8236046498f44d9a95a22e2208c5cf07da171a021c5e500850cde31e88750fb227bc4024329a2ca49ec236885c846715bc5e184d30466556a021c1e9036207a419480430ade069698f93cb0f92075497340a387e60fd4a2f4043808606c40f44043808606949ab80a3060e4e1c196d4a715f1028e0d2804303d24d5c35083290602028c19687ef23e65002196c56f0f7208cc9cb40a38aa61aa473f80a30c7a5272051c7ef0f724f7c1b187f50de607f47a8865f080211cc21f86c3067d010e0f481b1008615bc0fa83290c5a07a435083370cd61594051832d106d0cde0f483010652069443b8042865f07d44d54043834a0ca40f488230086069c3be83368087208c19481e90602010c2b68133065e03c409b8168826703cc579404390460ca420881e90ade1364021856b16220cac09944d9834a346426994d909b1010e0218823065210442b781f503d20c0478c86450c8e40342b58fdd0266064419c92ff0fa515ae209862d010a32e49e9900b0885010e0d2943b0d4a1fd43e087ef0ec60ca4316856f08263c6432294630c7211c4114846509fa45e4094836300864be483c40a3860219e4a60856d0ad6028c97791310ada15ac33c862d220e028c30f844490f7104c9ea487788263c64a7b8ceb120d1df633b862d08264c6c7ce81570b7a110a19bc1e9036a069c194862d08263c643228d451fba255c8f0801928c621ec27e93f527a104ce31684131e3204cc7ee94628267104c09984fc8087010c5ba41a583d20ca4350856f034a0cdc240c1b9011e50440c88635272613d49e5876104da403a19bc1b9263e1b7442e9453090a182465d81191bb9069619481e90ade06942649187090a137426d889f15c906960f481b90dba0c0419b86a90fde466c3b1877d034a12048f5883f10ee0c24a4e477d866e07a419486a10dba0c04919856f03ea2f3430481ed1b890cde0f481b90dba0ca4180856f16360cdc24b89f114b21df219bcb1b0d461fd437981e90dba0ca43168337227e29ac480876094d71b74316917f06561d82240caa514d62aa2195c197065609b413a9350866f07a436e83290c5a45fc0dc830110ba4fac23984850902197c31c876126a2188488693c102d50ca615b81e706520cdc5ea9136866f198433291d486530adc0f38b1b0d4a1fbc3dc8579226e154c24b87f50de646d45c4856f100207a41808337065206c45a7856f06de2d7478986392bde4a840fc43298c5e0c040dc91a3254219b40fc81d504821f341944b89856e079c3a88b88994300bc7674c258f9a4a8a5c4d0cb056e328415b856f03d206e418092a103f207549c981e710022c6c35291b51a6a1fbc24b87b90c5e468caf785790f9a19b419b8f571fb920fe8f789e7107d275e0f3830710da15ca400c1f5056d1df65e684dc8943469c7e4880083d317940f4877d13ae567c34581e90d4a1fbc8cd80112ab6079c12b84a093af07a43be89d70022542c71987508efb1df437a877d03d22e8c5c489ed23fe03ac5cb477d83d20ac458d86a50fde1d8c612801116762c74ad98cb702521df2612c1e916190e36046838c83d317940f44b618aca18b44958381082653a4612800d0c8a08ec018891d1fba11fc99149d793ae142458941e9aa6607a2429c635276245a4337866b19e907a64f491f316c2214c17f87f503d20ac25b0cb61152354cc24b48539b2e2d848f987ed22461fd437987ef03fa1ee43428e3105aa2a442a993970c7a4ecc43a94970cbe060c0e4844f1c2e3cbc4294a9196c247cc3f7919b092e57545484e31a3e61fb489186850a122b8453594fd2a1529ae8f987ef0f723cbc5354d9796c247cc3f787b90ade0b8c9cb89d0870302341c093d29a9718e4467492b88261ca44958677120133d611e897b2bee4cfc9514b6196c247cc3f7919b13e657544f14b61856218b45b091690cd61b7417f913319e12d861588b610aca33d46a585092a1632dc54e4d4b856226f465b89be99eb18b490c866d19e33c6498d8639297132de8f987ef0ec64e7c16d863904524d425b0d1f30fde0ac43b1919b19e232dc284950b16c24e8c0a591e515392d865b08e97164133c631692190cd646a265bc56f137a26ec171955a9943079c3a84bbb85162eea451c4011145323e2b2932e981f0dac6504bcb9e9612e47134bbd8bae568a5ddc56d26cd247600b891c8f230c0c3c84a218c562882126c569049906be9d081ae923b02ac9d7485780ee215a45cd3b71171240648e890096a705e48e14b17876a54ba510c0bb2bf918a6054862893ef0a1c9ae49c593ee) (ReplayFast.packedGroup 6 0x309a511cf651f1d265e2c28386910f16c413993768da3221c368492589ce39f42428cdc921f134427795bc881b31d453e41bb836a02f2014d32504860a144878313059600a4492840d067206ec20b80bc924b0b2c1898f04881b0c4c17c9325048a0a144928e6d05961034a4d877d09f1249e57e81ed14f924962b2869d264a090c142890f1bc204f4493841709ee02f433e86c11249249e18982cb1e0a0c4c1658285121e378409e92df1fba06ec19c492583762a1a490c6a1211a0152421c19723e91fe636c93b4867b1a649f942cd8d361b6c166833d232d143e28783308d731a6435c433186622d02292c1e7056d0cc65608c3706621b6c2928cab25fa210a198c843196632c41988cad132e1fb489187f50de619042ec8325060e30dc6ae87611951149661b81ed0ade32cc1988cad1716071c3018201125e2ea2198c921180630dc5a0833119561fe40f685e90db619fc5608cb30a4a18e48a495a5195e323460984211ca9248661b8b41066232ac3fc81ed0bd22b0413e9307229232ba3fccb8b0663249c2e885f719620cc43ee87f119350cc629286391446249c2e885f719622d043fc8f010b621a7414c855d0b262494490865f196644ac72d8183089e1c5c8e383410f020c3c1d091eb03ce0cc23fcc7570ff2326e8f98cb2924f2d04511869d0aba1a044938cb3158218cca9894ff0b12079c0f88c9b191a34649f14c9b9446107464d8cb1274a30da64dca230d3a1a042f8921318060a1495e4c578d3a157496e9577070a4e447b3960a94472b045d48c570bee32c4a9287ef2336288c0f3914f1681288e5d48c570bee32c4a9287ef233601545a08c9b11321f245114c578c662ea42ae85252a621624a7f81e716821d74658869928ce49d23aec5f12ab51496560875d1962149462b85f1119e300c5a08f1503ce484c6594f158eba32c429285651e32015262bcb8b0ebb14945609149186d16ee317953d201a438a2c8d55500a9149661b8caf168216ec56085251752164499e8caa8b232ea43ae8cb11682315c2c887c910873f1464d475d8c66157436d86991e3617dc7b88f550d6e171c42180bb25d5149661b8b41196618f43ae8cab0d024e943198cb123e6396c3fa86f30cbe14948b48ca88ebb07b479787b30f7e08a43ab932523d6300a2ddcc37195e2d0449385d10be217a46588cab0cfe1b6c9de82cd0d32157478d86b71752171c659827b03fe40343ae83070612300c17c9581220e16ec7d080bb22ca4bac9d5801b0ebe3c523aec6910eba0a825c5ccb3196232ac2f684dd0c120a648f987f50de62e2c31c86410c7a32b465785650d3a17148ac92df0c5e2b025c5c5f1124a24841928e5b0cbe060c227871706822e2c18747a58cf619cc3d24fe1969647ac6064fdf83e207bc018400b8016019a7e4c1d728e13f0e33e915b01c226127c0c05f00e2114c8e34b81876e1c243bc8781068e11241ba859317013ddeac38ab49ee317dca984f6f80860042675c07300f2110a5e0c3d125762f02042c0850c3d2f6e31691cf235121ee99386790e51021617e862d082621eca7b8ceb0cda19dc8a2808497932f6c2808bc89eb34a3c51093629ceb18c473a4f4b8dba4c4279bd40522c9168e2eb85510b45382679a918b078909760258e092a4e09748a24f018b5e4d92102d37f040a3c0279ac44b083e48da77bc77307893b1639087110982116491f822a910f3f0c4434e799cf241141108ec49cf3088c1128e789deb403412f4ef3a9f2501a74dc0171d353b3e34d8ef49c1b3cdc70683bd1e693a7e02c805f1d5938967b88e25077a3dba74ed06708b241ba4dac0770ee226d235cc5f70d713a5e8f183f89d2708e41264e818c8e12fa73fc08f2b2939b69bf94e305dd2b6ea7f803103e246c2520c2ff14820ce43c6831915b5158e319856303de163a721c68d26d138ce2868d329c63104ca6643afa5223f5c1d7835b09f138b67eb910b225210fa70bc6310abe46a268fc5091a3d24a649486d29b2f18ac89e431f8bb60c7a6aed3db0a4a3d2a6acc55f1d053516209929c9973103c65c4d358abe3c62694c1d31e01188e2b28e050c4533865308ce116fd34661be8385259d33d63208d6699c303ac6904cb9894a53842de84f8996f0d8c9e94c939a5214046ac4c7595c603ac4e94c2783da29ba56dc087017929ae0f68a78939729ac56d85091395303e0f68496979707b42ad4bc39eee12325c4ce9f1c591e36132826903aa1e325bcc6c30d960d0a5bacd5d0a0234b25a6c36d16992dbe62f850118e92d9628e90932bc52d760d9808f0a6e52bc27a816a8e83126c3a0433d850a0c4caaf833c969f0a144bd4b1ba2b20eac2224b1196f22dbc5b24af99a0a0dbc6964af38ade324c1b78c0e92af4c6c78c86451f3a57c40c88956955335742818d0494233384508453d882645e49e98d45003214f2535c501257129662098d4493e33f749a849ef8c7a125a26cc23b09b1241e40e87a29203539c72582c0913f0db41b58c44904718f46134105820a431a2b5c7c3100a2f2a2a1d5092ad602f2119c1b3248906968cd8763107d028e02180110c5a07a4350856f0466028c181856b090a18242f293bf0a8606922b5c4130a6d022e0458e6c8147010c1198823090a505c02181e9120215ac350856f05a6028c2f890d88ad707a4480808f0606)) (q (ReplayFast.packedGroup 6 0x19c42b6861b269226622e1c08f27a60b7420986351e3257bc31286770cf219ac338823726923852011c08b04920b34196819b0ab2008ca9f804316e9008e2ac808b0046010c5e4869119261d4c46b83090b8604a48f28767101621d23a9c2490272170e12482cd065a022c18081b11459156e783912d0a6d008e0458249059a0cb40cd855920122f5c2f8855901160924166832d033640240d8931f01ce21ac011432d8ab20b3404582490ea60a742e1855b151a010c8c7832d06121d742f8938726ad1d7669a8639100d156e04582cb0ab6022c1248559065a1d4c2f891f30fde1d8c8cd82cd053a170c18081b1107e0c1c19c45598ab20b3404586db0cfe0924180925d231e2e142e1898126ae17a42ad827d17964c1a2acc2cd1a5e022a166c08b28f60b3446a824906021d7436d93ab125a452463885e910110b3612483010eba1b6c9d5892d229231c4166892f0ab21744ad090ca8ebb33bc2f888570fde466c3ae8559219614948f5475d849225d402188d5125a01540f3875d2195215e67786a50d521a2450894eb0a06341a429c16d04523f62045c08b16bd04c609c823d0261022e0458b6f011653d44298249011e215c4d781e70ea2134c3549135120926be3e48248920b15e465b8b7a90af092442b8cef052a17a480448d798461404615485784922d7c14a85e519811d4e571850115ed022e04594f485bb04dc2538f9c853b187c08b408b8cfe09241818b5f052a4e6c04581391c22241434d82850f920bd4650881d22c6215c8ca408b85ba09245af939b011e18d414a830302861f240f38ca1103a1d4c018808b2542014c0618bc327a6548c1da86970802235c14e8bd7178e17a460948d7979e4d141678bc70c7a337a14ec2cf05391d4e1248b5f135e1f2216ec24916be1f2414c82492736241446b8b9b052a0c0c650881d17ee272c018916302520b743b287531982575459849cb849226be0ea93ca920b0a541818139145a1f247798ca122c64a6246bccdf17ee1a44280885305323c0c124808f0c6a2cb42f48fcb066e0d8c9e98c5c90a7092414a8cc090134cf486547cd8ac653fc2fe94488d5b07bc0f891048ab3156460e8c108ab314042ac446f8b8e172c237922889b318bc181826904c6022426c46978f922d8c9e545c3953a140454f42498f9a092435681e90d2e170a403c69106121b4c402876305b63d4c8f242499462284c12485c31a5e272a124ca3114b6092431c863d1a6a295a124ca310c62296c3e689f310a60c24501880728ca14341248a570be2235c4f1955b23e6079c3f7858f03fa19dc2ae8809146d235e5188a5b0f9a27cc429830914060c1c1be838526a6272a124d0870492157c3228245070a22e2429c7cd13e6296c3488a31100e464c43a86d30a1a3f1c52b48078f9a27cc40387f18fe25492404ca331e7d1756124855f0c8a08ec2ea838527b11f3634b85c30f9a202442986ac8f9b1a5c2e188d70f9a1ab246bc69d0d2e28c434089051eca15744e58e5d128a4f8c2b181ef041253fc8c184d10fa5214e52d8a31146e178452b881f8abe2f6a404c6970b861f36a9989e28d2f272c5188d2f142512560f685e9260d11ee34c86b688ef13348cc42958f9211dc98f8303145a035403a808f052911de0d989051cfe1f24047830319d90a7675c87e71e85066e0d8808f0f92066c98f8303145a035414ad5951fbd066e03c80a1015e4e4c29b952306fe1252098c93319950076641881f0d2e2c0c00e8295186208d417f813905e5007634b829518622c0c17f819b053e007405280b90262069c3b08d55145a33f424984790539007600e89af08ee3de48fb401d8d2e0a546188b031992007405c81310ec256046aa95eb047a11ec327829d96060a5461886970262560411e8c03223e501c33d8be51ae24244877829d1fb6065498c401d8d2e0a546188b03003a35ac0cdc62f12f608f433c8e82803b35bc58184770372066c00e931e88ef1a5c14a8c310a6a04e433d8ade8337332467e847716060bfc36e93ab1ac2066c579895a8d2f0a546188b0318062f941838315062e35bc34886971ac21a0431988531ad6566443a8805101207f437988d714c644f46aa87cd04523984a4b854f16823f3c6644b41880226bc23f8cfd1e26174490586b08f9b0a546188b030c6626bc3e680bd17062d0433d813922d52e0e2348cca96830a549ea8c3088ff11fc29b48d796822c0a429c633047a356234bc29518620c5458188530c5e08f4741866b0d2e44f45c5469796060bfc34b48539ade300c5f28691060e2e0c6b58875180a201234bc85314c50a566928b03052a18cc34082ff22862ea214acd25170635bc61b869716060bfc6018be50d220c2446b8767052a4794073812923f1235e40586d30daa141c31c850d016233f214acd6118062f94141875703da0a5234bcd61180635ac6928b8318ea1a5c2a988d70f6e3cba63ac49b1a8130de2848a62984f1a046cb4c0398061b745c5cb8b1aa9300e389881e975314046aa4b8b8a0234925a0c2ff10a714148a18d54903f298c2848d24803b214c6b580e70dba007497e8d60803b2e0c2a981ed170606e436e801d103e2f943df827b227100762b79439269a0074618485383721b74180931117063584581808f10a65044618812903da25dc8c84ac1885a0e1a543cc0f27c2) (q (ReplayFast.packedGroup 6 0xe2e835833b8cba41c2195c15120d641bc23c80a5014e02a40a8906b0a56401c8e68f271d1600d402c852720da113c15387d50e121e043a38e770e4a14446ab83a120ca164c2c283f30c05020683780811e4e0cac19d906886573a2c195815120d6113c153838b08fa1e5c38387d487173a2c0a8906b054e02a420e84290eba419482e83530836182c3c9838b0e911e4e1a9933b205638d43a3478d82123e923aec41d085220ec1a9906488ff0a9c1c5c6ff26150206040906720de0544835838b08fe186e32d907288ff41bc83480bf200e05dc745815120d611fc3f5453781fe1bea1c5c0bf200e05dc02f815120d6113c153838b0df61c0c37f87110f3656bc29b847d0cb641741a2841d107641ca1c5c0bf200e05dc02f815120d6113c1538dc9071611f432e865b083a41c4839875d20ba56bc30d87810a6d1d7641d87e30b5a380a30dce8b054e001c033453782a241ac32d90731d161f5c23fc5932b4d0e2e05f847e81030544835906f01023c9c05f8e8b08fe196c32e838b20e641c4834812f1e6a419223fce8b200e054483582a707bb01643cc87950dfe4acc000806687170544835865b0cba41ccaeb907081033a2c01a82a702a241ac3a3930b0dfa1c1c040865b085241cc097906486773a2c01a815120d60a9c878432d80b23a2a153c15120d602a41da82a720da0f2c1df906524e6419a153c15120d602a4153833b20e20f34196433b854e0ed4780832b865641ca196d2eb20c90cae0a8865b20d50a9e0a88bd8845f161493e41518182030c79390071d1601ac01a8059065a41cc0a8822100ce40ac1da822f0e8e0a9c83393c708fe16143838ac120d2114c8d542a7865a41cc74580c11e4e05443a3803500ce0ed47804151865a41cc74580c3200e030479380a9014e1bec37e86ff0ee61c1c0a883b5045e0a9c837832b270241941ea90710b5e0e2c4b4864f068a41a4305842508aa1012195c3b51d16016401a806b20ce4f1c74e83c92b6256bc838906320ba0cec8158e1b24a210740a1814722ee4db47f442a79d160a9c83680350a620cac83383c920e24a2c20e808086570a9c83683b5127a419478083d520e10a9e1e983dd078e4194838812f20cd08be0bb861f20de41b41e983c7045e41920a8c6fd0e0e1bec3a2832d20e63a2c0608f27006a030c8038dc9065605440bb817502e205cc83790631fd23e9415392d32b3a13d416a905d010241a49a38425205614dc832422f9122419a0a8c32b20da1bf438386fb0e220cb48398e8b01823c9c01a80c3200e186c1179067241210740a8875d07e2419445a906f0ea601f23aec6fd0e0e1bfc7458059290a187482e95af28463a743a9c147090f13d47f4415181823c9c74592090e021cec0619007083a12342918151033908be195915906b21bf438386fb0e8a0cb48398e8b0186401c0608f27014a0fac24394851076182c82e94230286051c1178fe905aa479c0a0470d87d6512a30dd0690e1a186c833470d865641b437d8711065a41cc745805901823c9c03580c3200e114c45993212b6212e42c99063252a41ba30dd0690dfa1c1c19690731d1603047938747025e4b6c832432b8c3641a43a9832a8c37030479380c3200e0cb4839861f0e1a3d74ae4861a8ea7030c8038e8b0df6016407f470d8e021cec37e8707029a4a14188461f82ee05d4837953920c5186e83387010e760cb48398e8b00b2030c80380c11e4e186c2298e9d20d213d495a8fe88c371bec03595b120c654e483784579d8a04347d2432d9d1603047938035065a115c9e3806708ae419c22d875320de3a2c02c80c11e4e01ac06190070df6186c38781711fd1115e30f906d065a41940608f2701520fa48b29159068a41a422b842508061e4c38692da8ea7030c803817701823c9c745845d0c3e41b4196906500b2387c37f822520e20fd434b93c722b24b648344697a6163a2a30fc32d20ca3a2c02c80c11e4e00d403580c3200e0f4c03386fb0c3e41bc22e81770e1d187e0608f270186401c19690651d1600d41e980670dfa1c1c30d8fe9028e01f230dc6fd0e0e0cb48328e8b01823c9c01a80810b8710942acc4f520d10cb6745805901823c9c01a806b0186401c6e4938120ce116c196906d078e019c37d95b10e1e418c0bb817102e641bc7f48fa51cee14de06d80c3014a02844069141057a4d24279915a865b4e04833845b1d1601640608f2700d60fbc19691ab0e0e39dc23fc0350e8e0cee040841d132d0cb6061900702ee0cae83785312be10b36979946684931cd429781a08337113423e87990f021bfcae8408b9b4a1b32011c32b0492008c04582cd065a066c36082cb011e18d4180878d0675066e19582490046022c4ba82cd065a0b2c0cd86770cf219c43e4915b12024f2a0cdc24901160cb41668635011e008c165939b12ea0cac34b819b0ab214dc05d80b9081611fc4878b1b0d3a461229bc24901160cb4166802305960cac9cd863503622902195c2490046022c4ba82cd065a023c0cd830105ba4f4c9cd85c30a6e186c322832b0f9114de336866b12ad0cae11d8ee080470b3419686350492022c18080230826187c29b939b0b8611943a9866d0d8219ac98d93fb2bf60cac3e24753882614dc180861f2736170c232808f27a60b7431a861b0c8a518c11d87e90f920a3c9a4461b8cf2) (ReplayFast.packedGroup 6 0x34683583db20e2493ca1340418046050c291807b0082419474584d3200e0344835815d076a170c5ec86c306a20eaca89415da6160e8c380906f0e762042068c0d11fd20574745804120ca008c6e483d720da0fbc4078437070e16042c3908a87af050c9c09067078e1f9a068c4d3200e3a2c01a804120ca01ec01181430a460004094955102d61ce439b86c50dfe46ec383930b00fe0ed420e85c301a20f5c2a440d1804614c4a89906f021a0d447d2906701a208aa2e1c54d0a9624f45ec44d3808241940a1802302aa3fa43c6817909a614e429f906f20da33cc391872f2835134e745805900d641ac26990710b8614a4226844b20ce41a41f391588b8741ac74587050df64d649859069076a45645ec452982f21c3a269c17907b64c2c37d872d2835010601184d320da14a47d2804106c6050c29180011d164ab4835853f200e4a9439c87370dfe1c1c985921b00fe4f1c838841d0ab311848f8452989a6043483644d389a63e942948e8b0a5f3fa4011852307a64c2c380873b2aa20424803452982860554803852f20ce0ee42ac842520d23a2c29485b389ea41ba2acc04125563a2a297c155200e01d402081430046148c000852f00fe1c1438587730e76067404e817702ea41bc831846d09ea44347be9069278a1eba297c4250a5e41a2269c0410286008c29184d3097641bc2ac8155200e4a9439b87070b8601fa2accfe901a205e40208143085601fc382872d0259134e020814309a61c2c03f842520d214bc7f48179149114be0a184f502aa41bc80385291d15134e0a180230a46458439d926b254a3fa40aa900688ff134c588447981a6553a1d8c4231e4d03ee38887210736003c07d4249800201cc98986f1083a10cc8348071089611f43cc87970dfe1e2c033942d000e40ac2028253278a3df4124906287474c2c37e87010e0e1cec9ac95510ab10ce6000841d08521bc4793432b9d16547437d8773078a41a42349201299614820a8c4630b7a4804a6541479d1610e4793842d20d205441e4907108a60d2c0a392770745051e7458035083a01443bf870700fe050c0a38e471fd10ba6371829f20e50a9ea8e87030f363cd4137d15920d10836a8e841f0692511437e41e1878e12f40a8d2412615050625e8330817f09bc82e40a58cae41ca040c1111f4900260bb852b089e48e4a5540018012000433d84fb0102050c0a8906b001241bc2278001014a0384174814120c60bb40c1905d03c23c9c05f8e8b200e52ac295923883c30004040814305d2418c004906f03063a2c0a8906b001241bc22780010cf219d433d8dc900b200d4ada87251cee41a42148fc320c902060408f271d160a9c3f3419f88523d3c940408182a241ac004906f089e000415380bf1d16401c02c852b010245048318339033e1cd423c8409259623e2040c15120d6002483780bf200e14ac74582a701523e9495287390e6a1bfc762951b2896419c32d9065256e16bc839400980020a9c040900703f607848328e8b007625c41958f270102401c0048fe9028a3d7400080d7041a553a004c1e120ca0a9c0a88e8b2a361bec3b9906b09ea0022195c1e120ca0a9c0a880811d16546c37d8773200e41ac3a98008841b050c0f090650002020480381fb054e3a2c01d897083c3078474541fb82ea05cc83191411f49078604081e1024a0204803893d20ce11fc02680011cee512c0eb934a83c30164040900700020a9c0a8906b014a450406e810720c60a1c0f08f5d024e00dc49e806720ce1bec226847f01f241a403895b083c3000405280dd020e0a1c8a090630102401c0a8906b021a4fc4836906900e2112c0a8824920d502060409065014202a405380a5239a3c9c74580010cea19ec153815120d6372498586fb0e8a16cc20e842320d20d4c27a94811fd2182c3f381491eba035c0288031232a0784815933b20b9020605280a701524734793815120d610a430b4009878a41a2000c15120d6186c0a8906b0c9e419c226832b1e4e0ec4832804d03f641b474580bf200e02041538dc9041a019c000874704920024831424980b205d4ad88248841b0544835832b1e4e0ec4832804d03f641b405f90070a5e02046e487010e7619748388009041a418a004c0a9014a02843d3926d2a0a15342d386c50dba498c27980088c9f0ec4832815120d602a41a8861da2ca18661f3833a876307ec8368e8b06563c9c05f900702a241ac2978081054e0d8c1d8951b0e061e6c32d8f3520e641a41ac9159252616bc1ff432b8656185e74585b3854e4822288c44b20d10cae20e851083f707ec793832b20ce3a2c2d9815120d61134153930b006a1bf438187070f3601fc282847c8b6710740fd8f270a230544835842920ca020421190691f7a13c40538dc90cba196c83890730c321d742d38617018911fe7938e8b02a241ac22682a708fe1ce43cc851108fa554421185598ab23fa2288c1510a5a41aa0fdc32b01023a2c1d89065009a39dc112907107e6265c04381fa88f30c1cad8833911c90ec605f90071d1605448359067089a017c15380a9014e00ec96b80670b261bec37f87730cb641cc94a864f20c6182c0ba95af26f2417430e9068865702040a8906b1b9202a419d83ed0b664a42040c15120d602a46e4906f0102149c836832b20ce11e41f68f01076255142d4447982a2)))) (q (q (ReplayFast.packedGroup 6 0x34206bc0091eba3fa40a48e8b0002419495691db20d641b422f80d38a7e124a068c0091eba0524a1140bf9d1602fc833845f00123d7400080d10df61c0439d80d3028605347938093283a1fdc00d84f5278e106c8378ec51f4a06349699339238208f417d927081a7117c00084930a4614c40ce817720dd03460048f5d006e117c0008067076a124205fc0091eba3fa4065814502e202fc39b872f025902fe74580091eba3fa40b8814508be00040ce8523091e0ed445f407b86223c9a024c04920d60d4403d93750c3501ee30c906a80b74564028c3ed0715012602090650a4641ac7458e09028e41a2020d06520d6148c745951d054e1c0c1ff879b1e6a41a47eb85af0c3500b6093800980820144832802d1f4a034c004906b06723a2c0b2805a801301240168fa501a60144832800920da3a2c1e980be809301ec83384610092459402087fa80931bf439e807b20ce014483280090082008c00083b5090a0fac74586f120e21afc01d8f2700920d141ac83a720d210948b78374809301ec83383eb20e200140168fa501a63724024867b0cea4654845404980f6419c74580010082008c24286f11e4e0fac838800500b21c0439d86ff0df611840168fa50a46042480395511fd24b4c068906f009203fc27b906881a34ce4949869d191501260168fa5004648d402092d30002002403d906707d604248038e8b090a1bc4793806b00b241bc2a484f902ee1b1436e9485238e090c22e927105de1ff4839402d80f6419c6e48049005a035c06c80d120d6512c23083eb0fe50346745804900f6419c02890651b92034422885b920e501260289065001241b402483d31d15012607b804900120492024c05120ca0104011804920de14e483583391d160594ac48f26809301247f4800920da33cc8b087011d1602fe020930b00b7553c793404980b60144832800920da04bc83784bb03020504745804920d6113c068404980824b1474582d500f6419c00084611cae03d401185230092013c793902b00d64c2c37d8d1b0e8a11749a380bf20e5050600480f7024904be07b800909ea41a4092805120ca008c291853901ab41ac7048e8a80f7010403d8f2701aa11e47d240d581aa008c004906d00a241941dc8393097a0cc424283f680f70354004906d00a241941dc8023028241ac242812f01aa008c0a0906b090a014403d800920da41941dc815d1d1641a422284530c5a4b5c2c982e881ab0024836805120ca0ee402080010de23c9c06a9069084a3a2c985819b8df61dcca2b40d5800201043788f27028241ac1c9800920da008c291815d1f4a12f406a8e9d0a72401c2438b272aa10576004906d00a241941dc8e8b26161bec38888b520de13d429740d580820024836805120ca0ee40118523097a4a6c3c191610eee49ac2718fe90afa03543d1414180a2419422680d11d1504be0a08fa480a304bc833800920da3a2c1e3800902ba41ac7458041283a3c9c097906700a241b498586fb0e4203d406980d51f4a3fa425e926a82bb04bc833800920da010400083bf02ba1e6437f819b20d2092434b8f26849310cc378415d825e419c137800920da0efc226847300a2010401185231d160574124847d1e4e41a420e930b2a260e3c38083fd0e761ddc2c2857d09c612e425e906f1f4a13d40848fe92aa2401a137c00920da0efc226835320d2066c3cc8e8b0493008c291815d076211f20cdc00920da0efc02080230a461e0437f88b3097212f48378fa51d160424985900704923c9a097ce8b025e4e04835412f825e3c9c1a88165084641a4233861c82cb002483683d9241104be004906d0082000498986f1283a10cc20e906b20d2112c74583d902ba1e643cb86ff0f1650b4033902b000e094c202944b025e1dd20aec041283a41ac00086f1001241b4011852307b20572086c3e7288241c2004c10d001205840b2906500a20d448b395130c622c6a0b2c0231d16148c0b2906b0a7e14c4803906f02ee066c83481a102ee016412dd36f0e69066e086816122b105960b0810d1d160344225826e80133a2c0049426828f13a48ac40098046000402086f1262618d47458dc904a6096c0b2927920ba203c837854120d60024803410d8002008c0208e8b0a46419c0b0810d20d62f6422680d120ca051c20e819b08fa164c3cc86ff28964c2ca168f2720564c4c21e858504b63e9c30241658a6649e20a3c0d120ca0104011852300024ba4a898f2706a64c2c83487030846574a086c16120ce008c020853f0a62401c837816520ca04342758fa50982051cadc4165804614c48378e8b20ce0ef401d806708ae1bea0b0c4e90045034602080230a460ce4a8e9223246d0106011852302860104793816102b6401c7f4817101a241940b2906b033a097639c86ff2a3a3a2a0b2c0d120ca01047938161200e056c7f4817102ca008c0a1852300023724745803b033a1ce437f8067076a0f4c9e3906d08c2124421d880e81a301047938161200e056c7f481710286008c06893811d16148c0ce873b284e45b421c8dc904a6097482e8e9d295503460208f2702c2401c0ad8fe902e201b40a180230a4641ac068906700be11343cf40d19d1601047938161200e056c7f481710046148c0a1819d0e721bfc0b2800101a250b4815914d1f4e512c1f392ae82bb1074219851108f9) (ReplayFast.packedGroup 6 0x1ec80340459f4a0104835841d001641a48338453005a401c0048f5d283a055c7f481791d1600dc022906d00f70fbc95f4045878e12f403380fb0df5010620e800b20d200b48038423083e3c9c832804d05363fa423980091eba002c834906708a6017c0388e8b17b200dc03385290df500b6196802d008241ac295800b20d211540bb807100123d740a7879e808300b40bb800b20d200247ae807b20ca011402080a5076a0fa4745906700ce1bfc7c040bf88763bf448140a580123d7403d9065008a002c834802d08aa05dc28680711d1601648e386ff00ce13e49e384a524f50106836800b20d201c403d9065005a11540bb8040812f118491d407ba702419c0059069012e3a2c02c83b500f600b422a817700e21e7c8d585230f16515c20e848c812f3a2c0059069005a00247ae8059006e14dc0334081806e019c8ee819c80f700247ae8143029a507479340419d1601641e991ad2a3500b6020819900590106837804100f62f648378081000208c203dd06f010200247ae8001012e3a2c01b80670dfa1c1c05284630a62123c20e843900f502960048f5d20de3a2c01b80670df6002c834804120ce114c02f8071014a3e940b9870e814b41bc04b80a51e4e0134039808106620104833800b20d2114c1a580091eba3a2c01b80670df61c441ce869300be132403880011b9202fc0b881fb02ea3fa483180db26723df415e907306ae166c01881c50dc203340678667094502fe005906908a6017c038870e814b00247ae814d01dd025e00590690082419c229834b0102419405280970dfa546c74540978f16002c8348001012e41ac231848f083a100a04bc78b0789020604b8080814b419400590690a4614c406a4097876a002c834804120ce0d2c229805f00e200247ae800107e63a2c838803700ce001437d8711073a16547be95b120c5020600590690082419c229805f00e2419404083f51d1641c496b921b0b2a1bec30f870e81034194005906920d6016e7458049aa3a3bdc37d404180020104835804907da0cea024c00100820124236916506b6002c5d6404188da14c4910400b80123d74020805b200e0204793814d01de57240408f2700b6401c0048f5d029a03bc0059065008a010405f841d1d164f1c9554081810210c4835805b200e0344837852b089e107404b80a481a3034c833805b200e00247ae915909ea0ed406840d380b6401c040843120d600247ae80d31fd201b40b88145089a017c296879e81a713d4040843120d6002c83283b7089a016c803841d20de14ac052c47d07ba3a2a040c0a5010241ac02d900700123d7404b84f501a33fa445f8e8a814b016c803808120d600247ae906f02ee14ac270800b04ba419204bc00b20ca0ed41db915920cd020602d90070082572405f405b8082000404b8f2700b6117c21880d280b70104835808100b6419a040c0410102113402080a500164194745951d0df61c8437f8059045641bc27a8fe900da05e48e340a580123d740648080812f002c04b83b522b24f1a04bc00900163d7404b8fe902923a2c83280452556107406b409780d601040048f5d02223e9406484f520de060404b80a520ce3a7440940a5ab92010204bc04102223e9427a906f00123d74064800b20ca41ac04b906722b20fb4a254097876e1134049c22b09821cac3c2929a801701040048f5d01263c9c0849067012e03bc0a68149200e3fa47458bd900161bec0888fa51d8a16ca04bc0410212117c1f780fe81270d4c219804d071e024c02088db07e60fbc835907108d60292049c04111b60fcc000843326fa53fc07c804d01260d4c20d94ad026e062a020c12700123d740688f2720da025c20e8431086641ac8328e8b2a3a1bf439e837320ce0104195409780123d740a08fe901a23c9c836800102ca41940c680970286476c745418d80123d740b29065008a05047f480d11e4e41b4000818d0036012ca408e8b2056182c1e988bf200e3c1c11b905d039208b43a486ff00cd06360b2906500123d740a08fe901960344793906d0002024c0a1871d1d15062e18184f1001237247878863031614ec56f416588d205040688f27001200046e4937d1f7a4ba41818f0f10c6062c29d8520828f14e42494127828e41ba068d06d1d16049c83383c7261603440a0c401028216ca093c401028241bc74582d9024d05768a5906e828f10040a0d06d20d200247ae8e8b006e01640a0906b07b2149c22780670df61c0438187110f121ddc3cd847d083a051c83284b1116a137c833902f054e3f5c30583ff0b2616bc8398faf0a2a01244ae870e828f41b40a0906b0a4e3a2c1ec844f00123d7401b80670e061e6c23e841d0df61c8445e8fa50e021ddc02c88031fd2036c0a38387289245644c2906700aa12e427141479d1641b483583d900123d7401b80670df61eac3888527089e186483383fd0972174447383a10a32145c1a781831c8505068368e8b0002117c0a08493083a10c42168f2720ca0f4c90441419d1600040a0824f28950506291906d00123d7401b906507a612c403386fb0e021c443bb88b509ca419c1ac95d90be241c2097d24100cd03bea258e8b01de39dc3f3924f17b103be8359065255a3a2a007c00f01dd049e98584f501a303447f4410987ca456207fc42d017e0b1c80340d9830246e2068c6fd0e0e)) (q (ReplayFast.packedGroup 6 0x133c01185f102a2292c69586a50fde09bc690953313d109be0fe8f631eca10049e6947c82a304fc26780230be20f1413783d7146a18f41ee824302a2396c3fa89df09721f042ab8e2687bb00444398a5482a3157434085f10d3a396c28693b702a200ac00b828927c50f5e267826f076a0f5c1ee89631486257c11643dd876a3d944b28a4505be08b21ebc5f10c86155c34482431cb61fd425c91b684df0ed42f88d1d299225ac4b68a47083a3d941378d22878b04fc54882430fea1bcc3f781fd0f721a2426783b50be2325a09fc3b50be204fc4db83b1078a293c2848d0a878b50ac51f895912aa08b21d8ca510a12343a09fc4c9004604fc1d89113277618cc52a43b1890a18c4190cf65064105460a885f9222505460a8855d222504fe264837f0afa532452585850afe18f409f8151107a142c4a041518d62295209fc37f0afa16142538991027e04ec2f88e5b0a1a3eec0a8902f07f90eae2f2801c8747327466b8ef08743414c758438b8abe007cad38e1886eb4e2424b4373a5ba32821adc30310c50d5e14a85d4845b17c48f9863d0fea14141928e5b0a161bcc116865e86ab0c24a23435397323abc198434f8d8609a21a4c66d2a890786ab381e0819702140654345a2f62492166d26105990cee40c8ef48673179432f42bd8ce20af2196d0a119410cae0149170862f15a450f43118aba3dc20bcc17928350bbe015891c813f191c04f42e98c5e28aa16cc6cb0c7d0b1e3409104857b19ac3e540e5a76e039215dc6d9054f13aca908f890a910a76168801284df47cc3fa86f30c820c947bf93db0a0a08b212ec25d046209bc587429b9f4e008a137c295150909765d28507174d090e2f891f28463090c5d5823119860926a908022846333143428243175617c435287ef0d4230ec5a18231180e47fc073864b060206c416581a5060e3bfc5694231848608c45d54243993e090c286829909ba330c2848a27049226b465a42498a1e3312121d4d5008a32d414c8243060e30ec26e8cc305a23bfa121c045196a30ec0dc8301168633148c9880523360694603928d284908c614294d50a6a0c4c61d422d8306113c8a3422b84520432106c37b277507ee10b807a83c3034412b41c98abe19140ea8e312806483c9e941c5a5ba2b6a0cec5ed0de9066e6c98def077a37920cccf691949063617f8862831717dc23d4187a2f6008a0b2c0290085057e5de89b128ed057680687df04c105464e292c0829f4a8c64a8010829b27ac14b4147910620ba0a0d4ed0b1504f682182211d7104de18b942e825f086c75441278b2a2582086cc952499042690e899d2a9903fea4e8afe81f735d46be8deb1b1d03e615d85b481df15946ff40d99fba233a05fc16b234a030405f40d7832e4b5206ac6a120320152069d5c100a903462af872903de07c4ab484190061033e17c8235062a0bca066c6810c6248646f09325062604fc09e8235019a4d4c1be8cb8819b18c400d8385011a397456d91090aba181a065c6310d020a5414e913d00220a148c088ea814b18f44be409785ca13f2049c303011e214c4cc407b8d0e1ec42d0405b97ce18ec5f54051916e3ae2024c3e7225101067bb8ab500822aec3a88a6c808b148c01140419576179455a40378bd2297a016c17b2b5d002e99793fc8013002477c822120b5002611282231d0d00060008041001204348324009805a41b400083b500123d7474580370082002c83484b1041a1c34835402d800201041f48050800300b4803805b20d6000403d815c8003016c8358049008a4194745802d200e00041e9922720d901ee0048f5d1d16534c005906908aa01ec02290650692057c37d407b80b641ac0208001012d016e0059069008a016c8324049808a41947458041001641a4230804920d50116020835126ea01049c0861b20d5010601690070082419c7458045078e0444836404580123d74022800b20d2419c4598785009b1c0ca694045805a401c020818720ce024c83684b920de029403d9067012641b40169007009a3a2c1e3800b20d200247ae803700ce1bec3b9804520ca032c7939301083a515a065d067001641a42119456814b419c049906d097241bc026802d200e002c83484530a4614e483583bf1d1600b4803800b20d200247ae80371c12019c83287030f3611f420e842326023c9a049c02d200e0444020404d805a401c02081111d16050c016900720ce41b425c906f014a06cc01690070082061c04985bd1e4e41ac026804520c90296833906d097241bc745802d200e06cc833906d078e00b48038041030e029402080df00123d7401b8143005a401c0c3800b20d2419c1a5805f00e2024c793807302ae16f47f4906b0196011403390650df60d5437081c5006102960a1802d200e05440778adf02ae3c9a049c02d200e01040c385bd01dd0106833800b20d200247ae8e8b006e0104097804100123d747d280c9001641a4833845300e20ed45ec809301b241ba049c02d2296401a020ce8b00823e94833802d200e13048378093076a452c5ec409380123d7401b800b20d2419c0cd806680f716f4835404580160124834404180123d747d280c9001641a48338453005a401c000841d008241ac0229065278e024c8378463028d01167d2804120d6107483380451e4e3a2c005906900f60784836407b805a) (q (ReplayFast.packedGroup 6 0xa14976938d23be1bac0f98e25217600cc0258e0d00fe044401e800f097d00f62db8e0d0b6e2dcc712859705aa0a640a98ee9023a00f415c8705214a1da4a0541538d3a0cac1428152822316dc2d890bb16e6165c34e832b050a0b5414c845b077a0b0c08884bf05723ed49728ee902a714fc08b83a2801f003c03fceab1d5a0d1c259842b02a61dec1bb400f858642bc259842b02a601fc384871f0ef2003c1bb42c3850a0b5414c845b077a044415c82eb1f6a2d4c1c8411180d2165c74f82990586428c088951f1dd1123e34e832b1575120634e832b155511e65378fe124262a62233c4bf0c11117634e95010ca217121c8cff71fea0ef4728438ba17255bc861436b82a218021accfab092d0c4e91e836b16990b8635c86c3203d0b7e2758022854f0bf47d3426d8436089484a4243816e041a0fbc35906c2173a0dbce991dba167477c416584da01dc9128ac481b309540fb409b9cea0152049c69b2915020662c8c61164a316a038c23d0aca036424091bc80df175c841406d81ce024a035c5650c8901a60358069272a01ac3428689130d01a604080690fde026c038806b00861fb4891876302ca22ec4cf89a70d1601b446c823d048601bc183903308f2023c4c58503128d01be3698e59036d01b6036806f05c1090e423850912c506de31c953d05bd06a611e892b0715059604d815790e6008a038c2ff00d6010c0fe807100de184c4d393ab0dba266c2818953052a1414427409b80d6010c3f7876310e2216404d805510aa21944c1850910b6032c410409b8fde466c0f3914f10a901a63f781fd010201a497a8763013605944ba87ef00d207f497a806b0be21d8c0ab81a90ec6260c46880230ec6260c03591a30cda19ac4708cf10a0e232a0d4c7ef0ec607f403492f502ae01ac2f888930046468c336866b114e33c4283888e82cb0204034845d2a6601aa0abc4971306237204dc06b10f2059442d898310a901a63f781a9013601a442a87ef0136125c066c869004501a63f781a90d02055c17c8029122e21e40349143132901a6014806b0d4201a428180cd1295055e3b1898311ba18ac3b1898302ae1a04153409b8ec6026c453898311c20c4c4bc850911d6213a0d4c7631136260c46c8029133e026c4d340818102217a04dc06b00e201bc7268242810306a4035807100de06dc3f787ed03fa448c4898613121202045a7830724a6396404d4081836e1fbc3b18080836f01ac2f886a50d1223ca0d4c85f115601ac00881a911fe1fc43b281e1010106a603588ab0d1600440f485e50d4a1fbc3b18131010101ae0358467106614244764157905a1424468409b9a960b7a035c06b08ce2432035c06b004502064638983111101ae33f8143013601b4038806f0a461b64251830319763e9c035825903523fbc0ad81571eda404c0db848f076a020475141a9a10a19fc36c8cbb205e0c0c7d3825900da01bc90581a909ea147c58c8f931fda01bc036839122f6139c14f8ff11fe612f467b8507127d0e469e086f683531b64842867f197606a40ab839109a506a636c85490a96139c9e0406b80d63c842568f3080d701ac03881a906063e9c12a8f2500d601c41108e1283530c0c8428fa704aa01b403584ad02d63c740d48e4b042e3c7a1c8d07d094a13ea0dbc6d9072106a60db81a90db208d478391c109a70e442a244ad89ea26b21c8c4e70721128e233885e891f1b640ab902715462542243c18b1569119e0a884668723421433f82bf19760e4448f896d12c624ec97a836b0bce1ed21c8c07100de141c48c89470722252a233c97308ce14244264481abee11ea233c87d0046119c4d991a30cda25cc283894d09024c6a23dc62f047a3092233c8a508ce0c1c038806f08f6268c97a87d10ece260c46f83131372230c3488e6088f721f45b3802288f3468c337897a88cf1d84011445d904a142444944578b625312225c56f08671a840204431863222c2212c07700f202b4057939c880b1a443ec4403a42a09a21f6c031253254da1ebc05307ed0f468c694431a910f160e995f486ff13047e642d1a5460bc20a8c2d102a10cc688f881b170e47f2190c30900410a9e89e802284df173489483d0840f2e1c103425f84d22b5c12f41518db6008c0df82a6827f0c841e280230d4204fc137882a827f1324011813f078a06cc0a8890b090a1b5c3628b5d15dd0c861e284c90046136c2678331090a0f5c318837f06410f5e1eb84cf0046132409f85f116b634e48f987f50fda1bcc891882887af1324011813f078a133c26d8331090a17c41eb82330d8a2d7457643d7895e12b4a158e6b2bcd0f162f883c507ae0fb428384cf19ce50ac67143ed8992008c09f85f107ae47cc3f691230fea1bcc1f68829092d0fb62648023027e17c41eb91f30fda448c3fa86f3078a20a4a998d1c87af0f145ad95332bcd0f16011813f036617c402a81e7078a579caad8cf907ae0f74267868923a652da1eecd0f0a0e33a21ebc2fd02720a140b582f504a645ca1e2c05503ce008c09f81b30be247cc3f7919b02a2125c14b91eb01ce12bca128c2082a3008c09f85f123e61fb489187f50de6054431e8b6927ed09be5e68c5c827f1a8409f882b027e054601184c90be2242c342815100221b7468981bf08e638cc2a44151921618f492983071072505a09fc13f0d12) (ReplayFast.packedGroup 6 0x26c08281470c6215740f3858f1a320e14340802302a6052c4e39169141d054e01186310d022a748b48bf282971a740e087ef0ec6466c8f7814b25f208a412693e2828f079c9c78866820b14240828851028d041600781c10fde466c08291ef0be218c43fa86f3028e559c4258d1719d5051e04d81e7020a18c42ae858f070a1a0468c800f03821fbc34e876327c60824126822925060c1ca7287d2820b142401189bf10e627ea04dc00f03821fbc8cd91eb0d3a157404d81b5052209e4340810503de0a5c0a393e2820b026c2ae81b5001e1a040e087ef233647ac34e81fd05220a5c3328279028e4f8c10495cf049a281c11494971411026e00781c10fde466c8f58291052e09e404d81470c6215742c78385004e315c15486810d3a4f8c33e8209049a092c83a8413141210bc895850d060e13f496987a48137003c0e087ef233647ac01382970522199462b86310aba1fd437981fd0be2161429e8a071412513431e84731c8a183a013c0270aba026c00585f91eca003c34e8105050a0b2c976815303e245cc09c8e2883e31a04a668bb92241054e007855d0136002c7b2810505960bf4714410583821fbc8cd81e7059647ac5f9850717e1009e00781c10fde466c2ae809b03ce47ac7b280271ce62102013c6330aba083404d81ef036a1a049ec932e801f008c2ae869d0be21a840138307045a17e426a810500aa160c15a907502a6082c155800f0c45054e0f88105804e08b42fc84d5060e1a0434e85f10c6204140a9829522d20acc24b8e6f13d10ace2ae907522562cea0a9c027060e08b42fc84d5020a157434e85f102a641d4105d12b14fd041601382ab041618c411685f909aa1a84183855d0d3a17c4082800f0c46054e24b8e6f14fd041615582b90c621a0414a916902a604141608122845b009c2ae86810d3a17c42c8822d09aa0acc3188c5706e60a548b4939102a6082c15c82ab21b20414160c11d064e150498442b3804e08b426a83070be20acc15ac4971cde1d32159c55d0d021a7431592a7028249d415992bc845b009c183855d0d3a17c47b2800b0556171c31c83250e99009e01382b5004e07c64399578804f3d9426a81f1052a15740da86810d3a27a41168945004e4f8a116c8950a12209a013d3430d3a07043f691230fea1bcc2f8802704121e941ab82c1092e5134a1494e5021e19220f8c6310d0229cc28489bb227a29b20e0c5f1272a1a248f98b710be247cc9ca8689038217c435491f312164e5434386891a863d941ee41c1aa6634f20dac1f11cba01520c9c02323d60a5c07385070366064c98f8bf0832747ac54b41538d022b2a034c06904590446034879e81c701a48e340df80d21022063c0690dd101fe03491b880eb01a438c406580d21c5201ec0690e2d00b603486e6804b11c43d3400b805a15742fc802522aa4a9c01e85890d861ae400585f1000a3d94032820b00ea0ea455d8f0505660ae418d9343017a477c08e81b50382480461c4075841617e49538e970d5d01962fc855d004a002c95385890d861ae48aa85f10d3a50642e383a924563c1455d403d8aba17e401285890d964a9c8aa869d17ba00f415c94190b8e0ea4915403d8aba17e4012802d0d3a455414282c5041207cc0b08f0c804b0dec005800507064b3c34e86810aba17e4012869d005a0dec005800507064b3c9a185f90aba1a041d483e500ea49647ef86eb00ca4674160819304ea02f403f94cd09e200f203fc3a9001600142fc869d0d0215741f2802d06f60e0c967934300ea496403286eb058209d48ce8193017a541401ecf0b004500b600580050bf21574340869d23ae3c4440b837b265e00b41f2807524b20824237824c805b002c00291d706f61a042ae8f11259e17e434e8025862e4f8a005c5f91eca1574340869d004a01fc18b800b05c2475cae18f112a620dec43f9259259e495416c840d1ee9002e2fc807f001600b4232803d0aba1172016c55d0bf201fca80803d21860c5c00583fd005a0fe201ec03d00ff002c2e085f92895002e01285f91eca157434e85c70d5e0194105800b205e01fc1f483e322a645541a687711609002e1d3855d0bf2171c340862b2ace05049ec800a80ff17e486983a70aba171c7b2902f018e0f9403f40c78bf243347b2855d22aa162485c834d0d86107c3b886b91a0101fe2ae85f90b8e1a048a983ff070626d4005925900eb037c7844025804a044431c855d013617e418b9501218601fc86c803d005a0fe42398f86805b17e475b83ef0b0e434c01690cd08d6288a016c44d0bf2017c1da859326421dfc3c187810e0e4584063828513ee4c5c1598075213642ac0168ffc818f17e49a180c724b201cc5788f40818f0a6406380df01c63efc3c78ffc807b17e42ae83170d021a743159567028200f203fc5f90aba0c5c340869d099204fc03f83fa822317e401285c1286500962ae85f91eca0ed42b7869d21be171c357806507520e9c0128eb721a6114408890d907ca455495390b9069a106c01d877112de4332088c681099204fc1ff807f8c56559c1c1803d93ee4f8a012c3e907c64364953813e801f1824240800f0c121a74195848f0b560a1402a8631007a01d403b8025002a0bdcafc82b90882047201ec609091e015463183850b560a1434e955704124f8a007c56f0b6216dc10495570d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x37c0cc80cd0046093412e8c4303821fbc8cd82b503ce015414a8ac8856b06e414b8fe10553039ca12425d81be06640668023049a17c48f987ef2336097402a81e724260a5c14880e70cca0aa436e83010372263c0b4813918110aa62f891f30fea1bcc3f781fd187e18f4a26860f084230ca12ec0df00461a043188295227a2aaa06fc199019a008ca4c89150be247cc3fa86f30a4618f49298e5b289a113c12e883501be1e5488a847c84bb01a4284891a849b222c24b824d13b601a45a5424d892e17c459486dd060206e44c78b4a819b008c0cc80cd046217c41269533169601ec5a2856514de18bc8b4866d167e33c49eb424d9652066406680d1aa6608c2066c199049a03340f3800f01a903360cc80cd049a07043f7919b0be211e40148aaa819b03340cc81c10fde466c068825d03ce015412b8295194e3034a8b8a2e84bb07847f040d1849a03340cc95670abe07043f691230fde466c00780d50c0e079c8aa91eb01a20d5c8bb40d1aace07140688ee2819b29bc0668b28849b06642b7825d0be254941268b291556556c43581e700aa1f2465e803c849b1fb489187ef0ec6466c0cc824d2ab6079c15b82a9157e46cc159cc2700450aa60cc87ed2246559c14a85d5293109365378b4b049a2c7c34f8354849b331c49589db0a162cf20cccc410332008c12682a9184e1ccc304960d158e1b741ad82cb1bb90aa65a4824d18161b746668ac725fa09f4118960d2ae109b63488309034a5082126c98d17621d846688691060e1b745a48935158e4bf4118960d004207b48e8801d199a11ec2b295f6849711a4900423f93da03ac586422d8a122812048c62b0abe1a8406a8607012108ae60f89ea80ef01dc03c92a884170a2ca0742098a12273c4e484771385026e04d81a083f7207415b41f188ca1db20f7c89915b906de8a791eb1719061e62481b682c7006c3af92dd2a0d01fe0c0807e82a7142401e41479cf61f3a022cc6702a22dac0228d3703da00740228d37008607043f7919b0f7217c40a3404595d60bfc0228d310d0218cc8a14147a3d64e5c61480291a7d00f60a9808118be2abc01e8c5b028e052c62c4147965a0204a998c5e807b00f43208c60807b054c01e824918bd00f6630815324a60c1c01e8285155e25ec8fe888118b900f65f98c61007a178462e403d807a31642f88b2d2426079c2c980d4810309240a9403d98c215bc2c98147007a02020a3c68d0c820a8c9b5403d8c82174c01e865f030e1f6a01ec44f0306054c34686410ba60a64474803d06820c3c0b18755028e3fec3e181878f7201bc5964147842e051a0b1c68d0c82174c2a887bd0f823cb203dc6410ba6154403d82172369054e0a98c3502c6316c0868c5f0cfe07bc62c855100461b640c38c610c82393c62295a5155d07be0b18c5b172e08040f78c4502c6316c0a98c3518c20c7c3ee87bb172e1a5432085db0b4a31520f7caaf0c62043462f818703b70bec14d418782c6316c6308b9706422fca086cb97165a09ec0a9816318b61a840864163955e076c62c8153186a061c62f85ef172e1a2c051889f26c2079c0f48c610d4a1fb4891801102c6079628684d883b731840c38c5f172e1a2c0a98c350bde1a943f69123002223bc5578b2d2ab6079c1ab8054830f008c63086d9030e316433f8b9703b63174557862f210a079431c930917e6201c71441e58cfe061c62c86d903b63174557869902a616ea0edcb970d22054c61a85e70aa618f47278c45155e18d4ad28f03066d061e01185f70d321eb20a9c18718be054c2fe8c61172e008c8bd896718b619d433880212c1e0c1c78185351c51061e0a9801101a6079c5cb85f12ab62cb20a9cc5902a6317c7b78c6103d22cb455794d902622fca0b1ce5b234218e44678f0282a7054c0c38c5a82a731645cb919f1659051e8f58b2c821b015c62c8c350bc6164c62f86072b8a1fbc8cd829103ce164440b854f18ba18ec0fd40cb84da38ba04dc73b00c902460a0920c804f3e6402a400f81361a740a5815310c2052c013800f03ca315c318869d0136051c340855d050a19f40e087ef03fa466c2f880230196058c0f3858503923d7c14b866519a602449f1804b088e1114244845f080213dc115861481231a7400c820903aa076c0488447088a117c27b810c82c71a042ae869d050a19f425386310b1e0e141638209049a08fc5dd81db02c62c6c96387ff245a403a065c0cb013507960a5869d0136054c56841b58a0e2aba0a9c2cb0655052e34e855d036a026c7398681050a4f8c0f78e92828f026c14280270aba1a0434e813f15b20bec11e91210e51026e013800f03821fbc8cd809b028e0aa48f581e700aa1f2456c41478136051c14a802302a6218404d81470046052c0a9c3011e95052e0a386310aba003c0e087ef2336052c8f581e70b1e34643b1809b004e0a541c28c570d021a740a993e304120934114824b25f241d42098129265610ba0a9c14701360a5455e414b828e18c404d82950d02008c89e8a96828f051c00781c10fde466c02a81e723d6233404d86810d3a0a4413c89390d5a2a6a0a3c00f03821fbc8cd805503ce47ac2ae86810d3a141c14888d304f219f425284a71fbe2a7204dc00f03821fbc8cd809b00aa079c8f581e5020b141c500409b804e1a8404d84d115b221cca0b409b801e) (ReplayFast.packedGroup 6 0x74c0d5403b807e00ec01285b70b8237cc32d8dfc807f00ec012803f1b2636342d8865b1b2900fe01d8025007e37a46f785b10cb637c201fc03b004a011c2d8956101020fe401f810a808f164c0128681008e019c32d8de708921dfc38392c30442366c1e28dc680cf37d4af08de2808f00fc02382211b7d011e32d82211b8d00ee112803a807f014c924403b804a19746c640378ba60eaa012c037044a009201bc025006e088c6be402581b600941fa8118804b009406d84830045009601b8025035e3702012c0b5006e009411080e2804b00dc06d803f016a011c045810b07e200ec1da80250df6019a012c27107e21c4411083b51b7636e41a39321116a0e746de8dc308b601e489680251b8d022e05a80db006e022a023c0b501b600dc023808b87d6042a023c0db008e0fec01b8dc50b2600fc0da84851bda538c936808a808f164c02340b5806e35f403080db006e35f401f86810d9219fc36380fb090a360c05a82ab04c2076c16940fb806e35f40da8d8e81b700dc340867f01b6182408540db8d0219fc3048d92807f00fc06d8d9307ea555a06dc221007e00dc340867f2b7e371201fc15d0b2600dc0cd803f076a036c6be8dc51b760fc401d8db9068e019c37d8711073a116c6e385b101c7086c6db40db807e0ed40cd815d0b2606bc1108d931b0a36241f8805f1b0e0d1c10b8d7f0b62365422d839d0f02036c6c881830d9e06d4291851a81b7038c23180370d8e05d40bf817b1af635dc6bc80c30a72036c27a849301f6562422241af8442363a01fc19b006e1a0433f8081035e00fc3048df8807f020434082211b0a362402f83b91b0e0e1c2168439083a362c6b98453007e1c940ba81831af6452c6c841af9afa36ec1e38dc0833700dc0cd86810cfe0fac304419b8216364a0aec0470233364c01b810b84423712023c6810cfe180201dc03b1b0e011c6be4037849a00da045d57b2afd00de08c810b01ce022c2e8819b04621a04364867f0d8e074c92481f5078a4c345b6826b0be242040758037254206bc08d846107f50466045821d044a35fa085c08b0d0219fca1c819b0116042c08c815d043a35fa012c6c104ea065c818802482bb089404541198d021704a9486591b4d042e2e8816107f5022e0cd86810d921b04363810b07d6364c08c808b2a52051610d8dd48233066c085823107d60fa46fc8d0d2a9612c40738d9308c2046438e81451b62047c25d8dfb0a7248020a2c25d021e4ce40a28db48233032415a8db08217066c1da82310d921b0436382a702160fec08c808b02ba044c6d841ab96da07d20aec15d05321f8408d8db482bb057410d88191ba90576335866923962d1c2e5410b83360ed4340867f07ea180408580f70b261a040fa938b04621b24363815d023e06ac0e98b6d201a09ac14c912d1b421ea415641ab81ee047c061866b0cd219bc364867f0d8e19b42e78465055e0b2416993e703564784290826512fe13e2156cdf72aba368a0aec681103a07d49c5866b0cd219bc36486c10cfe1b1ca9492e70f4604542e7840303aa4f2c23280c109264c547be82c92ab1042e340823102ba54a4085821b1b51057633f8681046207d436486c10d8e0ae46ce82ad05a6043c19f821b02ba367a156c2ad0436367a15cc23103360fd415a8dad1b56047c6868daf0a72008a15ac681103a043c15a82ad0572086c6e542b9855a0ae410d8dd2857312c412e42b58d921b0433f82d32b2e0cfa153c19b076a08c4340867f1b12361c6c9834707ea20743008d8f0b26056c6bb810b1aea12c468684b91b220654083825d859600f20adc681103a07d436486c7097a34341cf8d750f064b9c3d19161080649ac0ad8d7883370204aab819b0d0211846509164846308c46ec824d80a61a0436486c703ea3284970838f0872100a118c6810cfe360c1128ddd0c1218041f585931bb608c410d80008463221caf08dde83b72004493403b807600e46dc419b8336076c19a8d8883b70eec1e48d86836b1a0433f847f1a9e07b465f8d3a828b05146d940378d0219fc01b41598c7633d206fcd631abd033611b915e817f18d4047840f06f21112040c0cd02a2008c05f80cd0102037c50582a717dd037e06681590d32008c36c84eb0d6e056406f80811416033401186d90cfe17442fb82312b4230fc1ad8aaa81030334284808082b3056461e41a985f6331c0d4419985f606a20acc159033202fc06680231f4e0c0ca4c4199959205660ac8321017e03340cc8a9926b62aaa0ccc159017e03340ed8299017e03340108fe7124505660ac80bf019a19fc011819922d22e4a0ccd521019902fe05f80df81be2ca205fc0bf046218c406f8c330d961b0c9d581b4817f02fc0acc0df155502fe3178635017e324405f863501be07b42f48c43144a395205fc635017e097464c40bf8c5e05640cc80bf05321254331863d03da17a43d9949f23a2060c0e741598c6a037c61940bf8c6a037c61980cd09d609340ac86cb019a18d428388ad174e2bd44d681b308c602fc1368139180105661268bb304f60564653425d8a0e329a126c62f0333141c65141358bd2568206fc151019903460418089169e0a1464a93272bee04d445440cd833203342f880df046207043f787b903fa03441ba8b4b092e1a149ef8b3f062614244ed8bff150d03460cc80d101bf)) (q (ReplayFast.packedGroup 6 0x25e01286cc805b009433e400b804e079c00590d9004619340408099004e16142cb94c7010a0042005c157004e002c011802503ce03843f7919b23d640845c792190219002e04c80f70022002c0428099004e03dc008800b0b0a079c35487ef029e03a407680e7233614240408b73012e148c298853f005a02d408e8365267242bc1c88459072a05f204bc6a109dd00b674f8b7301ce47ac29f811d1dd20a4499c827f072200b4398925a801702642af8157004e020409581410016025c5d0816f22ee5124af680e482df00942af956724ba19144d482e503aa4f647ce4097804a157c90f893d24ba104c3228097135103de35080f709dd04ae040858914f60e2c2b0855d257503de012850902ae009c0f380990102148c0df913d17aa1a8c90890010fda039c07487a1023a03dc99c812b0b0a05bc7748acd06ba203c17c8fc882df0264013858503ce2f54800808103461cdc397925b1fea0e4472883bd010a3c042638a4f1ffe18f41d8412ba03a3ff40b881a3240604aa0abc0270132020436586310c56161c2c1801114f62684246414fa8624002042d0751d11009e0428099004e008c012801100aa18c489e40e1a3e62b3c3524085813201542af8027010a3c6431c85f101c20acc781832518c1038604c8055004e0a5404285f10102136c0118c27157a562c25040278132053c07080552ace157c40b8631004e08541be9299004a2f6c0358f19048a4f642d340e18132053c07081570be21aa43f787630abe01543188bdb00d608a40b7850915122b9416d8a9c82df27544de808b137d055e56c80e18132053c2af821500aa559c40b8631004e0df40128bdb00d63c6411d85ad00624f649f180e11f39053e04c8157029e0044284802310e626f20a7c0990102055c0a78023004a01542f884db002218c443992190a12275455989be82af02640088157004621cc5444157827e02640a7801102de055c572416f804a015431885f11566008c43992191539053e00881570b91026604080b1013200f41b684db0046504c0f485eb0022028c1c386a30a0e1fbc5ca8c530f721d8c3ce81b3188e126c25a947701ce3134a12832317e23d848f2808b2146439409486cb25fd02c604c8081016203fe03389f88163004401e8c7f09b603fcac68ea11f1a143405840ff8022141c0428c4a816318e405895e48133010c23a814f01fe05d404c808102de05cc34580431cd21a9c67087ef1c6e466c11585ef2852008c01286dd111a2bea0b9c09902de1a2c0ba8043029e03fc040850d1cd21a9c67087f50de617bc01186dd037e152c23980a50cbe18e40588afa82df010c4fc80ff829e05d404c86a1010258343048043151e009402180ff23e61fb43d0868503620c044358add01ce03a426d816f004644f421e8b79087610d48c3885d0dca12cc089850d072643ec87f8fd12046130c0b9935481ff2f8c07f955a82eb20040a7c02302ea066c2f881b90dba0bfc04c814f23e61fbc8cd81ab131e009407391a3008606945ef41ab804a066c0dc86dd05fe05bc93c82b6834b14947d6419b804a1b7465d414f82ea0264012804317c61a2c8d185f10d4a1fbc0dc93930dba0bfc3b08307034a30bc09c94b316ca053a0bac02501320bfc0ba80430be215f40f3955b290d05ee01282ff02eb18d48a1415d804a468a04cc04316fe02042fa80990362008c01283010dba263c24b88632466200204cc04303d5002e00580988277147c09d8eea8133205c315855f1a52512a005c55f0c56050440b956700160264a7f93d902ba027c2098645038a4c6c51082ef241e403c5d6415d8132559c2af862b028253fc9539177006222e41a880810d8a05d45d040999c620094040815d0d8a157c3158141254e205cab3932d113a0e245108e07251e13e427f8f7b1d4a41ec3238191126e47a417680991fba16fc53a95f302ea4ce48a18b172192087c8678f3d08462e520bac025228a3872005c00b2896013631582cd0099057631586c50535056e2738ece828b0bf4317823d169e03444eb82668233176c040410b804a468c011408ba3e61fbc3b1939f01160b6a07dc2fd034e3e5a07ac36d010103be17d93aa81c70094ad240db83da238a05ad0b71d6a0ef4860408b8c7203ba03fc3fd07fe2cdc1d2838e80cf0a640f48c65142a2ccc732810c80c31764450404da01a54ea023c79b00e900fe1e580808077032403f402580c200fc2c9803b004a1a04364867f0d8e011c0fa8265009a36346bf8d831b02017410e8d930c12019c04583631b1a0e4c226844907ee1e04089811b2b5e35dc0b98d7a80cf0ed46c986811942361caa483f32496554c6c48d8f1b1610741a5932102b61e046bb8799021e1d2c6bd404d8d8e1b2434081f516da00641328ca1103a19fc112821b1ba2375430483b51baa164c0268dcb2a3a1bec38884491b9a16bc32d8dd6809b1a04927924b2aa637346e7808f245e03d43c2804d1b3d018603081d525c2014c907803b004a019c10d8dd11b32372c21483cf2411019e0128061241e07549708053006600fc01d867f1b1a35fc6b98d87043a019a045cd890cb616bc6ca40678cb64b0c2148d931b2a2e042d78d8880c300ec023c04701c635f2023c22100c100fe01d86810cfe1804a1c81451b2500ee340867f00761804a1c937f1b26042c34086c90d8e) (q (ReplayFast.packedGroup 6 0x5d40c38571095212cc011806b0ae6079c2be830306ce0dc428387ed03fa466c9c2819b0d0a1bb413c8bf100d60c0c0e087ef03fa028c09c88eb05ea0c741148239149a10049788c4e83370c0c60c8d03129e2d64142813911d60a4c17a831d050208e44518a4c830f141c0518553189d05d60b7850701460adc05185f103821fbc3dc816f02ea01ec0f39397182a25d42848a3882eb042c035407b80d605d4317807b01ca008a03dc16f03821fbc8cd80a300f6141c0c34047808e11f20c3cb5903da47aa03dc16f0a0e05d4035862f084a07043f691230fde1d8c8cd80a3004638a4181807b189a066c1318187045208dca32863925be105c8ab8b2b23de279c97c419b83ce47ac59541878a1a1364035417582de028c0ba81870a0e313c2f881c10fde1a143f6912303fa52a443a82d72409061e051816f030e141c6814187814617c40e087ef0f7205bc8cd93df2aca12cc8f78b5882eb028c0e087ef23361ee4035817503ce47ac1ba4175800e15f20b7c06b02de008c001803c82df028c158408d82f24f4c04681f8828f18d4221838d087d028ea9980a2827706cc01140bf817e08ec16e8030825b0e040b740a38146008a070c30b1639028e0ba8147014601ac2b780e105f604ec9c582511e2e04b209dc06b01c20bec0ba814701464e3c0bc812da9d201ac31a812d002e0a24253808708263e7498d81b5046e4b4c488813b2b361892070c175028e01ac070817984763c5a070c06b0ade4e9c0708635025a021c11b8b6c82eb051c0e087ef0f7217c403586350ade0c0c04787c903ce15e41b180cd0f22013c90b41478be207043f787b9092e4f7c1b1837503ce07f4035855326e61fd43798635104627a209dc67117b504b60e094e90fea1bcc2f88635006203fe04684131a8a110c33b84732a2a3c62043c0170c6a104c9ec813b201e021c2a140e1925601aa06cc30102e901ae225804303821fb489187ef03fa1ee42f8829900d6154c9cb949d0d0a18f49d9920510ea3d442868183039e1004376849909f101ae2258043059601aa04ec173004501ae04e949d00f629aca5e844b0086027460780291c0a15bc0358800813b15bc2258043100207d40e087ef0f7217c435085732082153c300869d065602740008e050b624d4424b8b0729b22a9204ec44b008615bc35085f103ea4104300869d0c1207043f787b90ae615542a785791c1e1fd4379829903fe051c04e90350e7e1e2c06c86390e860ce49bc903a81b320040fa8411207e2f34573409d83821fbc3dc8e0f0532080a01cc56f007101f614c8f6118a500e614c8f6f00861a2c2f686a100821a9431787ef0f7200e40ce807d03ce383c59a808b167501f614c86a100860674141868b0bda1a943f6875905a60c8c59d88c9054207fc10c40398d1617b414c80430d4a1fbc06d8b1c806b07a407f403386d20202003c02300070c0414e800310e6066c00388c113fa0262003c8730006066c1c386dd053a06e429181432c1a182481181a30e6e1c1c0038f4900fa00d4768400781c23b44110904a800721cc14e80030be217a410f400390e6000c274945323ee11cc5e68a290906122c0dc829d02ba4e4c1808033000e3dbc0fd82b719424a8401881d903ae0c040dc92a10a1a05749c986dd01ca038406c8baf2a5a1d842798307005a524c341813f185e48445bf403383ce0adc10f81ed16ad001e10f8af91caa3a9a001c6dd179a13a4a298a2923ee06e41da815d0a460c040a1823103461ce439b87810e5e05e43f3954310e600cc00380030072027432a838f005e328466a8f2a813b0ed4115836b07d6164c04e904701c23d1204ed321073a0274096904901c23d1a096d07d09ea32840968fe482f3050c291823103461cdc39787390f0213a4a298a2923ee2f340dc83b50dba05740c3822b10e60dac1f585931d8e4c847648fd509ea39040bc8e52830f0ed40dc86dd25f619541f18edd1dce4c842c98207053e061a118c6dd037208c473386551ce108c636e8bcd076a06e418081430fce21cc1188f2301c20884801423197a619541c78ca104424012115d0231da21f9caa18f49007203848254225899a020210fc225043d02d605a81f8844b31f457e90090372057436e8225026e35946b489a504561d845f0869100260c542629453230e40c428684730bfe34ca115cc7d15fa2634112cc2d1ad205746b2830103722df41368a2917c104c609c823d02625604a5986292545087e68f8a5e843b17c472d421582f6008a037ced907ee0202036c023043a31945978215188e2ac403686d901c601ba0a2c65b1e5101b6a868c6b043a31942f68b2f11ea00f4636908f23e62ac43f787ed0f72466c3b181fd0a0e448c62380a317fe31a4036814517e901b68f591ef03ce01b210ecab1042a311c14a950c842b141c01e41eb83fa1ee42a985df27bd01be0f68c6d17ea53648f58c6b0eaa1ef47e5803d00460db4037808122f60112012c02527fd0636012818c83b700941ad40f9804a03e20e2c0251e6d06d60128c8e8363009443141af804a450a0d5c025223506960128e0282fb00942d44175804a48ca0b9c025227905c6012902482df00949f14157804a2e120a7c02524bd04ae0129218823b00948f640f7804a32ea076c02524a903a6012930881cb00948b440e1804a49e205ac02522b5) (ReplayFast.packedGroup 6 0x15f40ed8f5705d20c0c14881e7069d019601180470cf617c400580090aca01940bd8cf100f501960048047050a0a1c2b28a5880bb002c090404780160174090800900ba07043f69123001600e4aed863915fe519403280230a46002c01c83b500ba2bfc9298183083a07043fa86f30be200e44378ae90cbe144c02340658012027c34e814f00ba159400586a100821824014831714b101760048023009a003c04f8edf0c5e159434e802d03821fd437985f100161a8402e8609029e0c5c032892b010e03fc9ec406586061f248ab813303f1017676f85650d3a05e4096404d8012008c317800b00720394b00402784a20c0c2be400f8aca01dc05380b7046e27c2005c00f001500463af89208017008c004800b0dba0634004862b0022159402680270016017461392ed0ebe471403281c90c5600440ea8585037e1b74040852302564d8c8be80a7016e02ec66c8491250e2e2447e86ef1d1e041c54580c9106d0196004862b0022009c04085f50016079c25f8639039204ac5ea86a50fde1fd48cd86f3277206dc538405d801218ac953814100ba48340b181f31e2e0e2202ec15d0011002e013800b0102136c086400b8d420b4c004804d1f0600243158011009a009c04085f50d420b4ca2585850d521fd43c3800b0002021402e40618a0e2caa02ec05d0a462dcc23985310a7e086c1ef8eb51cc601b459d83970a2a026a013c6a10bf2008c030802705a617c427490d8804f009c01188690011009e0048565009a18ac00885f900460504ab3920d03e63a041208027035a06ba030c0230012159431585f902820834008956700c24a640f0920d03e63a04120812b035a063a030c0090c560184af385f100ca01ac267808b162901ae0458b1280cb2c842678b2280c30024315801103ce01845ea93950fde466c03284cf229e2e42032d14f171d0186004862b00222f540f39398804f1a84169944a8023570c0134009804601940048061002218c40358173157901ae004806100c727542848ae480c300440048065052a21cc4fa401180ca00440078065002201540f3800900c207043fa86f30fde07f42f883ad0166141c693401180ca0044439805503ce00242f88063027e2f5435187ef2336453c54a406380ca0044439800914fd01860e087ef03fa466c6818b5919fe47aca1b8c1904524c94629405f97820202004c061037e1b7402f806314aa002428485f115c247cc3f691230fea1bcc9fb8ce52899018e032887300c3019402f8011001e00f4284815280bf0194035806100be020400180110be2018c8f987f50de6178468a814b1899018e00885f123e61fd43798c4f063e052c640405f80c20194001801100be11cc09f800f0be202948f987f50de63bbc32f405f80ca01ac03080030022052c02f85f123e61fb4891821d27ee3dfc67b850719f50186081806b00ca01542f891f30fda448c0888ab900261d84183872700c6468492980610a1a18e45808e4910b9044603285f123e61fb489186850bc221d418387610022003c55b410380d617c48f987ed22461fd437986850102040c43a8d1512ee2ab2081c06500aa079c2f884972426010c552406b8286019414a800880bf14343e3400980ca17c48f987ed224618c400480111e9605cc17c89d10d0a21d468889be8013019441880650d42017c31885f123e61fb43d0800f0c0e0a7c2c58e210cee54248d8893902060af41658113001205bc67b405f80ca18c429185f123e61fb43d086a1027e003c1d78607053e017c8e2811119ee01ac089816f8d9e08220a9ca190bc2285a089c5f123e61fb4891957280d7148c0df82cb00d5044672d911d21be445c7c8845902260f847f1405f80ca003c14f81e70a4617c402181730366054c72d9117205205dc22c805f0221054e032800f0be247cc3f7919b19ee064c4f7406b9d3e430c86f901d08b6535c088406580ca01ac01c80690a122732034c03915b9019603580392b2601ac032803914ba00e42848d1c80cb01a417d82d50046148c2f891f30fda448c3fa86f30d0a01ac9fb944d10ea113c0c1815300ca0c3c84f806680cb00e43b7876b0f36019423e850b1089054e8f987ed22464fdc342887503061fd4379944d089e00e41da8d1501320a64187876b00ca23ec0bd894280d301ac011806902a6026401c816f13fa28520b7c03900d6008c284803d02f628d20a9c03905fe054c50a4069876a01a417f816e80d305d401c8a1d0afa079c1da85f123e61fbc8cd803923d6279401c850b128601a20bac3b50c6a06bc0b7c039142a23ec034406b80d605bc01185f1060206e400186dd131e00e457d416f80d600e40ba800302de35420bac03915fd05be01c94a080d71a84020806b014700e4599406b80d607043f7919b01461a840358635011e0c0c0d540a381ce436c14b407b807231fa035c039176a07043f691230fea1bcc01c85f118f6312c561944d27ee345463784730a1a1f1c040404382720bf48b1926e807301ec0f4806b1ede18bc212813102de028c03d804300722e520b7c07b0086141c086407b82de141c0c3817500f6066c035862f084a06740518bf0833b01ac31781c10fda448c3f787b90be2028c5a7823d060e21b409893c30af9066e0c3806b0c5e109403d816f0146306428481311479061e0b781c10fde1ee405185f100f6)))) (q (q (ReplayFast.packedGroup 6 0xfb4199808904bd029e04a80030272033ca59958505fa02f408192a3240203ec33d8679051a0a2c17991a504a613fc9688efa812b04e417e8ccf295a13ec03c867706be18cc1f68fdf205a163a016c13903662c2a00dc4a509fd005e06e802c802300440a8805480230a740dc801101ce540ca29830102d213a436e81b90a96030400181730876025400d80192a4e0c041a1916d08e64f04248927b05961d842328307266e02fc31b804101b216342e880d10fb201ea008c0e700221b749f280a703720c040b4871301ad004607381b9060205a400b95030ec205d427485310dba05cc38991e909ea000c0b793931efa02fc0208011019a18c404a937d00360ca4043809b0066059c30640d982320572066d60d0c12058a05fc0030dba309c06c84672c1a03349be80be82eb005c29886f682df07d402586310129059e880814b21f1058e066905a817f02fc825415d8c6e01042bd8bb7178a053484e401783720c0436e833f2a06461c06086dd03722a8c18081690322000c9c9843102ba1214481801720290576a81918701821b740dc8aa3092210ec0b94119823258342ae801c82b30ed41cd4081876e02020a9c3c10101053e1df8080829b0ef4040414b878602020a1c3c7010105061e78080827f0f6c040413787920202099c3d3010104c61e68080825b0eec040412b87aa0202090c3b90101044e1ec808082230e64040410d89ae0202085c5f3010100a60148d4c820b18ac0d4410385f20b4207fc695231103e60d38136813b02745c3408b85fa022a058c2fb1de5027613880f8811b015401180030119024604e80558162008c07f850900aa05ec04840ff810e05ec01e40e58bce020206fcb3518f22fecad08c8081ab09bc04040d3a4ca017a045c28d10ed01a6035850700d101fe700807e8083010404540098012087a068c00907a10076004801c819b002449340c980122aa205fc009118102ce0048c888163002451d40a5801235c2051c00917f9026e0048ad48133002462840918012274a046c0091671022e0048c86810f0024571408580122aea03dc009161101de004887e80d700246824069801234b2033c009182d01960048aa680c70024611406180122a4a02ac009143501360048a7c80830024533800700122c1201cc0090df24dc410f4035aa2202f2013c00917d218f45f6401180122c1431e8b088017056406f40098022002c01380090046309c01e40118046002c01a8027052a0024613806103821fbc8cd8027001600d414a805503ce002461388af04a60c0c31786a1112e06aa005c039004e00d4004800b0be24b243f7919b009a028c0208bb5002200e45fc8027006a002c004803923d6079c63c81e51efd0106181808f0f9201040fc805301190136013800700690106317856d2bde08ec06680c4806b009c00486a1006a010409080478c5a027201ac02700120acc2f886a1006a002c96487ef2336002406a81e7202e00441698001008e29e41008a68806b00d409080090c5a00d401386a1013a010201ac0110012002c06a8035004e18ac0f385f1241a12fc6ac827513262a5c55e921314d900d600580090c56157c00880270032091c01a8319132500d601380090c561a8400580d50022157c0a086070096013c7ac8023006a06cc0b384f516ed00d601380090c561a8400580d50096013c0d54011804e0024008803501a6331c02140358016009c01a80630d421804026832e80c740341088b872a550136004862f004e10940984035804e0bf40048e9100c600d2008c02705fa002400880991d220134031c0d1206501360088099006b002401484328023009c17e800b00121a84315855f198e004404886071ab212fc0a082752609009e00480270c5e002c01a8199009a15f40f3806300ca17c496487ef233647ac08289fe80cb002c38d8009004e18bc01a8199009a018c2be81e7272a1fbc8cd91eb052e03ac7e9404d8012013401ac0350012042c01340358072019401a959280cb00e401e822d038200f43f7919b00c600e4a8b8a14806b002401a8027169e0c1c17d823d0c5e494c31c95ef16d9018e01c806313ca009c051850b042a2d42031c02700c60bfc004862f00ca06bc92b4065804e0854031c0090abe002c5ed8b2b0a16276202ed14f23d60532023d14f23d62a02013c039004e011c53b404d8016207a013c063004e17c400592c90fde466c01c8047009a0b8c02e81ef151d017601c800900522a84a8b8068809b17c400480392426556c54780291541011e52a800b103e0022013c00b0d4201040048e1714a9002e005802700b9002e011800b0072011c05880270d422f3402040278012009c495804c804f002408580091dbe002c01c8047016215940138645070202fc5b040278016011c01c958d004e18e4929807a804f011c00580650ce60c8c01c958d004e019ca434027801215943178621082e106400f8027046e3b7c0058039008e02c41da86a10286025c36f852322ae3d5c7bc80bd010656449f782d32146429c8568f3308a2067a032c0090aca18bc3108417008e007c8068027046e57bc00580391dbe02c42e385cf08220fac032803522ae151c278817d28120a3a032c0270d421b7c04b404780160194090800b0046011c0048edf0c5e0194144828704f219ec0e087ef23360394051829103ce) (ReplayFast.packedGroup 6 0xb60018077004e17ec00f903d009e012c86a829f0c5e085c0168000809f000c02a8077004e17f400f8f772079012e00f903d009e07b44f786392bde012c0018077004e17ec10894e3041e01e4b0494c2809f013c001805521aa01dc01385fd0bf6190463c404f8006015403b80270bfa17ec00f903d053e085c55a80010c5e00b622b8f8503be0812013d0d3005a007e0018077268a000c03b804f21a617f46508027003e4ce434d84ed00b6434494983d709e602d202dc00300ee13b4867804f21a617f4650805b097242f41d980bb26ee4b3202dc05500d9007e0018077009e434c2fe807b103200047dc8ca103ea009c27690cf1e1a07e40ea81d900b6434494984f5217a12f400f829f0c5e1df202dd09900023ee40c084bb003e0a7c305862f039603143a482752376336c07e401f808a435400f820100b618f45e8407b800601dc34d84ed1e1a02d40fc81d31029013e00180770ba21af403b832d004e4ce440c8fb90002000c03b865921aa13b4abe90cf217a16640094027800601dc2769345004e434c049804f10325102027c02721a600b6111903c804f000c02a80770bfa00b481e80271eed012e1d08000804f00b481e94bd00060154016807709da433c9a2802725621b1417d86bb0ce61a6c04e82110056084c853802f1f7202ec5cc83b32bfd009e001807709da4d14361862f0c6a1aec339869b042200bc013402d800601dc2fe938b19422074016803103a64b32016c00300ee13b48678ff900a6012c0278eb1216600b48ed8f7280f3056c001407780060b7c001807722a6433c7588143217a16dc00081332166493c1d04077a19e01e403b8eb080f342f486781431d6101de0999129216501c60179299047247f2035d0571d0a050c828406980aa2af2033c64102bd01961248002807b015401e406381ea3f2a030c50913c101560a88002809b04ac0968ed68083010409f813102a63b1a020c0411da2020476e4047a21e053477640418282052c87b402b8426084405b802b020d00e600081cd21ba12ecb0340379fae13e200ecd471ada1d046b3401b99fe08045df40179c7e3ab40288013897a0112008c01100263af409990e8802704840a68ec08023439475d814321c1003e7548221206d002675990b5029a42fa003d3ed002d000e001804d011a000e02a8009000e000a004c013001e01040018065026a021c0048507012218c404d400f8006003c0088022801f000c023800306020074011800f0372309c8f791a500121d3c00d8069235e448c3b0850d0cc23ea200ec1290006008c00789772651005624d868f0dd9000e02a803d000600da007c0630a0e019a001c085002a18b42128003011a0a540ed827d00121b7c3e481e723d638e43a7801d23b2027c0079157161604a477292f8802b000c0208085011a0c0c31a8295011e09f40048023002a079c1344015a60e15dc60d80e48007028c0018014806f141c04c400d8c5a104c2b2800d0c4e18e41148928806b2db40e99482804f009c27f402d9e763fe40a48f728053044c7564027a90213ea00dc1b92822240c42e40038d86000c31680388027000c0428003004605cc009862d0136141c043401380460bf400d80130dba06e419f40138046461c42e801300060c5401482fd01ae4bfa00dc041000601dc014806100461b7407c847300360c1c18a807b1ef2042c202401b80461b740dc82fd067d005609c801b014202ac05680af002a05cc715401b803605cc001808480370bf404b8003022e009c00d8417199e13fc238901a804f0bf447b82f505e619e4ab1401b8006045c6ad82fd0416006c8d292ef253200c417a94ad2be2210a00dc6df034e06ea001c139004e0bf49c180270006005417e8089010600dc28e801b0a3e00d200dc0270006005404480370a3a020c17e8197005a325400d93c8806f52b427d84a507d900b6200802700060054045802d00120bf4499851d290254140cb8041205e32544218361017a154c4a4809504e219d403585cf006e02944c48427126100b6016802785fa009c31a81570dbe31cc05940278116002405f80410aa604e405380b11bc24634060830700e2333c27f850d093219ec76a916b0452397c046827b004d01c60608307027202c406794b31bc202fc02080a7080201e4817922d1c764a8c00e841508d201c4a5686730cee0fb4a0685ce818302c405f80410272029c17e958305e219ec27f84fb00e210042869247003902c609c82fd0dbe03a405882f305e2096433d816b09fe092c27d40b1817e04e405382fd060e025411c825905ce05ac0b680b10312032466784ff0a42129425380c0819301042008e3b003a1a740d29481083652b4060c0f322b90256183804102720bf417a867b0cea19e414284ff09f6100481780951c1638ec13885cf003902fe09c82fd047a21ec0ed82f300f2105c23d86de80e3033ca5982fd00e2378427f84fb205e48b4a408469005e159c9218a74814f029c06440b3811e03ec09c8b0b019e52cc2ad80bd0816333a053c157042a1b7a04ac2fd05ea0bcc0cb93348117029c00a8cc700820bf409c80952756143436f851f0a3a14ec8d2816b010602f411a808b05ea0bcc1f6867b0cea541413884ff080207dc00e92470165029e17e8003027202546f093ab2b0a029c23484ff0cf6129425382f11fbe)) (q (ReplayFast.packedGroup 6 0x400b809b005600c4011803d011e004406c85450132033c07d80a7006618d40048469038a067c0ce4033800203ec04d803d0132036404785d102a2013c07a8f8b00b900c6000801701b2038c00fc01f015500ae0cc80118002005c04d808f0132030c0088559070e12348a580d92b7600f4019802b0a0e05ea008c011002e02648a585af08c216dc8ac834909f1004600080170132452c04d808f021e00441178031031600f41128151209e41542608f9e80630004008801701b2026421b809701363a6c061824f22960c0c07184068023000408a810f01f6005c04c914b01360364047813b0062038c05380110312065c0b18027029a03ac7a640318002005c04c914b01b2023c027803d031603d4015c22521ea0dfc88140178002046c0678016802702642d781f1002500a607280d2803f142401e4017827e0372009c00100de023c0208046801f0244b0740018002002e0728022801310fc08e81468003005c00780230206000404881f507d605dc040800b0282004c73b8009018a2e1c25c8142802f008c00b80010102007c00981110325007e000818b001e020488590c1217e035c0468673033612ec0688fb6802f003c29c818c801f020400f80290046040c048800f0011004e000818a801f035c286854480130004044800100162c940c940018336003c0048013000202e40838e772896024440e40018056005c0098009001e020473b803128960ecc0488001103a090c3294001800204bc02881568057005c009933905f60bc433a817d0045005e009933902ea04e48a080a702ca45aa009c0090102003c009817524da00047c180310766005a009c0230026020414f8123029200240818091001e241c73b401380120204009802b0766008c08183eb024605ac3fd4031a89639dc0488ca08057004c00480af015202e4230846d074a00d40388ec30246055407880f300620fb43f2818301e6002403f800901023f5c1f3945f1f2a00aa01ac46d08c2068a009c00f00020204005801321ae005e10d8016802700d405c80a9001e0204004801308d200e44628071814a3b0a01cc2fb01ae023433a91fd0256003c12a8e76806b003c040800900260beca0f802301ae023433a91fd05e208d452981850249004e000800b002605cc0ab8127007202442868b2502b5004e7d986ab214a004c854402b9e72029c09b95a880130204014801f2216002405d86030b0a003c73b402988e600a2007c0350336403400780cf02f202341e29482801f00d40cd807304222e1c40c81331f0a00ac00c807101aa003c0a040d5a0720884756400f80160354007864102ad0356856813d1f8100d60cd900d0676033c0bc808d0d861b1401a400982420022005c00b0103033c09f808c8017020400580bb8206008a005c0d5029609c40cd821103ba2064139937f00d20214af791fd29060cec05d8091001504f625e8172801700ac40c814b04e209cc7d1813d001e3e6c0058173013e12dc74a40bb8176180c2b192fd1f460694a0e801e829703540cd821281ab0004100802302ee0212028c00104360142014c02901a905067c188191f45034699c84fa818b4dfc930845704e603440ef80c50d860232099c211042600bc8924049832a057201fc0d70a9100a601f8133009200a485f403f828200fc0898eaa828342d40a08eb28287431436790a48267053c0a58eb2824304847568133215d048609081431d55069601f8113029e3aac9348eac8347035c2a2419d83460674089814f1d79068e75f90e7028643b20cfc50902c5009e013809e833b3b040a590e8833705dc011413f81ae008a09bc07d02de2efa02fc13f0045013624680d700be033c06e4047826e013402341379d9643fc09b90f2833305ac0114197829a03d40ad40df807a00ce07a80330161015602a80de8327015455b40e180aa038203ec05500f9064602a823e8317015455840038316000a0c7c7ad0005063615d8002831301541a941878622000a0c1c7cd000506061a2800282fb1fe4001417b80aa311a0bcc33d000505de767800282eb01546a9417380aa2e620b7c0551ec105b602a89f482d71bdc0014169857e000a0b3d45b0005058e02a95b682bf2d54001415d9632000a0adc0552b19055e02a8b9e82a70154ac5415180aa3dda0a6c0551e0505268428002827f409c001413980aa472209ac05528dd04c602a8e28825b3d54001412b9f4e000a094c0551ddd04664d68002822f212400141038d7e000a07ec055110903ee167800281f3015418240e589d6000a06ec6b700050366359800281af1b6400140d18d36000a067c6990005033602a89ec8193015463d40c180aa285a05fc05517e102f602a8b94816f015450640b580aa2caa059c055189902c602a8c4a815b015450a40ab80aa2702053c0550645029602a81c28147015459a40a180aa2cca04fc0551675027602a8c78813717dc00140998bf6000a04ac0551505024e02a8b9c812317f4001408f8d6a000a046c6bb0005022e02a8a6c8113015455a408780aa2ab2042c0551745020e02a8c7e81030154642407b80aa31da03cc055163901de02a8bf880db015454b405b80aa2fea027c00300aa121a016c0550059012e02a8b0c805b14244ec402780aa232200fc00300aa01dc01385fd003e40f4016804b03da31fa025c0551676) (q (ReplayFast.packedGroup 6 0xf2000c13f00061744003800d007a002c00080f5013200240b8805503b6064a004c003000e00f400080f50132002c002c5090181000609f8001000e07b400185d1001a00f40058fcb0af21efc3ab80050132016c0b88f5b018100160008007001a000c2e881ed0af21efc3ab80050012003c0f6803d2baa0a5c07380eb263e004a007c13f000e000c2e8800103da15e43df87571f96003401e829701d601b40b880aa801b001c01e800d01ea000400781ed00c6002400d80bf0a1202dc00185d10af21efc3ab82a9052d003e002800d800600f400580990031001e041813f00160274004800100ca024c13d8691003a000c2e880110046001c2a6850d08e634cc0648089027e024c34880e302b6003403b400b827e005c005800f002a03dc00ec0b10037141c01e4017827e003c97e8015827e00f400780150532005c319850902da03a40b18020802f002c01e85090159005601e850900270194066400f803e01a400780650129003e0058089027e008414c803d02a64dc42838086801700f40328001001e03ac00580cd0006005c2c9856f000a002c0118507023208cc2868485164a2efa007d0b10001002e00085510bae07b40198e950936127424f820103da175c34a827b0aa20dc42558fad044e51cc3a780590eb61f0c07f8edb054a031c5de85a3237605fc0e8845b2b5d001630180028003022c002809f0002028c00480030ba2004400b8099001e002c0d88496801700f405080f512b611cc02f400180020282002c00301360012000c08b000617742c9856f0c06027c000868d0c8201e4151936b01c2003c009800b092d001600080650009004e0458003002e06c2007c03d060600b2005c6410d1a0a8c72c8b250aa203f4045803d0016113c03a8785001e004c3e1859f028a383c3d98c130f6e0b5c1a5801502b1004e32081eb0c2218d405a400f8aa21f6c3ee87b90f76051497b400b807a23c432f80b50fb618d43084001800201940254001813e028c320808b007a000c00885d105320804000800f01420244082800b053e125c0098025212e41340848f6b1f62089422a803a801f080404582fb0c8200f403381c706de079c05a82570c6a0d62005c2990146008418680010402190407e803d000600442e88603020a0a7c24b909720224134084810d04b60682002c09f004e006a001c023001e035c0058003000a079c014801d01c604c200ec18f0d06033c33980e500ca029c00e802a8053063c06b80cf02d203dc6509553005100ae06b805d0e9e448c36a8e590a1a011401580370da100760328135033e063c067806502ae190409a80d702d205ac07b815b08e623c40b7400f831e002c00281e700ca07d4007802f007a03e402e812b0c5614240b1801c805f019400780a7001600140c780cf0ebe00c4906938d25da07d440c86830ce6039406b800302d606cc08c851f005e13d47ac829f04ee078c8188389009900be08c80490a1a06cc0b5803103ce00bc27f80e729620a5c014952d0e9e4bec89193311a1100be0d980e5023d003e002800f008600140fa818f019e1d7c018920d00ca05d493684bf060e002c0f3803d003a453c0c88296803b1a0c06780030e9e448c36988750251003e002818f019e1d7c018920d03e654ac01e8005238a01940c780cf1032039406584af1c45002e0028065004603940c780cf0ce20074183803d004e028c2ee800b005e1d7c01881f3241a54ac030800f13b900c60298028805f0014011801d060e0194013800b01ae03ba005c18f0cea033c0fa8ca123fa00c40144005805e0012003c0e5007d001600380050006019400580930042027200cc5070165001600c802f000e00d401e8307000a019408585dd02c2059c1c1837b02ae4a642848535018100d62ee809c805f17a400cc0650046035c00c802f007a009c28380b501c6022a017c019003b008c0c780cf00ca000c00dc04b0042028a00cc01b003a008c0c780cf01ca000c032801902b6055c0b981ed01b615442b590568033008c0c780cf00ca006400089aa80330074011818f019e039403280351356084400c802f071e034a01ac18f019e039403289ab030204cc0a8806a8037008c0c780cf00ca006a00ec023031e033c005c0650016006e0de8e788017008c06b80e5022e18c4183818f0cea019401e8507026202f429a807c800f033c0c780228007027c0118069007a000c04180350006063c0678007029209ec0f685e9267a0072003c18f019e000c01a827b007a1424530805714c9000e034800302d205b2001c069000601ec00385010bba349a003c06900f653fc03280030422002c52d8295297e019400384cb212a140c00d40078a0633a2001c63300160194001818702be04b4362835118e63f7c2ae80cf01da0024032811f0202001a01ac0650109003e318800f1c5a08940889110806715d48a7403180a638f2000c331000100aeadd8000804b043c000401781b20002009c115000100460478000801300040048011002e026404d808f070e01bc2db80250056004c83b81131d19004e01280170132004404d8009070e004c10d8ecb0cb63b4a015c001004a005c04780990022026c004838700de16dca488ecc804b005c04c809b01be0026000802b0062004400b809901b2023c06780230a8a002407d80a7004e067401292868013) (ReplayFast.packedGroup 1 0x80030136002c01e8007000a0004001809b00160a540c940078002000c04d800b0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35972 : (runProg 6 (evenMask 217) (s35972,get4 s35972 0) p35972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h56 h64 h68 h76 h84 h90 h106 h107 h109 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s35972 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,Z7398,(R u1 Z4 1)⟩,⟨(R u20 Z926 20),(R Z4969 u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,(R Z5522 u106 106),Z1871,Z1871⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6714 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z4254 u90 90),Z7613,(R (R Z270 u8 8) u22 22)⟩,⟨(R u57 Z1245 57),(R Z5208 u22 22),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2058,(R Z5643 u32 32),Z2058,Z2058⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6801 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4450 u32 32),Z7811,(R u76 Z520 76)⟩,⟨(R u126 Z1542 126),(R Z5303 u22 22),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5748,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3355,Z6887,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z723 7),(R Z4603 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1751,(R Z5408 u90 90),Z1751,Z1751⟩,⟨Z2598,(R Z5982 u68 68),Z2598,Z2598⟩,⟨Z3645,Z7153,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4055 u22 22),Z7463,(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z982 20) 24),(R Z4992 u106 106),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R u46 Z1926 46),(R Z5547 u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R Z2766 u125 125),(R Z6734 u68 68),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4300 u90 90),Z7672,(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),(R Z5229 u22 22),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2097 57),(R Z5667 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,(R Z6822 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z595 76),(R Z4477 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1600,(R (R Z5330 u90 90) u106 106),Z1600,Z1600⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5778 u106 106) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3422,Z6920,Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u32 32),Z4686,(R (R (R Z783 u8 8) u12 12) u32 32),(R (R (R Z783 u8 8) u12 12) u32 32)⟩,⟨Z1790,(R Z5439 u32 32),Z1790,Z1790⟩,⟨Z2635,Z6142,Z2635,Z2635⟩,⟨Z3716,Z7212,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4088 u107 107),(R Z7529 u28 28),(R u1 Z42 1)⟩,⟨Z1062,(R Z5014 u106 106),Z1062,Z1062⟩,⟨(R Z1972 u110 110),(R Z5596 u32 32),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u56 Z2830 56),(R Z6756 u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4362,(R Z7751 u28 28),(R u71 Z364 71)⟩,⟨Z1389,(R (R Z5249 u22 22) u107 107),Z1389,Z1389⟩,⟨Z2207,Z5694,Z2207,Z2207⟩,⟨(R u126 Z3200 126),(R Z6852 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z646,(R Z4520 u107 107),Z646,Z646⟩,⟨(R Z1657 u88 88),(R (R Z5354 u90 90) u107 107),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2499,(R Z5809 u107 107),Z2499,Z2499⟩,⟨Z3505,(R Z6999 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z804,(R (R Z4924 u22 22) u32 32),Z804,Z804⟩,⟨Z1824,(R (R Z5464 u106 106) u107 107),Z1824,Z1824⟩,⟨Z2658,Z6386,Z2658,Z2658⟩,⟨Z3784,(R Z7256 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4204 u22 22) u32 32),Z7577,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u88 88),(R Z5046 u127 127),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u71 Z2010 71),(R (R (R Z5616 u32 32) u106 106) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),(R Z6781 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4419 u127 127),Z7769,(R u65 Z430 65)⟩,⟨(R Z1473 u61 61),(R (R Z5273 u22 22) u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2266 u12 12),(R Z5718 u107 107),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3317,(R Z6869 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z689,(R Z4566 u106 106),Z689,Z689⟩,⟨(R u65 Z1704 65),(R (R Z5377 u90 90) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z5855,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,Z7100,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4943 u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1844,Z5497,Z1844,Z1844⟩,⟨(R u20 Z2675 20),Z6602,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3830,Z7290,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3884,Z7415,(R u1 Z11 1)⟩,⟨Z958,(R Z4978 u127 127),Z958,Z958⟩,⟨(R Z1897 u45 45),Z5528,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6718 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z290,(R (R Z4263 u32 32) u90 90),Z7617,Z290⟩,⟨(R u121 Z1277 121),(R (R Z5212 u22 22) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2071,(R (R Z5652 u32 32) u127 127),Z2071,Z2071⟩,⟨(R u57 Z3021 57),(R Z6806 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4455 u32 32),Z7821,(R u76 Z573 76)⟩,⟨Z1566,(R (R Z5312 u22 22) u127 127),Z1566,Z1566⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5755 u106 106) u107 107),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3375,Z6892,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),Z4650,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1760 u106 106),(R Z5418 u32 32),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2607,(R Z6002 u68 68),Z2607,Z2607⟩,⟨Z3661,Z7163,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4061,Z7488,(R u65 Z30 65)⟩,⟨Z1023,Z4997,Z1023,Z1023⟩,⟨Z1937,(R Z5554 u107 107),Z1937,Z1937⟩,⟨(R Z2771 u125 125),(R Z6741 u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4318 u32 32),(R Z7737 u28 28),(R u71 Z322 71)⟩,⟨Z1369,(R (R Z5234 u22 22) u127 127),Z1369,Z1369⟩,⟨(R u46 Z2141 46),(R Z5673 u107 107),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6839 u28 28) u68 68),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4486,Z599,Z599⟩,⟨(R Z1604 u127 127),(R (R Z5340 u32 32) u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2461,(R Z5784 u106 106),Z2461,Z2461⟩,⟨Z3428,Z6963,Z3428,Z3428⟩⟩,⟨⟨Z788,Z4695,Z788,Z788⟩,⟨Z1797,(R Z5445 u107 107),Z1797,Z1797⟩,⟨Z2642,Z6182,Z2642,Z2642⟩,⟨Z3729,Z7220,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4103,Z7540,(R u65 Z66 65)⟩,⟨Z1072,(R Z5019 u106 106),Z1072,Z1072⟩,⟨Z1977,(R Z5601 u32 32),Z1977,Z1977⟩,⟨Z2864,(R Z6760 u68 68),Z2864,Z2864⟩⟩,⟨⟨(R u1 Z389 1),Z4374,(R Z7755 u28 28),(R u1 Z389 1)⟩,⟨Z1393,(R (R Z5257 u22 22) u127 127),Z1393,Z1393⟩,⟨Z2242,Z5700,Z2242,Z2242⟩,⟨(R u126 Z3206 126),(R Z6857 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z657,Z4535,Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5361 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u110 110),(R (R Z5816 u107 107) u127 127),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3521,Z7014,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4928 u22 22) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,(R Z5471 u106 106),Z1828,Z1828⟩,⟨Z2662,(R Z6410 u28 28),Z2662,Z2662⟩,⟨Z3801,Z7265,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4218 u22 22) u107 107),(R Z7591 u28 28),Z194⟩,⟨(R Z1128 u88 88),(R (R Z5193 u22 22) u90 90),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u71 Z2018 71),(R (R Z5621 u32 32) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),(R Z6786 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z450,(R (R Z4429 u32 32) u106 106),Z7778,Z450⟩,⟨Z1485,(R (R Z5279 u22 22) u107 107),Z1485,Z1485⟩,⟨(R u76 Z2286 76),(R (R Z5724 u107 107) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3323,(R Z6874 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R Z701 u110 110),(R Z4571 u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1723,(R (R Z5383 u90 90) u107 107),Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R Z5862 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3606,Z7105,Z3606,Z3606⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z4951 u90 90) u127 127),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1849,Z5504,Z1849,Z1849⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6634,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3840,(R Z7322 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3915,Z7422,(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R (R Z4982 u32 32) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1903,Z5535,Z1903,Z1903⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6724 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R (R Z4274 u90 90) u106 106),Z7626,Z294⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5218 u22 22),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2079 u120 120),Z5657,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3031 57),(R Z6812 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4466 u32 32) u127 127),Z7828,(R u76 Z579 76)⟩,⟨(R Z1579 u23 23),(R Z5316 u90 90),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2408,(R Z5768 u106 106),Z2408,Z2408⟩,⟨Z3384,Z6896,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),Z4655,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u106 106),(R Z5422 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2612,(R Z6018 u68 68),Z2612,Z2612⟩,⟨Z3668,Z7172,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4069 u32 32),Z7497,(R u65 Z34 65)⟩,⟨(R Z1049 u23 23),(R Z5002 u106 106),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1954,Z5579,Z1954,Z1954⟩,⟨(R u126 Z2815 126),(R Z6745 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4323,(R Z7742 u28 28),(R u71 Z327 71)⟩,⟨Z1377,(R (R (R Z5238 u22 22) u32 32) u107 107),Z1377,Z1377⟩,⟨Z2151,(R Z5678 u107 107),Z2151,Z2151⟩,⟨Z3114,(R (R Z6843 u28 28) u68 68),Z3114,Z3114⟩⟩,⟨⟨Z628,Z4495,Z628,Z628⟩,⟨Z1639,(R (R Z5345 u32 32) u90 90),Z1639,Z1639⟩,⟨Z2485,(R Z5797 u107 107),Z2485,Z2485⟩,⟨Z3445,Z6976,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z796 76),(R Z4707 u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1816 u107 107),Z5452,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2646,Z6226,Z2646,Z2646⟩,⟨Z3756,Z7226,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4120 u127 127),Z7550,(R u65 Z70 65)⟩,⟨Z1107,(R (R Z5028 u107 107) u127 127),Z1107,Z1107⟩,⟨(R u7 Z1987 7),(R Z5606 u32 32),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z6769 u28 28) u68 68),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4383 u106 106),(R Z7760 u28 28),(R u1 Z398 1)⟩,⟨(R u76 Z1439 76),(R Z5263 u22 22),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2247,(R Z5707 u127 127),Z2247,Z2247⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6861 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4550 u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u65 Z1689 65),(R Z5367 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),(R Z5842 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7061,Z3564,Z3564⟩⟩,⟨⟨Z833,(R Z4933 u22 22),Z833,Z833⟩,⟨Z1832,(R Z5477 u107 107),Z1832,Z1832⟩,⟨Z2666,Z6430,Z2666,Z2666⟩,⟨Z3809,Z7270,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4231 u22 22),(R Z7595 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5197 u22 22) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R Z5633 u32 32),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),(R Z6791 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4434 u32 32) u107 107),Z7791,(R u76 Z467 76)⟩,⟨(R Z1496 u125 125),(R Z5292 u22 22),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u109 Z2332 109),(R Z5737 u127 127),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3328,(R Z6879 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z707 7),(R Z4582 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1732,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1732,Z1732⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5871 u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3613,(R Z7130 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z909,Z4955,Z909,Z909⟩,⟨Z1856,(R Z5510 u32 32),Z1856,Z1856⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6650,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3860,Z7339,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3935 u106 106),(R Z7448 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z973 20),(R Z4987 u32 32),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u109 Z1914 109),(R Z5541 u127 127),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2757,(R Z6728 u68 68),Z2757,Z2757⟩⟩,⟨⟨Z298,(R Z4286 u90 90),(R Z7647 u28 28),Z298⟩,⟨Z1341,(R Z5223 u22 22),Z1341,Z1341⟩,⟨Z2083,(R Z5662 u127 127),Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z6816 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4471,Z7844,(R u76 Z588 76)⟩,⟨Z1584,(R Z5323 u90 90),Z1584,Z1584⟩,⟨(R Z2423 u45 45),(R (R Z5773 u106 106) u127 127),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3390,Z6900,Z3390,Z3390⟩⟩,⟨⟨Z758,(R Z4670 u127 127),Z758,Z758⟩,⟨Z1773,(R (R Z5434 u32 32) u107 107),Z1773,Z1773⟩,⟨Z2623,Z6050,Z2623,Z2623⟩,⟨Z3691,Z7202,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4078,(R Z7524 u28 28),(R u1 Z38 1)⟩,⟨Z1054,Z5008,Z1054,Z1054⟩,⟨Z1963,(R Z5591 u32 32),Z1963,Z1963⟩,⟨Z2825,(R Z6750 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),Z4346,(R Z7746 u28 28),(R u71 Z331 71)⟩,⟨Z1384,(R (R Z5243 u22 22) u32 32),Z1384,Z1384⟩,⟨Z2194,Z5689,Z2194,Z2194⟩,⟨Z3119,(R (R Z6847 u28 28) u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u109 Z635 109),(R Z4514 u106 106),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1653 u88 88),(R (R Z5350 u32 32) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2489,(R Z5803 u107 107),Z2489,Z2489⟩,⟨Z3471,(R Z6995 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z800,(R Z4731 u127 127),Z800,Z800⟩,⟨Z1820,Z5457,Z1820,Z1820⟩,⟨Z2651,Z6370,Z2651,Z2651⟩,⟨Z3776,(R Z7252 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4195 u22 22),Z7563,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,Z5040,Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R (R Z5611 u32 32) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 (R u24 Z2885 24) 56),(R Z6774 u68 68),(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4399,(R Z7764 u28 28),(R u65 Z422 65)⟩,⟨Z1461,(R (R (R Z5268 u22 22) u106 106) u107 107),Z1461,Z1461⟩,⟨Z2254,(R Z5712 u106 106),Z2254,Z2254⟩,⟨(R u126 Z3302 126),(R Z6865 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z681,(R (R Z4555 u106 106) u107 107),Z681,Z681⟩,⟨(R u65 Z1698 65),(R (R Z5372 u90 90) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2524 57),Z5848,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3572,Z7090,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4939 u32 32) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,Z5490,Z1836,Z1836⟩,⟨(R u56 Z2671 56),(R Z6538 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3826,Z7285,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4239 u22 22),Z7608,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R (R Z5203 u22 22) u90 90),Z1235,Z1235⟩,⟨(R u56 Z2044 56),(R Z5638 u32 32),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2962 121),(R Z6797 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4443 u32 32),Z7802,(R Z514 u12 12)⟩,⟨(R u126 Z1530 126),(R (R Z5297 u22 22) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z5742 u127 127),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3341,(R Z6883 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4587 u106 106) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1739,(R Z5401 u90 90),Z1739,Z1739⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5966 u68 68),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3635,Z7145,Z3635,Z3635⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4960,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1867 u68 68),(R Z5515 u32 32),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2695,Z6694,Z2695,Z2695⟩,⟨Z3864,(R Z7357 u28 28),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,Z7403,(R u1 Z5 1)⟩,⟨(R Z943 u23 23),Z4972,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1893 u45 45),(R Z5523 u107 107),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6715 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z287,(R Z4260 u90 90),Z7614,Z287⟩,⟨(R u57 Z1248 57),(R (R Z5209 u22 22) u32 32),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2061,(R Z5645 u32 32),Z2061,Z2061⟩,⟨Z3018,(R Z6802 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z522 76),(R Z4451 u32 32),Z7812,(R u76 Z522 76)⟩,⟨(R u126 Z1546 126),(R Z5305 u22 22),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5749 u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3359,Z6888,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),(R Z4614 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,(R Z5410 u90 90),Z1754,Z1754⟩,⟨Z2599,(R (R Z5990 u28 28) u68 68),Z2599,Z2599⟩,⟨Z3647,Z7154,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4056 u22 22),Z7466,(R u65 Z27 65)⟩,⟨(R u24 (R u20 Z983 20) 24),(R Z4993 u107 107),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨Z1928,(R Z5549 u106 106),Z1928,Z1928⟩,⟨(R Z2767 u125 125),(R Z6735 u68 68),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4306 u90 90),(R Z7733 u28 28),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),(R Z5230 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2099 57),(R Z5668 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6823 u68 68),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4478 u107 107),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1601 u127 127),(R (R Z5331 u90 90) u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2454,(R Z5779 u106 106),Z2454,Z2454⟩,⟨Z3424,Z6938,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u32 32),Z4687,(R (R (R Z784 u8 8) u12 12) u32 32),(R (R (R Z784 u8 8) u12 12) u32 32)⟩,⟨Z1791,(R (R Z5442 u32 32) u127 127),Z1791,Z1791⟩,⟨Z2637,Z6158,Z2637,Z2637⟩,⟨Z3718,Z7213,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4094,(R Z7530 u28 28),(R u1 Z43 1)⟩,⟨Z1064,(R Z5015 u106 106),Z1064,Z1064⟩,⟨(R Z1974 u110 110),(R (R Z5597 u32 32) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2836,(R Z6757 u68 68),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z369 71),Z4363,(R Z7752 u28 28),(R u71 Z369 71)⟩,⟨Z1390,(R Z5252 u22 22),Z1390,Z1390⟩,⟨Z2210,Z5696,Z2210,Z2210⟩,⟨(R u126 Z3201 126),(R Z6853 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z652,Z4529,Z652,Z652⟩,⟨(R Z1658 u88 88),(R Z5357 u90 90),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2500,(R (R Z5810 u107 107) u127 127),Z2500,Z2500⟩,⟨Z3512,(R Z7000 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z808,(R Z4925 u22 22),Z808,Z808⟩,⟨Z1825,(R Z5466 u106 106),Z1825,Z1825⟩,⟨Z2659,Z6390,Z2659,Z2659⟩,⟨Z3786,Z7258,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4206 u22 22),(R Z7588 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1125 u88 88),Z5049,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u71 Z2012 71),(R (R Z5618 u32 32) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),(R (R Z6783 u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4422 u32 32),Z7771,(R u65 Z431 65)⟩,⟨Z1476,(R (R Z5275 u22 22) u106 106),Z1476,Z1476⟩,⟨(R Z2267 u12 12),(R Z5719 u107 107),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3319,(R Z6870 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z692,(R Z4567 u106 106),Z692,Z692⟩,⟨Z1712,(R (R Z5378 u90 90) u106 106),Z1712,Z1712⟩,⟨(R u121 Z2542 121),(R Z5856 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,Z7102,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z856 65),(R Z4945 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1845,(R Z5498 u127 127),Z1845,Z1845⟩,⟨(R u20 Z2676 20),Z6610,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3833,Z7292,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,Z7416,(R u1 Z12 1)⟩,⟨Z961,(R Z4979 u32 32),Z961,Z961⟩,⟨(R u109 Z1899 109),Z5530,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2719,(R Z6719 u68 68),Z2719,Z2719⟩⟩,⟨⟨Z291,(R Z4265 u90 90),Z7622,Z291⟩,⟨(R u121 Z1279 121),(R (R Z5213 u22 22) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2074,(R Z5653 u106 106),Z2074,Z2074⟩,⟨(R u57 Z3022 57),(R (R Z6808 u28 28) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4462 u32 32),Z7822,(R u76 Z575 76)⟩,⟨Z1569,(R Z5313 u90 90),Z1569,Z1569⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5757 u106 106) u107 107),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3376,Z6893,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z740 71),Z4651,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1761,Z5419,Z1761,Z1761⟩,⟨Z2608,(R Z6006 u68 68),Z2608,Z2608⟩,⟨Z3663,Z7165,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4062,(R Z7491 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z1044 u22 22) u23 23),Z4998,(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨(R u46 Z1942 46),Z5570,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z2803 126),(R Z6742 u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4319 u32 32),(R Z7739 u28 28),(R u71 Z324 71)⟩,⟨Z1372,(R (R Z5235 u22 22) u32 32),Z1372,Z1372⟩,⟨Z2145,(R Z5674 u107 107),Z2145,Z2145⟩,⟨Z3105,(R (R Z6840 u28 28) u68 68),Z3105,Z3105⟩⟩,⟨⟨Z620,Z4490,Z620,Z620⟩,⟨(R Z1605 u127 127),(R (R Z5341 u32 32) u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2463,(R (R Z5785 u106 106) u127 127),Z2463,Z2463⟩,⟨Z3430,Z6964,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z790 76),Z4696,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1813 u107 107),Z5448,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2643,Z6206,Z2643,Z2643⟩,⟨Z3750,Z7222,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4108,Z7544,(R u65 Z67 65)⟩,⟨Z1073,(R (R Z5020 u106 106) u127 127),Z1073,Z1073⟩,⟨(R u7 Z1981 7),(R Z5602 u32 32),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6761 u68 68),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4379,(R Z7756 u28 28),(R u1 Z392 1)⟩,⟨(R u76 Z1426 76),(R (R Z5258 u22 22) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2243,(R Z5701 u127 127),Z2243,Z2243⟩,⟨(R u126 Z3208 126),(R Z6858 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u46 Z659 46),Z4539,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u1 Z1672 1),(R (R Z5362 u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2504 u110 110),Z5838,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3522,Z7040,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z823 1),(R Z4930 u22 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,(R (R Z5472 u106 106) u127 127),Z1829,Z1829⟩,⟨Z2663,Z6418,Z2663,Z2663⟩,⟨Z3803,Z7267,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4226 u22 22),(R Z7592 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5194 u22 22) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R (R Z5623 u32 32) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),(R Z6787 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z459,(R (R Z4430 u32 32) u106 106),Z7779,Z459⟩,⟨Z1487,(R (R Z5280 u22 22) u107 107),Z1487,Z1487⟩,⟨(R u76 Z2287 76),Z5732,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3324,(R Z6875 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R Z702 u110 110),(R Z4573 u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1724,(R (R Z5385 u90 90) u107 107),Z1724,Z1724⟩,⟨(R u121 Z2550 121),Z5864,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,Z7106,Z3610,Z3610⟩⟩,⟨⟨Z873,Z4952,Z873,Z873⟩,⟨Z1850,(R Z5505 u127 127),Z1850,Z1850⟩,⟨Z2680,Z6638,Z2680,Z2680⟩,⟨Z3854,Z7325,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3919,Z7428,(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R Z4984 u32 32),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u109 Z1905 109),Z5536,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6725 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R (R Z4275 u90 90) u106 106),Z7627,Z295⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5220 u22 22),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),Z5658,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3032 57),(R Z6813 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4467 u32 32) u127 127),Z7829,(R u76 Z582 76)⟩,⟨Z1580,(R (R Z5317 u90 90) u106 106),Z1580,Z1580⟩,⟨Z2418,(R Z5769 u106 106),Z2418,Z2418⟩,⟨Z3385,Z6897,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),Z4658,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z5431 u32 32),Z1765,Z1765⟩,⟨Z2613,(R Z6022 u68 68),Z2613,Z2613⟩,⟨Z3670,Z7176,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z35,(R Z4071 u32 32),Z7499,Z35⟩,⟨Z1050,Z5005,Z1050,Z1050⟩,⟨Z1957,(R Z5587 u32 32),Z1957,Z1957⟩,⟨(R u126 Z2816 126),(R Z6746 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4330 u106 106),(R Z7743 u28 28),(R u71 Z328 71)⟩,⟨Z1378,(R (R Z5240 u22 22) u32 32),Z1378,Z1378⟩,⟨(R u46 Z2154 46),(R (R Z5679 u107 107) u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3115,(R (R Z6844 u28 28) u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u109 Z629 109),Z4506,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1642,(R (R Z5346 u32 32) u90 90),Z1642,Z1642⟩,⟨Z2486,(R Z5800 u107 107),Z2486,Z2486⟩,⟨Z3446,(R Z6992 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z797 76),Z4715,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1817 u107 107),(R Z5453 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2647,Z6286,Z2647,Z2647⟩,⟨Z3757,(R Z7248 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4189 u22 22) u90 90),Z7557,(R u65 Z71 65)⟩,⟨Z1108,Z5036,Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R (R Z5607 u32 32) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6771 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4384 u106 106),(R Z7761 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5264 u22 22),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2248,(R (R Z5708 u106 106) u107 107),Z2248,Z2248⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6862 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4551 u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1692 65),(R Z5368 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z5843,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,Z7075,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z840 65),(R Z4935 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,(R Z5479 u107 107),Z1833,Z1833⟩,⟨(R u56 Z2667 56),Z6434,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3818,Z7273,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4232 u22 22),(R Z7596 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5198 u22 22) u90 90) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,(R Z5634 u32 32),Z2030,Z2030⟩,⟨(R u121 Z2956 121),(R Z6793 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4435 u32 32) u107 107),Z7798,(R u76 Z477 76)⟩,⟨(R Z1497 u125 125),(R Z5293 u22 22),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2334 109),Z5738,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3335,(R Z6880 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z710 7),(R Z4583 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,(R Z5397 u90 90),Z1734,Z1734⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5954 u68 68),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3620,(R Z7132 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4956 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1858,(R (R Z5511 u32 32) u106 106),Z1858,Z1858⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6682,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3861,Z7342,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3939 u107 107),(R Z7450 u28 28),(R u65 Z23 65)⟩,⟨(R u24 (R u20 Z976 20) 24),(R Z4989 u32 32),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨Z1920,(R (R Z5542 u106 106) u107 107),Z1920,Z1920⟩,⟨Z2758,(R Z6729 u68 68),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z308 7),(R Z4291 u90 90),(R Z7650 u28 28),(R u7 Z308 7)⟩,⟨Z1355,(R Z5224 u22 22),Z1355,Z1355⟩,⟨(R u57 Z2086 57),(R (R Z5663 u106 106) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),(R Z6817 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4473 u106 106),Z7849,(R u76 Z591 76)⟩,⟨Z1585,(R (R Z5326 u90 90) u127 127),Z1585,Z1585⟩,⟨Z2426,(R Z5774 u106 106),Z2426,Z2426⟩,⟨Z3412,Z6904,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u32 32),(R Z4671 u127 127),(R (R (R Z779 u8 8) u12 12) u32 32),(R (R (R Z779 u8 8) u12 12) u32 32)⟩,⟨Z1787,(R Z5436 u32 32),Z1787,Z1787⟩,⟨Z2625,Z6098,Z2625,Z2625⟩,⟨Z3696,(R Z7205 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4082 u106 106),(R Z7525 u28 28),(R u1 Z39 1)⟩,⟨Z1056,Z5010,Z1056,Z1056⟩,⟨Z1966,(R Z5592 u32 32),Z1966,Z1966⟩,⟨(R u56 Z2826 56),(R Z6751 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4347,(R Z7747 u28 28),(R u71 Z332 71)⟩,⟨Z1385,(R (R Z5245 u22 22) u32 32),Z1385,Z1385⟩,⟨Z2196,Z5691,Z2196,Z2196⟩,⟨Z3120,(R Z6848 u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u109 Z638 109),(R Z4515 u106 106),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1654 u88 88),(R (R (R Z5351 u32 32) u90 90) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2490,(R Z5805 u107 107),Z2490,Z2490⟩,⟨Z3472,(R Z6996 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z4921 u22 22) u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1821,Z5458,Z1821,Z1821⟩,⟨Z2655,Z6374,Z2655,Z2655⟩,⟨Z3778,(R Z7253 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4199 u22 22),Z7566,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R Z5041 u127 127),Z1119,Z1119⟩,⟨(R u7 Z1996 7),(R (R Z5612 u32 32) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 (R u24 Z2888 24) 56),(R Z6775 u68 68),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4403,(R Z7765 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5270 u22 22) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2256,(R Z5713 u106 106),Z2256,Z2256⟩,⟨(R u126 Z3303 126),(R Z6866 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z683,(R Z4562 u106 106),Z683,Z683⟩,⟨(R u65 Z1700 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2525 57),(R Z5849 u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3574,Z7092,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),(R Z4940 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,Z5492,Z1837,Z1837⟩,⟨(R u56 Z2672 56),(R Z6542 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3827,Z7286,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z247,(R Z4246 u22 22),Z7609,Z247⟩,⟨(R u57 Z1239 57),(R (R Z5204 u22 22) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2047 56),(R Z5639 u32 32),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2963 121),(R Z6798 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4445 u32 32),Z7806,(R Z515 u12 12)⟩,⟨(R u126 Z1535 126),(R Z5299 u22 22),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z5743,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3351,Z6884,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),(R Z4594 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,(R (R Z5402 u90 90) u127 127),Z1741,Z1741⟩,⟨Z2587,(R Z5970 u68 68),Z2587,Z2587⟩,⟨Z3641,Z7147,Z3641,Z3641⟩⟩,⟨⟨(R Z915 u90 90),(R Z4966 u32 32),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1868 u68 68),(R Z5516 u32 32),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2700,Z6702,Z2700,Z2700⟩,⟨Z3866,(R Z7359 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,Z7409,(R u1 Z6 1)⟩,⟨Z954,Z4973,Z954,Z954⟩,⟨Z1894,Z5525,Z1894,Z1894⟩,⟨(R Z2716 u84 84),(R Z6716 u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z288,(R (R Z4261 u32 32) u90 90),Z7615,Z288⟩,⟨(R u121 Z1274 121),(R Z5210 u22 22),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2067,(R (R Z5646 u32 32) u127 127),Z2067,Z2067⟩,⟨(R u57 Z3019 57),(R Z6804 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4452 u32 32),Z7813,(R u76 Z525 76)⟩,⟨(R Z1547 u90 90),(R Z5308 u22 22),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5752 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3372,Z6889,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4618 u107 107) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1757,(R Z5413 u90 90),Z1757,Z1757⟩,⟨Z2602,(R Z5994 u68 68),Z2602,Z2602⟩,⟨Z3651,Z7155,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4059 u90 90),Z7469,(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z989 20) 24),Z4995,(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨Z1931,(R (R Z5550 u106 106) u127 127),Z1931,Z1931⟩,⟨(R Z2769 u125 125),(R (R Z6738 u28 28) u68 68),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4307 u90 90),(R Z7734 u28 28),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),(R Z5231 u22 22),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5670 u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6824 u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4479 u107 107),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R Z1602 u127 127),(R Z5336 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u46 Z2456 46),(R Z5781 u106 106),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3425,Z6953,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z785 76),Z4688,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1792,Z5443,Z1792,Z1792⟩,⟨Z2638,Z6162,Z2638,Z2638⟩,⟨Z3719,(R Z7217 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4097,Z7537,(R u1 Z44 1)⟩,⟨Z1067,(R Z5016 u106 106),Z1067,Z1067⟩,⟨(R Z1975 u110 110),(R (R Z5598 u32 32) u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2851 u23 23),(R Z6758 u68 68),(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R Z4366 u127 127),(R Z7753 u28 28),(R (R Z386 u68 68) u88 88)⟩,⟨Z1391,(R Z5254 u22 22),Z1391,Z1391⟩,⟨Z2212,(R Z5697 u127 127),Z2212,Z2212⟩,⟨(R u126 Z3203 126),(R Z6854 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z653,Z4530,Z653,Z653⟩,⟨Z1659,(R Z5358 u90 90),Z1659,Z1659⟩,⟨(R Z2501 u110 110),(R Z5812 u107 107),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3517,Z7009,Z3517,Z3517⟩⟩,⟨⟨Z811,(R Z4926 u22 22),Z811,Z811⟩,⟨Z1826,(R Z5467 u106 106),Z1826,Z1826⟩,⟨Z2660,Z6394,Z2660,Z2660⟩,⟨Z3787,Z7261,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4215 u22 22) u106 106),(R Z7589 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u88 88),(R Z5050 u127 127),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u71 Z2013 71),(R (R Z5619 u32 32) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),(R Z6784 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,(R Z4423 u32 32),Z7772,Z436⟩,⟨Z1481,(R (R (R Z5276 u22 22) u106 106) u127 127),Z1481,Z1481⟩,⟨(R Z2268 u12 12),(R Z5720 u107 107),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3320,(R Z6871 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z695,(R Z4569 u106 106),Z695,Z695⟩,⟨Z1714,(R (R Z5380 u90 90) u106 106),Z1714,Z1714⟩,⟨(R u121 Z2544 121),Z5858,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3593,Z7103,Z3593,Z3593⟩⟩,⟨⟨Z859,(R Z4946 u90 90),Z859,Z859⟩,⟨Z1846,Z5501,Z1846,Z1846⟩,⟨(R u56 Z2677 56),Z6622,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3835,Z7312,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3907 u22 22),Z7420,(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R Z4980 u32 32),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1900,(R Z5531 u127 127),Z1900,Z1900⟩,⟨Z2735,(R (R Z6721 u28 28) u68 68),Z2735,Z2735⟩⟩,⟨⟨Z292,(R Z4266 u90 90),Z7623,Z292⟩,⟨(R u121 Z1280 121),(R Z5215 u22 22),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2077 u120 120),(R Z5654 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3029 57),(R Z6810 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4463 u32 32),Z7823,(R u76 Z576 76)⟩,⟨Z1572,(R (R Z5314 u32 32) u90 90),Z1572,Z1572⟩,⟨Z2401,(R (R Z5759 u106 106) u107 107),Z2401,Z2401⟩,⟨Z3380,Z6894,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z742 71),Z4652,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u106 106),Z5420,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2610,(R Z6010 u68 68),Z2610,Z2610⟩,⟨Z3665,Z7168,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4067,Z7494,(R u65 Z32 65)⟩,⟨(R (R Z1046 u22 22) u23 23),Z5000,(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨Z1951,Z5575,Z1951,Z1951⟩,⟨(R u126 Z2806 126),(R Z6743 u68 68),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4321,(R Z7740 u28 28),(R u71 Z325 71)⟩,⟨Z1375,(R (R Z5236 u22 22) u32 32),Z1375,Z1375⟩,⟨(R u46 Z2147 46),(R Z5675 u107 107),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3106,(R (R Z6841 u28 28) u68 68),Z3106,Z3106⟩⟩,⟨⟨(R Z621 u45 45),Z4492,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1633,(R (R (R Z5342 u32 32) u90 90) u106 106),Z1633,Z1633⟩,⟨(R u46 Z2469 46),(R (R Z5788 u106 106) u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3441,Z6965,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z791 76),Z4703,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1814,Z5449,Z1814,Z1814⟩,⟨Z2644,Z6218,Z2644,Z2644⟩,⟨Z3752,Z7223,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,Z7547,(R u65 Z68 65)⟩,⟨Z1074,(R Z5023 u107 107),Z1074,Z1074⟩,⟨(R u7 Z1984 7),(R Z5603 u32 32),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6762 u68 68),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z395 1),Z4380,(R Z7757 u28 28),(R u1 Z395 1)⟩,⟨Z1427,(R Z5261 u22 22),Z1427,Z1427⟩,⟨Z2244,Z5703,Z2244,Z2244⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z6859 u68 68),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z663,Z4547,Z663,Z663⟩,⟨(R u1 Z1674 1),(R (R Z5363 u90 90) u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2506 u110 110),Z5839,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3524,Z7045,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z827 1),(R Z4931 u22 22),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1830,(R Z5474 u107 107),Z1830,Z1830⟩,⟨Z2664,Z6422,Z2664,Z2664⟩,⟨Z3805,Z7268,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4228 u22 22),(R Z7593 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5195 u22 22) u32 32) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R (R (R Z5624 u32 32) u107 107) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),(R Z6788 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z460,(R (R Z4431 u32 32) u106 106),Z7787,Z460⟩,⟨Z1490,(R (R Z5281 u22 22) u107 107),Z1490,Z1490⟩,⟨(R u76 Z2288 76),Z5734,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3325,(R Z6876 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R Z703 u110 110),(R Z4575 u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1726,(R (R Z5386 u90 90) u107 107),Z1726,Z1726⟩,⟨(R u121 Z2551 121),(R Z5865 u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,Z7112,Z3611,Z3611⟩⟩,⟨⟨(R u20 Z879 20),(R Z4953 u32 32),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1852,(R Z5508 u127 127),Z1852,Z1852⟩,⟨(R u20 Z2681 20),Z6642,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3858,Z7336,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3923 u32 32),(R Z7445 u28 28),(R u65 Z20 65)⟩,⟨Z969,(R Z4985 u32 32),Z969,Z969⟩,⟨(R u109 Z1908 109),Z5538,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6726 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z296,(R (R Z4276 u90 90) u106 106),Z7628,Z296⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5221 u22 22) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2081 u120 120),Z5659,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3033 57),(R Z6814 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4469,Z7830,(R u76 Z584 76)⟩,⟨Z1581,(R (R Z5318 u90 90) u107 107),Z1581,Z1581⟩,⟨Z2420,(R Z5770 u106 106),Z2420,Z2420⟩,⟨Z3386,Z6898,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),Z4659,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1767,(R Z5432 u32 32),Z1767,Z1767⟩,⟨Z2619,(R Z6026 u68 68),Z2619,Z2619⟩,⟨Z3689,Z7189,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4073,(R Z7502 u28 28),(R u1 Z36 1)⟩,⟨Z1051,Z5006,Z1051,Z1051⟩,⟨Z1960,(R (R Z5588 u32 32) u106 106),Z1960,Z1960⟩,⟨(R u126 Z2818 126),(R Z6748 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4334 u107 107),(R Z7744 u28 28),(R u71 Z329 71)⟩,⟨Z1379,(R (R Z5241 u22 22) u32 32),Z1379,Z1379⟩,⟨(R Z2160 u58 58),Z5687,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3117,(R (R Z6845 u28 28) u68 68),Z3117,Z3117⟩⟩,⟨⟨Z631,Z4508,Z631,Z631⟩,⟨Z1644,(R (R Z5347 u32 32) u90 90),Z1644,Z1644⟩,⟨Z2487,(R (R Z5801 u107 107) u127 127),Z2487,Z2487⟩,⟨Z3469,(R Z6993 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z798,Z4716,Z798,Z798⟩,⟨Z1818,(R Z5454 u106 106),Z1818,Z1818⟩,⟨Z2648,Z6342,Z2648,Z2648⟩,⟨Z3763,(R Z7249 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4191 u22 22) u90 90),Z7561,(R Z87 u68 68)⟩,⟨Z1109,Z5037,Z1109,Z1109⟩,⟨(R u7 Z1992 7),(R (R (R Z5608 u32 32) u106 106) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2877 u127 127),(R Z6772 u68 68),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4386 u107 107),(R Z7762 u28 28),(R u65 Z418 65)⟩,⟨Z1447,(R Z5266 u22 22),Z1447,Z1447⟩,⟨Z2250,(R Z5710 u106 106),Z2250,Z2250⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6863 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z679,(R (R Z4553 u106 106) u107 107),Z679,Z679⟩,⟨(R u65 Z1694 65),(R Z5369 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2516 57),Z5845,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3568,Z7082,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4936 u22 22) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,(R (R Z5480 u107 107) u127 127),Z1834,Z1834⟩,⟨Z2668,Z6442,Z2668,Z2668⟩,⟨Z3823,Z7275,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4235 u22 22),Z7605,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5201 u22 22) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2036 56),(R Z5636 u32 32),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2957 121),(R Z6794 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4436 u32 32) u107 107),Z7799,(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1498 u125 125),(R Z5294 u22 22),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 Z2336 109),Z5739,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3337,(R Z6881 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z713 7),(R Z4584 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,(R Z5398 u90 90),Z1735,Z1735⟩,⟨(R Z2584 u58 58),(R Z5958 u68 68),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3632,(R Z7135 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4957 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1861,(R (R Z5512 u32 32) u107 107),Z1861,Z1861⟩,⟨(R u20 Z2686 20),Z6686,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3862,(R Z7354 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3947,(R Z7451 u28 28),(R u65 Z24 65)⟩,⟨(R u24 (R u20 Z977 20) 24),(R (R Z4990 u32 32) u127 127),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨Z1924,(R Z5544 u106 106),Z1924,Z1924⟩,⟨Z2761,(R Z6731 u68 68),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z315 7),(R Z4295 u90 90),Z7665,(R u7 Z315 7)⟩,⟨Z1358,(R (R Z5225 u22 22) u106 106),Z1358,Z1358⟩,⟨(R u57 Z2091 57),(R Z5665 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3059 121),(R (R Z6819 u28 28) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4474 u106 106),Z7851,(R u76 (R Z593 u68 68) 76)⟩,⟨Z1590,(R (R Z5327 u32 32) u90 90),Z1590,Z1590⟩,⟨(R u109 Z2429 109),(R Z5775 u106 106),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3413,Z6918,Z3413,Z3413⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z4675,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1788,(R Z5437 u32 32),Z1788,Z1788⟩,⟨Z2632,Z6102,Z2632,Z2632⟩,⟨Z3708,Z7210,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4084 u106 106),(R Z7526 u28 28),(R u1 Z40 1)⟩,⟨Z1058,(R Z5011 u127 127),Z1058,Z1058⟩,⟨Z1969,(R Z5593 u32 32),Z1969,Z1969⟩,⟨(R u56 Z2827 56),(R Z6752 u68 68),(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4350,(R Z7749 u28 28),(R u71 Z333 71)⟩,⟨Z1386,(R (R (R Z5246 u22 22) u32 32) u127 127),Z1386,Z1386⟩,⟨Z2198,(R Z5692 u127 127),Z2198,Z2198⟩,⟨Z3121,(R Z6849 u68 68),Z3121,Z3121⟩⟩,⟨⟨(R u109 Z641 109),(R Z4518 u107 107),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1655,(R Z5352 u90 90),Z1655,Z1655⟩,⟨Z2497,(R (R Z5806 u107 107) u127 127),Z2497,Z2497⟩,⟨Z3477,(R Z6997 u28 28),Z3477,Z3477⟩⟩,⟨⟨(R u76 Z802 76),(R Z4922 u22 22),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1822,Z5460,Z1822,Z1822⟩,⟨Z2656,Z6378,Z2656,Z2656⟩,⟨Z3780,(R Z7254 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4202 u22 22) u32 32),(R Z7568 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,Z5043,Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R (R Z5613 u32 32) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 (R u24 Z2897 24) 56),(R Z6779 u68 68),(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩⟩,⟨⟨(R u65 Z427 65),Z4407,(R Z7767 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5271 u22 22) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2259,(R Z5715 u106 106),Z2259,Z2259⟩,⟨(R u126 Z3306 126),(R Z6867 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z684,(R Z4563 u106 106),Z684,Z684⟩,⟨(R u65 Z1701 65),(R (R Z5375 u90 90) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),(R Z5852 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,(R Z7097 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),(R Z4941 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1838,(R Z5493 u127 127),Z1838,Z1838⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6562 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3828,Z7288,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R Z4247 u22 22),Z7610,(R (R Z268 u8 8) u22 22)⟩,⟨(R u57 Z1242 57),(R (R Z5206 u22 22) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2052 u8 8),(R Z5641 u32 32),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6799 u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4446 u32 32),Z7808,(R Z518 u12 12)⟩,⟨(R u126 Z1536 126),(R Z5301 u22 22),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z5745,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3352,Z6885,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),(R Z4598 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R Z5406 u90 90),Z1744,Z1744⟩,⟨Z2589,(R Z5974 u68 68),Z2589,Z2589⟩,⟨Z3642,Z7149,Z3642,Z3642⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4967,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1869 u68 68),(R Z5519 u32 32),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2706,Z6710,Z2706,Z2706⟩,⟨Z3868,(R Z7360 u28 28),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R Z7413 u28 28),(R u1 Z7 1)⟩,⟨Z956,Z4975,Z956,Z956⟩,⟨(R Z1895 u45 45),Z5526,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6717 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z289,(R (R Z4262 u32 32) u90 90),Z7616,Z289⟩,⟨(R u121 Z1276 121),(R Z5211 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2069,(R Z5648 u32 32),Z2069,Z2069⟩,⟨(R u57 Z3020 57),(R Z6805 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4454 u32 32),Z7817,(R Z545 u107 107)⟩,⟨Z1553,(R (R Z5309 u22 22) u127 127),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5754 u106 106) u107 107),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3373,(R Z6891 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4619 u107 107) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1759 u106 106),(R (R Z5414 u90 90) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2605,(R Z5998 u68 68),Z2605,Z2605⟩,⟨Z3656,Z7156,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4060 u90 90),Z7471,(R u65 Z29 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z4996,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u46 Z1935 46),(R Z5552 u107 107),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2770 u125 125),(R Z6740 u68 68),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4311 u90 90) u127 127),(R Z7736 u28 28),(R u71 Z321 71)⟩,⟨Z1368,(R Z5233 u22 22),Z1368,Z1368⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5671 u106 106) u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6827 u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4480 u107 107),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1603 u127 127),(R (R Z5339 u90 90) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2459,(R (R Z5782 u106 106) u127 127),Z2459,Z2459⟩,⟨Z3427,(R Z6961 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z787,(R Z4691 u127 127),Z787,Z787⟩,⟨Z1794,(R Z5444 u106 106),Z1794,Z1794⟩,⟨Z2640,Z6166,Z2640,Z2640⟩,⟨Z3722,Z7219,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4099,Z7539,(R u1 Z45 1)⟩,⟨Z1070,(R Z5017 u106 106),Z1070,Z1070⟩,⟨(R Z1976 u110 110),(R (R Z5599 u32 32) u107 107),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2863,(R Z6759 u68 68),Z2863,Z2863⟩⟩,⟨⟨Z387,(R Z4371 u32 32),(R Z7754 u28 28),Z387⟩,⟨Z1392,(R Z5256 u22 22),Z1392,Z1392⟩,⟨Z2213,Z5698,Z2213,Z2213⟩,⟨(R u126 Z3204 126),(R Z6856 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z654,Z4531,Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5359 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2502 u110 110),(R (R Z5813 u107 107) u127 127),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3519,Z7010,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4927 u22 22) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,(R Z5469 u106 106),Z1827,Z1827⟩,⟨Z2661,Z6398,Z2661,Z2661⟩,⟨Z3789,Z7262,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4216 u22 22) u106 106),(R Z7590 u28 28),(R (R Z163 u8 8) u12 12)⟩,⟨Z1127,Z5052,Z1127,Z1127⟩,⟨(R u71 Z2016 71),(R (R Z5620 u32 32) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6785 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z440,(R Z4426 u32 32),Z7777,Z440⟩,⟨Z1484,(R (R Z5278 u22 22) u107 107),Z1484,Z1484⟩,⟨Z2285,(R Z5721 u107 107),Z2285,Z2285⟩,⟨Z3321,(R Z6872 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R Z700 u110 110),(R Z4570 u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1720,(R (R (R Z5381 u90 90) u106 106) u127 127),Z1720,Z1720⟩,⟨(R u121 Z2547 121),(R Z5859 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z7104,Z3596,Z3596⟩⟩,⟨⟨Z864,(R Z4948 u90 90),Z864,Z864⟩,⟨Z1847,(R Z5502 u127 127),Z1847,Z1847⟩,⟨(R u56 Z2678 56),Z6626,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3837,Z7313,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3911 u90 90),Z7421,(R u1 Z16 1)⟩,⟨(R Z966 u84 84),(R (R Z4981 u32 32) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u109 Z1902 109),(R Z5532 u106 106),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6723 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R Z4271 u90 90),Z7625,Z293⟩,⟨(R Z1282 u90 90),(R Z5216 u22 22),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2078,Z5656,Z2078,Z2078⟩,⟨(R u57 Z3030 57),(R Z6811 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4464 u32 32),Z7825,(R u76 Z578 76)⟩,⟨(R (R Z1574 u23 23) u32 32),(R Z5315 u90 90),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2407,(R (R (R Z5760 u106 106) u107 107) u127 127),Z2407,Z2407⟩,⟨Z3382,Z6895,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),Z4654,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1763 u106 106),(R Z5421 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2611,(R Z6014 u68 68),Z2611,Z2611⟩,⟨Z3666,Z7170,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4068,Z7496,(R u65 Z33 65)⟩,⟨(R (R Z1047 u22 22) u23 23),(R Z5001 u127 127),(R (R Z1047 u22 22) u23 23),(R (R Z1047 u22 22) u23 23)⟩,⟨Z1953,(R Z5576 u127 127),Z1953,Z1953⟩,⟨(R u126 Z2807 126),(R Z6744 u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4322,(R Z7741 u28 28),(R u71 Z326 71)⟩,⟨Z1376,(R (R (R Z5237 u22 22) u32 32) u106 106),Z1376,Z1376⟩,⟨(R u46 Z2149 46),(R Z5676 u107 107),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3107,(R (R Z6842 u28 28) u68 68),Z3107,Z3107⟩⟩,⟨⟨(R Z625 u45 45),Z4494,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1638,(R (R (R Z5343 u32 32) u90 90) u107 107),Z1638,Z1638⟩,⟨Z2472,(R Z5796 u107 107),Z2472,Z2472⟩,⟨Z3443,Z6968,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z795 76),Z4704,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1815 u107 107),Z5450,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2645,Z6222,Z2645,Z2645⟩,⟨Z3754,Z7224,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4119 u127 127),Z7548,(R u65 Z69 65)⟩,⟨Z1075,(R Z5025 u107 107),Z1075,Z1075⟩,⟨(R u7 Z1986 7),(R Z5604 u32 32),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2874 u120 120),(R Z6764 u68 68),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4382 u106 106),(R Z7759 u28 28),(R u1 Z396 1)⟩,⟨(R u76 Z1430 76),(R Z5262 u22 22),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2245,(R Z5704 u127 127),Z2245,Z2245⟩,⟨Z3231,(R Z6860 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u46 Z665 46),(R Z4549 u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u1 Z1675 1),(R Z5366 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,Z5841,Z2507,Z2507⟩,⟨Z3563,Z7046,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z828 1),(R Z4932 u22 22),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1831,(R Z5475 u107 107),Z1831,Z1831⟩,⟨Z2665,Z6426,Z2665,Z2665⟩,⟨Z3806,Z7269,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4229 u22 22),(R Z7594 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5196 u22 22) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R Z5632 u32 32),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),(R Z6790 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4432 u32 32) u106 106),Z7790,(R Z462 u12 12)⟩,⟨(R Z1495 u125 125),(R (R (R Z5284 u22 22) u107 107) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2289 u106 106) u107 107),Z5736,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3326,(R Z6878 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R Z704 u110 110),(R Z4576 u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1729,(R (R Z5388 u90 90) u107 107),Z1729,Z1729⟩,⟨Z2560,(R Z5868 u127 127),Z2560,Z2560⟩,⟨Z3612,(R Z7129 u28 28),Z3612,Z3612⟩⟩,⟨⟨Z897,Z4954,Z897,Z897⟩,⟨Z1855,(R Z5509 u32 32),Z1855,Z1855⟩,⟨(R u56 Z2683 56),Z6646,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3859,Z7337,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R Z7446 u28 28),(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z971 20) 24),(R Z4986 u32 32),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u109 Z1911 109),Z5540,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2748,(R Z6727 u68 68),Z2748,Z2748⟩⟩,⟨⟨Z297,(R (R Z4278 u90 90) u107 107),Z7629,Z297⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5222 u22 22) u32 32),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2082 u120 120),Z5661,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3034 57),(R Z6815 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4470,Z7832,(R u76 Z585 76)⟩,⟨Z1582,(R Z5320 u90 90),Z1582,Z1582⟩,⟨(R Z2422 u45 45),(R Z5772 u106 106),(R Z2422 u45 45),(R Z2422 u45 45)⟩,⟨Z3388,Z6899,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z751 71),Z4666,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1770,(R (R Z5433 u32 32) u106 106),Z1770,Z1770⟩,⟨Z2620,Z6030,Z2620,Z2620⟩,⟨Z3690,Z7197,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4074,(R Z7522 u28 28),(R u1 Z37 1)⟩,⟨Z1053,Z5007,Z1053,Z1053⟩,⟨Z1962,(R (R Z5589 u32 32) u107 107),Z1962,Z1962⟩,⟨(R Z2821 u120 120),(R Z6749 u68 68),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4342,(R Z7745 u28 28),(R u71 Z330 71)⟩,⟨Z1381,(R (R Z5242 u22 22) u32 32),Z1381,Z1381⟩,⟨Z2193,Z5688,Z2193,Z2193⟩,⟨Z3118,(R (R Z6846 u28 28) u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u109 Z632 109),(R Z4510 u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1651,(R (R Z5348 u32 32) u90 90),Z1651,Z1651⟩,⟨Z2488,(R Z5802 u107 107),Z2488,Z2488⟩,⟨Z3470,(R Z6994 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z799,(R Z4730 u127 127),Z799,Z799⟩,⟨Z1819,(R Z5455 u107 107),Z1819,Z1819⟩,⟨Z2649,Z6350,Z2649,Z2649⟩,⟨Z3775,(R Z7250 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z88,(R Z4194 u22 22),Z7562,Z88⟩,⟨Z1110,Z5038,Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R (R Z5610 u32 32) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 Z2884 56),(R Z6773 u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4394,(R Z7763 u28 28),(R u65 Z421 65)⟩,⟨Z1458,(R (R Z5267 u22 22) u127 127),Z1458,Z1458⟩,⟨Z2253,(R Z5711 u106 106),Z2253,Z2253⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6864 u68 68),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z680,(R (R Z4554 u106 106) u107 107),Z680,Z680⟩,⟨(R u65 Z1695 65),(R Z5371 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R Z5846 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,Z7088,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z845 65),(R Z4937 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1835,Z5488,Z1835,Z1835⟩,⟨(R u20 Z2670 20),Z6446,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3824,Z7277,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4236 u22 22),Z7607,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1177 u88 88),(R (R Z5202 u22 22) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u56 Z2042 56),(R (R Z5637 u32 32) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2961 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R Z4442 u32 32),Z7801,Z493⟩,⟨(R Z1499 u125 125),(R Z5296 u22 22),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2339 109),Z5741,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3339,(R Z6882 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4586 u106 106) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1737,(R Z5399 u90 90),Z1737,Z1737⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5962 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3633,Z7138,Z3633,Z3633⟩⟩,⟨⟨(R Z913 u84 84),Z4959,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1866 u68 68),(R Z5514 u32 32),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2694,Z6690,Z2694,Z2694⟩,⟨Z3863,(R Z7355 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3967,Z7461,(R u65 Z25 65)⟩,⟨(R u20 Z980 20),Z4991,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1925,(R Z5545 u106 106),Z1925,Z1925⟩,⟨Z2764,(R Z6733 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z4298 u90 90),Z7671,(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨Z1361,(R Z5228 u22 22),Z1361,Z1361⟩,⟨(R u57 Z2093 57),(R Z5666 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6821 u68 68),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4475 u106 106),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1591,(R Z5328 u90 90),Z1591,Z1591⟩,⟨(R u109 Z2431 109),(R Z5777 u106 106),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3415,Z6919,Z3415,Z3415⟩⟩,⟨⟨(R (R Z782 u8 8) u32 32),Z4679,(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨Z1789,(R Z5438 u32 32),Z1789,Z1789⟩,⟨Z2634,Z6118,Z2634,Z2634⟩,⟨Z3713,Z7211,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4086 u107 107),(R Z7527 u28 28),(R u1 Z41 1)⟩,⟨Z1060,(R (R Z5012 u106 106) u107 107),Z1060,Z1060⟩,⟨(R Z1971 u110 110),(R Z5594 u32 32),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u56 Z2828 56),(R (R Z6754 u28 28) u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4354,(R Z7750 u28 28),(R u71 Z362 71)⟩,⟨Z1388,(R (R Z5248 u22 22) u106 106),Z1388,Z1388⟩,⟨Z2204,Z5693,Z2204,Z2204⟩,⟨Z3123,(R Z6851 u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u109 Z644 109),(R Z4519 u107 107),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1656 u88 88),(R (R Z5353 u90 90) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2498,(R Z5807 u107 107),Z2498,Z2498⟩,⟨Z3500,(R Z6998 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z803 76),(R Z4923 u22 22),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1823,(R Z5463 u127 127),Z1823,Z1823⟩,⟨Z2657,Z6382,Z2657,Z2657⟩,⟨Z3783,(R Z7255 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4203 u22 22) u32 32),Z7571,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1123 u88 88),Z5045,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u71 Z2007 71),(R (R Z5615 u32 32) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6780 u68 68),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4415,(R Z7768 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5272 u22 22) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2264 u12 12),(R (R Z5716 u106 106) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6868 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z686,(R Z4565 u106 106),Z686,Z686⟩,⟨(R u65 Z1703 65),(R (R Z5376 u90 90) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),Z5853,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3579,Z7099,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4942 u90 90) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1843,Z5495,Z1843,Z1843⟩,⟨Z2674,(R Z6566 u28 28),Z2674,Z2674⟩,⟨Z3829,Z7289,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4248 u22 22),Z7612,(R Z269 u8 8)⟩,⟨(R u57 Z1244 57),(R (R (R Z5207 u22 22) u90 90) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2057,(R (R Z5642 u32 32) u127 127),Z2057,Z2057⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6800 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z519,(R Z4447 u32 32),Z7810,Z519⟩,⟨(R u126 Z1541 126),(R (R Z5302 u22 22) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z5746 u127 127),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3353,Z6886,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),(R Z4602 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1750,(R (R Z5407 u90 90) u127 127),Z1750,Z1750⟩,⟨Z2596,(R Z5978 u68 68),Z2596,Z2596⟩,⟨Z3644,Z7152,Z3644,Z3644⟩⟩,⟨⟨Z917,Z4968,Z917,Z917⟩,⟨(R Z1870 u68 68),Z5521,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2713 u120 120),(R Z6713 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3875,(R Z7361 u28 28),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35972 ok35972)
