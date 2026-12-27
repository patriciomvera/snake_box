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
private def s20478 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156845822038) (lf 57349) (lf 57349)) (node (lf 16040583343) (lf 7969876226739257507860) (lf 16040583343) (lf 16040583343)) (lf 6376087579) (lf 3522869)) (node (node (lf 647199) (lf 1053942375477067830) (lf 647199) (lf 647199)) (node (lf 105015911309471) (lf 8781415875692177211418) (lf 105015911309471) (lf 105015911309471)) (lf 15772475619) (lf 3473785)) (node (node (lf 1269787) (lf 981894675970031688) (lf 1269787) (lf 1269787)) (node (lf 57729796874309) (lf 7969930282029413957674) (lf 57729796874309) (lf 57729796874309)) (lf 136355080093896) (lf 123151745466379)) (node (node (lf 2886000675) (lf 5903624713299868942348) (lf 2886000675) (lf 2886000675)) (node (lf 14027448519) (lf 8560226109981379395658) (lf 14027448519) (lf 14027448519)) (lf 136905708208312) (lf 8412634117704157593628))) (node (node (node (lf 1597579) (lf 102260219002932) (lf 1597579) (lf 1597579)) (node (lf 34638307581975) (lf 7674539171474529533974) (lf 34638307581975) (lf 34638307581975)) (lf 794709) (lf 3162439)) (node (node (lf 1319057) (lf 900822188511789114) (lf 1319057) (lf 1319057)) (node (lf 14161600707) (lf 7674701306558673305632) (lf 14161600707) (lf 14161600707)) (lf 127558718357668) (lf 105563585478667)) (node (node (lf 1946378261) (lf 9150611991234194735176) (lf 1946378261) (lf 1946378261)) (node (lf 14564270277) (lf 936857586492899398) (lf 14564270277) (lf 14564270277)) (lf 7449960551) (lf 1053936881274535964)) (node (node (lf 125905692565667) (lf 8781325796003048243212) (lf 125905692565667) (lf 125905692565667)) (lf 123709085573321) (lf 3482023) (lf 981870489130188828))) (node (node (node (lf 10000375941) (lf 981894675969933364) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361651925142) (lf 1071957876451164182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123710025195679) (lf 3178841)) (node (node (lf 7748434236364146507923) (lf 112163071967308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840311491) (lf 8781650066171335786528) (lf 125907840311491) (lf 125907840311491)) (lf 131407143526567) (lf 12885327883)) (node (node (lf 6375596059) (lf 119852807929940) (lf 6375596059) (lf 6375596059)) (node (lf 8634004080183119200394) (lf 7969885257028256448574) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 974947) (lf 8412535038512355262492)) (node (node (lf 126456052433063) (lf 7969876222341210996748) (lf 126456052433063) (lf 126456052433063)) (lf 46734814781461) (lf 3277077) (lf 1053942379906416694))) (node (node (node (lf 614411) (lf 918839889314283574) (lf 614411) (lf 614411)) (node (lf 855786745484361882) (lf 7969930271034297679894) (lf 855786745484361882) (lf 855786745484361882)) (lf 123709958062288) (lf 3424615)) (node (node (lf 12282159251) (lf 1035951072483262560) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821735768159698950) (lf 855785095410728998) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7047274569) (lf 136352327884920)) (node (node (lf 1297089471455674396) (lf 1117021358502264916) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 936861435992506508) (lf 8781587035567761784900) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523800679) (lf 1035933477881298972)) (node (node (lf 129205167022243) (lf 7305631310497920057364) (lf 129205167022243) (lf 129205167022243)) (lf 66526963769431) (lf 3293473) (lf 128655746760810)))) (node (node (node (node (lf 155659) (lf 119858311184474) (lf 155659) (lf 155659)) (node (lf 3557187619) (lf 8781541973183208931348) (lf 3557187619) (lf 3557187619)) (lf 122610245066955) (lf 3391803)) (node (node (lf 1433745) (lf 918839889582719034) (lf 1433745) (lf 1433745)) (node (lf 864796144030826654) (lf 7674737332057157451802) (lf 864796144030826654) (lf 864796144030826654)) (lf 1876069) (lf 3219847)) (node (node (lf 120407060603027) (lf 1053952271081701448) (lf 120407060603027) (lf 120407060603027)) (node (lf 12101532535098593321030) (lf 8781623050071129653290) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 1630363545429098570) (lf 94568469397532)) (node (node (lf 12013838499) (lf 828743704692031500) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 8560262142076933308496) (lf 14966972619) (lf 14966972619)) (lf 1720444884563640414) (lf 85767679016988))) (node (node (node (lf 873787397950750852) (lf 112163071557684) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 101717107957927) (lf 7674566193072293806102) (lf 101717107957927) (lf 101717107957927)) (lf 696349) (lf 3342663)) (node (node (lf 1543675923) (lf 981886979388637242) (lf 1543675923) (lf 1543675923)) (node (lf 8338874188302428700867) (lf 8191237162221244547104) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 57731273252903) (lf 1035913683047514123)) (node (node (lf 88521223397517) (lf 981896874993287244) (lf 88521223397517) (lf 88521223397517)) (node (lf 15638143177) (lf 936859785516154954) (lf 15638143177) (lf 15638143177)) (lf 69826438324327) (lf 918820090991247388)) (node (node (lf 125355399856260) (lf 7969714092754625363980) (lf 125355399856260) (lf 125355399856260)) (lf 123709085524113) (lf 3244301) (lf 12886310964))) (node (node (node (lf 13221666949) (lf 5772050484) (lf 13221666949) (lf 13221666949)) (node (lf 12953526455) (lf 7969849206241004863510) (lf 12953526455) (lf 12953526455)) (lf 1008928926708908190) (lf 3162463)) (node (node (lf 46732801122309) (lf 125357211287636) (lf 46732801122309) (lf 46732801122309)) (node (lf 125907840311429) (lf 828755800930730020) (lf 125907840311429) (lf 125907840311429)) (lf 9076870068535266394310) (lf 105565331218486)) (node (node (lf 10805829787) (lf 136347495612500) (lf 10805829787) (lf 10805829787)) (node (lf 44535388921925) (lf 8560199081786545356862) (lf 44535388921925) (lf 44535388921925)) (lf 2023651) (lf 837755298235498524)) (node (node (lf 860199) (lf 8781541968785162420236) (lf 860199) (lf 860199)) (lf 5704818709) (lf 3277079) (lf 102266124795962))) (node (node (node (lf 1663115) (lf 1026926280371372086) (lf 1663115) (lf 1663115)) (node (lf 1581229) (lf 8560262110191096102934) (lf 1581229) (lf 1581229)) (lf 123709555343520) (lf 3375473)) (node (node (lf 1319063) (lf 1035953271506518116) (lf 1319063) (lf 1319063)) (node (lf 1035941177416278210) (lf 936849888703545382) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 66527500738633) (lf 112159514869836)) (node (node (lf 12953329823) (lf 125352782102614) (lf 12953329823) (lf 12953329823)) (node (lf 1695823) (lf 8560199086184591867974) (lf 1695823) (lf 1695823)) (lf 7986798647) (lf 7527172387765978988572)) (node (node (lf 8633913990596238000266) (lf 828753600833699860) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 66526426865737) (lf 3260711) (lf 109962706206792)))) (node (node (node (node (lf 548883) (lf 128654404206698) (lf 548883) (lf 548883)) (node (lf 12282388627) (lf 8560226080294565445652) (lf 12282388627) (lf 12282388627)) (lf 122060489244874) (lf 3309887)) (node (node (lf 1695883) (lf 1026926280639807546) (lf 1695883) (lf 1695883)) (node (lf 4765294659) (lf 8560262112390119358490) (lf 4765294659) (lf 4765294659)) (lf 1603338648727093284) (lf 3408255)) (node (node (lf 8043492070650799079562) (lf 1053952271081717832) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 128106595147973) (lf 972881985465417790) (lf 128106595147973) (lf 128106595147973)) (lf 131407411765419) (lf 900814493943660572)) (node (node (lf 15235080355) (lf 7453151215494289850380) (lf 15235080355) (lf 15235080355)) (node (lf 16040845519) (lf 8560289168072744091736) (lf 16040845519) (lf 16040845519)) (lf 3187075) (lf 1035913683047972892))) (node (node (node (lf 4630618117) (lf 125357211287604) (lf 4630618117) (lf 4630618117)) (node (lf 105015642841255) (lf 828753600967917590) (lf 105015642841255) (lf 105015642841255)) (lf 69825498701915) (lf 3195211)) (node (node (lf 10403094675) (lf 109964048367688) (lf 10403094675) (lf 10403094675)) (node (lf 55531042054213) (lf 8191246169420499304480) (lf 55531042054213) (lf 55531042054213)) (lf 131407277777123) (lf 11543150603)) (node (node (lf 720662262378037388) (lf 1053954470104957004) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 120410416455883) (lf 1044949475108126800) (lf 120410416455883) (lf 120410416455883)) (lf 131407344877742) (lf 1035913683047710748)) (node (node (lf 6912663591) (lf 855785093665898508) (lf 6912663591) (lf 6912663591)) (lf 1728595) (lf 3211535) (lf 123156845822004))) (node (node (node (lf 581639) (lf 128649974677556) (lf 581639) (lf 581639)) (node (lf 1531963) (lf 7674728322658879438870) (lf 1531963) (lf 1531963)) (lf 53332690018385) (lf 3514795)) (node (node (lf 10537312403) (lf 12885934164) (lf 10537312403) (lf 10537312403)) (node (lf 1026930679425286276) (lf 909828290805055524) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1908841) (lf 102260219002891)) (node (node (lf 10671579287) (lf 119855223881812) (lf 10671579287) (lf 10671579287)) (node (lf 5436448837) (lf 8560262132181328658494) (lf 5436448837) (lf 5436448837)) (lf 1859763) (lf 837755301054070812)) (node (node (lf 1342104577679573002) (lf 8560262104693537964044) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 52232641372183) (lf 3195163) (lf 109964049088584))) (node (node (node (lf 1207006482449645572) (lf 900819986669961270) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 69823216705591) (lf 8781695096670051434518) (lf 69823216705591) (lf 69823216705591)) (lf 6778806307) (lf 3482023)) (node (node (lf 14564139159) (lf 1117019164310962278) (lf 14564139159) (lf 14564139159)) (node (lf 1646665) (lf 1071957877524906022) (lf 1646665) (lf 1646665)) (lf 860233) (lf 125351037140999)) (node (node (lf 12953329809) (lf 9150621013826612281444) (lf 12953329809) (lf 12953329809)) (node (lf 7449747535) (lf 8560226107782356140102) (lf 7449747535) (lf 7449747535)) (lf 2039929) (lf 8412616103305648078876)) (node (node (lf 11611234445) (lf 882806691967041556) (lf 11611234445) (lf 11611234445)) (lf 12691900407449987498056) (lf 3195179) (lf 1026932876770050124)))) (node (node (node (node (lf 1335429) (lf 100061195714612) (lf 1335429) (lf 1335429)) (node (lf 169328347856932) (lf 8781650059574266019860) (lf 169328347856932) (lf 169328347856932)) (lf 794715) (lf 3195205)) (node (node (lf 927837191354318986) (lf 900822185693216826) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 13624713411) (lf 936849888300892192) (lf 13624713411) (lf 13624713411)) (lf 127558718603460) (lf 85771235524636)) (node (node (lf 1286173) (lf 8634058121173113978952) (lf 1286173) (lf 1286173)) (node (lf 128107668906183) (lf 909834889216999492) (lf 128107668906183) (lf 128107668906183)) (lf 130857655943338) (lf 981879287236476956)) (node (node (lf 1351717) (lf 8559955859918876213260) (lf 1351717) (lf 1351717)) (lf 6510223437) (lf 3260675) (lf 1026906483659030556))) (node (node (node (lf 1155205) (lf 12885934132) (lf 1155205) (lf 1155205)) (node (lf 135802505322663) (lf 882806692101259286) (lf 135802505322663) (lf 135802505322663)) (lf 69825364451359) (lf 3211601)) (node (node (lf 12013723795) (lf 112163071623244) (lf 12013723795) (lf 12013723795)) (node (lf 97926681115943859833552900) (lf 8191291205416773091360) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 131407277777063) (lf 125355869110279)) (node (node (lf 4228128799) (lf 1053954470104973388) (lf 4228128799) (lf 4228128799)) (node (lf 129207314784459) (lf 1044957171689521246) (lf 129207314784459) (lf 129207314784459)) (lf 909417) (lf 864791194482688028)) (node (node (lf 127005875364007) (lf 936849886958714892) (lf 127005875364007) (lf 127005875364007)) (lf 14698569923) (lf 3326223) (lf 837769597792239670))) (node (node (node (lf 1138699) (lf 864793395250806838) (lf 1138699) (lf 1138699)) (node (lf 1414164371814629402) (lf 7969885235038023893014) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 53332287299617) (lf 3457381)) (node (node (lf 10256777031044682629126) (lf 136352327729238) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 98530627489893313900199942) (lf 1071957877390688292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121032807) (lf 12886040660)) (node (node (lf 14966579351) (lf 1117018059967332436) (lf 14966579351) (lf 14966579351)) (node (lf 114912724082829) (lf 8560181070686570725444) (lf 114912724082829) (lf 114912724082829)) (lf 8523817079) (lf 105563585953820)) (node (node (lf 129204227498147) (lf 8781325800401094754324) (lf 129204227498147) (lf 129204227498147)) (lf 53332287348821) (lf 3178785) (lf 119859653738586))) (node (node (node (lf 112711552966797) (lf 100061330178102) (lf 112711552966797) (lf 112711552966797)) (node (lf 1432213954964668446) (lf 8781370839695903424538) (lf 1432213954964668446) (lf 1432213954964668446)) (lf 15504023779) (lf 3375481)) (node (node (lf 1515681) (lf 918844280784126024) (lf 1515681) (lf 1515681)) (node (lf 48933703852103) (lf 7674737340853250474026) (lf 48933703852103) (lf 48933703852103)) (lf 136904835915977) (lf 128649974677511)) (node (node (lf 8265006124671624773776) (lf 1117019159881777254) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6375989319) (lf 8560289158177139441734) (lf 6375989319) (lf 6375989319)) (lf 206716307046488) (lf 900805695837372444)) (node (node (lf 12819226795) (lf 7674701299961603538964) (lf 12819226795) (lf 12819226795)) (lf 16711950553) (lf 3326251) (lf 125355869110356))))) (node (node (node (node (node (lf 286725) (lf 125355869110358) (lf 286725) (lf 286725)) (node (lf 1466419) (lf 7674737328758622568468) (lf 1466419) (lf 1466419)) (lf 6107521051) (lf 3359031)) (node (node (lf 1216014782356865030) (lf 100064014549046) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 864796144299327662) (lf 936849887898239002) (lf 864796144299327662) (lf 864796144299327662)) (lf 15504007363) (lf 3506553)) (node (node (lf 50031738724379) (lf 1008916274136907848) (lf 50031738724379) (lf 50031738724379)) (node (lf 57730333745221) (lf 8560226092389193351210) (lf 57730333745221) (lf 57730333745221)) (lf 136355080077512) (lf 8456421387)) (node (node (lf 3422904355) (lf 6051198665889813790732) (lf 3422904355) (lf 3422904355)) (node (lf 14966989007) (lf 8781587038866296668234) (lf 14966989007) (lf 14966989007)) (lf 1121531562716496056) (lf 8486421093999130017820))) (node (node (node (lf 1335443) (lf 102260353220660) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503578662) (lf 8559982887014198624278) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 794701) (lf 3211591)) (node (node (lf 1712273) (lf 918836584202731578) (lf 1712273) (lf 1712273)) (node (lf 15235342531) (lf 8560145022098342395936) (lf 15235342531) (lf 15235342531)) (lf 1892455) (lf 900805692213133319)) (node (node (lf 18143888187405) (lf 9150620998433449492552) (lf 18143888187405) (lf 18143888187405)) (node (lf 15638012101) (lf 972886383511928902) (lf 15638012101) (lf 15638012101)) (lf 8523735147) (lf 1116987276057837596)) (node (node (lf 125905692565637) (lf 7969687071156861091852) (lf 125905692565637) (lf 125905692565637)) (lf 123709085556937) (lf 3383707) (lf 1035913684658733084))) (node (node (node (lf 11074117765) (lf 109959619084340) (lf 11074117765) (lf 11074117765)) (node (lf 9076626847213796245654) (lf 7231979443291280621590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123160269373646) (lf 3211609)) (node (node (lf 1220629) (lf 12885606484) (lf 1220629) (lf 1220629)) (node (lf 125907840344261) (lf 8781695102167609573408) (lf 125907840344261) (lf 125907840344261)) (lf 135805726941383) (lf 12886040628)) (node (node (lf 4228112407) (lf 123151745466452) (lf 4228112407) (lf 4228112407)) (node (lf 8634058123378647646346) (lf 8191246185913173721150) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 974899) (lf 864793393505976348)) (node (node (lf 1035927981531652258) (lf 7674737324360576057356) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 5973385285) (lf 3162391) (lf 105565599924282))) (node (node (node (lf 1155211) (lf 105565330767926) (lf 1155211) (lf 1155211)) (node (lf 1581243) (lf 8191291199919214952470) (lf 1581243) (lf 1581243)) (lf 1013431976446263456) (lf 3457383)) (node (node (lf 12282224791) (lf 1053965470992777312) (lf 12282224791) (lf 12282224791)) (node (lf 127007083520195) (lf 882806693175001126) (lf 127007083520195) (lf 127007083520195)) (lf 8121032805) (lf 12886040702)) (node (node (lf 1297089471455674396) (lf 128651317035092) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 114362968260748) (lf 8191327254005001420868) (lf 114362968260748) (lf 114362968260748)) (lf 8523800663) (lf 1053947876390813724)) (node (node (lf 6862972516324592599178) (lf 7674566191972782178324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 66526426882121) (lf 3326241) (lf 136352328155256)))) (node (node (node (node (lf 286731) (lf 1026943871886327904) (lf 286731) (lf 286731)) (node (lf 3959873587) (lf 7674755343157132083220) (lf 3959873587) (lf 3959873587)) (lf 122610245066907) (lf 3522875)) (node (node (lf 1695889) (lf 105565599203386) (lf 1695889) (lf 1695889)) (node (lf 860289795624386718) (lf 8560181047596826542106) (lf 860289795624386718) (lf 860289795624386718)) (lf 57731139018789) (lf 3416479)) (node (node (lf 120407194820755) (lf 1117002666804412488) (lf 120407194820755) (lf 120407194820755)) (node (lf 12101532535098593321028) (lf 882809992917844030) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 1630363545429098538) (lf 819749700650844188)) (node (node (lf 15235063971) (lf 7010429357724455305228) (lf 15235063971) (lf 15235063971)) (node (lf 16040714443) (lf 8781623070961850581072) (lf 16040714443) (lf 16040714443)) (lf 1720444884563640382) (lf 981870486714220572))) (node (node (node (lf 1089541) (lf 12885590068) (lf 1089541) (lf 1089541)) (node (lf 105015777091751) (lf 8560009908611962896406) (lf 105015777091751) (lf 105015777091751)) (lf 630813) (lf 3457353)) (node (node (lf 1812111379) (lf 1053944574500307002) (lf 1812111379) (lf 1812111379)) (node (lf 1613893) (lf 8781532972581023940640) (lf 1613893) (lf 1613893)) (lf 61029808136231) (lf 1053928084040663068)) (node (node (lf 10537361557) (lf 1008918473160163404) (lf 10537361557) (lf 10537361557)) (node (lf 1663051) (lf 1044946176573243466) (lf 1663051) (lf 1663051)) (lf 131407411994831) (lf 85767544537116)) (node (node (lf 1026915284114751620) (lf 8191075021639542636556) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8265082710607389065360) (lf 3260685) (lf 109962706092084))) (node (node (node (lf 13221798021) (lf 119852807913524) (lf 13221798021) (lf 13221798021)) (node (lf 16711622839) (lf 8191210135125922136086) (lf 16711622839) (lf 16711622839)) (lf 123160269275294) (lf 3211615)) (node (node (lf 10182836931262867980292) (lf 126456722931796) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1026932878649893058) (lf 855785095276511268) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9076870068535266394278) (lf 105565598990347)) (node (node (lf 10805829783) (lf 8456421460) (lf 10805829783) (lf 10805829783)) (node (lf 5436448843) (lf 7969930293024530235454) (lf 5436448843) (lf 5436448843)) (lf 2023635) (lf 8043618171436002656284)) (node (node (lf 860197) (lf 7969930265536739541004) (lf 860197) (lf 860197)) (lf 52232775721031) (lf 3293463) (lf 1026922981165400122))) (node (node (node (lf 1155085) (lf 1035933479626129462) (lf 1155085) (lf 1155085)) (node (lf 1581213) (lf 8781623039076013375510) (lf 1581213) (lf 1581213)) (lf 1859683) (lf 3408241)) (node (node (lf 12416458903) (lf 1053967670016032868) (lf 12416458903) (lf 12416458903)) (node (lf 126457260597442) (lf 972878685722574886) (lf 126457260597442) (lf 126457260597442)) (lf 8121032805) (lf 1117004867103031372)) (node (node (lf 15100813471) (lf 126452293746774) (lf 15100813471) (lf 15100813471)) (node (lf 5436465227) (lf 8781560015069509140550) (lf 5436465227) (lf 5436465227)) (lf 16712130791) (lf 900805693018800156)) (node (node (lf 8633913991695749628042) (lf 8560036929110215540756) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 66526963769417) (lf 3408169) (lf 1117002670294368328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769590141796404) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550824099) (lf 8781587009179482718228) (lf 12550824099) (lf 12550824099)) (lf 122060489244826) (lf 3350935)) (node (node (lf 1433759) (lf 1035933479894564922) (lf 1433759) (lf 1433759)) (node (lf 5033730115) (lf 828753601639006240) (lf 5033730115) (lf 5033730115)) (lf 128108474425509) (lf 3441023)) (node (node (lf 8043618172539944263818) (lf 1117002666804428872) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13490512069) (lf 1044939579503476798) (lf 13490512069) (lf 13490512069)) (lf 129207851638955) (lf 918828892453175324)) (node (node (lf 12013887651) (lf 7674512144379207122956) (lf 12013887651) (lf 12013887651)) (node (lf 1712209) (lf 8781650096957661364312) (lf 1712209) (lf 1712209)) (lf 3195139) (lf 1053928081825890332))) (node (node (node (lf 2483200005) (lf 126456722931764) (lf 2483200005) (lf 2483200005)) (node (lf 105015642841239) (lf 7674611229068567592982) (lf 105015642841239) (lf 105015642841239)) (lf 69825498701911) (lf 3244363)) (node (node (lf 12013707411) (lf 109964048384072) (lf 12013707411) (lf 12013707411)) (node (lf 97926090784102505085681668) (lf 8560181050895361425440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 128108608643239) (lf 12886310923)) (node (node (lf 1302559) (lf 1117004865827668044) (lf 1302559) (lf 1302559)) (node (lf 129206509478091) (lf 1071971072872398928) (lf 129206509478091) (lf 129206509478091)) (lf 131407344681134) (lf 1053928081825628188)) (node (node (lf 10847144912192639614982) (lf 882806691430170636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 5839167571) (lf 3244303) (lf 125355869110324))) (node (node (node (lf 1646725) (lf 8456405044) (lf 1646725) (lf 1646725)) (node (lf 34638576115755) (lf 8560172038198548529174) (lf 34638576115755) (lf 34638576115755)) (lf 53332690018337) (lf 3375461)) (node (node (lf 85771907383428) (lf 119859653066838) (lf 85771907383428) (lf 85771907383428)) (node (lf 1026932878649892996) (lf 936849888569327652) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7047274597) (lf 102263910203450)) (node (node (lf 12819095707) (lf 1117015860944044116) (lf 12819095707) (lf 12819095707)) (node (lf 44535388872717) (lf 8781623061066245931070) (lf 44535388872717) (lf 44535388872717)) (lf 1728691) (lf 900825489059938332)) (node (node (lf 1342130965958639626) (lf 7010438369321756573716) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 103367511432038939215151174) (lf 3244315) (lf 112163072344140))) (node (node (node (lf 112711552868493) (lf 8043681236124437119030) (lf 112711552868493) (lf 112711552868493)) (node (lf 69823216672799) (lf 7010483408616565243930) (lf 69823216672799) (lf 69823216672799)) (lf 7181492323) (lf 3359091)) (node (node (lf 1319061) (lf 126456723128422) (lf 1319061) (lf 1319061)) (node (lf 44535120453701) (lf 936849888971980842) (lf 44535120453701) (lf 44535120453701)) (lf 8121032777) (lf 125351037141003)) (node (node (lf 15100813457) (lf 1035953267077333092) (lf 15100813457) (lf 15100813457)) (node (lf 5302214727) (lf 8781587036667273412678) (lf 5302214727) (lf 5302214727)) (lf 1693419988264484952) (lf 8486403079600620503068)) (node (node (lf 11611185293) (lf 891813891221798932) (lf 11611185293) (lf 11611185293)) (lf 12691900407449987481672) (lf 3244331) (lf 11543429204)))) (node (node (node (node (lf 1597573) (lf 100061329932340) (lf 1597573) (lf 1597573)) (node (lf 169328347856916) (lf 8781695095570539806740) (lf 169328347856916) (lf 169328347856916)) (lf 745557) (lf 3227973)) (node (node (lf 1187981) (lf 900822185827434554) (lf 1187981) (lf 1187981)) (node (lf 14161584323) (lf 1044936279357980704) (lf 14161584323) (lf 14161584323)) (lf 127558718603428) (lf 837755296490422283)) (node (node (lf 18143888236565) (lf 9150566955237920948296) (lf 18143888236565) (lf 18143888236565)) (node (lf 14564270279) (lf 936856486981271620) (lf 14564270279) (lf 14564270279)) (lf 129207784521898) (lf 1008900885000749084)) (node (node (lf 6778298403) (lf 8781316788803793485836) (lf 6778298403) (lf 6778298403)) (lf 12396644407632502292552) (lf 3285391) (lf 1053928081825906716))) (node (node (node (lf 1220741) (lf 918844280247222324) (lf 1220741) (lf 1220741)) (node (lf 135801968320663) (lf 891813891356016662) (lf 135801968320663) (lf 135801968320663)) (lf 69825364418639) (lf 3244369)) (node (node (lf 14161207443) (lf 1026932878112227404) (lf 14161207443) (lf 14161207443)) (node (lf 97926681115943860034904068) (lf 8781587015776552484896) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 135805324288199) (lf 125355869429860)) (node (node (lf 6375612447) (lf 112158642454604) (lf 6375612447) (lf 6375612447)) (node (lf 129207314800843) (lf 1071984267011932264) (lf 129207314800843) (lf 129207314800843)) (lf 909393) (lf 7379517370382741323804)) (node (node (lf 100067236438178) (lf 972878683977744396) (lf 100067236438178) (lf 100067236438178)) (lf 14698569875) (lf 3178773) (lf 105565331488822))) (node (node (node (lf 106507) (lf 7527109351664846848054) (lf 106507) (lf 106507)) (node (lf 1414162721943142426) (lf 8560181045397803286550) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 123710025179345) (lf 3539301)) (node (node (lf 10256777044238822162438) (lf 12885934166) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 98531217785703672605851654) (lf 8560145024297365651492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7047274569) (lf 12885606411)) (node (node (lf 14966841503) (lf 125352782102612) (lf 14966841503) (lf 14966841503)) (node (lf 112713566560397) (lf 8781541999571487998020) (lf 112713566560397) (lf 112713566560397)) (lf 8121147495) (lf 981890282352754716)) (node (node (lf 129205167038635) (lf 7969687075554907602964) (lf 129205167038635) (lf 129205167038635)) (lf 48934106603593) (lf 3211553) (lf 123158188621920))) (node (node (node (lf 6346382602072256233604) (lf 1008906378532257846) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11732696719070832541726) (lf 828753601236353050) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 15772459235) (lf 3408249)) (node (node (lf 1777825) (lf 8265060189303468556360) (lf 1777825) (lf 1777825)) (node (lf 57729796874311) (lf 8560181056392919564330) (lf 57729796874311) (lf 57729796874311)) (lf 136904835899593) (lf 128649974677515)) (node (node (lf 1335331) (lf 1117021358905032810) (lf 1335331) (lf 1335331)) (node (lf 7449731143) (lf 8781650087062056714310) (lf 7449731143) (lf 7449731143)) (lf 136904835801273) (lf 918820091528314908)) (node (node (lf 16040452267) (lf 8560145015501272629268) (lf 16040452267) (lf 16040452267)) (lf 16711885001) (lf 3375413) (lf 128654404042836))))) (node (node (node (node (node (lf 548869) (lf 126455380754518) (lf 548869) (lf 548869)) (node (lf 3691421747) (lf 7969885233938512265236) (lf 3691421747) (lf 3691421747)) (lf 52232909905995) (lf 3424567)) (node (node (lf 1187979) (lf 1035927978309894198) (lf 1187979) (lf 1187979)) (node (lf 864796144299327646) (lf 1044936278955327514) (lf 864796144299327646) (lf 864796144299327646)) (lf 15504007331) (lf 3539321)) (node (node (lf 85232590831888008332066826) (lf 1026930672914825288) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 57730333810761) (lf 8781587021274110623786) (lf 57730333810761) (lf 57730333810761)) (lf 1925227) (lf 1117015862219309152)) (node (node (lf 11208532131) (lf 6124985642184786214924) (lf 11208532131) (lf 11208532131)) (node (lf 16040730831) (lf 8560262138778398425162) (lf 16040730831) (lf 16040730831)) (lf 136904768684216) (lf 8633995046589074866204))) (node (node (node (lf 1597587) (lf 102263037575220) (lf 1597587) (lf 1597587)) (node (lf 11437512780695877238806) (lf 828750302432985110) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 794653) (lf 3227975)) (node (node (lf 14027071633) (lf 8043699252721969889338) (lf 14027071633) (lf 14027071633)) (node (lf 14161633475) (lf 7674728328156437577760) (lf 14161633475) (lf 14161633475)) (lf 61029942616135) (lf 85771235786780)) (node (node (lf 1946329101) (lf 9150639012831959007304) (lf 1946329101) (lf 1946329101)) (node (lf 14564335817) (lf 1044943977549987910) (lf 14564335817) (lf 14564335817)) (lf 7449960527) (lf 94568470003740)) (node (node (lf 94569074278532) (lf 8559982881516640485388) (lf 94569074278532) (lf 94569074278532)) (lf 114912724066449) (lf 3178765) (lf 100067101294644))) (node (node (node (lf 13221601413) (lf 112155823800372) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361651826838) (lf 7305766419586253045782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1008928926708908190) (lf 3277145)) (node (node (lf 46732801122323) (lf 119859653066836) (lf 46732801122323) (lf 46732801122323)) (node (lf 112713432342661) (lf 828753601907441700) (lf 112713432342661) (lf 112713432342661)) (lf 135805726941351) (lf 9328820276)) (node (node (lf 6375596055) (lf 125351037157460) (lf 6375596055) (lf 6375596055)) (node (lf 8634058124478159274122) (lf 8560181067388035842110) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 811059) (lf 7379535384781250838556)) (node (node (lf 319525) (lf 7969885229540465754124) (lf 319525) (lf 319525)) (lf 5973385237) (lf 3211543) (lf 900822191598796858))) (node (node (node (lf 1269899) (lf 105565330784310) (lf 1269899) (lf 1269899)) (node (lf 1532077) (lf 8560226081394077073430) (lf 1532077) (lf 1532077)) (lf 123709958062240) (lf 3391851)) (node (node (lf 100066162565266) (lf 1117015865776078944) (lf 100066162565266) (lf 100066162565266)) (node (lf 127007486189767) (lf 891813892429758502) (lf 127007486189767) (lf 127007486189767)) (lf 7047258185) (lf 918844280247222279)) (node (node (lf 158336117121054) (lf 1117015860944044118) (lf 158336117121054) (lf 158336117121054)) (node (lf 112713499443340) (lf 8560262135479863541828) (lf 112713499443340) (lf 112713499443340)) (lf 8523800631) (lf 1116998271174115356)) (node (node (lf 8633859947400709554314) (lf 7969714097152671875092) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 53332287332425) (lf 3211559) (lf 12886311038)))) (node (node (node (node (lf 548875) (lf 123156846067808) (lf 548875) (lf 548875)) (node (lf 12550856883) (lf 8781559987581718446100) (lf 12550856883) (lf 12550856883)) (lf 122610245001371) (lf 3162431)) (node (node (lf 1302667) (lf 105565599219770) (lf 1302667) (lf 1302667)) (node (lf 106115624272032) (lf 8781541976481743814682) (lf 106115624272032) (lf 106115624272032)) (lf 1603338648727339076) (lf 3359103)) (node (node (lf 120409073868947) (lf 109959619182664) (lf 120409073868947) (lf 120409073868947)) (node (lf 114912455614661) (lf 891817192172601406) (lf 114912455614661) (lf 114912455614661)) (lf 1630363545428901930) (lf 837764099160358940)) (node (node (lf 11476983971) (lf 7231790286609372577804) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 8781650092559614853200) (lf 14966972615) (lf 14966972615)) (lf 1720444884563509310) (lf 1008892084881096732))) (node (node (node (lf 1409392645) (lf 12885606452) (lf 1409392645) (lf 1409392645)) (node (lf 101717107859607) (lf 8781370837496880168982) (lf 101717107859607) (lf 101717107859607)) (lf 1826911) (lf 3490121)) (node (node (lf 5570207763) (lf 102263037788218) (lf 5570207763) (lf 5570207763)) (node (lf 46734412161093) (lf 7674737335355692335136) (lf 46734412161093) (lf 46734412161093)) (lf 108203214782563847118798918) (lf 85771236130844)) (node (node (lf 10537361549) (lf 1026932871938080844) (lf 10537361549) (lf 10537361549)) (node (lf 99739700883462732043010058) (lf 972891881070067792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407411994799) (lf 85767678754844)) (node (node (lf 125355869642884) (lf 8781370831999322030092) (lf 125355869642884) (lf 125355869642884)) (lf 941365585509941392) (lf 3326221) (lf 112161729380404))) (node (node (node (lf 188423) (lf 123151745450036) (lf 188423) (lf 188423)) (node (lf 16711688377) (lf 8560145016600784257046) (lf 16711688377) (lf 16711688377)) (lf 122610177917086) (lf 3318163)) (node (node (lf 10182981046450943836164) (lf 128655746220116) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 918844288368394372) (lf 882806693040783396) (lf 918844288368394372) (lf 918844288368394372)) (lf 9076843046387410583718) (lf 105565599653946)) (node (node (lf 12819112095) (lf 1026940568519524436) (lf 12819112095) (lf 12819112095)) (node (lf 44535388921869) (lf 8560226103384309628990) (lf 44535388921869) (lf 44535388921869)) (lf 2023603) (lf 8412553052910864777244)) (node (node (lf 162734700544036) (lf 8191291194421656813580) (lf 162734700544036) (lf 162734700544036)) (lf 52232775720983) (lf 3326231) (lf 1035930180420157498))) (node (node (node (lf 1206980094170578948) (lf 1116998272918945846) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1417373) (lf 8560289131788860375062) (lf 1417373) (lf 1417373)) (lf 6913040483) (lf 3441009)) (node (node (lf 1515671) (lf 125357211500644) (lf 1515671) (lf 1515671)) (node (lf 126457663258823) (lf 999900283486847014) (lf 126457663258823) (lf 126457663258823)) (lf 8121032777) (lf 5772050439)) (node (node (lf 12953329821) (lf 1117021358502264918) (lf 12953329821) (lf 12953329821)) (node (lf 5436465223) (lf 7969930297422576746566) (lf 5436465223) (lf 5436465223)) (lf 16712130743) (lf 900805693153017884)) (node (node (lf 11611234469) (lf 7674611227969055965204) (lf 11611234469) (lf 11611234469)) (lf 12691792317210438565960) (lf 3457321) (lf 109962706534472)))) (node (node (node (node (lf 1138821) (lf 105565330522164) (lf 1138821) (lf 1138821)) (node (lf 12550824083) (lf 8560262109091584475156) (lf 12550824083) (lf 12550824083)) (lf 122060489179290) (lf 3547567)) (node (node (lf 1695903) (lf 1116998273187381306) (lf 1695903) (lf 1695903)) (node (lf 5033746499) (lf 882806692772347936) (lf 5033746499) (lf 5033746499)) (lf 125909316706469) (lf 3539327)) (node (node (lf 8043618171440365453450) (lf 109959619199048) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128107132035271) (lf 1071961177267748926) (lf 128107132035271) (lf 128107132035271)) (lf 130857656139978) (lf 94568469659676)) (node (node (lf 15235113123) (lf 7969660049559096819724) (lf 15235113123) (lf 15235113123)) (node (lf 5436465225) (lf 8781695132953935151192) (lf 5436465225) (lf 5436465225)) (lf 3219847) (lf 85770363371548))) (node (node (node (lf 4630683653) (lf 128655746220084) (lf 4630683653) (lf 4630683653)) (node (lf 100617327796375) (lf 8781415873493153955862) (lf 100617327796375) (lf 100617327796375)) (lf 69825364451415) (lf 3342667)) (node (node (lf 14161191059) (lf 1026930679088971848) (lf 14161191059) (lf 14161191059)) (node (lf 97926681079912863791333380) (lf 8781541979780278698016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 135805726957799) (lf 12886311051)) (node (node (lf 2214846491) (lf 112158642438220) (lf 2214846491) (lf 2214846491)) (node (lf 120410282221763) (lf 1044953873154637912) (lf 120410282221763) (lf 120410282221763)) (lf 131407076245678) (lf 85770363109404)) (node (node (lf 100617059360931) (lf 891813890684928012) (lf 100617059360931) (lf 100617059360931)) (lf 6107619411) (lf 3260687) (lf 126455380754484))) (node (node (node (lf 1646737) (lf 123151745466420) (lf 1646737) (lf 1646737)) (node (lf 34638576050203) (lf 8781532967083465801750) (lf 34638576050203) (lf 34638576050203)) (lf 53332689952801) (lf 3391845)) (node (node (lf 1237015) (lf 125357211287638) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 972878685588357156) (lf 1630279) (lf 1630279)) (lf 66527500755045) (lf 12885590023)) (node (node (lf 14966579355) (lf 123153758814292) (lf 14966579355) (lf 14966579355)) (node (lf 5167947789) (lf 7674737355146901635140) (lf 5167947789) (lf 5167947789)) (lf 135255098540210) (lf 918839887569453084)) (node (node (lf 102816082665643) (lf 7674521155976508391444) (lf 102816082665643) (lf 102816082665643)) (lf 103367511432038939215151126) (lf 3277083) (lf 12886310996))) (node (node (node (lf 112710479093893) (lf 9150485880549023481910) (lf 112710479093893) (lf 112710479093893)) (node (lf 1432179320012849182) (lf 7674566195271317061658) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 7181459523) (lf 3391859)) (node (node (lf 1515669) (lf 1117021363334217834) (lf 1515669) (lf 1515669)) (node (lf 48933166964805) (lf 1044936280029069354) (lf 48933166964805) (lf 48933166964805)) (lf 136904835916005) (lf 126450682986503)) (node (node (lf 15101075617) (lf 1053967665586847844) (lf 15101075617) (lf 15101075617)) (node (lf 6375989323) (lf 8560262136579375169606) (lf 6375989323) (lf 6375989323)) (lf 206716307161192) (lf 8633977032190565351452)) (node (node (lf 95119165653132) (lf 936849887495585812) (lf 95119165653132) (lf 95119165653132)) (lf 136904298930377) (lf 3260715) (lf 119858310889556)))) (node (node (node (node (lf 1204363) (lf 100064014286900) (lf 1204363) (lf 1204363)) (node (lf 169328347742228) (lf 5903651740395191353366) (lf 169328347742228) (lf 169328347742228)) (lf 745549) (lf 3260741)) (node (node (lf 10805715085) (lf 8043681238323460374586) (lf 10805715085) (lf 10805715085)) (node (lf 15235326147) (lf 7231979448788838760480) (lf 15235326147) (lf 15235326147)) (lf 1044961022799544484) (lf 837755301926486044)) (node (node (lf 18143888236557) (lf 981894678385999944) (lf 18143888236557) (lf 18143888236557)) (node (lf 15638012103) (lf 972885284000301124) (lf 15638012103) (lf 15638012103)) (lf 1071985919098699946) (lf 1026915283510263836)) (node (node (lf 55528894275619) (lf 7674521151578461880332) (lf 55528894275619) (lf 55528894275619)) (lf 114912858317001) (lf 3293443) (lf 85770363387932))) (node (node (node (lf 1351813) (lf 109956800512052) (lf 1351813) (lf 1351813)) (node (lf 7010591510958326464662) (lf 936849887629803542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 105784551419033653416149022) (lf 3342673)) (node (node (lf 12013756563) (lf 1035940077366984780) (lf 12013756563) (lf 12013756563)) (node (lf 112713432342723) (lf 8560262115688654241824) (lf 112713432342723) (lf 112713432342723)) (lf 128108608413863) (lf 136350985551883)) (node (node (lf 2080595991) (lf 9150566957436944203852) (lf 2080595991) (lf 2080595991)) (node (lf 129207314768067) (lf 8781532989073698357310) (lf 129207314768067) (lf 129207314768067)) (lf 860241) (lf 7527091322972686172188)) (node (node (lf 126455515504802) (lf 1044936278015803404) (lf 126455515504802) (lf 126455515504802)) (lf 119860928987282) (lf 3195157) (lf 900819992575541302))) (node (node (node (lf 221195) (lf 837769591886659638) (lf 221195) (lf 221195)) (node (lf 105015911211163) (lf 8781541974282720559126) (lf 105015911211163) (lf 105015911211163)) (lf 123710025179297) (lf 3359079)) (node (node (lf 10256777044239291965446) (lf 1117012567241195610) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 98531217821732469624815622) (lf 8560262117887677497380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 860263) (lf 126456722931723)) (node (node (lf 1318945) (lf 1053968763756265556) (lf 1318945) (lf 1318945)) (node (lf 114912724033677) (lf 7969930296323065118788) (lf 114912724033677) (lf 114912724033677)) (lf 8121147479) (lf 1008911880117026844)) (node (node (lf 102816082649251) (lf 8559982885914686996500) (lf 102816082649251) (lf 102816082649251)) (lf 66526426882133) (lf 3244321) (lf 125357211877476))) (node (node (node (lf 7526974222789667537028) (lf 1026920777310175286) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106115691372703) (lf 8191120065332397817882) (lf 106115691372703) (lf 106115691372703)) (lf 15369789635) (lf 3424633)) (node (node (lf 1777849) (lf 9150503904843137646664) (lf 1777849) (lf 1777849)) (node (lf 57730333745223) (lf 8781541985277836836906) (lf 57730333745223) (lf 57730333745223)) (lf 136355080093924) (lf 128652189450324)) (node (node (lf 2617548835) (lf 5534689831825006821388) (lf 2617548835) (lf 2617548835)) (node (lf 7449862223) (lf 8781695123058330501190) (lf 7449862223) (lf 7449862223)) (lf 136905708339416) (lf 8043699236229295472668)) (node (node (lf 12819226791) (lf 8781505944386189901844) (lf 12819226791) (lf 12819226791)) (lf 136354476007624) (lf 3391797) (lf 136350985551956))))) (node (node (node (node (node (lf 155655) (lf 1008926174841929818) (lf 155655) (lf 155655)) (node (lf 3959857203) (lf 8560181044298291658772) (lf 3959857203) (lf 3959857203)) (lf 52232909840411) (lf 3359035)) (node (node (lf 1302673) (lf 1053942376819408950) (lf 1302673) (lf 1302673)) (node (lf 864796144299262110) (lf 7674728324857902694426) (lf 864796144299262110) (lf 864796144299262110)) (lf 15772442787) (lf 3187075)) (node (node (lf 85232590957989897410068490) (lf 1035937872303784008) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12101532535098123534404) (lf 8560262121186212380714) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 61030076604459) (lf 1117019160754192486)) (node (node (lf 11476967587) (lf 6272559594774731063308) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 8191327260602071187536) (lf 13893198023) (lf 13893198023)) (lf 69826438225983) (lf 918820094346887196))) (node (node (node (lf 1597603) (lf 109964048269364) (lf 1597603) (lf 1597603)) (node (lf 93696104730988573316399126) (lf 7010483406417541988374) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 696397) (lf 3260743)) (node (node (lf 1204243) (lf 102260353433658) (lf 1204243) (lf 1204243)) (node (lf 15235375299) (lf 7969876233336327274528) (lf 15235375299) (lf 15235375299)) (lf 61029942616103) (lf 85771235803164)) (node (node (lf 88521223397525) (lf 1117002667207360584) (lf 88521223397525) (lf 88521223397525)) (node (lf 15638077641) (lf 1071965575314260038) (lf 15638077641) (lf 15638077641)) (lf 8523735143) (lf 105563585675292)) (node (node (lf 125355869642914) (lf 7674566187574735667212) (lf 125355869642914) (lf 125355869642914)) (lf 123709085556881) (lf 3195149) (lf 102266124582964))) (node (node (node (lf 11074183301) (lf 112158642372660) (lf 11074183301) (lf 11074183301)) (node (lf 9076653868811560468630) (lf 7674701301061115166742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123160269373598) (lf 3342681)) (node (node (lf 46732801187861) (lf 123158187999316) (lf 46732801187861) (lf 46732801187861)) (node (lf 125907571875973) (lf 8560036937906308562980) (lf 125907571875973) (lf 125907571875973)) (lf 131407143297191) (lf 128652189450292)) (node (node (lf 6375858207) (lf 128649974693972) (lf 6375858207) (lf 6375858207)) (node (lf 1679437) (lf 8781541996272953114686) (lf 1679437) (lf 1679437)) (lf 1666396739890462770) (lf 7527109337371195686940)) (node (node (lf 7046750245) (lf 8560181039900245147660) (lf 7046750245) (lf 7046750245)) (lf 48933972254741) (lf 3227927) (lf 918836590108311610))) (node (node (node (lf 1400971) (lf 1008911881861857334) (lf 1400971) (lf 1400971)) (node (lf 1532061) (lf 8781587010278994346006) (lf 1532061) (lf 1532061)) (lf 123709957996704) (lf 3285391)) (node (node (lf 1237141) (lf 123158188245088) (lf 1237141) (lf 1237141)) (node (lf 113263121064130) (lf 909828290939273254) (lf 113263121064130) (lf 113263121064130)) (lf 860261) (lf 109956800512007)) (node (node (lf 158336117121052) (lf 123153758814294) (lf 158336117121052) (lf 158336117121052)) (node (lf 114362968211596) (lf 7674755370644922777670) (lf 114362968211596) (lf 114362968211596)) (lf 7986798679) (lf 105563586281500)) (node (node (lf 8633913991695816810634) (lf 8560027921910960783380) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 66526963769429) (lf 3227943) (lf 109962706190408)))) (node (node (node (node (lf 286739) (lf 125355869323364) (lf 286739) (lf 286739)) (node (lf 12282388643) (lf 7969930269934786052116) (lf 12282388643) (lf 12282388643)) (lf 120410684874907) (lf 3277119)) (node (node (lf 1433739) (lf 1008911882130292794) (lf 1433739) (lf 1433739)) (node (lf 1597507) (lf 7969930273233320935450) (lf 1597507) (lf 1597507)) (lf 1603338648727339044) (lf 3383707)) (node (node (lf 6862900449933387776138) (lf 1008916274136924232) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 119310502125765) (lf 936853188446388286) (lf 119310502125765) (lf 119310502125765)) (lf 1630361895557480490) (lf 105564660269084)) (node (node (lf 12013854883) (lf 7305577262904345001996) (lf 12013854883) (lf 12013854883)) (node (lf 16040714439) (lf 8781695128555888640080) (lf 16040714439) (lf 16040714439)) (lf 3162371) (lf 1026906483659014172))) (node (node (node (lf 2483134469) (lf 119859653066804) (lf 2483134469) (lf 2483134469)) (node (lf 135802102669479) (lf 828752501456273430) (lf 135802102669479) (lf 135802102669479)) (lf 53332690034775) (lf 3162443)) (node (node (lf 1812127763) (lf 918844288031883336) (lf 1812127763) (lf 1812127763)) (node (lf 55530505183301) (lf 7969885240535582031904) (lf 55530505183301) (lf 55530505183301)) (lf 108203214782563847118798886) (lf 11543150599)) (node (node (lf 10537312397) (lf 1035940071327039564) (lf 10537312397) (lf 10537312397)) (node (lf 99740291179273090748661770) (lf 999913478834339920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407344877774) (lf 981870486713958428)) (node (node (lf 1368103) (lf 828753600296828940) (lf 1368103) (lf 1368103)) (lf 1008921229322158224) (lf 3162383) (lf 11543412788))) (node (node (node (lf 319495) (lf 126450682986548) (lf 319495) (lf 319495)) (node (lf 136352328261814) (lf 8781505945485701529622) (lf 136352328261814) (lf 136352328261814)) (lf 1843297) (lf 3342687)) (node (node (lf 10182981059645083369476) (lf 136352327729236) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8412634141899923931268) (lf 891813892295540772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9076870067985174806694) (lf 918836587893719098)) (node (node (lf 14966595743) (lf 1117012562409111636) (lf 14966595743) (lf 14966595743)) (node (lf 42336231399437) (lf 8191327250706466537534) (lf 42336231399437) (lf 42336231399437)) (lf 1859795) (lf 8633913981795782049820)) (node (node (lf 1400875) (lf 8781587004781436207116) (lf 1400875) (lf 1400875)) (lf 48934106488855) (lf 3162395) (lf 1053944578929672250))) (node (node (node (lf 9887797112474035109892) (lf 105565331111990) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1564735) (lf 8781650060673777647638) (lf 1564735) (lf 1564735)) (lf 7181475939) (lf 3457393)) (node (node (lf 1777815) (lf 1053968769527660646) (lf 1777815) (lf 1777815)) (node (lf 126457663250626) (lf 1044936279760633894) (lf 126457663250626) (lf 126457663250626)) (lf 991337) (lf 5772050443)) (node (node (lf 15100813469) (lf 8634112179761805312100) (lf 15100813469) (lf 15100813469)) (node (lf 6376005711) (lf 8191291226307494019142) (lf 6376005711) (lf 6376005711)) (lf 16577781943) (lf 8043681221830785957916)) (node (node (lf 95119232770189) (lf 8560054943508725055508) (lf 95119232770189) (lf 95119232770189)) (lf 12691900403601495457864) (lf 3522857) (lf 112161729445964)))) (node (node (node (node (lf 1204357) (lf 900819985864507444) (lf 1204357) (lf 1204357)) (node (lf 837769598262853778) (lf 8781623037976501747732) (lf 837769598262853778) (lf 837769598262853778)) (lf 120410617757850) (lf 3178821)) (node (node (lf 1695919) (lf 7527172404258653405242) (lf 1695919) (lf 1695919)) (node (lf 13356277955) (lf 891813892027105312) (lf 13356277955) (lf 13356277955)) (lf 128108474179749) (lf 94568470110236)) (node (node (lf 8043618172539877081226) (lf 8486484168583169130568) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14027399367) (lf 891820490707484740) (lf 14027399367) (lf 14027399367)) (lf 130857656139946) (lf 94568469676060)) (node (node (lf 8338730055520019054755) (lf 8191020978444014092300) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5436448841) (lf 3227907) (lf 981870486714236956))) (node (node (node (lf 4630814725) (lf 136352327729204) (lf 4630814725) (lf 4630814725)) (node (lf 105015642742935) (lf 855785094336987158) (lf 105015642742935) (lf 105015642742935)) (lf 69825364451407) (lf 3178833)) (node (node (lf 10403111059) (lf 1117002671636545608) (lf 10403111059) (lf 10403111059)) (node (lf 97926681115941660810297348) (lf 7969930276531855818784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 131407277777095) (lf 11543863380)) (node (node (lf 2214846487) (lf 1026932871938097228) (lf 2214846487) (lf 2214846487)) (node (lf 129206375243971) (lf 1071975470918910040) (lf 129206375243971) (lf 129206375243971)) (lf 7449944145) (lf 6863008536317934354460)) (node (node (lf 127005875298467) (lf 909828289194442764) (lf 127005875298467) (lf 127005875298467)) (lf 5839151171) (lf 3293455) (lf 11543756852))) (node (node (node (lf 13422952580) (lf 8456421428) (lf 13422952580) (lf 13422952580)) (node (lf 1414164371814629418) (lf 7674737329858134196246) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 6510223393) (lf 3424613)) (node (node (lf 10256632915856606773254) (lf 126456722931798) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 56630687899719) (lf 1044936279626416164) (lf 56630687899719) (lf 56630687899719)) (lf 7047274597) (lf 12885590027)) (node (node (lf 12819095703) (lf 1053967664244621396) (lf 12819095703) (lf 12819095703)) (node (lf 114912724082885) (lf 7969885260326791331908) (lf 114912724082885) (lf 114912724082885)) (lf 2023543) (lf 105563585937436)) (node (node (lf 129204361732267) (lf 8559964871516177481748) (lf 129204361732267) (lf 129204361732267)) (lf 1777753) (lf 3326235) (lf 12886310998))) (node (node (node (lf 112711552835717) (lf 918834385179476022) (lf 112711552835717) (lf 112711552835717)) (node (lf 1432213954964701214) (lf 7969714100451206758426) (lf 1432213954964701214) (lf 1432213954964701214)) (lf 7181459491) (lf 3252619)) (node (node (lf 1777813) (lf 136352327778424) (lf 1777813) (lf 1777813)) (node (lf 57729259987013) (lf 8781532978078582079530) (lf 57729259987013) (lf 57729259987013)) (lf 128108608659657) (lf 126450682986507)) (node (node (lf 123708011454609) (lf 9150639029324633423974) (lf 123708011454609) (lf 123708011454609)) (node (lf 7449731147) (lf 8781623065464292442182) (lf 7449731147) (lf 7449731147)) (lf 206716307161176) (lf 9150485866255372320796)) (node (node (lf 11745452199) (lf 1044936278552674324) (lf 11745452199) (lf 11745452199)) (lf 15101272265) (lf 3309867) (lf 123156845822036)))) (node (node (node (node (lf 1335435) (lf 105565598990388) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 7010456384819777716246) (lf 1499191) (lf 1499191)) (lf 745501) (lf 3342661)) (node (node (lf 14026940557) (lf 9150485882748046737466) (lf 14026940557) (lf 14026940557)) (node (lf 13624729795) (lf 7305766425083811184672) (lf 13624729795) (lf 13624729795)) (lf 125909249589412) (lf 105563585478663)) (node (node (lf 15944730714125) (lf 9150593976835685220424) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399365) (lf 1044942878038360132) (lf 14027399365) (lf 14027399365)) (lf 1957999) (lf 1035922482765021212)) (node (node (lf 6778429477) (lf 8559964867118130970636) (lf 6778429477) (lf 6778429477)) (lf 123709085573325) (lf 3350935) (lf 8412697168098940895260))) (node (node (node (lf 1613957) (lf 109956934729780) (lf 1613957) (lf 1613957)) (node (lf 9076653869361651925158) (lf 1044936278686892054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123710025195727) (lf 3359063)) (node (node (lf 14161240211) (lf 1053954475876499532) (lf 14161240211) (lf 14161240211)) (node (lf 125907571876035) (lf 8781623044573571514400) (lf 125907571876035) (lf 125907571876035)) (lf 131407143526599) (lf 102263909990452)) (node (node (lf 4228112411) (lf 8634112166567665778764) (lf 4228112411) (lf 4228112411)) (node (lf 8043708269824413548682) (lf 7674737351848366751806) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 202317522337872) (lf 819740899725983772)) (node (node (lf 126456052375714) (lf 8560145011103226118156) (lf 126456052375714) (lf 126456052375714)) (lf 5704933445) (lf 3227925) (lf 100067101540406))) (node (node (node (lf 352267) (lf 837769592020877366) (lf 352267) (lf 352267)) (node (lf 102816351084699) (lf 8560199059796312801302) (lf 102816351084699) (lf 102816351084699)) (lf 123710025113761) (lf 3408231)) (node (node (lf 84023517546408279781031942) (lf 119859653361754) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 98531217821735768226848774) (lf 828755801064947750) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8121032807) (lf 126456723234918)) (node (node (lf 158331889238044) (lf 126452293746772) (lf 158331889238044) (lf 158331889238044)) (node (lf 114362968260804) (lf 8560226106682844512324) (lf 114362968260804) (lf 114362968260804)) (lf 8121147447) (lf 1026926278626541596)) (node (node (lf 129204361715875) (lf 7231844334202947633172) (lf 129204361715875) (lf 129204361715875)) (lf 53332287348809) (lf 3277089) (lf 126456723505254))) (node (node (node (lf 7527046280383705464964) (lf 1008906378532274230) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015911309487) (lf 8560054946807259938842) (lf 105015911309487) (lf 105015911309487)) (lf 15369789603) (lf 3449251)) (node (node (lf 972878685320429716) (lf 109956934828104) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 48933703852101) (lf 8560199070791429079082) (lf 48933703852101) (lf 48933703852101)) (lf 128108541542600) (lf 136348770959444)) (node (node (lf 2885984291) (lf 5682263784414951669772) (lf 2885984291) (lf 2885984291)) (node (lf 14027448523) (lf 8191291228506517274698) (lf 14027448523) (lf 14027448523)) (lf 136905708339384) (lf 8265060165114212745244)) (node (node (lf 16040452263) (lf 7305793440084505690132) (lf 16040452263) (lf 16040452263)) (lf 1794139) (lf 3473717) (lf 11543756884))))))
set_option maxRecDepth 524288 in
private def p20478 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ba33fc15701311976023867f0cb9321623d84989907117c0bc4c8182b62f0a63fc4810a3531f622c839a98f70a4416c4c79804a0b9a63bc16100de31d62d385da8d1f0e443474c73871a0bba5e1c201178531c61c682ec98df11ec28d4c6d8b7e16a2635c29718d30e341734c67840e095a623c35300dd2eee0518bba987b0e041734c3988b205822f4c0d90bd206ca2ccc0d91796166261bc4170899305622983cd02c230e406c4bbd878e0332347c2010a6919c62f386708d1312a4343c29105b519fe01180d28cef16ac2ef815e8ce7027c1ae807e853b0a7414d85548ce305041b785b2848b0c7462e423d847a153412245f58bea183c13a466780362ef2331c05b1829181e2af860683a3017c0e84661826e319a32ec047034901c602d807083a7017c0e9410580ba0412083c05d020d0b7602882dc85b7014416d406d80b601b2197c061065d0b6602882d885c3014417042df80a20b7a0d9c04f0365037e02680de81b3013406c40db809a036a06ec04d01b9035e02680d6865b0184196406f80b601ba32bc67f0cc1181633f86048ca319fc32b45978cee165a2dfc6770b7d18be3438c468b1f1a1c2c746158d0e18ba305c6150c15180630a86008bdf18542f7462d8ca218b232cc6710cc518ae338862a8c9f19c432c45478d1e151a323c68f0cb9184e309864e8c8b184c323463d8c2618f230fc6130c3d186633386448bbf199c2ef45938d12164a2cec6890c31151e33985468027167400945998b32004a2cbc5970025164e2c980128b1f163c0094c05815e01346024bd980ce2f625edc06717b52eae0518baa977302945dc433f80d20cfa03fc06300fd0d060348340868701a41a141eb80ce07aa0f1c06703c5079603381e483cf019c0f34ba780ce2e9a0f4c06703d101f6031807c80f7018c03d411180ca0442087c065021d04560328114978f0a7c5e34c0d814630322e3c5f30cee171c09f804f044230f2326c14f0899175661b85d48c2319343084bff89de0a1231ac6130c69173e2d285af8d0e173a2c8c06117fd020e030808308b216442d74c678152035a632c1850351318e07080c098c3021c045844c9753019c5d44c5f88aa059262ec03d00ad1a2e04a868a81070dac0414c5b87ee11a260acc1500e1170633385c098b30d1c1d64c579872059262ac6230c631a243184c078106301c06c434580d20d12627c13f00ba313a629c38308b61122628c3910899313e0578221183931361c58532989708042994c4983f614ca2dcc5b9010509ee2c3827a988f16bc041468b812614ca33ac68b0cea151a2dac5b50105311660a806c8c1f199c3074bf981062fe40b245f78c9a17da30dc6770c3518a63098628988730a45f1cbe31845305660a80829883010c0f78c3f830e06925d9c08307362ecc2d74c3d815e035a0e8c25503a130ee02f81d08bdb17b434045fd8d1617f2304c68b0c1130e660485dc986f199c2fa4c359852081c5f24c338c7a184c2d64c31870230be14b82e6985b031c4664c2b82ea11a22f6c6710bd9058e5fe81628e9f1d3c06388aa985315642ba4c278492090233ec67f0cf916de2db8082984b081c10d4c23840e0862145c1530515308626a8ba497cf082c13882588d1b1a3c3468be68c0f081c12c86070d1e19e42ba4c138136304a2f3c6770bcd307e08c815e983b01340418c0701bd306e10c8bc597c615d22fec5fd0431169e34485a68ca7123c2a38bc50ca530662f285f18d1217c260bc135023a020c0378c158b5e1a1c2d24c1380c600e403d459f8c52020c2cf85b88b6716cc0414c1181060b6c2d986258cee1892607c0af0b35303601e8bba9817301c041459b8b36020a604c6770b8d301e2e386770b65166e2cd85b48b871a1c2e145c98cce17522cac1d30b2a17c22cdc59b0b92035a602c13d01ad300e27b81a88ba31a242e84c0187121132310c6870c4116462c885d902c12ffe0af8bfd81062fe65fc85d88227019408945e98b92199c2f44bfb8bb616f634485bc978b1a3c339466580d22f120d6c68b0cc9069e0d380190359045e03280b7022d2fe634385ae97ef17442cac5950b6316c40414bf5810e02241454bf383fa19be0c281ba8b4316843374bf1885a119a5f7c5590b162e6e5cd857297db0a5c1754beb8036009c0d24bb1807e2ec25f4c09b00ad2e7e0328116850b15645cf4283850a024c1414bdd831e06442aa45a397ba168c3464be78ab216325f2c21b17c719ec5f0c68b0bf9168e2d186790aed0f4e2b382d707a52f7e5e4802897bb15942c646038d1e180a31fc68f0c7d2f6e0fc81e297b307dc0f24bd78566004c30b86870b1d2f5619c835e97a7162429f868d0d1e19a25e8c017004a0b325e7c38d17812ebe14f8bae8c1b1a1c3064bcd8c4e2f2e33385c8979306240c58554978f0e1c1734bc587120d125e1c39101312f060a78444977f15ac2c14bbd804a034a324c6870c912eee19380569773117c5dbc383075d2ed6191805697671a1c31b4baf80d20e1c19f444780d20a645d74443888e02542214bab87022eaa5d8c0a3063e015a5d7c35706fe0cfa5d6c381062e0b9a5d5c317075d2ea60fd81e6974f06340f14ba58aea123c5d1c67b0cab1a2c32a43a187420ea404c4ba18ab2133426784d10a3e2e7e2ba8b9d8b162e6e33c8b998d1e1a325cbc55f0aed) (ReplayFast.packedGroup 6 0x10ac495477f884e1084214877e9b9f22e4215875690ab0f7442a4cc7833e331a6e6c37f0681372e26a85749b9308342414dc7853e0e1c1a04dc5840634f26e1c0950511352e6a584a09b83028c02b43a5874a02626dfc2a7068936f61c9853e9a9f11cc2ad8d4e9b770a9c14c84989b731364699867d8cfa1a4a488c3dd07d224426dbc2c31a2536d629384d917dd36ce0a880b7022134f669e85789a6715846994db188de33fa6d7cd95038a12ba6d6c52711dd23fe293895c87d70f841f588fe9a8f351c33d4dab803606a26d4c52112bd369e34685769b4b0e8c1fa84609b470b0c24f4be58a462fba5cbc3dd040a031c5f28b969b430b240d1849e8cfb19f46144d9f8a4e33ba605c04d181536760c681f703d5366e05880d287cb0f941f383d9122520762ac855f103934e62698d388b4715942d14d9982b2039260ac13b182935762b08d5c9a5b0a4c69644bf871e12fa5e1c063178531de0558c769b1300bc0384cf386f633ca64ec02d1939063e0c78d889afb0dac6be444982aa11226cbc1551ae535860168d609b2b134c6634cc5813e3312052c14f0149198602686609a4b05546924be980722fa25d3c1f7174d364e04b83409b23017402f825a9b1f0e440fd80989b1b0e346524cff833e33fa6c5c023002e06a26c4c229037d361e0c281be9b0b11ec24d4d838aa6090a16ec29105b929de0c081b2808f011c069477d88361df24d4cb2b1676141c57a477d8852109c3be49a3934626a453b45638ace15742b189789b0315bc23c84c89aff13c427789209a4b02fc6924bc381362f0a64bc09b192d2e6e2aa829d090a00a22c4c559173616226bec29306920cb2695c4b71a552f660c68bd888930e2420684488a631c240cf871c8a5f14bc04b85309af7149c2c586930c0a195c1118545095d35e6022807a9a9f353c2ba4d77825201f2636c02d18d935d61a382cc9ae710340884d71826e301a67ccc3b0bee33e26b7c12318e935b61de85549347048c08d89a29ad7152c2a982469ad305146b3c3d101b135961ab82cc9ac7169c0364d61824601ba63bc02d023e03322e9c5bf0ba5173e01a85ce98db048c63b462d805a31b2183c5730c5a0c1a671cce30a7d357e21e86130b99357629384ac9ab7099c0884d5997ca15d2684cd090921355e3468c289aab04dc0b24d53978a086a6a8cbe10435353e2a386789a9b189c3128bcb0b66002406c468388f2126a316c62d0d05352e281850108f2127a60bc05d182d3526236848c9a8f2f8410e4d45801a0b82636c12318d9350e2ac85889a830ce428a4d3f852a0cb2678c13d19e134f62fe867a98db01bc63680cc87a70ecc1e94d3b994601ba69cccc71a6f342410c4d3589f606a2699c5270b1134c623c84cc8a27144428984c89a4f04e413a45cf8282047c2038c470b9e349a697c29105ea0b62696c36b06920cb4159861b0c6534ae1c782e89a530a6419f4d278156047c0824d2588162e7a13dc14704f5348e2068bae9a4302ec072417782ee0e9c2334d1f837a007c04c4d1d8562346e237848c9a3315642b94d1786720d92689c4791a25345629084730a1131fe15f82c700511c1e034806718fd1a5e13486968cdb2b7c573850715e11946328866c8e0b137438346ff8e0a108437f4d1389ee1262688c3970a7d343e0348065082934361fc85809a172e642c5451d8a6a147234bc6b704d610a434b4d098c9e17fa10dc2050435341e13882849a0b308c30086851a01340e237848e9a0313bc2ba4cff89ce123a67ec06300ce07d2258c4b10aa933ee00a801f03511afe06386be9353047c4d4419583ee06340de4193832606542aa4cf980be16da67bc185037933166628cf584da01f20bec04f02fa163a679c4ab05bd33c60578c0696c72d8c228845915512d8e5b18455154d33be2b0858a99db053c04c4ceb871e0bb2674c3810759339e0c381e299cb26f401689f68d1b1a3433c4ba3974615d2671c5a10d013386203832c99bf141c19745c98b9216ac0374bbd806a2ef266ec06703f2026266dc1fd0375336605480af12fd301e0268c0699af125c0d44483890633562b7855499a7022c044853299a305fc0e94ccf86f6129416d4ccd812e022c0de801900ad332e0a880b701c90b4e1c382d2981704dc60580dc8b4709c42d14cc987f21612663c46d091d194e23686528dbb148c2c546a98dba1aa2169c29f05d10b2e165801b05a5331604f807e99870a6416646f78afa152424d46a98d5210a437b4cc18ab211ec19c84110a2a147c2168588997f153c24d849900960a6c166450d8a46143265ec07306c532ee23d851499730ce42084cb788fe00a265ac1f9050d32ce33d8576996311fc23e8028995f152424f4cad80c2017c28646dd84d61b7212dc20704b532ae030805f08de143a145c1f904ba0a2a654c06106ee18ba653c0170349329614b830f05cd31d60af8c7500d9320e022807c814b02946414ca38b4e188a650c02d009a32743308c9f8b86169264ec12300d9326e2408514993316dc30882748cc700c43314c97807201f264ac151016e043a649c3f708c532460368c7502c12ed601f8bb4991f00c41a98070991b043c08980bf0821130e01e832900ad11161ff8444897f009405980b505de12fc261855485470a8c150855499170a741664c8987060c941d74c8786de)) (q (ReplayFast.packedGroup 6 0x259228ec091011e01a4033851c9d6704740b04eb18c523a1235dc06300ce07d427386ba8a67024404785329d5f00941dc8c7d882e31f42084ead8ece367c3b048c7918e10943ab4e8d89d63a323a5c74b083e106c3a4474b8e9610a4454443f866210fc2084eab80ce01a4637427d89ca09f2754c353193d3a9e05480da9d4b157c5e2878c9017067c4054ea38a8a0862750c6210c813a7e2d38d609d3b188430b435d86ba320a69dce69069a34ea74dc1431c653a6627189049d2f0ea40b984689cc300d47304e958902145a749c19f188536ee6dd8340868b02c46cb42a5854a10241a24e919c2600a2747c555099e2f740fe823103753a360cf81aa844706c41114a6d827a050453644318862350a5fdc0a9026e2fea03fc03900fd3a2e138820b04ad29fe2af8d009127017c02e8a7e90d723cc449827110d53a260c2823719b53a1e1e78e509d0b04e42dc4e8387020bb235fc6bf0da53a0661e89e58036015a4edc99513b604744f24e7f85ea0f1c3b5497189de139c26e89709cfb02bc06c4e7b8a5a077c28b4e79871234a273bc43d014e0ffc088404b892e012a6a7c5710a05287e09c8a1e995b0c3461842598416096263ec155021d08b611b822d0519315e09b8c5701ad254e5d884688ca32b941108b0c8c3f187c2d641f7807a12640d4418d831a07dc0dd45fd870e0a7c17745f585f231f22a1c29912a50896026804f0449150619c84168a1707fc0e041ab835615042a141ab8bfa15d2025c04b035512360db81a4854f153c2098417054e254a1cbc389067d0abe29384d91a0d09f61cb82af0a7e1944246416982d209f414644ad849205b4146434b87ee385a129c5230ab211cc61482850cfa19ec3408147035a19642d08cad1a2a142c25684af1bbe0dd40288295036216e40c186351a9e10141a5832c8307094c0c185f5187539d60258e349ce70fd42be4ded831e0bbc6f68027045e06fa738c145079a38ca737c3791a5d39b61b683cf1a5d39ae2e285bd019d39a61b9829505b1399e1868c6a9ccb02ac09a81049cc702dc6cb4e6185220bd472fc3c70565327e6b08c9f0cc10eae19280a308b60eaa624c5111891397623d85169a73067c69c4e5b8a220d0272cc0c70435395e10382588447082c11146938c12095a32bc46d0d221a4c32a86571b5d39562638e229787056c5e14d0d8ada092c686459b809a166a64cc139193135360268d4c9ca70f1c15b4e51826e38ca727c05d19e12f7e01e8bde9c9b031c6124e4b8a3e14fa346c68d1a31392628b8ba7099d391e0328069082d39162a5854d018101fe04d807e9c87128424d847d059939062a88549048138fe016813918e913162628554850f056c1434e3d8ade133271dc47f0342126a707c211173d318e0688c628ac7158c7074e079c0e0f741f488b29c6b01a471a4e398faa10843ed4d478186351a713c47b0936389c623c04b09312e760188c46831315440c48b9c9c6f054c5cf4ca78046329a71ac299005138ce05480d883f307e40f54e31847e03c41234e2f83fa06f2716c3d119e10cf619e8cba9c5715bc71285549c53090c05d85549c3f387c5974e2788f6146c61f849a9c4b083c7124673808a19ca712c21100510eae1c183aa9c4707fc0de45778ab215da710c89504e221b246fc42f11bd387e5998587161d38761278b349c3710b433e4e19915a308c4294e1782de118a44dc3e911353856445827110c5237646e843111c9181630286929c2702cc05a85549c230fec2be482d905e10d44164dd98aea30a46ec4e0f8ab625aa706c16f1b7a324a705c81504e2207a33ec67d1a852f4e2918bd29c1315641e18ba28fe71fcc1f483dd0fd11fce3f983e30fcd2446488890907c6251a703c8b107c6230a684cd0904310a2604480870511381623785089c07106c3ea494f88361f6249ec56b07ea13e42be4933927a106c20e8932927b253c213893c9c030e8c62d439f874e0e7c04c45438a86123a6ffc4e30cfa378a6d3c5591b4d37f621684149bf70f841f387f29a1718542d24cb38abe32ca334cd0b0cd137e621087fe9bef067c3db4df5883210843fa4de1886237826f9c46f0a1537c6291850a8ad310843ea43a588e615a429081b1095d0e761ce83a49bdf067c1028d389bdb0a8c1774b9d8932012c0d24577973a15da6f5c32b06bd37a619582ab06bd372e63f84989af7092c2bf4cd58046009c1de42c7858e1272403c7f70836201a4b2c24b0b05254e1c4834092931a0432c84ae928711e424e491f8a4614fa481c019004e0b321f5c47919a90f962b28d7a87bf240c1f283eb07bd240e4818dcb123d240e4a1895307c6240a48fc91f07b625921efc94907be242a6f3c5230b1108561098215005137962af855d10c92fee0668bfb02c1303e0268c0e9bc7148c6a14ce399c634626f0c43311a5377e29384d90a7d377626684cb1bb70e3c1734d3787f62efa5d2c299068517f65d2867b0a8a17f22a1c5431a6d351e6a3857896ab153c2a58b549bb3156c2ae896a96ab06dc2674305860a0c0c17e8b549baf08341304ba39746346a6eac46f033e123a659c2050cea32ca4b3c3dd12cd191e32386789ba719642564c2188da156c6104cb78942126c1648cb69ba315bc1214dcb87ba0fa4487492b8ab6372a3c6c20504311dfe3bf892b0ef6108c3c6492b884a) (q (ReplayFast.packedGroup 6 0x240ff814b01320e14505414b80163b144cc40839d6a002e005899313b625f4363899b1302263c18e84b71a560b4c013814b132239544cb8985010638424c0c9db12fa002c4c98eb9130238442f3c36d026e0be41e785e7001a1b82363c00b1d75179e17c8988897b0c7425e8ccd05d9002e005832701463a02005c4d10bce266c19389db12fa3ae44c0800b132e0df409b898f17760f4400c803f1a9a26344d18291130a0b8425186c71d95262609b83cf02ad1a1e1b682f30d0d261e23d849e8bcf028c4cc83850012261c2f38984930f07fc25c8d1e93071034226497f843e166a372c3791c591b1e10f81be8d130ffc22640df81be2f347344237842202dc11b8688898b1304262468984ca2f64130461380be04e45fc40839d7226041e6804f00c204ec1b784590012020c2dc8cf1180e04643098e7712fd179e0e281c9130630344cc41c79a4a3a3a005ce1101460e0c004800b1332008404c898703fe054e0e4898480172ec460680a30706002c4c78009131a0a4417a8153132201a404c89891d7226044c180ed12fa04dc1e7815706f6266c0ff81c51309055e6a682d882a7002c4c7898d05ea3ae44c0806106e62624076897d026e3b52005cc690036002c4cc8bbb02973ae44c0829f1322018414b898d05420094004899306c21b1c1b58d7b132a116417f839b0dca18e431b86310c5e3b0c6be8137026a262c1ff897d12fe31c40728dc91c6d002e5058c6901462792004c00905e2071c4c98087131203f44ca86bb05fe2632004c1c7132600241b589910d12263c0058995001f0c6c5e3400b801626140e3899300120dbc4cb815b131605644be8221029e26040aa8cd908b2315a004c1c7132604cc0a589810012262c0ab815302b625f466c899708aa35ec4ca83cd182a03642e6864508520fb2004c1c71326313c004814b1302002c4c2804f026616d42ef800f12fa056462f8996801f002c4c2804f001204cc2d985e7044206cc007859a80131a244c7800b130a0254030805d132225fc14f815102a605544be898b132e00241e682e7063626520a5c00b130a04cc0a58149029a359c4be4c4f89461a244c781c713263ae44c08cf306260c6c4c6899508b2313c344898f0bfa071c4c9800b130a013c09986c7176533ce344898f012a0bb2627c0611d9d1a26627897d0d1203bc6794ecd85e631ea679c1c71326313c4be814b130205644cb8455132a118c17c83cb121d1a260e3899306da313c4be815112fe0174099800b130a013c2d9862502b2265c04a809305e21a244ca83cb05be33cc25185351335359e4c5897f19b20884766468985e20ca419089990d122632627ce11038e264c1b6800b130a0f3c6b38981029205344bf8c4f1315359e1e781c713260be41b684591ace173431e86450736109c1f641c7801626140438eb913023b644cc81c71312260c07e8c5d01da265418b8edb12fa263c3138bcb1acf002c4c2892f1ace3b5a76dced91332002c4c282f1064a0c5c18f8995131e263425482dd07960f3c4cb815912f93b660058985181a07144c14ed78442262a767c5fd1321359e099815702a6056c4be8cd91ace265a4c3ceb51335002e00589db12f9002e767800a85d3173431482de8017024c0dd8027003207040438057130e0ba426383171332002c4cd4987812606ec0c289830382261c25c8ed6930f263c04981bb0032021c02b82f1031a261c02f813313360dec4c480fd132a3b561e786e09d9f3b5476c84b9097a266c4c7821f1d723b3c4c04ed9836e26640e58983007a06a423c81f71762282a76ac087012633dc0de81c113060064013821f00ae3b5476bc1cb13313b5675c898106522ed41748327132a26344c78993125e2f347364ed3979a0372768c3d105bd3b3e099837b1d960f444cb815512fe3364766c05d0b353b2e6a68c0b00be00344c382e109460652764c15701c93b060a18ec099af061466b4ec7846a155414e80bb077930761b58293065d17a614a82da801714dc4c940098286013411080090b6630742f3800f03650026004800b0bd13b160518a0a85d30c7425e8ccd05d13b0e09c862e9d83017c2d94ebf853e2eb275ec089011614d2222c4451af93aee29d89929d7303e44c442a587120a9275bc3130d753ad629c89989c2326546bdc0fd1311282e29e899293b703b44c449a389560a441bd82e0896312d4258488f90d209c444848678f761f0c13887e48dfb219c138888e8d8f1b1c505834f13251b1e1a9834913211aae35586fd018e1b1a497c137079e0372382c0a90b351bfe02f859a8def012406946e3871e0bba370cc071a9a1b7e00882d88d9b0fe42be46c9817a043a361c56d1af51aee01f80568d4f0c045b646a58032009c1684697885210ac497430d861a1262111c6a507ba1a9a048c9a313b5008627780210d2e1bfa010c2230122008417780910042088c173856b09a2384234bc2230122008437082e7127a0bba299c54d0aa21322111c53304461c142688eb48a67088c35d84d11b023aac29942238d761b8426886c30d2e088c36646c384ca1b0a111c69709a2088c35a46c3810a005400f805707f6069437b42238d92082c042806300ce07d4361819918ba086470885fb0dc6155c2b5860304e2088c36f46e18d2e1b8235dc015003e06a435d4eb58ada021400a805707f6) (ReplayFast.packedGroup 6 0x2af45c880a113290cfe76784c1043e02d4190803d030a30140d4833f1d4e0f3c1528a90867f0a944ee40679d9e13040dc84a3043e07bc05a832106260bc401e818515662dd450380a101f206a415f82c300ce0a94545833f027a30142e686290a210cfe034838b067e383c6ce4511815239d2152c2bf00ca31fc05f8e2a80cf0b0c15f856f01aa019c1a18e0f18fe38ac5b48241017e0dac6408a8b14da2de41e6840708a2357a0f7c0b506420c4c178803d026e2c0c6aa821f112606542518ecf09822e1433085cd181218a42ee82a516ea30e408c8123138e07bc60942a58946019c1b68bfd1b7a0b7c14c8511079e38ac1528b90970b2854503836d125e0f3c174489385e22ec41898321160635545c28cf70946087c09b815d01aa02d401e8ec9015219842e68629112639d65fe8afb16d20dac37f4bfd86da3b725c2cbb106260c845818d55043e04dc0ae80d5016a00f40ff8ec911262ff40548b8516ea2c1c1b986fe9aab06140c681bb03fe2ff429d8b9497fb04dc02684590bce2bec5be805f06e22e965fe8d54960704dc05a832106262ec40c28a1117122dc405483cf174a06340dd8b0303fe017c603837b171d2e965d882f106262dc41908b89079e02d45088e870b9a18a47348b8102ba035401e8893830a38d41088299035203fc24a82c3045e08dc28985551cba0eec5d240b5976202d407a8b30816b39d405880a71daa3b6409b8ed7043e0c841898185007a035c60485dd016a2dd454584591872372408c89c70136010416181a8816b029c09b80b1042200f40c2836d016a0654449897e9ceb061473a8ed91dae087c76a832106262ec4178803d1da201940478cf709463b6c5b88b8106e63b7a76dc05900ca03d476c8ed7043e3b5419083131db62c9276fcedd0c4e2f2c4978c0515213b7616f85e9079e2e1276dc13706da179c2cd80af152102d605a83eb03513b6607380f5147d3b5e079832106262ec40c28199035e06ec5f98d8701ce07fc07a828d12f63b5c538853b14c93b5e5928ed7079e2cd276bc8d91bca17b276ac0f301ea2a6a768cc7f03513b3e72d8ec49d9b00f40d44ecb879e037a764ca151422179c5034ec5807a319272dcd810626344a0e9c469029e11820c0c18103a529ce04580870895289e1e88d5e943f121c0ec8516943b287409e8137028629ca50eca1d026a04fc5134a1d943e28726adcd5b04c1367601481bd03760eec1f545138716388c69483bb09890d0e1c58e5a846f01a40c681950ade38942898d9d068608dc0868ec387760302651cd83191f328c6474d8f80ce363a5f1cbe30ae50b4e16980569d2300ec7484ebb8856109c3b54eb990ae0f7442949798a722e2a4bbc97712f1315660e8c551cd13ad61e583cd14893ace1b18d7906bd081e0cf84e7040d3abe19c8c9a9d430a8c2674e9383b2121c0cb482f905e1c9c081881e91bb237447b4e818abe356273ec0a118b939ee2ad84df0ae939de27b86829cdf2b540e28aea9ccb0b0c4c34e55849e03fa716c38b067d32d613282691969372e0758464931f14b464d43159c76372a186c3150619209671685dc9027263c0fe8d368e6f204c39b80c710b91d464128751018e22b2714ce290e8538de0548c569c5b30246a64e298ece09c439c4e11903e2f9c40a4cb5996a07d2517ca3f145e122c51c48c78a7a14e455d42438aa2090a3aec8c7085210843ae4e0f8aa208446e54df39c46091a3a7c74f0e65223e44788ec817302e476448838abe15644414dc9826a3aca6dec3791da136d619a8eae9a7f13ac7494c1d86e634fa4ccc34918390ea61d489988b07092c2c14d8386da3b326bdc4851cf531261c58c489aef0f2c7374563823639920b4c24902d10d762b88562822f054408b409f813e0d726b3c2111c51158e2ac85629abf357c7194c31978e30c41b1409d813a35da6a6c13d1cf925fe4bf81be8ccb10343324d378a96360a68fc3a305860d7a684cc0d165933ce0fe81c099e309c46da4ced836e065a670c5270cae34ca66fcd0d01c921461d1835e906b149c1424733906a214413584290e6525ee27c8d3692ef148c293897692f325e4290897a99b3234406387668a6b146c28a81fb0a6919a6334853e8b2b017c2ca43a589ba0e92666c1e1032d090e120824303fa002a62fc4250e29313e10586748c3f00c4159861f00dd306e4c48c158a9e15025fcc13702c1081e1038d0883cb11ec4c489871a2e061c02181ef03c92f7625c850a976f0b0c25044d589aa156c60d4a0b821e04540aa841092fb0ddc4be42a385460b9a4f2c5231be5276e1bc845307960b6475083ec887b0dd4229843c93470dd467045c78302171c0e8458981620442020c04100f9133626784cd0a3e13442c4499b890e26222cfc37b0b3d1726018811d0b9204122c1c3fb0ada160a2f6c4ef1a0217b40e642c788f213dc163499982e6324a4cbc39308c51dbe214876e932b01a41c48cec93270e8c1b34991841a383a4c7c54b0aa609024c6ce230a2d262e2918dbc8bab3a2c5f381d30baa04120edc1db0a35262619c851a83cb01ec044809f17aa07924c2c09f00f526061b781470c5d25f61498cde8d8f14bc29a838b0a350cce1998c9a85a702240dd415387c20f9c461414b85e22f1a041c45b176d002e5ee81bc8013002c4cc81530106266c00589990042)))) (q (q (ReplayFast.packedGroup 6 0x29ac52a8a7113b20f1c46584df119d09064bb835d0bd908de72081f6845f073405a422d80a20dec60841cd830a144c6c381cd045e08b47118327054907360e681850a2606f411b844f0477025c049844a846f061401e8513045a34d40e6805509860c9c00e81851c4638bc0de8093032a361c11b8249095a098c146824101e61b2413082e90992114429942378b3e13f472e815312ee236447b843314dd08b60e681850a2606f404b8093011e388c0ca8d8700aa130c268803d01d208ec11a822d01c206a465884fb1cba1314226823706ba054c2b98679173218fc1ea827907660ed446243d591b6235c4698527086109e61ea8de111bd08de2278977119e236446e83d9172507360c28513037a025c049808f1c4606546c3832709a200f40d484fb1cba124c0e680e9047608d411684c5089a324c47088e511c6094c47341cd8a26361c01e8185046e06a427d8489043e388c7178055098612f419384d1003a0bc40cc81af0c0a057407f8249039a291c30985e8839b04e40b281cd0bc217ac2f7861117c21a146938279184630a441b46138c3a177c0b2853b0272293a302c513030a388c19382a501f228a429d8a2c854b0a9451e42b7878e00d415b45e993a629145248a43006a0a447294237830a144c6c3821f1c4638bc0ca84bd064e03cc07380f514762894028823714ce28cc523837b0c2508de1b68051046e04e40b285e10bb21844317827900be1aa42938a348b3f2984299c53b14d5144e01e80588993299c5308a2114a228cc4ea8587078e095445644c58aaa05361dd814c85d3298c29d8a6e854b14ec5204261948e08de29d8a4e829b0ee401440b78a762cda05ac01d030a019e01e81a908f207da02cc18518050076191801d004200f40c28059029a361c717858312e20afc63f8e2500ce03e407982410a7a02d2033c18506460074010814d1b0e160c5d88e2312e231fc053803d1c5e06f404b8195046e087c02c832106260bc405b8a1d0a7a231c4bc8261054a0a547658066854b14e45c142618a722dca05bc0b1016d06ee3be877a829b0c8c0dd8ec5030a2ec4190801d0042015402c856f007a0c4c0f782bf1c4a069416184c104da09a4748814d01f211a43bf414d848203fc6408461029a05e20f7c1851b0206a20ddc1851d9a0c4c0c28323037607fc00e8021092a31fc264853d03dd089e1b6837106d62daa0f7c059064602d407a81ee816b0c8c05a8e4480b30c8c00e802106420c4c0c2803d035e03540748e8901da016415282e9031a06ec6c3828d03fe14cc130822718c90cfe61b8c92844f125472e84c90aae13bc44a886d11ea23dc1058e210dba181411342e98352038463f42a5977e160c6c341b9879e2c8205ac2f11762007405a805913aa0c4c5018321141e0f3c0dc803d030a0a940c681bb17e627b40ff89f900be284c0a1837b0dc10a960d48495054906e60c28d871c5e388c10f89f91426050c252837b05d2037205ac185003a008401e81a918fe02f405f8495016a0164190831317620bc40dc80f903de087c1528195037a388c04b8237147a2cb459083cf1d4e17343148e69165107be0c2801d176206ec0ff8539166506e60c280ff0aaa08bc0dd81ff118d02d60ae8059003a0084190803d016a02de0c281a901fe12547078c7f045e02fc2aa40b580b200741908313176206140c681bb1b0e07fc74a853914ce2c145c58b730152017c1e78d7106f20dcc5c68b8305321992033ca571466291c5338051199e017c09c859e80b300740108185007a02d200ecbb100ce007402c8a64816b02dc7684059976203b4598401d807a06140d482bf030a0cfc71184a303de0bc418980b500ce06e41b6851300ca018c00e89d714be288c4cf85e9005a047c6b18622803b00740ff866f030a388c2518e8901da08d426283bd07fe2cac031805900ca0db402885e90c46189431885b3183a0d344df813f1349144e15f833f03fe19bc0c28e23098207bc1898067037200f47078c7f0a2602ec7154513857e388c26084a303fe0db402882f114be367415280610bd2288c31285b302663144536433f80ce00f40c2833f1d9e06f404781a918fe038429d8a70867f07bc178831300ce06e419f853b16750cfe6c384a317e60db402880f901da28ac52f8a4d00c23ac42f441ef830a00f40f7833f031a06ec04b81a9046f0a6411b433f8532061401e8ecf032a06f404b81a9046f0b0c72e834083df0a6401e81851c6a01a40ff866f1c4a144c1618ec48373296c0768b2480cf02d4190831317620bc40c281ef00ce06340dd8bf31b0e07fc0dc8ab301f22c920dcc4a3009a08dc1b681b9067e0f3c16f86250dfe27bc76089fa8dff3a6c55180f916250cfe55e80f9166906e61b685cd181218a40dc83cf05bd08de5088b89169a2e3c1e78e9b06f60ba2033c0b506420c4c5d882f1007a061410f806714222e245b883cf1d4e06a42e682bf058618a47348b8100d238d470782370a26360472e8d930379019e10f832106260bc40c2803d00ce06540de8e2f1c46023c04b81a9057e0b0c72e8c7f0682029c19f8b7d15f62d141b8851182861bfa19fc33f01b6035c1e7814316a10cfe1b6804d0b9a302431481b9079e39a457f8ec1169106e60268b071d822d42033c1ef06420bc425181b900ce0db419f85cd0c522ff46de82df079e) (q (ReplayFast.packedGroup 6 0x33dc0f78cd7043e017c29d8a0901ea2c9a004c009014e03d407b8b22814f00240068be9014e271407e89b4814f029c00480d5007a003402b808919ee02140c282d303de12cc2b7821f1cfa016c08389e1156a02a41b8859b0286051454f81531561041e053800901aa013401e800d17d206141698057011233dc0f78cd7043e04dc02f8a0913fe0dc41a9866280bf04dc02d80a9193e166c1b8805e814f002406a803d001a015c0c282d3043e028c73e8be913862db455680f71942280a004c0d5007a00345f4818505a6015c0448cf703de335c10f80a31cfa002408380a701fa2adc4e58ca1141d029e01e800d00ae022467b818505a607bc5f480a319ae00244dc803d001a015c0448cf7010a061416981ef1cfa028c10f856f0966335c06a8009020e016c05389e3157602a41bd859b028a036c0a98ab8814f016c0068e7d030a00f4169821f00ae028c5f4812b06f6029a095c1370b3602a44fa410781ea03dc684400981aa00f40068057011233dc0c282d3094639f45f4810702561a1c3138bcb001203d407b89ba8013087c00486610a7626b2095c107001a2fa44e080fd1365041e0c2800d007a0b4c73e8057011233dc25180d506da02140f784b30ade087c02d80df020e03dc07e812b13be02a42cd8143028a2a74554815384621314630412b86da04dc2cd80a913e1041e1b6821f154e04dc2cd80a9140203d458e40df991e1a1a06ac03d001a015c0448cf7030a0b4c0f780d501be128c0518be90352122424b810714ce268452a835300620bcc14886871d3a0ad2083c03d001a015c0448cf7030a0b4c0f7810701fa037c051853b1479041e06f803d001a015c051859e81bf03b40778b370a76342206ac0d514b203f451d40d5801a39f45f48e8901ce03bc50289c516822abc0918e3e81830f5c042820d098a02d61ef8c6108c5029e5c58abb139e03dc6508a12811f0f5c01e800d00ae022467b84b3030a0b4c2b780a30116021c0428e7d046a06a426284f5089a118c1ef401d828a0f447698dbc801b02d401e8185180602d425e81cd003a051419380c101ea0bc40c2803d1b0e06f4711821f011e035406f836f001a0dbc0a280a70a762a3206fcb3316420df40a2800d87a2003206ac12b01a90036370800d02ad036e09b81431541035605886670051029e02e8c0e80bf2d6c1a989c880b32aac1a989ac803b02d419380c101ea061401e80df00be007402c8e231665017e05a803d030a300c6c3401d81be02d425e8327018203d406d80f3039a035400e803d030a01640ca81bd1c5e388c0478093012e204c59b821f01ea029c02f80b1020e103456085e716f5041e4c88d5b173d017e06a8a1d00be041c1b68b26820f01342cd85b3015e3024546892f14f1017e02f805d1501029e07a80d51c82087c15482270052029c0588a1d067e166c225810681bf02d401e81851806037a083c05f00ba29f206fc0db018203d46c381cd01aa02d425e8185037a204c04b8093011e087c7178195064e03cc00e82f1007a037c0a98463089a0ffc2068a1d0a76041c5478a89150e0f3c1bd829102ad041e026805d015e30142e28c090ba2041c0c78af904aa2cfa0c7c37b0b65054e225853b165d037e07a80d51c8203cc10f851f05e20aa401480a70162287419f844b04f214ec5b780df16fd02d606080f5039a035400e8185016a361c717823681b703dc06040d796e60b745b040c1839a035400e8185054a361c0de8e2f0112030426180fd046d0306152803d030a06a406b84fb0182388c0ca8e5d01b5035e0608185054a388c0ca8d87007a06a472e8199035e035a06dc1990a25035e2c18240818313240c282a51c4606546c3803d037a06a472e8489012e087c71781cd003a0bc40608327097a036c5b98a09168e2bf45ad80a9078e00d40a1851101ae089c2e2859d056e0aec14783470681036e1e7815301b62cf457b8b610286017c1b686e082a73a9c06e814313f9036e14885c50b9a167431482b71cda284a060c4c9086606141528e23032a361c01e81bd035239742448097011e087c71781cd01aa00741788583046e03e40c781f70a9e32c46f680a70182036c5048b5b156a0f1c0a988ce81b70f3c06d85c50b9a16743148e690a662aac46c815382a6315a299c2911aee0adc5068a19081a36fa264c185054a388c0ca8d87007a06f40d48e5d012e024c047821f1c5e073406a801d033213242c1823701f207dc6588ded014e144c5a98b0916ee2afc0a1805f12fe315c1bc844f08962e4a289c1af048113260c282a5039a0c9c25e84c91c4638bc0ca8b8b16a6285c5848b7706da050c29944c99c5e0654264851306f6050c29d8a0f160214ce054805f12fd144e29d8b4a899314ec5b64433830a00f413481a48863157444143d586d60d341cd8c3300e10ed6148822c85d3017437242a5830a00f460180b484f309e41e783cd16de14ec5bd427984f20f445c3853b172509e65b6853b16ed098613083d1079a2d02130cb43079e2d3a117c3cf1945073600e8185039a08bc0338185007a361c0de80e10352023c65881f6845f073400e8185045e361c717826101ea08da130c1cd045e361c2c181851c4638bc00e803d033206bc0d48c85046e092407e82610a72294c4eb8279119623c41e384ef14d109e613c852111e909e62ad85ec84c3) (ReplayFast.packedGroup 6 0x31fc658849881c7038c140823c893b0c4c0048d3088ff25541f0894a831315440c4849a88cf39f407f444d884e1e0a225c42b1259100607f803b1b810f961fe80fe84ff09fc1408098876b10743c543a1889a119a1bec46908ca11041d042d18852106c3cf42a9836e38f212bc1091d8508de216899682830504131823684831dd42148908846f08d411b82590482138c1ca4241985219ec5f08753104e3964458423784ce050211ac2350e7610a4438423584da1ef20a0c141113e21d449382710aca2484485823512360df430582d0846b106c4854141876a050411a890d10e21dac74c883d04e2181c0908c34846b050415484eb028208dc12b8234846f09040a0c3b5023208dc486890510e23a6441e82711852181c0d58c351a0e355c33d81410802067405585230c12175211bc3b50866112c11b84e307ca082c23f83dd0ab20f146ac883e88ff09c42ac8d19084e1a3433d842d0c122f9c7458101039e104c1d88c4f08de34fc41d8c1b0e6508de21984e3076a0f94225820b0ab208dc20d83c51ab22102225c433076a0f9469f8816886709ac45a43e584da1fb21dac89908521f14136874486fb1a542c58d9f0dba109c28f8923124a3abc47e42d184e215945f38e8b0202073c21388fd1836244c49283b30dba11bc627869084af10a4168423584ae09642ac8d190cf619e43048b99046a21c41388e8b19e21b740e7890712123aec240898911f108d61be827117de147c68c86791732156467886dd08521dcc3ba8eaf04690e56154890486fb10a439d4259921a10a43bc4257913210a43a2423786fa08dc12b8271072a243212bc55f0ae619ec304825904ae243448084010b45095e105855f0ae619ec3048257039e19e45cc83951a0e147c20d82af0dba245c74a8918872b106c48e437184820dc43b5437d90e2106c43942d185a21daa1b8c429083e2402152c52b0a5a02620f4c2a51935064e0c981e8867f1d1420f889c85ef0bdc19f834d069226ca19fcb1906a626da17bc9b916520d3c58d42df8a9e154c75042d18eee0f743b642a988521dc2152cbc7099d08d62148234851f34b429f4279991a1052130c899084e225a12ac4811c91092e0e785168483106c3b742379132106c44e4235884e1da2116c33913121464240868e845324541ee890c83ef20fc1ee883c83df06c426e83e4839b0db416c41c78caa2f847518cfe831f09845254157840a3a020a9cacf09562b62095c46d1291041e6a0854f1971037e1308a4881b70b0c24c40d78a4a0e5429f40d58afa152424e40c188fe061424d40b59bf620041ee87f6814f0f9c3d7409190161ec2047c35f192d019e4de81231535017e2738d7e801b1a0c1684009807a061400680570112022c67b8009097a30bc033405985ee1a9a00ecb6516ea0bcc5c44009801a00f402b8009011233dc25c818505a61b0c01e8185001a0b4c02b808919ee002425c80670ade39f402f801d191608a4118828d115e109c458401d80be00f40c2800d05a6015c042808919ee002426080a3035212e4033856f003a069402c821f1cfa2fa41608e2500523a4471584c504da02fc05380fd011e02442778776814f03fc630846707f9017e02f803d030a00341698057010a022467b8009098212e4033856f003a016410f8e7d17d203d407e84f1011f29a455e89d11942285202fc185001a2fa401e80570146022467b80090972019c16980850ade130400e8e7d00be023c10f8a99147a32844dc408f9cfa023c54d82fb152d023e10f8be9011e0bec51f8ca11379023e51d8ca11369017e006803d00ae022467b800909720164053805f01ee023c4fb405f807a003402b808919ee002425c805900be2cd2053c03d00ae028c4fa80f71659023e17d89f280bf0bec5914059801a00f402b8009011233dc26084b9030a0b4c2b780851cfa0f5c0d28067003a01642628229042203fc13686f680b300f40c2800d05a6015c04283d7011233dc2b780090982028c25c8e7d00ce00740d28059053a3a4407f824b016901661eb8229042203fc1368046803b08d42628ec68013061401e800d05a6015c0448cf70946028c04580871cfa2fa40f784b319ae0024047805f014e007429d89a101be295200ec36d05f2087c2f383cf003a0b7c312863b01820e6c29d805881830f5c227844b1356037c5b140a78ade128c10f808b010e029c5148aa5134e2aec1e7829105ea016c1bd801d045a393c55c80db14ea112c7478d0d01823492053c56f0946087c045808701aa029c2258d0d0182041c1e7892f0b9a18a406b837b1a8a302a06bcb6105ea035a083c4a314ce2674528805b05ea0ed409c8135148e071c51040a787ae118c05383cb06f2243c38082f51816294206ac21f089e114c22580a794c62e344e683cf06f6016c605405f807a003402b80090146022c0438e7d00be2ab4053844f08a6112c5b740a7807a003402b80a300be2dcc73e8aad011233dc0c282d303de00240478a57043e022c04380a706fa0ddc5b78b67089a103462b80af1511029e01e800d00ae022467b818505a607bc004808f0146017c52b8e7d155a04dc5f489c300b601345d2405f801a2fa402f853b1391017e01e800d00ae022467b818505a607bc004808f00be14ec52e405f801a39f402f853b1569017e01e800d17d2061416980570112))) (q (ReplayFast.packedGroup 6 0x78c28d41db8a66076c29ac26b002514ce0ed826d130e1e1c5e88903007e1aec372808904ce078a0edc53303b614d4333842b04d21fba333c53503b609a438a453589de157c2ba867b17c217b40ed8e59084e09a438944a78cce10a43ba439189ee250a0edc571002636143cb84a7049e09943a24095867235040ed85350722025413c47a397d207d23d0c15501311e5e00989871b0a11ec2b887a1049e129c38c859f05820b246a084b50f2e1d1614187450f451e5e23d8eab042a1e5c26247a395960714570479784261e5a3d0c01308f6167c1c287188f3f1c443de8e590f550e1619c8d410a6a3af41c28eb28f330e4c5f847979b0a129c6664795864636123c3cd850646261a3a4c42b0e911e1672e8cbb03c6025c6944783889a168c12983b4854f32c4262410f854e31f4087809506811e0660c81808efb03e44a941e9890207a23bac715084e1c4a3b9c2c11a951dc627389588d3f13dc34f40c1837e129c0604741828a289a1cfc39f06c50df6164849e82d70fdc3a0816a853b0a746b6416b813205ac1be476f88da12ba3aac3910a6919be33784290ea91db629f8569872615a238cc7190852107c3fa476b8856228a38cc71508361c6237ec6fd11cd1d9e0e7810118351d6e216851f020d1d662408517174e132a3aac41b0f411d1671484290e69070e04b81c28e830fdc74b473f883610a43cb473d9a1e05342094337857a0cdc4284305812e370a02cc0590a4623fa17dc8db10ca09c444640599b52258a00ec01d060a1cf45af82f916b1007600e805916ba0bec5ab473d85fe0bd45b8473b815a17aa39ace1511a11cbe28d81fb0a291cae25c85168bd314842f44729947a2c3c1108ae88e0302a47358e328dff2f1c6758cba894f06345ee8e5c894b129425384a9164d129657284a515e11bde5988b1f06a626f2372c9871c6a31ba370c6c70a2d1a7e5e384b7197507ee0fd81e28d2f24444b6896107b6249233ac4bb054519a629186688c8f191c2ba466f8f2a107c4a846678e2a10ac3f74661804a043a301c6030e5e106c39546038852107c42545f78e6a10a442945eb8eae107c462459b8ece10a446845698caa06b468d8de91c090b46168894d083e1e3a289c94508521e62286c20d1b6a38921f0c52307c2378a009c0130b3609b400987ba88ef1c8406387fa88eb1c8421487fa8027004c3f0826d00261d8c2af8733040a13bc6168d58815b10a405643e18a2614fa1dbc42d1c190ece4ad83dd12d107de0fb83e907c621221d2c89907c6229a105c2c31826264a0a0c5710a01035e4298427108d03262f5884907c22132062c4270fe102b620d875a802702b40a084ef0abe15d433d8be1076e157c2ba867b17c21a0432c820b074a381c00984291056086c66c8be504ca3852009c55f0aea19ec5f086810cb2082c1d28e070b4206b43a987590d421a7c3ab8727084e0ecc65980d708ea11dc20d821b0192031400985970bee18cc19687670a4614346838c3a874b36dc2cf420b874a082c72c8696877f148c68843b78f5208963878e590fa902b60a084ef0abe15d433d865517c2089405683b70dc220aa1dbce070cdd0896418875f1cb22322056c2f10abe15d433d8ba30ad202b41e4882a815b157c5d185750cf619546818037035a32ac23786790c0608140ce82250cea18142cf83bf015a0edc1a38bd68ad3354434243a5874a1d820acc40d02aa30020a0c4ef0ad205040ac8e0704da099c33087e482b31a9c2af857102b215d4061867b0d022f8432c821b084e20a46db820b874a20ca0a0c66709de15a40a080c304151b8668e88268417157c27785750cf62f84136821b0fae20c41d9846f04ce082c33a466789de15a437081418ae2056413687d70cce0f8c0a046678abe09b42b9867b0caa199a0acc16f07ee395466581311c0211942348159198a005c07246e18abe030c6a9882a8d8709c45f245698ad209b43ed46a784da1f5234bc3a511951a564648693884e22ea2b4c26d0ad1082e102820a8d1f067c3c646858e4e10a4415466f8abe15cc33d86551ba9199e3ee8d030ccb067c3d446639052109c415466190ce2f92105c20b103d13262b0866088fb32dc119c47d099102e611980b8827f04fc33b465789ce195a330c4e719c110f609d843c8beb04ec64344df86da17d2129c4df04a518a658f8b2505e62cc21dfc46f17460efc2a3422984520f8c1f4894a8c271e2420f89408c1721f421487408c0b230c21487588bdf1efc214870a8bc309c436e457d82ea38021f3c3e70afa21ea1f3c3e707c221e20ddc77d037610ac20f8928889b178434b844c8bdb17b439584270e5117b6214842b10890ed61da8793084e1e121dac429085624c20ddc77d076a06ea2f5c3e710a917a629189728afb0f7443f447f88fe0f9c4b3444b8afa112c3c745e18d2e1e422eac82f1c2117463d1842912bd168e2d18795084e1e1a2d1c429085624d22cfcdcf0852109c3aa459b8e7210a4431457d8852109c3c0455184e21c2a299c53310ee10ac39f45338852109c39e41418ae20502292c6930d21144e21683931c2d14460a6810b082d13ae6fa880689930b0424c44c3994e2fac0d283bd17911306124823e84af11e469882971bb9034607080d104ad08f6013823c8957025c177423d804a006c11e4281832a263211ec02109a2) (q (ReplayFast.packedGroup 6 0x35840378c1d06850c6616780a315d2022c2fa83190cea31c2167c5f1059d1fa657485f58a7a2bba2f8caed01462ba422a87ee859f2bb43fa8ae5013626bc3f787e900b601440518ae906de0c04045813b0bea16c431b85f107360d1c1a6835315ce2b8c01f853d15de0c8c16747f78a762bc23fac0550fe3026c4d7405580aa1fbe0508a9280ab016c0518ae915da0dbc18087ef0bea000402a83d515cd015602a8bc68fdf0c040518ae90c6e0e6c1a9834d15c62b9c1898bc68603028c574808b05e20c0457582ff05f22b8c6178ae4868727a43ae8ae68603028c574808b06861fc457783010fdd1fc61a182f105021fa63f48af08fdf329457147e9814614ec574434385e2028c5748ae501360284028836d05e626bc5498ae300b61fa42d383428fdb01440518ae906da0284549809b135e1fa42d380a11526026c4d7805b068716c409b834181de28c2167c29906860d041678adf0a0a125c6688ac48fd300fc3b38347069a330c57347679ac203dc4f4475d8232047453d80b11ae51a465f58ca707790f4e348826b07a51a463488e38821304241dd85408d2309b41e9458b8342068c15344218aca09c42c586910c123a2c3b38be683cb079423d898903b23304164814c87a71d74134842085970f6c1e9418f892e0b2a06fc18f01bd1f6e5988ce516560f544de4397881a0e5a3e9cd0b00dd04ae2ad812b1255110e1ff84428f8304744de47738ae21dcc087457f82b63372246c56b0afd00362b78479046612641648ddd091a00320f4ce95031a07a23dec7e904d222ca0edc5530a96076a3d8c0a117691e9e4218c23114119960d181a100510f0e028806106e616ca1c2c6650fb90d46031806906c5025604a8384850312dc67541b5832a06d414042bb86a20f0c15d46df8b8618841e883790dbe35a23cbccd51791063e75a818e8f2b06c438f4787831a07d23bfc56d0b011dd6572837915d91db64fa89f105e627ca2bfc4f50afd1d6e2958e5c8eab38ec01481a308f91d162168bd28e570ce4713471b98e217f417582a108211bf62fe8e8317da0d7a292c47b0709136e292858a882f136c20b46e188f61b82357c33918f91a362408ba70e551a1616082c91c4919a629389748ccf067c3da442188421fdc214871a8c0f067c39945ef978e30c41b245d586722f5468b872f00322612210c42118bd15a615285168a87148c399451d82aa260a162c077058a264a28ac5230ed910fe32f86910ccd0266723843f013113ae0b78c5a81230abc04885150746381c2754515814e024427583d70a2913ae053826d055e13ac0488571091214741d1850309c6387228ec0a7012213ac28ac16f08d113ae05382af01220fdc24485710a06138c1278267055e0a0c4338b12899f1d5428a409189c6029c136809109d60abc053801304ce147410d8e1508421bf21f3c4cf0632132a064c5230dba19a42b48690812312241f380c901223a9228ecdf91019104e383851c873b009c6d542af84d6029a112c1a70825086e5f7875b0d19029e271821b014e0abc342855f043615d433d8be104ca0892157c0a704ca17ba053c0a70a86029c10d886f10b21ce461a80c710c5029e10d80a7103a15d433d86090baa004c41c881f1c220e7415781011829175610d88148207040c303439d8baa20e210dc4e30435023624082650e260ce46da898f193626240ec8029011a0a941ce8cbc84373a342fb826904351786746873284371d1410d8c290cf22e6434085a10cf606b432a85590bc209443ba846f1a06148c6ff86dd1be214fc0a3817f06de33e46d886ae8eeb086c614867b17c21ccc34787c08bc330a433c8b990ab210a43fd87750bc217ba3bacc290cf619546d887a68e8b086c614867b0caa12242988d030e411c4e03b82c51a2d086e134821b0902098c38984290bde0abc3e447138e160abc38645119a8232e428f8e1a855f30a433d86091a0e3a2c28f824a843730a433d860917c2098c28884290bde0abc10d812117ce1f22157c84f055e2082288c4890e161c242988ea48427084c28846e5890238aa333cd3307963572288c4871999023600b808c832712140c9449d86461272046c08d0a2119861078e0e8b9304d42e446298cc237322a1c19f1d4914ce2f6810f1d1a112a147c28f1c09104e1348412882f149c6884413821e03160628e8d074b1ebc21387ac818b03143fc40a79d1a17b2048c091033e029a1d0c0fd0c510cf61d283dd11350cee45184290e8d0b7e136859e83cf022c66982de821f079c136810f05371f5421387d284ab15c44c38d850f2a1402121c0c70ea5079e087859e83b706dc123410f84d6043a0b8c54f0485043e0878e7702e106ee20b8543082505c60b88782821f09ac3bf810f08f2127c0ed826302d205d401f86bb1762095404583a08327083c67641418ade2f640f38ba90326025c16f410f821e0504250410f84d606ec0b88bd10ae2098c280810e84ab2f4448182cd1c6a0a6c63e410f9c86126c65f801b021d078e0ba8249051905c64c3879502e106d60da86e082e309a40ed8d850ae214042b7898717a211ec0b881e3041a0a720b8c1db1b0a14cc2b88501130e2f44481847b04c615bc75581690cce05c41528515067a095419d82e68ccf261c1468bdb007e1b92299c24903b5078e23d850112061e14295852d1a52) (ReplayFast.packedGroup 6 0xb45748aeb15ce0d3403785ad0c7a0dac000839b07b234ec75b8ae48083000c574802f13d200fc19080fb152603bc518804115ca0db40658ae70532097c09b8d7518d9097e574844f08aa2bb42248a7b0732013401789e9005a305a065c137069a115c6364041800603ec54980ef146204dc574802f13d2363457682bb08aa2b9c1a68c6c80072ba401789e9005a2b8c5ce85a90b7e000c17f8aeb061e0f24066400395d22b8c5ce85a50c2a16a42df8353005e27a4016806b06022bac00183c1061e032c1888ae5063601045e387bd15ce0d8407d8d7d11f61da4217813104be2bb2188cb9d0b52186c31285a506a6016c02882911b061a1c15a858f0ace067426982090ca50c3e01789e901520d02001cb9d0b5216fc016800300220332180cb9d0b5216fc1e38bbd0022000a15dc30f178d0a5e1ab8114823b016c01789e901520514603411784ce045a05cc34706ae0d6405c8ae3135e16ac2d3805b0bbe0a5c53d8ebf02390a5e01789e90156372420c85c8823b04740aa840d18a504ce7288a30823b2b940288aed0eea04ec2d8411586fe000419283ac81c700bc4f4811b01562bac5de80b115c502e601789e9068e0d646b089ae816704d40af40b1853200fc18f8d64811f3afc5724055815235a2024c3cb07a20d04575404180822ba414b80491bb61fda024c31115d10106020804902662b8c2278ae9005e27a418d8bc715ce01841b5834901f62a4c0778c6d146226bc026808f0232058a024c04101f62b8c01789e907922ba45498041005e27a45718035089e0124576813b06362f1c573834918da26bc0778a3117f6046404740498082113c1a08a93005e27a4571803517f60464091811b135e29ec047838d130501060208ae315d22bac17f802f13d20f1c5e38ae70692011e1af88f880832b8c5748aeb05fe00bc4f483c7006a113c18e8aef0b0a13bc1f986430b3a1dc424482ba805f00bc0208ae5008e2ba4024831d15de12fc02a404980822b941e980f701e6118c1c68c78808f00bc0128041175a2b92017c0b3005d010602080f715d6012457182f507a6047457483a301ce02e2020c675008e2b9c1b98001016601044d7804915c60d3c018829101ee2bac17a83d3089e0f3c63d8c550c46189c1ff859d1796186415a8d4d07e229ec05380b10b12038c08a4047800202cc02089af023a2ba416a80f715d60f4c22780e714620f3c023877508be2a4c180834514f50c064128dc8808f02cc07b8aeb00922b8c17a83d3089e0f3c63d8627179618646a683f114f614cc0588046817302e45184049809204be5d88ae880930124572811d81ee2bac07380f31462179c549404981ee2bac14b831301ce28c408e8cad15d201243de40b3816604bc4d742cf80023ada082c34706b60d0c1cd40b381660b3c57483d3020a2b8c07b8aeb0232113c0ae846305b22b9417c836d0cea04dc5fc83cf01b2176216cc31318d50b3e082812795c6000418f86ba820b041407b8aea820b19d4018811907a6113c16783cf079a2b945768105024e2a4c5fc85db0b4e01bc1a3834f1a462b9a082c38d006204641e9844f14f604f405782d9068e01bc2d285ab0b5e177c0828bf907fe193454942d994f602bc09e803102320d5403785a50b5e04141ff8baf08062b9a167c3d30062046416c86270b560b3c5ce806f15ca2ba41a3838100020c5c1d642d982320f4c2278bcb0bbe35345fc8a7b024e2a4a167c29105ea00c42278e6d1aee0b645748aed0102117c6488a9281b318842e182d90022036212fc38d089205542228ae6823b0f346348aec8093000417f8ae30092015a069c45908a22a4c5e78aec81730f3c3de40b381e62a4a02ac53715e1000e1a9861e80031fc40008aed01422a4c09d80a315d211540b2800115da04ec0518ae908aa016c1b785d900aa18bc0288ae48003000c0508a93059e026c4d78001023a048c53d89e9017a00be01d80d280070464000c00115c60b3c0508a930166028c574809b135e19dc5ce4001859e028454980b301462ba404d803f135e016c0008aeb1b1a2b94028836d000603dc4f4802d1889000e08c811d024629ec6cd89e88003026c4d782cf01422a4c059830101462ba40438459005e046408e831914f62b9c364836b07aa094412f8001000633e456f402f813626bc16780a1152602cc0518ae91872178c31e80b9005e0a5c14c8ae515ce0d3426f40b981462ba40508a93059e02cc22c809b192226ba059c139026e2b8405c8a30805f026c4d782cf0a9a154c042802f005a2b144f480b317bd0c66091831886230c442fa434386d62b9a18cc75d13d10b3e0518ae9059e2b9429d853d15e22bbc18e8280859f026c4d7805b01422a4c18c8aeb059e028c57485f115c60d0c1a3834d15ce0a6473c839707fe29ec08e81350c72158c08289e9015e19d231cc36d00a22fda1a1c0a315d20db40508a93013626bc18c8aeb059e0c0426f863b0c72189431885a71ac227a41a1800505b20f3c33ac0e714610d0e04d89af01422a4c6b089e9010e01bc1a18119023a0ffc2c48a7a8be30284549809b135e028c574835309be18ec312861b1cda398451880e713d10c66167831915ca026c4d7867515c6028c57483530be119d619083190fda2b922f8c0a11526028c574836d060229cc227839b0c72169c3b34343810e))))) (q (q (q (ReplayFast.packedGroup 6 0x18d44d18347069e01fc4d74063805e27a45d88ae3006a001c0078ae700c629ec055811b080e01ac06640638022018c1a0409f869e31b2031c063089e00bc4f48bb115c600d40078ae7000e0dd409d8061000202a45fd80b3180e04644d783d115ca30f4012801b054201060208a0a80c700440078ae7005e27a400383750276018400083af07022b9402885b3009330240778049026500465758bb115c6003c573802f13d2001c04f8a7b00c600441ff81171b6500465d88ae3000e2bac01789e9078e114c05c864101960bc400883ec81972bac05c8641005e27a40078ae7000e2ec4571809f14f60dd41e384530526000403180cb087a0fb432582f50c622b94196838118b1032e0a8842d001e0f2c6658ae5070230f417682a1090610444c840b9801e2b9c5d88ae3000e0dd414980010c4218543248d77065a10f45728347002233a204fc0ab0236101c5de806b8ba6158a02ec049000d004618b832515ca0f2c575400795da00440078ae7000e0dcc572836b15d20ddc578805d15d600bc4f4831718d62b8c1e38c7105022efc57784ef1215018e017815d01fd017657582f118d62b8c1818062800f0044576800700d60174574406b824e01ac578801115d6001c17882f506062b94031c28115dd001e031801115d62bb40078ae7005e27a4026800700a228c4572809f15d20b6457183c7069202e204fc05115ca2bac01789e91cce0c5c57183c70dcd018e0318ae102720044575800f15ce018401789e9000216cc317861b0bb2027c4d780390196046403e834702ca113c22c805715d22eac18f8ae51cc22b8a065c139001e1644573409f827200bc4f4812302bd01ae04f89af000600bc4f4806b15c6018c570813915da003c57380611cce2b9402885b10b4e327204fc06b15c6004457680cb00ba027a065c06b15c6018c570801115d62bb416c8ae500a2032c04fcae90ce609b404f40cb8272003c57380610002116474281630c7a020e08c8105190501ae0088aeb001e2b9c01789e9078e01ac026800700a228c457280b3135e020c05c834915d20c5c37340b9801e2b9c149802f13d200d415986170c3a18542e0832d019a0ffc08c811b1b6629ea059c34f0c5901ae0078ae700c2018c5708139005e27a40358083135e0d3c74f85b081070bc45f4406b80222bac0318ae1001e2b9c0308139052600bc4f483c7006a16cc654861b0bb20acc1a3834f135e307c64b4063805e27a40088aeb00d62b8c1e38aed001e2b9c000806315e22f0c64089af00ca0d3c31680ab14f5018e0358aed02b60004031838319ba003c5738adf0a0e2b8c0008083064e30345628cd10bf218d462c897c810714e4577406b9762018e00189af15d22bb4000806319021fda02ecaeb05e20bfc17c8ae318d62b92008c01100ba000c02d405d95da0044000808280b72fa44d74003805e27a4091800280230c9419487e8801f003c4d7806b152600bc4f481230006004405c8114801f016c572800f0021016e0358a9300fe0d64574802f13d2016c53d805d026a046c1b6805108ae058a02dc0cb0a3a01fc1ac8ae900b62b8c179836d00d62a4c1a38aed08aa0e6c31d86250165032e03f835915d2016c57182f306da01ac5498347005e27a41c4833115da032c09d845502c20e6c08c811b0c6e29ec36f8db3146101fe64b826d00fd032e00880cb001e2b92065c05b15c617743128aed016701246c1406b81f6004202dc011005e27a402d89af00d6000c09180b181f62a4a035c2970021016e022800100220c8402b401180b600444d7835b15c60d64574834715d600bc4f4806b15ca398430b861b0c4218ec73684df146203a4549406b80b600444d7835b06b20a7c0358ae901620c7469587f6816300bc4f48ac515d62b8c1e38aef0942161424584ef12b101ae02d8011135e0d645748001048a17d202dc011135e01fc00889af007200444d7800119e90106132807a80232bac01789e9005a010454981230022000c576805b14f610342238ae3078e01ac5188bfb089e1122035c40d022e398a02dc041152600bc4f481230006016c2df80e280b71774059404180820a7c5d68041059e0e1c0358aeb005e27a45748003023e29ec0748a31178e016c5768d23081a264c5e0405b86de0f3408e404180b62b8c058804080b72b94575805b01d228c401789e900da0104047cbb915d9016e57582f1008202c41938ae315de016c040c0e91461016e5728291005e27a41e38051005a016c00080a9079e01b4576814f011e34bc16e8081094a38cc38085991b1e17142e6820915be1674322817f056e13541f7408f878e00b431186270b3a1864159842307d901b67388bcd1aed010601789e9024a000a008c02f13d22bac09d812308a6000c0b080b10bba2b8c3128d77011d000e574802f13d200b403685a90c4a032c5778003007e01040558a7b00ca02a451880110002015c07482f106420c4c5498aeb15ca1164648836d05b604e409d84a515c2320457640cb800600045da40418006000475b8ae90196000c14c8041068e00fc12f82cc80832ba4572836d0006010457580cb029600bc4f4802d00de16a42d685bf0c7a03341cd83d90f7a097e19185f482970be40a58ae4819701040018ae9005e27a4016800115ce0d3403785a90b7e033406582f10d75032e001802f13d2) (ReplayFast.packedGroup 6 0x24e47048936823b0f5c1e9802509de0434614867917321a042d0811d07c21cca08ec3d707a60094277810d185219e45cc86810b4202cc1f08e8d12ad043605983b31d1a3ae2059c02509de043c0cc80b304ce02e41ee855d178a386205cc94b084e24ea059c10f033200942778c290cf62f8401b8733043a308c1e28267115500de1e9802509de30a433c8b990d02168401b8523076e378a030c57d1199009601280610e7e184a030c02507a60f741f180b30856107c1b88061125102ce3c5841d06e21dec030c57d0e7500962b880250d2e009401bc3d307ae13bc1148559006e004c615817507261d1423240378452148c5ff826f03c6381a012c0610aba0f741e984ef004a168c4b185750cf600dc4ad8e8d0bed00de0d68d1f1b6e0cac68a85d0804b01841ee84ef004a00dc05c844b0a460474059810d0cfa1a0422683cb0cb211cc6ae411d802609a4253410d88f213bc2b7867d085a343c0868023002e084426240b987ba00dc17880b9023a1bcc3c786f1013d04761788db70dea1e44354809e817313bc29484730aba02cc33e86810796374a01bc2f109de255c1da86f90df61e4c1a38db701722572012c0610bc202cc34085a10cf606b432a855d07ba0bc41ff84ef004a340c01b8523051d018617884ef00c2144c08e81250f3610a44a341259c121e2437786ed013d04763ce8429129501861e98061023a344c3c1411d87460d9c60982690c09043608684f70f05043608684790f0501861e983d7058614cc1da85a3092e12542918061021a088c21586e8821b0c542534061858614cc24b83bb0376043408584ef0cfa10b413c80611b760e2c23180f91675046e119839c822f09b40f2409f89de30a42918681084a0a1433e842b0b42027c29f41159b0e1e1a089c4e30a7d04162a4817081c7084463140d9847a0e72069c4850551033e2958332803b0e8400e40cd86461e8a065ccc907f234342348465064e2eec20080171b3102e661486810b42149c1428db91bbe109404f40b389de30a2058cd0d07a502962198394813f051c1b78bb2813b073c022408f857e344a041c1c5001d012e23d8989030e1cac0258c411a2d0206119875480ff0d1c299406b83f61e12032c93d07a5018e23c86830092130a030c6291919017639b821c80b71afc34e4049988e126a023ca850f822a6a022c27f1bad010611c800a80671204125402f9cca043a012c4ef174500462918ce2801f156c32384ae800f2214290888680070e143ee80030fc606ac3d440038fc6138c3ee4001800e0b3c0018aeb00022ba4003800f15ce00bc4f48ae3006a0a4c17f8349078e0acc696861d07fe1864008831d15de13bc1f9844f01a5004601789e915c6003c573800115d20d240018aeb078e0bfc0234003800602c2000c003152603ec5d88003152602045758ae3000e0c5c0008c5d158a016c01789e9015201340078ae7052600d40018a9300c200942c985c5002100960078ae705260d3c01789e9078e00d401982b90152000c549819d019e00942dd4033805e27a40018a930c2e00962e180119ce2023a003c003152603a45728003152628c40038a3115ca00445768145005e27a4054800f15ce0dcc0308c0680232b940078ae7052a0dcc518801100820b8401285c50c620cbc2828033094614ba019cae5001e2b9c14a83731462004402082e1004a1714318832f183a172c3088e6905e20004578866d0a5231745628033080629ea019c051001e2b9c030802f13d202a414a80330b2605ec0018a93029e0dcc318832f0a0a30741ff8001008a2b840a1804900ba05e4052845d15d20be4575405d805e27a401985a700062a4c08c812900de26ba024c27704a205b4089404584ba07e2012c00f15ce2b945188011008239a4178829506e600bc4f480a900a201840008ea71ad2353474d821f15da29ec5708c5d158a00cc012832f0c66165c0bf828b15bd009600080651902003c0124041805e27a4054800f15ce0a541b980010c46189c3188bcb065e3a9c6b48d4d1d36087c5768a7b15c201946408025851619b2008ca31001e2b9c572834700222b8c1a789af005e27a4054800f15ce0dcc0018a930072325c04e80fb023229ec575813d05ea0f3c5de80d90b750046518812f068e003c573800315260d341a489af15c6011404e8a7b027a2b940078ae7002230241e14011827a00bc4f48ae500062a4c7198007879e03ec57540038022000c4d78be9000e00445748455001e2b9c1ba802f13d20bc40128ae500822b8c01a829306920e6c31d831b0c36397c5754041804a0c4c572402585e2004400189af000e2ba422a813b001e2b9c0008295004a2b8c1908aeb0796073431386250bbe18ec0418c38804b003c5738295000e0044574845506ea0d241cd863b00ba18940e6401180220c940088bb115c6001c09d800f15ce00bc4f48041004a26bc1a78d61013e16a42178c091ca20d02012c011000e04ec0078ae7005e27a40128ae500920f0a012c02500d501060358063001e2b9c5d88ae3052600bc4f4800706ea04ec02089af004a2b941e1807f0c4a18c419682ad00ba39a2012c00f00020092020c293069e3584685832c804b30f4150801b004a04b4020407f801e2b9c00383750276018402885b080d7003c5738bb115c60a4c003802f13d229ec20385630bae)) (q (ReplayFast.packedGroup 6 0x222200ac3d3002a007c27b81f704de15bc277804701ae09b413480eb0e662f942fb40eb88f21a7c5d0883881af0054137801f09ee07dc02384790ade13bc075869f17421eda023c015003e13dc0fb857104de11e427780d7008e1a34075c73317ca1eda06bc12900122fa402b80871969007e23c856f0936007c06b811b0012377206bc015003e07dc13784ef01d61ccc5f280d681d711e42b78c850092095c1188c8a803f005413784790ade13bc6db80210456132c28f828501ad005600a83a5002a09a433140159b6e07dc00a813104da11e4094856f0bee03ac286801f098903ae36284290d31007e1f5856f017219e45cc86810b4213bc00f81b703b6045c11f8733123e379c71880eb046d04c63d784290e1209ac3d440159b6e07dc23c856f017219e45cc860304da003400a81310e6609ac34f882d099a099c34641319bc609ac3ec84350fad005600a8852817313bc680855d1852215c2778c291a02157409884ef0af230a41148d010ab615744b58db7017104c674689688253068c6d0810e802b106c00a411f84da308c3e1410d8252043204fc129013d0446094870481ff04a40b140bf82522602042c1291ae101fe0948c0680e304a464c406f8252164a036c1290b71019e09485b480c704a42db40558252165a026cb1b092e2b4a010c4f708f212642b7849d07220c4c026802107220afc23c82c71c4a13dc24684ef1b6e15bc06984c51265013673b847909ee019c094805509ee11e42b784a3043e0b8c26380011ace013c0268eab1b0a0c3402486651c5630fc59880631c4e2bd4204840f14ee2ce43388a84809b0c6c18984f7177e013402a8db71b8e2cac18b8b31098e0b8c172856f12862c7c1a4803d0dd63894625823e80ab13dc72d404d809a0152033c0091c79015627b84791c7a002409e404d89ee013428f84790ade0b942638d6700aa00947558c850a5a0124330831517360a746e8823f1c4e102433f826f07522ffc23f405586362cd2026c479027a13dc2b780090995011e00485031a96011c04286ba808f140c023810f1a960b242598773041a15bc2aa81b70052131405f8e1317d21ec40988718808f098c3f1403b8f561e9c62187c480570fe41e94015901209b4337400597d20054043808b01460284598803b005603dc0738129153628fc09b804d166a11644de80550232011c2c48bc707fe2cac1b5834d0b6218c42d3832d000a01c202ac137192200c46178b1e8057005401d80a11536028c5f489f700ce015451f802b01fd01564de89f7193a16ac2ef8b3101de2cd422c8c3902762ce46358bc7163e0bfc3ed403b964a00540518b3101422a6c5f4803b166a015407385e7147d015654d8459137a27dc0338c9d0b56177c0b3403b802a028454d80ef147e00ae09b8142802b2fa44de80570d7600ec58f89f700de2ce400a8b2500aa16a40158b3501f6327454d402b85220f1c17a806d13b628fc0748a9a802b01bc59c8057007600ac00b86bb17d201fc00a8b1f13ee2cd41e389bd023e03a451f8e710b8a18c42de8c77150a05240888bc707fe2cac1a7829306ea0cb208fc9f7166a26f454d80670276114c648407f80de2ce402b803b13ee1aec58f801b00322fa44de80fb00ce0b9c5e38bad02962cac59885cf1509005602b801b002a0b9a037c057003601bc6348b2480df31745f486bb00ae005c00d803b00fe01bc4fb8b1f15ae056c598811f166a03ec1d5813104ce05545cf840d06c9047e1e382f5107a067c25080a480ff27dc58f89bd0232019c08f80fb01d2053c5428b35147e04446cb83ff16560d3c6348b2505ea0f3c62a406f80ae006c099806f05ce2c92037c0570d762c7c015801717d226f4148806f150a05540888d9707fe2cac1b9834f0fa60cb2037c12917d226f402b80190d762c7c01d89f702b62cc40ae8a9b0522317456b802b015601fc59a80ef075628fc1a38c9f00de087c2d2813f02fa2c4c66d800080ff0f5c1e382f50b0a18b403f877682bb03ec73f8b3482670e341c18b2502b62cc200ac05700762fa400a813101f605bc59a858507bd005608c809700ae00ec4fb86bb163e317456b801500322fa44de814b164a056c598813306fe2ce4595834f00aa16a46c440558c4a30246bb8b3501de015451f415b82521aec58f829100a2015c01d89f718ba2b5c0158be9137a0d4c5ce82f30b520c0430d8b35056a03bc517819b0152165a0a5c12906d2025c58f89bd070e0e3c1c6838116562cec59c8b310dee0a4c5ce85a50c1a18541978505135207ac12e82511626051c13d810d043e0634000414397d203dc4de8ce51ade27da09ecda3021d04e62b68964826b232446884c9119504ce1c187a0825f135c663412d89022622094c129025a340409485590aba1c0a096c12d025e09a4358412f8cf6098c3048d9104d604ca096c6b304ca04b433d8609025d04b609484ef0aea157436d4129825a04a435084290dad04ce34d84290da104be3658d910d8104b613686b3025300dc13486bc824f12e47114125891215c4001411d8a2e38b428d4037849a00da086c04f0c5d02ce13881ee80c30bac1768027038500de1e981750195009608680b307a615c401280610d2d00961e98025016605bc01b8e01045104361e9802501660f741f487bd074613aa059c4ef0166043408e842707ba) (q (ReplayFast.packedGroup 6 0xb62b8812f02462fa46a7800501da03e4016412f81ea017c094c5030009048e01d83e9055e09a43fc402d93a229a450a8abd005a048c09b8c7482171104085873c82430fd43bf40c9819209b409087d880d7047403581df19cd048613580c8806730a433d86091a0e00cc7454117856200ea081c19902790326064873a8203098c2b784ef0e0e1d6428f867d085a05dc0b482a481d7067c0e340338a3e00ca064c2690e3102fe10f80a711aa1d7c4188b97003d02ce26c883480db18f403640ad8146116c64440a585fe00ea04fc5210cd102062f4896e80f301e419a82bd06c9010e586803b031e2c2c1798c0d161d00ee01d803700861d4c13687d0808700ec2148042807700ec136826b0fa100ee056803b07a6096412084ef18521a042d0844f0a462ffc33e891f06de020435180bf0c6e3aec1cd4081813e10a4373403b815a00ec05280811d1a09a43d54081904e02b401d8e8d014900ee05680b3007606640068254807702b404080b90cf62f84277803b04c61f42040c0c9015a02e433d8be101020994136890d114239343bc4081816603240568eab08f602e433c8b990cf62f8400682550a02066424c8c2301022f4408b826504da0cfa040ceab0102099413040c98f5609a441340b3815a08d42778a7f0166209c3e8815704da090c01040b38cf62f8413487e704d61e7a056c8b704d21faa04ec4290e99020e5ed8ba71ad501ee4a7802080cb10a438f871705961c42031c78d1846216a00dc01b17d608cc721404788520082022c78114ed00be46b8269100900860178043119e1f5401088cb008a035c46440459056010c74688ce804300bc01080b1119d0086022888b11a2008412988cc8043008446484ef1056310c0cc84a304a9010e058802e8043234424484a30086008409a40438ac2149c32b8cee8043149c26980210a7e011c335402186de051c01785610a4e134c10f86d500c6184413a80430bfe00843b7865f008f1954097882a8043071401040438ac2149c269846d0c9e19646d7400f8a4e134c236800f038a3082017c7d504ca010c46588d110c602cc445401f90c620ac102802f0086232c2b8801e80871f5402388c90086233c13680a6808f234402188cf10c6157c01788b109da15d433c8b9900261b643ea882b1d4a0664087826504da045c44587350eae040c462404391a2010c4648863008e23343ea826d00ca147c2f58265111610842cf40658086232402388cd0ad600bc0f4404790c6159401788b109ca11bc291827d11721f5413287350191010e1e984f50ad61b32017c02f119e010c27d88d110c60f4c49e8e73119615240f780db008e1cd2022c2650fa900be0218013005e066443184ef1d4a20aa021c8c90086233c35380a68087010c03288ca808723244318def10550086611882a803f34e446488b109c2128c46785011cf619ec5f082190332126c6c2846b119a1484041401586fa043a006c02101ae098c35a80d7003e0054075800d0ade00840568479041a155405c867b035a2f8427783d302021c640908199092e012c69e821d0a8a11dc02284c500860d9c1b283a706fe0cac207809d0a1d01162b78019036e061c0f3807b06ce0d941bf840f0089048623c856f041a15541dd849f05920a9c0db819303ba084c0f38d790bde2d543458c4d073d0406133802081d7035c01082630535035e13280208117022c62e40ad8042007c13287f28043007c01080ad04da1fca056c02104d609b4701802104da09ac35a802104d602b423c8015017219ec5f080d71846066424f86850c12008400f826d059200342b780eb0fb213140db8193039e050412d869f067204046fe84cc81d7008413687e481af0084136826b0f8502b60568015017219ec5f0810f0332308c45186cf004215bc20d8219114a080c068858b0f8d02b600a80b90cf62f840878199184611e42b78427083a086436988a9040615541dc83bb0cca1f22010c015017219ec5f08021021e0664611833b00b7109c3a44021802a008400f819900b602b43b984790332127c34282c901d6035c38a811b84d21d5a075c7c904d2222a06bc41f0ade02e433d860917c230940908e5704b609bc0e78193005213140708c27118902b60cc8cfd0d6d016e21480ad0d5a02b402d80d70b3502b600a80b90cf62f8402d8c2509de1a042d080ad1d561aac4c58350815b00840cc805b015a035e23c80210332127c3428015059202e433d860904d21c642b784c5036e064c0e78c6704de1302056c429015a1c3c23c849f0592007c3b98e2b0d0a02e42b786791732079426281b703ce015a02dc4290e1a09a43a14021802a02e433d8be1184615bc23c80210252086410180d70342087402d84c50e95035e01084790252005405c867b17c2308c3a580b90cf62f84611856f035a086410e85450406016c26281b71d26064c3a781cf1be21d42010c015017219ec5f08c230432087410180210e96016c23c849f0592007c006833d0ade13142aa81b70326050434f83390ea213345d0842d04de105464a81da8043005405c867b17c2308c00f821d0432151400684790d0216840d684ef092e00842ea874f0ea2247c29183931bd61422010c015017219ec5f08c230e95007e00a8479027a00846db801f0492011e133859e803f02e433d8be103320924611888b084e) (ReplayFast.packedGroup 6 0x4c0cc80430862340433d8be1008e0f743c6885e808f1e3442e4043802610c40cc8d04802b15c412784ef06422cd2009ce770029002e1e9800b0026010c13587e48087002c00980258e4a10a43ff40138016004613682690b35002e00981750022009425380470192002c21484ef0ff630a433c8b990d021684021404789de30a433c8b990d02168420f87210087378c3cc891e804b09a4009c0470022004c00680210852041a008c04700d201d4008803b04d6004c277802518521a042d08253077e035c45e4025802613bc61486810b4222fc20b80d711dd0046023826b0026010c1c98025001a13bc0088c290d0216846d6853e8087011c034807504d6004c06b806509de30a433c8b990086378c6dc8059084e24fa03ac07504d61f8203ac04704a609ac009800d0fbd01a608c826d001609ac03d4065885a0d2a005c4ef185219e45cc800b002609ac13187210ab21b742a8870c8017011c0058d1f0586264c1d180690afa0fdc1058e1704ce01d42168409081a010c07180ed1962040a005c0470ae201946a582c9001a140424d81890a9e1524723847d01a20384082824901fe09bc123800b0112015a032c047089e0ffc2778c290cf218fc2b88025001a1c6c280852f01ee1974078805901f603fc2c38064820f1d8c129876081ff13bc614867917323ab207dc249000903c633e8b9516762df450d837901e21d0453840f7808e00342978199089e13bc133826b02de03b433e8b7d158604ec1bc805101fd03b62778c290cf62f8408f8542808f011c05bc0b7001e030c214871c8187003c3fc4047816e003c13480470ebd02f600782d0816f09ac2b8826d000502d600788308153003c47640918332005e1368532801f003c134801680db01b41cd4017801e0b7c746801680f301e40ec8109005101ce38984c4802f0f4c07680c3017a0244007848904ca01cc67d81ed002e266c05b4073801e099407680bd012213bc67e8017143e07641078487032e03bc28f8193035e0324095841f0e61005e039800f0152005c10886030776011419c854119721b940eb8c95045a02d46f9851881df07644cd40ed84da003a061c269001d02f627780b90cf61ccc007826d0d02168428a85f6816f032420f8726816b152404a40a9817201cc34085a109de00a403b860301330ce435783630a9e0e4c7258d4080e736d43014045802e0ce40a6810b073e01cc04c400f824a0abc05c8679173219ec0d6865509de087c007846f1a0637dc2ac85231bfe279436e8e05085a051c0c1832b0a8e0ec420280a6801f04941578249008a37dc0078667015202b60e2800081530494022860704c62e9c24482251bee02e433c8b990d0216842778e950d1a04b428f84c715ea03240898d43164a05fc21c836f00a21652022c489024a069c05c867b0caa13bc2b8848f15ae11ac27e8263008a00045d384b90a2e1ccc4088d3f0f9d011609282af091215c427781a715ae13f42b78503017219ec32a848f08e211ac2488d950d02168410f81af008a02a456485e50c6202b428f8c490226266456840ad844a069c1f38ad50afa02d2054c0b90cf619546ca821f0365029e20880c8810f0994447407f87b600ea038cbc90351010e277867c805b1e54385401d8fae09b43024009802a39f400a802d0012125c0024009801215e4340862b002a066401685710076007402180ef166a2c742498c5d05e614040438b23097634846e28554808700540cc80431a8e119a021c57100120ff200ec03b06120b5402180ef01ee00744fb8c0d0ed9010e6848b34803b030c1f24009802a0664016803b016e03ec07780f7086215cc5f186810c5600740048393015a30341848b39147e2a6c4fb837902760f44054807e803b15cc340862b0cf62f840cc82ab092e0c2c1838a3f153627dc1b681370f1a0442004c0b701ee03bc00a80fb089e002401d80a70eda007462e8be906ce02f4144804300e22a6451e87291c6d01c6000804f01da0bcc1b68a951472088403840ed962e2a5c51d89b50ca23aa2053c0b701f6001400a802d18ba029c05e8012816f0054016857100762cd424b8c0d163a140459682f3164612dc05b40bd851a098c5fa406b88f601aa053c69f0dfd005605385350029029e05380c908360054135801e814f00b4087847b002a099c6a0851f09de029c1358735050a2342053c02d021e0054136826709de00ec1f4826b0fca219c10d4015805a029c05e810f1d5611ec6c28015130e0b0410a80ed04ca1c62076c095025a35040f0814d096102f601680a7017a03b438c84ef0af219ec304847b021e025409681cf020e10a43df87ff1d161f22083c7250e1600cc38640ed8fe602f601680a708f6261c0878eab1b0a005416080bd0192106c064841f023502f604a812d1a82076425a8029029a131405e8540814f03b40538013085209a438540a7807603b405384ef07d2004c134826308521c94361870c81db004c07682690f7d03b601280a7002603b413487fe81db13bc361826904c61f22053c01304d211d2016c03b00be00b401082b107d2379405384e9002602442b984270cf6218446086551a9222f41338033111102fe064841b0041017e016803b00be02fc305405f8026008447683e904ce223c6d38577085a147c20d80c9020e1a4a016c57100be15c401680fd0251)))) (q (q (ReplayFast.packedGroup 6 0x2b4c007819f0a86147c50f80330006009400484f9037e38bc0de802b0476387a007c00f000600dc5998025001213ec27c852711d1003e0018025001213e40038ad3001b14bc0e28001024e142c0c881b480132cc40188007800600944bd8003004a002459884fb1b16003400381511996337c2b6801d165e110c01e800f00e10076001802507f62cb40048b31003a0f2c18e8b20803b00dc00e4007800600940048b3109f600d46c38001147a0e7400683fb165a00f40d48187031601245978c7302b22c841e78007099e14ba024caf3000228f40a283cd000e14bc28281810d8e17cc1008c090e520372003c02f1666145c0d880070a46220201ac0030ada00f403881a9030a34da004c003004a13442c1802501b200346658d87147a000400180250a722ccc1fd86e3165a2c842548008801b000c01283fb12f600345988139006a361c0e48000806b0034598803183962b4a006c003006e009427d803115a600341c2403380960002006c03115a602b40018037004a0fec596897b04ca16042a5856d001a06fc01181c1161e009c51e809705f60bbc0dc4031806e000c01284fb19f6362c1ce803300520614000804f030e2bcc0bd81a704ca0fec5968a8306460c7458d8b2105220124018805500de17cc31181d11aee2c3c5978283050e343411d403180062a0c012804907f62cb40188035137227d407380f3147a2a641e785c705d202145878b2f06f62f0c5994049815e02ac51e80e713e900ce0298024805704840014025800600ac00180250ad61602012c02500660004024804b838a2b4a024c02501160bb2019c003097a04e4030402596422cb4019802516361aec01b8b311636022475e84ff1666013424b81c50002065406686e10fca148c3f04047806e1f92022c0b10005008601b8020808710a43964023838206fc049802301c9002e2fe80a680130f3c01740038012000c136800a802f005c2408c9b0a36147c0e784da806f09ac01b800280830bc41cd403b85f200ea019c2fd0075009617a803a803f0b5c01d401b89e200ea00bc3390191004e19a80c8801f102c064400d99e607f4020400984d6000e0068429001209a4001400d801a09a4010400380061c8a006c0030ff9002e00187e28013000c3b24005813e0202001c00904da00242b88003001209ac2778571001e00146ec867b17c2002c12a819901820034127800100261ed40d887a4801f003c05b400384d6000a007c00d0016001412a800f001206642778c3f1cba1b8410084ad0f861f9462187a8801f002c002803d04a90036133800980120014132800f0a660664006801709de376433d8be11846016c3a34017800a0d740048265001e003429981991a0219ec5f08c23043a031c3b5400f8016003c23d8009000a09a404a80be801f003c1348008801f005c0078021013a02e4010867b17c200340078e4d0ebd005e1328008801b00340048269016900360048269001611ec002800d105210ac39340158f1a308c02e40138f1a308c3dc4009801e00243d980090016129c002847b001b02543014009804a002427780051bb219ec5f0800d002614c400782630f963934061401389de003c62182630f9500362538025001213bc0028dd90d02196433d8be1001611ec12a8095033203246218ea50432151400682630f99003627780b31b7235740a3843700a209d43078066801300142b880030016129c2928718800b00140068012800b0f4c002800f0012017c00685710afa000a006c26504d2005c0058707000a003c004805f090200344c4871300f20232006c0050012003c447800d0a3e2ffc054400d8016120400685168013001400a80c5000a002400a8203017219ec5f08269016a024410c40158012154c27780050016120400a826900361444054401b802a005e136800501790056002800b0012083410784810ae21cbc001833904d61c62009c005018900260028009018a004c0058009090215bc2aa80b90cf22e64002800f0ae20f4c19b80150a3e203c00b8d42802b120428b8eaf19aa0ef405d80150105005e00983d3089e001400782f10012203c5ff8147068e02e434085a109de003c35c88030a7e10ec036401584c6000a009c3d300160024002800f0ae2000c2818101101d002600583d3002600240678707090215bc2aa80b90d02168427780050ae2005428182a301a609b405e8265008a053403b8098802b003c38384810ade005413682d0802b03bc0394013800a003c1348694801b07b400b40098902104c044809303ae15a2002c00d07a600241348013000a00f461f40058016004c2408015007613cc00480050332397428f84b50036098c21885750cf61a045f085a11a22018c3d6401b8902012c1318ca70d221e5c10b8554800b05d40058c8500920014134801b1c4e0b341ab80fd08d1001601d84f30009002600a800900760fa400f40098026005401d84f30ae2093c0028497001200f45f48bbb10560d9c2138828802b15c427b83d30066005412784ef07ee2cd200ac269001612040098db709ee023c68983d3006600540248eab187e0694035875b00850056131801480670f4c005848109ee01240478db700263aac0198265187e06943ad811d008735ec0b540338016010c75c84ef008e01641ee8033103501660198818808f20841ee88228087) (q (ReplayFast.packedGroup 5 0x1e2148020800b012c06d4001800201cc1e94001804600041938070800300c41e980090002025462e40018012001404680011cde024c01b80a7014500060038009002600ec0528001162e31c4230400180e2002404681c5003a0002009cad5007602945678bed159900261e980710096002421684608013001401e8005004e132401b4005811a008c002808719fa01c4193832307a600fc2a68549001201d470082c506ce03a4079814f06be07c40ac8389032e39143448013005100261e9844f004601c4193800706460c740258087007207d423481d308c202846c7807d001203a401a4009800e008c0028001004e00244ca822705ee01040338636801300140008031004e075403d80090102067c0a9407d811615fa033c10d04e6019a01cc09b007213ac03e408780e2008c193831d06460f4c025800703e611a423080e9085a0994018802700ba00d404384c900f500d65888b0d13622c2c1178a36804700c41e9807109fe027c0484005806200d40468027037e33cc6c380a70a16008c50f826500e202a40028b3715aa025c58840a9804e2c9c5678b0d012f150c0cf808100962fa2002c027012e150c0548acb033e00145f440a98a4e01ea04bcb150156290201ac08d00620452013c027006301bc01f4027806201c401a80a903fa025c04681bf004e00640ff804704ca0bbc0118bbb000e14ec5938b1514822cdc055c3cf011102a601a808d038100d600081b1011a00d2002c04b0009029e0df81c1004e12aa051c01f1645027e0508071007e1ec462e8cae813310a404140598012016204ac0950146026204ec3a708d1026623483d2812b05cc1e94037806e1f7a043c037010d024e01b87d680071b3400140918196000a047c0d5000502363bf8002811700dc1824089806e0bea042c0370b35020e01b8e28810300dc447407b806e21aa03cc03710cd01de01b8e1480eb3694001407387f2000a038c585000501be2b5800280db00dc39c406b806e23aa034c0370ec1019e01b886080cb00dc45e4063806e22ea030c0370ebd017e01b870e80bb00dc141405b806e20ca02cc0371071015601b88e880a713d4001405189f2000a027c0370f75013601b8868809713ec00140498af6000a01fc581000500f601b87dc806b00dc4374033806e23b2018c03711e500ae01b8890804b00dc3e1401d80062ed4044803f05a6070427a86a4801b00dc006400f806e2052006c4290e4d002601b8e0a800f000c01b8025001213ec0038ad3001a003c0cf88ec801f00dc41c800d8006009400484f9000e2b4c00e800f001a2cca00ec003006e009400484fb000e0e14569400f800e) (ReplayFast.packedGroup 4 0x16002826d00420014004821f08520214132808303dd00260108429000f01140364005800e011c0028045009d00160f7821f04ce01e2001c131004209b4006400187a6000400280110012066413682650006155c037854b00e6011402e800f002a17ec5cc858d1b3e10b4017802701be10d4005400f808a01dc13680988003002400181a70a9201cc0008498800b002402283d300e6000c0378549001e008402c805b09ba00641338043000a17b200cc265034d002600c8008803701cc2324009803e008c0088045001201340f7805480130084004801b09ba2edc21380648047002400f8021008a137403d842904ce01a200cc4e700130114004801900b2099409840198012003e1e9800300de0114008800f03de016a004c03100520f4c001806f00e600440228009010201ec044819f01d611b421f8adc80130994133802907a6129c1338021000601bc03980450026008c700809d00ae00640df8009018e27ac0e289e680130114004802d158d00c60148045006201741328267000d00c656d803104da008400480c7004627ea018cadb033e00f2014c3d300e60004047401f80de000c1e940118022011a002c0050dfa01fc00f8b7480031df400040279b960002011c0f5000100760248000800f001c02f401381f20002004c19f00c1))) (q (ReplayFast.packedGroup 2 0x13440cf84910cb61804005819f00421a3c10e80c704da001a005c00900021344001819f0922196c300820700420874063802504ce017a004c033000a01540098003008a0134102856500120004268801d07a6006c234842d07262f4c035803d009a1594132826d010200ac030841f002d002603184270041) (q (ReplayFast.packedGroup 1 0xc0008053000a0032001c001001200840028003022e0144005800d84da00da005c00100120084001811700a20014003c42900d1000e00180090002) (ReplayFast.packedGroup 0 0x30002014c0028021000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20478 : (runProg 6 (evenMask 217) (s20478,get4 s20478 0) p20478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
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
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h56 h64 h68 h76 h84 h90 h94 h106 h107 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s20478 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5278 u22 22) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1175 71),Z7148,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u46 Z2299 46),Z3570⟩,⟨⟨(R u7 Z315 7),(R Z5477 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1591,Z7342,Z1591,Z1591⟩,(R u121 Z2544 121),Z3862⟩,⟨⟨Z599,(R Z5664 u106 106),Z599,Z599⟩,⟨Z1830,Z7678,Z1830,Z1830⟩,(R (R Z2717 u84 84) u120 120),(R Z4595 u107 107)⟩,⟨⟨(R u1 Z823 1),Z6886,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2010 71),Z7835,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3120 u122 122) u128 128),Z5006⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5330 u90 90) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1358,Z7183,Z1358,Z1358⟩,(R u62 (R u46 Z2360 46) 62),Z3642⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z5531 u127 127),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u65 Z1700 65),Z7456,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2612 u118 118) u122 122),(R Z4071 u32 32)⟩,⟨⟨(R u46 Z659 46),Z5696,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u68 Z1859 68),(R Z7749 u28 28),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u56 Z2826 56),(R Z4933 u22 22)⟩,⟨⟨Z897,Z6916,Z897,Z897⟩,Z2061,Z3335,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5355 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1390,(R Z7256 u28 28),Z1390,Z1390⟩,Z2431,Z3725⟩,⟨⟨Z436,(R (R Z5607 u32 32) u127 127),Z436,Z436⟩,⟨Z1744,Z7487,Z1744,Z1744⟩,Z2652,(R (R Z4263 u32 32) u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R Z5753 u106 106) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1920,Z7778,Z1920,Z1920⟩,(R u57 Z2939 57),Z4960⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z7012,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2145,Z3417,(R Z5218 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5432 u32 32),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1499 u125 125),Z7283,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2501 u110 110) u128 128),Z3787⟩,⟨⟨(R u76 Z522 76),(R Z5633 u32 32),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1791,(R Z7588 u28 28),Z1791,Z1791⟩,(R u20 Z2676 20),(R Z4464 u32 32)⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z5784 u106 106),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R Z1972 u110 110),Z7811,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z3029 57),(R Z4986 u32 32)⟩,⟨⟨Z1067,Z7075,Z1067,Z1067⟩,Z2248,Z3473,(R (R Z5243 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5291 u22 22) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u57 Z1244 57),Z7157,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2332,Z3591⟩,⟨⟨(R u71 Z321 71),(R Z5510 u32 32),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1604 u127 127),Z7378,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2560,Z3868⟩,⟨⟨Z632,(R Z5668 u106 106),Z632,Z632⟩,⟨(R Z1843 u4 4),Z7684,(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4921 u22 22) u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z6891 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),Z7844,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5012 u106 106) u107 107)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5341 u32 32) u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1369,Z7197,Z1369,Z1369⟩,(R u62 (R u46 Z2367 46) 62),Z3651⟩,⟨⟨(R u1 Z389 1),(R Z5543 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1706,Z7465,Z1706,Z1706⟩,Z2623,Z4103⟩,⟨⟨Z680,(R Z5709 u106 106),Z680,Z680⟩,⟨(R u68 Z1864 68),(R Z7754 u28 28),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2836,(R Z4941 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6942,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2074,Z3375,(R (R (R Z5195 u22 22) u32 32) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u76 Z1426 76),Z7261,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2451 u127 127),Z3750⟩,⟨⟨Z460,(R (R Z5611 u32 32) u106 106),Z460,Z460⟩,⟨Z1757,(R Z7502 u28 28),Z1757,Z1757⟩,Z2660,(R Z4320 u32 32)⟩,⟨⟨(R u71 Z733 71),(R (R Z5759 u106 106) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1925,Z7785,Z1925,Z1925⟩,(R u121 Z2955 121),(R Z4969 u106 106)⟩,⟨⟨(R u24 (R u20 Z977 20) 24),Z7021,(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,(R u46 Z2154 46),Z3427,(R (R Z5225 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5437 u32 32),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z7288,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R (R Z2506 u110 110) u128 128),Z3826⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z5638 u32 32),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R Z1814 u67 67),(R Z7592 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2680,(R Z4520 u107 107)⟩,⟨⟨(R u76 Z790 76),(R (R Z5806 u107 107) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1977,Z7821,Z1977,Z1977⟩,(R u57 Z3033 57),Z4991⟩,⟨⟨Z1074,(R Z7097 u28 28),Z1074,Z1074⟩,Z2256,Z3503,(R (R Z5249 u22 22) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5309 u22 22) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1277 121),Z7165,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2342 u110 110) u125 125),Z3611⟩,⟨⟨(R u71 Z326 71),(R Z5515 u32 32),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u1 Z1663 1),Z7393,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2586 u54 54) u58 58),Z3882⟩,⟨⟨Z647,(R Z5676 u107 107),Z647,Z647⟩,⟨Z1847,(R Z7737 u28 28),Z1847,Z1847⟩,Z2761,(R Z4925 u22 22)⟩,⟨⟨(R u65 Z853 65),Z6895,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2023 71),Z7849,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3318,(R Z5016 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5346 u32 32) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1378,(R Z7217 u28 28),Z1378,Z1378⟩,Z2404,Z3663⟩,⟨⟨(R u65 Z418 65),(R (R Z5588 u32 32) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1726,Z7471,Z1726,Z1726⟩,Z2640,(R (R Z4191 u22 22) u90 90)⟩,⟨⟨(R Z700 u110 110),(R Z5713 u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1899,(R Z7761 u28 28),Z1899,Z1899⟩,(R (R Z2873 u120 120) u127 127),(R Z4947 u90 90)⟩,⟨⟨(R u20 Z926 20),(R Z6992 u28 28),(R u20 Z926 20),(R u20 Z926 20)⟩,Z2083,Z3384,(R (R Z5201 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5378 u90 90) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1447,Z7267,Z1447,Z1447⟩,Z2459,Z3763⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5616 u32 32) u106 106) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1762 u106 106),(R Z7525 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2666,(R Z4383 u106 106)⟩,⟨⟨(R u71 Z742 71),(R (R Z5767 u106 106) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u46 Z1935 46),Z7792,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z2962 121),(R Z4978 u127 127)⟩,⟨⟨(R (R Z1044 u22 22) u23 23),Z7032,(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,Z2207,Z3443,(R (R Z5235 u22 22) u32 32)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),(R Z5444 u106 106),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1566,Z7292,Z1566,Z1566⟩,(R u57 Z2516 57),Z3830⟩,⟨⟨(R u76 Z582 76),(R Z5645 u32 32),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1818,(R Z7596 u28 28),Z1818,Z1818⟩,(R u56 (R u20 Z2685 20) 56),(R Z4565 u106 106)⟩,⟨⟨(R u76 Z801 76),Z5855,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u7 Z1987 7),Z7825,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3071,Z4996⟩,⟨⟨(R u94 Z1110 94),(R Z7129 u28 28),(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R Z2267 u12 12),Z3519,(R Z5262 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5317 u90 90) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7171,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u62 (R u46 Z2351 46) 62),Z3633⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5522 u106 106),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u65 Z1692 65),(R Z7448 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2607 u118 118) u122 122),(R Z4060 u90 90)⟩,⟨⟨Z652,Z5683,Z652,Z652⟩,⟨Z1852,(R Z7742 u28 28),Z1852,Z1852⟩,(R (R Z2769 u118 118) u125 125),(R Z4929 u22 22)⟩,⟨⟨Z864,Z6899,Z864,Z864⟩,(R u56 Z2044 56),Z3323,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5351 u32 32) u90 90) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1385,(R Z7249 u28 28),Z1385,Z1385⟩,Z2417,Z3690⟩,⟨⟨(R u65 Z427 65),(R (R Z5598 u32 32) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1737,Z7480,Z1737,Z1737⟩,Z2646,(R Z4229 u22 22)⟩,⟨⟨(R u7 Z713 7),(R Z5721 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1905,(R Z7766 u28 28),Z1905,Z1905⟩,(R u56 (R u24 Z2885 24) 56),(R Z4953 u32 32)⟩,⟨⟨Z961,(R Z6996 u28 28),Z961,Z961⟩,(R u121 Z2126 121),Z3390,(R Z5208 u22 22)⟩⟩,⟨⟨⟨Z194,(R Z5418 u32 32),Z194,Z194⟩,⟨(R (R Z1470 u30 30) u61 61),Z7274,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2472,Z3780⟩,⟨⟨(R Z515 u12 12),(R (R Z5623 u32 32) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1787,(R Z7530 u28 28),Z1787,Z1787⟩,(R u56 Z2671 56),(R (R Z4432 u32 32) u106 106)⟩,⟨⟨(R u71 Z749 71),(R Z5777 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1954,Z7801,Z1954,Z1954⟩,(R u57 Z3019 57),(R (R Z4982 u32 32) u107 107)⟩,⟨⟨Z1056,Z7052,Z1056,Z1056⟩,Z2243,Z3469,(R (R Z5239 u22 22) u32 32)⟩⟩,⟨⟨⟨Z293,(R (R Z5464 u106 106) u107 107),Z293,Z293⟩,⟨(R (R Z1578 u23 23) u32 32),Z7306,(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,(R u121 Z2535 121),Z3858⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z5653 u106 106),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1823,Z7668,Z1823,Z1823⟩,Z2700,(R Z4573 u106 106)⟩,⟨⟨Z808,(R Z5868 u127 127),Z808,Z808⟩,⟨(R u7 Z1995 7),Z7830,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z5001 u127 127)⟩,⟨⟨(R u71 Z1169 71),Z7140,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u76 Z2287 76),Z3525,(R (R Z5271 u22 22) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5279 u22 22) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1235,Z7153,Z1235,Z1235⟩,(R u46 Z2304 46),Z3572⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R (R Z5480 u107 107) u127 127),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R Z1601 u127 127),(R Z7357 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u121 Z2547 121),Z3863⟩,⟨⟨Z609,(R Z5665 u106 106),Z609,Z609⟩,⟨Z1832,Z7680,Z1832,Z1832⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R u1 Z828 1),Z6887,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u71 Z2012 71),Z7836,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z3121 u122 122),Z5007⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5331 u90 90) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1363 u28 28),Z7186,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u62 (R u46 Z2362 46) 62),Z3644⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z5532 u106 106),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u65 Z1701 65),Z7459,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2613,Z4073⟩,⟨⟨Z663,Z5700,Z663,Z663⟩,⟨(R u68 Z1860 68),(R Z7750 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u56 Z2827 56),(R Z4935 u22 22)⟩,⟨⟨Z909,Z6928,Z909,Z909⟩,Z2067,Z3341,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5362 u90 90) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1391,Z7257,Z1391,Z1391⟩,(R (R Z2448 u107 107) u127 127),Z3726⟩,⟨⟨Z440,(R (R (R Z5608 u32 32) u106 106) u107 107),Z440,Z440⟩,⟨Z1750,Z7488,Z1750,Z1750⟩,Z2656,(R (R Z4264 u32 32) u90 90)⟩,⟨⟨(R u7 Z722 7),(R (R Z5754 u106 106) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1922,Z7779,Z1922,Z1922⟩,(R u57 Z2941 57),(R Z4966 u32 32)⟩,⟨⟨(R Z969 u67 67),Z7017,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u46 Z2147 46),Z3422,(R (R Z5222 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5433 u32 32) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z7284,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R Z2502 u110 110),Z3789⟩,⟨⟨(R u76 Z525 76),(R Z5634 u32 32),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1794,(R Z7589 u28 28),Z1794,Z1794⟩,(R u56 Z2677 56),(R (R Z4468 u32 32) u127 127)⟩,⟨⟨(R (R Z782 u8 8) u32 32),(R (R Z5785 u106 106) u127 127),(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7812,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z3030 57),(R Z4987 u32 32)⟩,⟨⟨Z1070,Z7077,Z1070,Z1070⟩,Z2250,Z3475,(R (R Z5245 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5292 u22 22),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u57 Z1248 57),Z7158,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2334,Z3596⟩,⟨⟨(R u71 Z322 71),(R (R Z5511 u32 32) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1605 u127 127),Z7381,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2576,Z3875⟩,⟨⟨Z638,(R Z5670 u106 106),Z638,Z638⟩,⟨(R Z1844 u4 4),(R Z7733 u28 28),(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R (R Z2741 u54 54) u61 61),(R Z4922 u22 22)⟩,⟨⟨(R u65 Z847 65),Z6892,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2019 71),Z7845,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3233 u61 61) u64 64),(R Z5013 u106 106)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5342 u32 32) u90 90) u106 106),Z35,Z35⟩,⟨Z1372,Z7200,Z1372,Z1372⟩,(R u62 (R u46 Z2368 46) 62),Z3656⟩,⟨⟨(R u1 Z392 1),(R Z5547 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1712,Z7467,Z1712,Z1712⟩,Z2632,Z4108⟩,⟨⟨(R u94 Z684 94),(R Z5710 u106 106),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1871,(R Z7757 u28 28),Z1871,Z1871⟩,Z2863,(R (R Z4942 u90 90) u106 106)⟩,⟨⟨(R Z915 u90 90),Z6943,(R Z915 u90 90),(R Z915 u90 90)⟩,Z2078,Z3376,(R (R Z5196 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5374 u90 90) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u76 Z1430 76),Z7262,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R Z2452 u107 107) u127 127),Z3752⟩,⟨⟨(R Z461 u12 12),(R (R Z5612 u32 32) u106 106),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1759 u106 106),(R Z7522 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2661,(R Z4371 u32 32)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u46 Z1926 46),Z7787,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u121 Z2956 121),Z4971⟩,⟨⟨(R u24 (R u20 Z983 20) 24),Z7027,(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,Z2194,Z3428,(R Z5229 u22 22)⟩⟩,⟨⟨⟨Z247,(R Z5438 u32 32),Z247,Z247⟩,⟨(R u126 (R u94 Z1542 94) 126),Z7289,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,Z2507,Z3827⟩,⟨⟨(R u76 Z578 76),(R Z5639 u32 32),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7593 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u20 Z2681 20),Z4548⟩,⟨⟨(R u76 Z791 76),(R (R Z5810 u107 107) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u7 Z1981 7),Z7822,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3046 121),(R Z4992 u106 106)⟩,⟨⟨Z1075,Z7105,Z1075,Z1075⟩,Z2259,Z3509,(R Z5256 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5313 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1279 121),Z7166,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2344 u110 110) u125 125),Z3613⟩,⟨⟨(R u71 Z330 71),(R Z5516 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u1 Z1666 1),(R Z7413 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2590,Z3883⟩,⟨⟨Z649,(R Z5678 u107 107),Z649,Z649⟩,⟨(R u68 Z1848 68),(R Z7739 u28 28),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2764,(R Z4926 u22 22)⟩,⟨⟨(R u65 Z854 65),Z6896,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2030,Z7850,Z2030,Z2030⟩,Z3319,(R Z5017 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5347 u32 32) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1379,Z7233,Z1379,Z1379⟩,Z2407,Z3665⟩,⟨⟨(R u65 Z421 65),(R (R Z5589 u32 32) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1734,Z7472,Z1734,Z1734⟩,Z2643,(R (R Z4203 u22 22) u32 32)⟩,⟨⟨Z705,(R Z5715 u106 106),Z705,Z705⟩,⟨Z1900,(R Z7762 u28 28),Z1900,Z1900⟩,(R (R Z2875 u120 120) u127 127),(R Z4948 u90 90)⟩,⟨⟨(R Z943 u23 23),(R Z6993 u28 28),(R Z943 u23 23),(R Z943 u23 23)⟩,(R u57 Z2086 57),Z3385,(R (R Z5202 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R (R (R Z5381 u90 90) u106 106) u127 127),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1458,Z7270,Z1458,Z1458⟩,Z2461,Z3775⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5617 u32 32) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1764 u106 106),(R Z7526 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u56 Z2667 56),(R Z4384 u106 106)⟩,⟨⟨(R u71 Z745 71),(R Z5772 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1937,Z7793,Z1937,Z1937⟩,(R u121 Z2963 121),(R Z4979 u32 32)⟩,⟨⟨(R (R Z1046 u22 22) u23 23),Z7044,(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,Z2210,Z3445,(R (R Z5236 u22 22) u32 32)⟩⟩,⟨⟨⟨Z289,Z5446,Z289,Z289⟩,⟨Z1572,Z7298,Z1572,Z1572⟩,(R u57 Z2518 57),Z3833⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R Z5646 u32 32) u127 127),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1819,(R Z7647 u28 28),Z1819,Z1819⟩,(R u20 Z2686 20),(R Z4567 u106 106)⟩,⟨⟨(R u76 Z802 76),(R Z5856 u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u7 Z1990 7),Z7826,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3092 u58 58) u64 64),Z4997⟩,⟨⟨(R u94 Z1119 94),(R Z7130 u28 28),(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R Z2268 u12 12),Z3521,(R (R (R Z5268 u22 22) u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5318 u90 90) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7172,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u62 (R u46 Z2354 46) 62),Z3635⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z5523 u107 107),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u65 Z1694 65),(R Z7451 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2608 u118 118) u122 122),Z4067⟩,⟨⟨Z653,Z5685,Z653,Z653⟩,⟨(R u68 Z1853 68),(R Z7743 u28 28),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R Z2770 u118 118) u125 125),(R Z4930 u22 22)⟩,⟨⟨(R u20 Z868 20),Z6900,(R u20 Z868 20),(R u20 Z868 20)⟩,(R Z2052 u8 8),Z3324,(R Z5025 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5352 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1387,(R Z7250 u28 28),Z1387,Z1387⟩,Z2418,Z3691⟩,⟨⟨(R u65 Z428 65),(R Z5602 u32 32),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1738,Z7482,Z1738,Z1738⟩,Z2647,(R Z4232 u22 22)⟩,⟨⟨(R u7 Z714 7),(R (R Z5724 u107 107) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1911,(R Z7768 u28 28),Z1911,Z1911⟩,(R u56 (R u24 Z2888 24) 56),Z4954⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6997 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u121 Z2128 121),Z3412,(R (R Z5209 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5420,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7276,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2485,Z3783⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5624 u32 32) u107 107) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1788,Z7537,Z1788,Z1788⟩,(R u56 Z2672 56),(R (R Z4435 u32 32) u107 107)⟩,⟨⟨(R u71 Z751 71),(R (R Z5778 u106 106) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1957,Z7802,Z1957,Z1957⟩,(R u57 Z3020 57),(R Z4983 u32 32)⟩,⟨⟨Z1058,Z7064,Z1058,Z1058⟩,Z2244,Z3470,(R (R Z5240 u22 22) u32 32)⟩⟩,⟨⟨⟨Z294,(R Z5466 u106 106),Z294,Z294⟩,⟨(R Z1579 u23 23),(R Z7322 u28 28),(R Z1579 u23 23),(R Z1579 u23 23)⟩,(R u121 Z2538 121),Z3859⟩,⟨⟨(R u76 (R u68 Z590 68) 76),Z5656,(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1824,Z7671,Z1824,Z1824⟩,Z2706,(R Z4575 u106 106)⟩,⟨⟨Z811,(R Z5871 u127 127),Z811,Z811⟩,⟨(R u7 Z1996 7),Z7831,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3117,(R Z5002 u106 106)⟩,⟨⟨(R u71 Z1171 71),Z7143,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u76 Z2288 76),Z3563,(R (R Z5273 u22 22) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5280 u22 22) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1239 57),Z7154,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2306,Z3575⟩,⟨⟨(R u71 Z318 71),(R Z5502 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1602 u127 127),(R Z7360 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u121 Z2548 121),Z3864⟩,⟨⟨Z621,(R Z5666 u106 106),Z621,Z621⟩,⟨Z1835,Z7681,Z1835,Z1835⟩,Z2719,Z4668⟩,⟨⟨(R u65 Z840 65),Z6888,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2013 71),Z7838,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3123 u122 122) u128 128),Z5008⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5339 u90 90) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1365 u28 28),(R Z7192 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u62 (R u46 Z2364 46) 62),Z3645⟩,⟨⟨(R u71 Z369 71),Z5534,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1703 65),Z7463,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2619,(R Z4084 u106 106)⟩,⟨⟨(R u46 Z670 46),Z5703,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u68 Z1862 68),(R Z7752 u28 28),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u56 Z2828 56),(R (R Z4936 u22 22) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6930,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2069,Z3372,(R (R Z5193 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5363 u90 90) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1392,Z7258,Z1392,Z1392⟩,(R Z2449 u107 107),Z3729⟩,⟨⟨Z450,(R (R Z5609 u32 32) u106 106),Z450,Z450⟩,⟨Z1751,(R Z7491 u28 28),Z1751,Z1751⟩,Z2657,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R u7 Z723 7),(R (R Z5755 u106 106) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1923,Z7780,Z1923,Z1923⟩,(R u57 Z2946 57),Z4967⟩,⟨⟨(R u24 (R u20 Z971 20) 24),Z7018,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,(R u46 Z2149 46),Z3424,(R Z5223 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5434 u32 32) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7285,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R (R Z2503 u110 110) u128 128),Z3803⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z5636 u32 32),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1797,(R Z7590 u28 28),Z1797,Z1797⟩,(R u56 Z2678 56),Z4469⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u32 32),(R Z5800 u107 107),(R (R (R Z783 u8 8) u12 12) u32 32),(R (R (R Z783 u8 8) u12 12) u32 32)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7813,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z3031 57),(R Z4989 u32 32)⟩,⟨⟨Z1072,Z7078,Z1072,Z1072⟩,Z2253,Z3500,(R (R (R Z5246 u22 22) u32 32) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5297 u22 22) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1274 121),Z7162,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2336,Z3606⟩,⟨⟨(R u71 Z324 71),(R (R Z5512 u32 32) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1657 u88 88) u128 128),Z7382,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,(R (R Z2581 u54 54) u58 58),Z3880⟩,⟨⟨Z644,(R (R Z5671 u106 106) u127 127),Z644,Z644⟩,⟨Z1845,(R Z7734 u28 28),Z1845,Z1845⟩,(R (R Z2743 u54 54) u61 61),(R Z4923 u22 22)⟩,⟨⟨(R u65 Z849 65),Z6893,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),Z7847,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3234 u61 61) u64 64),(R Z5014 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5343 u32 32) u90 90) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1375,Z7201,Z1375,Z1375⟩,Z2401,Z3658⟩,⟨⟨(R u1 Z396 1),(R (R Z5550 u106 106) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1723,Z7469,Z1723,Z1723⟩,Z2634,(R Z4120 u127 127)⟩,⟨⟨(R u94 Z686 94),(R Z5711 u106 106),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1893,(R Z7759 u28 28),Z1893,Z1893⟩,Z2864,(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6945,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2079 u120 120),Z3380,(R (R Z5197 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5375 u90 90) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u76 Z1439 76),Z7263,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2453 u107 107) u127 127),Z3756⟩,⟨⟨(R Z462 u12 12),(R (R Z5613 u32 32) u106 106),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1760 u106 106),(R Z7523 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2663,(R Z4372 u32 32)⟩,⟨⟨(R u71 Z739 71),(R Z5762 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1928,Z7789,Z1928,Z1928⟩,(R u121 Z2957 121),Z4973⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z7028,(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,Z2196,Z3430,(R Z5230 u22 22)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R Z5441 u32 32),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7290,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u57 Z2509 57),Z3828⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z5642 u32 32) u127 127),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z7594 u28 28),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u56 Z2683 56),(R (R Z4553 u106 106) u107 107)⟩,⟨⟨(R u76 Z796 76),(R Z5812 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u7 Z1984 7),Z7823,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3048 121),(R Z4993 u107 107)⟩,⟨⟨(R u94 Z1107 94),Z7113,(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R Z2264 u12 12),Z3512,(R (R Z5257 u22 22) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5314 u32 32) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1280 121),Z7168,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2345 u110 110) u125 125),Z3620⟩,⟨⟨(R u71 Z331 71),(R Z5519 u32 32),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1672 1),(R Z7445 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2596,Z3886⟩,⟨⟨Z650,(R (R Z5679 u107 107) u127 127),Z650,Z650⟩,⟨Z1850,(R Z7740 u28 28),Z1850,Z1850⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4927 u22 22) u106 106)⟩,⟨⟨(R u65 Z856 65),Z6897,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u56 Z2036 56),Z7851,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3320,(R (R Z5020 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5348 u32 32) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1381,Z7237,Z1381,Z1381⟩,Z2413,Z3670⟩,⟨⟨(R u65 Z422 65),(R Z5592 u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1735,Z7473,Z1735,Z1735⟩,Z2644,(R (R Z4204 u22 22) u32 32)⟩,⟨⟨(R u7 Z707 7),(R (R Z5716 u106 106) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1902,(R Z7764 u28 28),Z1902,Z1902⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4951 u90 90) u127 127)⟩,⟨⟨Z954,(R Z6994 u28 28),Z954,Z954⟩,(R u57 Z2095 57),Z3386,(R (R Z5203 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R (R Z5383 u90 90) u107 107),(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1461,Z7271,Z1461,Z1461⟩,Z2463,Z3776⟩,⟨⟨Z493,(R (R Z5619 u32 32) u107 107),Z493,Z493⟩,⟨Z1765,(R Z7527 u28 28),Z1765,Z1765⟩,Z2668,(R (R Z4429 u32 32) u106 106)⟩,⟨⟨(R u71 Z746 71),(R (R Z5773 u106 106) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u46 Z1942 46),Z7798,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4980 u32 32)⟩,⟨⟨Z1051,Z7048,Z1051,Z1051⟩,Z2212,Z3446,(R (R (R Z5237 u22 22) u32 32) u106 106)⟩⟩,⟨⟨⟨Z291,Z5452,Z291,Z291⟩,⟨(R (R Z1574 u23 23) u32 32),Z7302,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,(R u57 Z2524 57),Z3835⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z5648 u32 32),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1820,(R Z7650 u28 28),Z1820,Z1820⟩,Z2694,(R Z4569 u106 106)⟩,⟨⟨(R u76 Z803 76),(R Z5859 u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1992 7),Z7828,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4998⟩,⟨⟨(R (R Z1125 u88 88) u118 118),(R Z7132 u28 28),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,Z2285,Z3522,(R (R Z5269 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5326 u90 90) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7173,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u62 (R u46 Z2356 46) 62),Z3637⟩,⟨⟨(R u71 Z362 71),Z5524,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1695 65),Z7453,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2610 u122 122),Z4068⟩,⟨⟨Z654,(R Z5686 u127 127),Z654,Z654⟩,⟨(R u68 Z1854 68),(R Z7744 u28 28),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2771 u125 125),(R Z4931 u22 22)⟩,⟨⟨Z873,Z6912,Z873,Z873⟩,Z2057,Z3325,(R (R Z5028 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5353 u90 90) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1388,(R Z7252 u28 28),Z1388,Z1388⟩,Z2423,Z3696⟩,⟨⟨(R u65 Z430 65),(R Z5603 u32 32),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1739,Z7484,Z1739,Z1739⟩,Z2649,(R Z4247 u22 22)⟩,⟨⟨(R u7 Z716 7),Z5730,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1914,Z7775,Z1914,Z1914⟩,(R u56 (R u24 Z2897 24) 56),Z4955⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6999 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R (R Z2131 u106 106) u107 107),Z3413,(R Z5210 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5421 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1487,Z7277,Z1487,Z1487⟩,Z2487,Z3784⟩,⟨⟨(R Z518 u12 12),(R Z5630 u32 32),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1789,Z7562,Z1789,Z1789⟩,(R u56 (R u20 Z2673 20) 56),(R Z4451 u32 32)⟩,⟨⟨Z758,(R Z5779 u106 106),Z758,Z758⟩,⟨Z1963,Z7808,Z1963,Z1963⟩,(R u57 Z3021 57),(R Z4984 u32 32)⟩,⟨⟨Z1060,Z7066,Z1060,Z1060⟩,Z2245,Z3471,(R (R Z5241 u22 22) u32 32)⟩⟩,⟨⟨⟨Z295,(R Z5467 u106 106),Z295,Z295⟩,⟨Z1585,Z7340,Z1585,Z1585⟩,(R u121 Z2541 121),Z3860⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z5661,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1826,Z7672,Z1826,Z1826⟩,(R (R Z2714 u84 84) u120 120),(R Z4576 u106 106)⟩,⟨⟨(R u1 Z814 1),Z6884,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1997 7),Z7832,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3118 u122 122) u128 128),Z5004⟩,⟨⟨(R u71 Z1172 71),Z7144,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2289 u106 106) u107 107),Z3564,(R (R Z5275 u22 22) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5285 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 Z1242 57),Z7156,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2310,Z3589⟩,⟨⟨(R u71 Z320 71),(R Z5505 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1603 u127 127),Z7372,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u121 Z2551 121),Z3866⟩,⟨⟨Z625,(R Z5667 u106 106),Z625,Z625⟩,⟨(R Z1842 u4 4),Z7683,(R Z1842 u4 4),(R Z1842 u4 4)⟩,Z2735,Z4704⟩,⟨⟨(R u65 Z843 65),Z6889,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),Z7843,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3231,(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5340 u32 32) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1367,Z7193,Z1367,Z1367⟩,(R u62 (R u46 Z2365 46) 62),Z3647⟩,⟨⟨Z387,(R (R Z5542 u106 106) u107 107),Z387,Z387⟩,⟨(R u65 Z1704 65),Z7464,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2620,(R Z4088 u107 107)⟩,⟨⟨Z679,(R Z5707 u127 127),Z679,Z679⟩,⟨(R u68 Z1863 68),(R Z7753 u28 28),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u56 Z2830 56),(R (R Z4939 u32 32) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6941,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2071,Z3373,(R (R Z5194 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5372 u90 90) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1393,Z7260,Z1393,Z1393⟩,(R (R Z2450 u107 107) u127 127),Z3732⟩,⟨⟨Z459,(R (R Z5610 u32 32) u106 106),Z459,Z459⟩,⟨Z1754,Z7499,Z1754,Z1754⟩,Z2658,(R Z4300 u90 90)⟩,⟨⟨(R u7 Z725 7),(R (R Z5757 u106 106) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1924,Z7781,Z1924,Z1924⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4968⟩,⟨⟨(R u20 Z974 20),Z7020,(R u20 Z974 20),(R u20 Z974 20)⟩,Z2151,Z3425,(R Z5224 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5436 u32 32),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7286,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R (R Z2504 u110 110) u128 128),Z3823⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R (R Z5637 u32 32) u127 127),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7591 u28 28),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u56 (R u20 Z2679 20) 56),(R Z4473 u106 106)⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u32 32),(R (R Z5801 u107 107) u127 127),(R (R (R Z784 u8 8) u12 12) u32 32),(R (R (R Z784 u8 8) u12 12) u32 32)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7818,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z3032 57),(R (R Z4990 u32 32) u127 127)⟩,⟨⟨Z1073,Z7093,Z1073,Z1073⟩,Z2254,Z3501,(R (R Z5248 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5302 u22 22) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1276 121),Z7163,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2339,Z3610⟩,⟨⟨(R u71 Z325 71),(R Z5514 u32 32),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1659,Z7388,Z1659,Z1659⟩,(R (R Z2582 u54 54) u58 58),Z3881⟩,⟨⟨Z646,(R Z5673 u107 107),Z646,Z646⟩,⟨Z1846,(R Z7736 u28 28),Z1846,Z1846⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4924 u22 22) u32 32)⟩,⟨⟨(R u65 Z851 65),Z6894,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2022 71),Z7848,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3317,(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5344 u32 32) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1376,(R Z7205 u28 28),Z1376,Z1376⟩,Z2402,Z3661⟩,⟨⟨(R u1 Z398 1),(R Z5587 u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1724,Z7470,Z1724,Z1724⟩,Z2635,(R (R Z4189 u22 22) u90 90)⟩,⟨⟨(R u94 Z695 94),(R Z5712 u106 106),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1894,(R Z7760 u28 28),Z1894,Z1894⟩,(R (R Z2872 u120 120) u127 127),(R Z4944 u90 90)⟩,⟨⟨Z917,(R Z6961 u28 28),Z917,Z917⟩,(R Z2081 u120 120),Z3382,(R (R (R Z5198 u22 22) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5377 u90 90) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7264,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2454,Z3757⟩,⟨⟨(R Z464 u12 12),(R (R Z5615 u32 32) u106 106),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1761,(R Z7524 u28 28),Z1761,Z1761⟩,Z2665,Z4380⟩,⟨⟨(R u71 Z740 71),(R Z5766 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1931,Z7791,Z1931,Z1931⟩,(R u121 Z2961 121),Z4975⟩,⟨⟨Z1023,Z7030,Z1023,Z1023⟩,Z2198,Z3441,(R Z5231 u22 22)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z5442 u32 32) u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1553,Z7291,Z1553,Z1553⟩,(R u57 Z2512 57),Z3829⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z5643 u32 32),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7595 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u56 (R u20 Z2684 20) 56),(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R u76 Z797 76),Z5853,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u7 Z1986 7),Z7824,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3059 121),Z4994⟩,⟨⟨Z1108,Z7116,Z1108,Z1108⟩,(R Z2266 u12 12),Z3515,(R (R Z5258 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5315 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1282 u90 90),Z7169,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R (R Z2346 u110 110) u125 125),Z3632⟩,⟨⟨(R u71 Z332 71),Z5521,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1689 65),(R Z7446 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2602,(R Z4056 u22 22)⟩,⟨⟨Z651,Z5682,Z651,Z651⟩,⟨(R u68 Z1851 68),(R Z7741 u28 28),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4928 u22 22) u107 107)⟩,⟨⟨Z859,Z6898,Z859,Z859⟩,(R u56 Z2042 56),Z3321,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5350 u32 32) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1384,(R Z7248 u28 28),Z1384,Z1384⟩,Z2415,Z3689⟩,⟨⟨(R u65 Z424 65),(R Z5596 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1736,Z7479,Z1736,Z1736⟩,Z2645,(R (R Z4216 u22 22) u106 106)⟩,⟨⟨(R u7 Z710 7),(R Z5719 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1903,(R Z7765 u28 28),Z1903,Z1903⟩,(R u56 Z2884 56),Z4952⟩,⟨⟨Z958,(R Z6995 u28 28),Z958,Z958⟩,(R u57 Z2097 57),Z3388,(R (R (R Z5207 u22 22) u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R (R Z5389 u90 90) u107 107) u127 127),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7273,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u46 Z2469 46),Z3778⟩,⟨⟨(R Z514 u12 12),(R (R Z5620 u32 32) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1773,(R Z7529 u28 28),Z1773,Z1773⟩,(R u20 Z2670 20),(R (R Z4431 u32 32) u106 106)⟩,⟨⟨(R u71 Z748 71),(R Z5775 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1951,Z7799,Z1951,Z1951⟩,Z3018,(R (R Z4981 u32 32) u106 106)⟩,⟨⟨Z1053,Z7051,Z1053,Z1053⟩,Z2242,Z3449,(R (R (R Z5238 u22 22) u32 32) u107 107)⟩⟩,⟨⟨⟨Z292,(R Z5454 u106 106),Z292,Z292⟩,⟨(R (R Z1577 u23 23) u32 32),Z7303,(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,(R u57 Z2525 57),Z3854⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R (R Z5652 u32 32) u127 127),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1821,Z7666,Z1821,Z1821⟩,Z2695,(R Z4571 u106 106)⟩,⟨⟨Z804,Z5864,Z804,Z804⟩,⟨(R u7 Z1993 7),Z7829,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z5000⟩,⟨⟨(R u71 Z1167 71),(R Z7135 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u76 Z2286 76),Z3524,(R (R Z5270 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5327 u32 32) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,Z7179,Z1341,Z1341⟩,(R u62 (R u46 Z2358 46) 62),Z3641⟩,⟨⟨(R u71 Z364 71),Z5530,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1698 65),Z7454,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2611 u118 118) u122 122),(R Z4069 u32 32)⟩,⟨⟨Z657,Z5691,Z657,Z657⟩,⟨(R u68 Z1857 68),(R Z7746 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2825,(R Z4932 u22 22)⟩,⟨⟨(R u20 Z879 20),Z6915,(R u20 Z879 20),(R u20 Z879 20)⟩,Z2058,Z3328,Z5030⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5354 u90 90) u107 107),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1389,(R Z7255 u28 28),Z1389,Z1389⟩,Z2429,Z3716⟩,⟨⟨(R u65 Z431 65),(R Z5604 u32 32),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1741,Z7485,Z1741,Z1741⟩,Z2651,(R Z4260 u90 90)⟩,⟨⟨(R u7 Z719 7),Z5743,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1919,Z7777,Z1919,Z1919⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z4956 u106 106)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7007,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u46 Z2141 46),Z3415,(R (R Z5212 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5422 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1490,Z7281,Z1490,Z1490⟩,Z2489,Z3786⟩,⟨⟨Z519,(R (R Z5631 u32 32) u127 127),Z519,Z519⟩,⟨Z1790,(R Z7568 u28 28),Z1790,Z1790⟩,(R u20 Z2675 20),(R Z4452 u32 32)⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u32 32),(R (R Z5782 u106 106) u127 127),(R (R (R Z779 u8 8) u12 12) u32 32),(R (R (R Z779 u8 8) u12 12) u32 32)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7810,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z3022 57),(R Z4985 u32 32)⟩,⟨⟨Z1062,Z7074,Z1062,Z1062⟩,Z2247,Z3472,(R (R Z5242 u22 22) u32 32)⟩⟩,⟨⟨⟨Z296,(R Z5474 u107 107),Z296,Z296⟩,⟨Z1590,Z7341,Z1590,Z1590⟩,(R u121 Z2542 121),Z3861⟩,⟨⟨(R u76 Z595 76),(R (R Z5663 u106 106) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1829,Z7676,Z1829,Z1829⟩,(R (R Z2715 u84 84) u120 120),(R Z4584 u106 106)⟩,⟨⟨(R u1 Z817 1),Z6885,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2007 71),Z7834,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3119 u122 122) u128 128),Z5005⟩,⟨⟨(R u71 Z1174 71),Z7145,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2295,Z3568,(R (R (R Z5276 u22 22) u106 106) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20478 ok20478)
