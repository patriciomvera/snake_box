import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s40146 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539313) (lf 7674638249566820237332) (lf 90117)) (node (lf 88859811120685952352403462) (lf 1116976278525526040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 123158994157640) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835916005) (lf 1130507971483648042) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1269899) (lf 126450682724363) (lf 828755801064947750) (lf 1269899)) (node (lf 8707709976289488437388) (lf 864791188308672564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 981897982089117834) (lf 15034122366) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007269) (lf 1130517869235929162) (lf 2007269) (lf 2007269))) (node (node (lf 3556941843) (lf 14631403531) (lf 8781695118660283990078) (lf 3556941843)) (node (lf 12416639155) (lf 954865387798216758) (lf 12416639155) (lf 12416639155)) (node (lf 14698569875) (lf 1103490769484300296) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 7453232278088559411208) (lf 3326217) (lf 3326217))) (node (node (lf 10805829787) (lf 900803493190074392) (lf 10805829787) (lf 10805829787)) (node (lf 864796144030826654) (lf 9150485882748046737466) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13134550210374361710628) (lf 137999044771866) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309887) (lf 7674539165976971395084) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335443) (lf 3408255) (lf 6272613645666841002010) (lf 1335443)) (node (lf 3288637449) (lf 7084369473998944649260) (lf 3288637449) (lf 3288637449)) (node (lf 1035941177416278210) (lf 119860190068808) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15906480301) (lf 1103492971191943216) (lf 15906480301) (lf 15906480301))) (node (node (lf 647215) (lf 100064887128118) (lf 999900283486847014) (lf 647215)) (node (lf 11745452199) (lf 102261695397940) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 1035953273251348580) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264484952) (lf 5460866824533992112136) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1302675) (lf 15034171531) (lf 1302675) (lf 1302675)) (node (lf 136351858475160) (lf 954873084379725878) (lf 136351858475160) (lf 136351858475160)) (node (lf 189121973256216) (lf 1130488178260787212) (lf 189121973256216) (lf 189121973256216)) (node (lf 3277083) (lf 8560081958509419560968) (lf 3277083) (lf 3277083))) (node (node (lf 106113677861009) (lf 819738702179123224) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557105825) (lf 123157785428026) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616135) (lf 1130514567882424352) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211591) (lf 6494001588452941152268) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 819749699509993516) (lf 828752502127362080) (lf 11074084997)) (node (lf 783720904639398026) (lf 1008911881190506540) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 57729259970569) (lf 14631469260) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407076245678) (lf 138002266783818) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473613) (lf 1035930175722176523) (lf 7010555475006696325162) (lf 3288473613)) (node (lf 401425) (lf 109959619084340) (lf 401425) (lf 401425)) (node (lf 16040714443) (lf 136354475212906) (lf 16040714443) (lf 16040714443)) (node (lf 2105581) (lf 7231790284410349322248) (lf 2105581) (lf 2105581))) (node (node (lf 12416393353) (lf 136354475212811) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029098) (lf 116560447225910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1576329145188204574) (lf 1130517865075179532) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3522857) (lf 7453376393276635529224) (lf 3522857) (lf 3522857))) (node (node (lf 11208532131) (lf 981890282084106264) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 116561924325440) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 1130512369127571492) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227993) (lf 7010456383720266088468) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4899086345) (lf 94566456066059) (lf 828759099465662500) (lf 4899086345)) (node (lf 130304007577771) (lf 116559776137260) (lf 130304007577771) (lf 130304007577771)) (node (lf 936859236700815496) (lf 1035953272311824484) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056437) (lf 1103496271069052996) (lf 2056437) (lf 2056437))) (node (node (lf 14027071633) (lf 1026926274868150279) (lf 1071953475720118320) (lf 14027071633)) (node (lf 12282388627) (lf 14630600756) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322191048) (lf 1130488177992351752) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3187075) (lf 6125057697579801018376) (lf 3187075) (lf 3187075))) (node (node (lf 270363) (lf 126453166358630) (lf 270363) (lf 270363)) (node (lf 69823216705583) (lf 1035927976967716918) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859683) (lf 1130517865612050452) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 7010429357724455305228) (lf 3506485) (lf 3506485))) (node (node (lf 3557072901) (lf 1026937273474383896) (lf 3557072901) (lf 3557072901)) (node (lf 125907571876035) (lf 119859653197888) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047274597) (lf 1103489671985922086) (lf 7047274597) (lf 7047274597)) (node (lf 3424615) (lf 6125057704176870785044) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 855785094202769428) (lf 548875)) (node (lf 127005875364007) (lf 837764092583641132) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027628456416746422278) (lf 1117004871196672072) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1117020816129425608) (lf 1130517867088445482) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9887652990688889487364) (lf 136348770959412) (lf 7231916401692590342182) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 119858981683252) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 125358553677924) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147495) (lf 134704133767248) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108257235077) (lf 126457528238091) (lf 8781560015069509140550) (lf 117108257235077)) (node (lf 135802102669479) (lf 837769593363054646) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 1103496267042521096) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326221) (lf 8560036922513145774088) (lf 3326221) (lf 3326221))) (node (node (lf 1302683) (lf 123155503284248) (lf 1302683) (lf 1302683)) (node (lf 175926223028272) (lf 119860996030522) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474425541) (lf 1103472079396962336) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408193) (lf 6125039685380314759180) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 774702701744422923) (lf 7305631313796454940698) (lf 1089541)) (node (lf 1333122667527847972) (lf 8412535047308448284716) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 57729259987013) (lf 123158724952136) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960527) (lf 134701986283568) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433745) (lf 864793387331960843) (lf 7674728331454972461094) (lf 1433745)) (node (lf 16040452263) (lf 116561117970484) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 126458467795046) (lf 5302214727) (lf 5302214727)) (node (lf 141303956185273) (lf 6124949611188743929864) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1253401) (lf 14630871146) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 900819988146356278) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066955) (lf 1103473177566429196) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178785) (lf 891813890416492552) (lf 3178785) (lf 3178785))) (node (node (lf 864779649745617040) (lf 918836588765986840) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7121298999747529801888) (lf 1035930175990972474) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 108203214782563847118798918) (lf 1130534359092019232) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 765688908372852748) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 900814492802809900) (lf 8560081971703559094304) (lf 13221601413)) (node (lf 1417261) (lf 864785694911365164) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 14228750442) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449747505) (lf 138003608961118) (lf 7449747505) (lf 7449747505))) (node (node (lf 5435957257) (lf 102263910383674) (lf 8781541985277836836906) (lf 5435957257)) (node (lf 105564995961004) (lf 125358016593972) (lf 105564995961004) (lf 105564995961004)) (node (lf 8781650092566125297862) (lf 1117018059967381604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941693) (lf 8781316786604770230280) (lf 1941693) (lf 1941693))) (node (node (lf 101715631349897) (lf 1035953267949748324) (lf 101715631349897) (lf 101715631349897)) (node (lf 9224227823600260169882) (lf 1026940574022533174) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321423) (lf 1130488178797658132) (lf 15101321423) (lf 15101321423)) (node (lf 3260715) (lf 936823495189987336) (lf 3260715) (lf 3260715))) (node (node (lf 11476983971) (lf 954873082366459928) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1035940077366984768) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 134701180977188) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211615) (lf 693635712381304852) (lf 3211615) (lf 3211615)))) (node (node (node (lf 110511187435657) (lf 102263909990452) (lf 7674638258362913259556) (lf 110511187435657)) (node (lf 130303739125901) (lf 1026940573351444524) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 1117019165116268646) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 1103509465208782916) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 105562445267008) (lf 104465953390654) (lf 1812111379)) (node (lf 169328347856932) (lf 126458870415412) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008921229322158224) (lf 1130493675550572552) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3318163) (lf 7010501413119470108680) (lf 3318163) (lf 3318163))) (node (node (lf 2214764557) (lf 9329164394) (lf 2214764557) (lf 2214764557)) (node (lf 96114251527134608856825886) (lf 1116992771602710582) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6778806307) (lf 1130491477735243802) (lf 6778806307) (lf 6778806307)) (node (lf 3424567) (lf 7674512144379207122956) (lf 3424567) (lf 3424567))) (node (node (lf 125905692565667) (lf 116558434123800) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747322053) (lf 123158188081216) (lf 117111747322053) (lf 117111747322053)) (node (lf 8121032807) (lf 1130514568285077542) (lf 8121032807) (lf 8121032807)) (node (lf 3391851) (lf 7674584206371291693076) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 1071957876316946452) (lf 77978150488493595035746308)) (node (lf 126456052433063) (lf 116559775694892) (lf 126456052433063) (lf 126456052433063)) (node (lf 12027736546106338197510) (lf 1026937276695609416) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355080077512) (lf 1130534359763107882) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 918813498284261508) (lf 837769595577647158) (lf 8191147093527231856678) (lf 918813498284261508)) (node (lf 7449468971) (lf 100062672109620) (lf 7449468971) (lf 7449468971)) (node (lf 114912724033677) (lf 136353669906538) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 1130534362313244752) (lf 7986798647) (lf 7986798647))) (node (node (lf 954846693886673028) (lf 14631469063) (lf 1044949469739286608) (lf 954846693886673028)) (node (lf 16577388711) (lf 954868686333149238) (lf 16577388711) (lf 16577388711)) (node (lf 1728711) (lf 1103503963624030216) (lf 1728711) (lf 1728711)) (node (lf 3260687) (lf 7305676339897124077576) (lf 3260687) (lf 3260687))) (node (node (lf 1826975) (lf 1116976278525083672) (lf 1826975) (lf 1826975)) (node (lf 106115691421857) (lf 1117009268303659066) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307766132901) (lf 1130496975696117792) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522881) (lf 7231844329804901122060) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 900803493189845003) (lf 6125057707475405668378) (lf 4630585349)) (node (lf 1400875) (lf 7379535393577343860780) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 1026930673317609544) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735087) (lf 1130531061630828592) (lf 8523735087) (lf 8523735087))) (node (node (lf 1695883) (lf 116560715268107) (lf 7674737338654227218470) (lf 1695883)) (node (lf 401455) (lf 1035933474257109044) (lf 401455) (lf 401455)) (node (lf 7449731143) (lf 14630764650) (lf 7449731143) (lf 7449731143)) (node (lf 1121531563521933496) (lf 8559919828922833928200) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 48930482233353) (lf 14630764555) (lf 48930482233353) (lf 48930482233353)) (node (lf 1414164371814629402) (lf 119860459126838) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1126021967331868874) (lf 1103478675124649996) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211559) (lf 1044936277747367944) (lf 3211559) (lf 3211559))) (node (node (lf 8265006124671624741008) (lf 8412553050711841521688) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933327044768) (lf 918844288031850560) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608643271) (lf 1130496975964553252) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293515) (lf 1044936278015803404) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7231862348606289805445) (lf 1026915279751708683) (lf 8781695102167609573408) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 900814491930394668) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035271) (lf 125358956970084) (lf 128107132035271) (lf 128107132035271)) (node (lf 202317119488048) (lf 138004682702958) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 9731940489) (lf 102263910547514) (lf 909828291610361904) (lf 9731940489)) (node (lf 105564995944592) (lf 125358553464884) (lf 105564995944592) (lf 105564995944592)) (node (lf 1513254010252492816) (lf 126452293779558) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1720444884563640382) (lf 6493947543058389352456) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10404224882845061103626) (lf 1117018061242564708) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105565801365676) (lf 119858982273078) (lf 105565801365676) (lf 105565801365676)) (node (lf 141302345490641) (lf 1130494775867523092) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391789) (lf 8781695088973470040072) (lf 3391789) (lf 3391789))) (node (node (lf 15235113123) (lf 9150485864056349065240) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 1026937276158738496) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 1130534359360454692) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 6272613642368306118676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109961364447364) (lf 13690634251) (lf 891813892295540772) (lf 109961364447364)) (node (lf 103915728511117) (lf 119858311184428) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175328513094792527882) (lf 126458468663398) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056419) (lf 1103496271203270726) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 112163608395783) (lf 936857586492899398) (lf 12013707411)) (node (lf 169328347742228) (lf 1035953265466703924) (lf 169328347742228) (lf 169328347742228)) (node (lf 1745107) (lf 1103478674856214536) (lf 1745107) (lf 1745107)) (node (lf 3482023) (lf 8560027915313891016712) (lf 3482023) (lf 3482023))) (node (node (lf 1279039888104259596) (lf 7379472332187444281368) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 106115691405487) (lf 1008911882130030650) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 1130500273828397082) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 8781316788803793485836) (lf 3391803) (lf 3391803))) (node (node (lf 1026915284114751620) (lf 119856969007128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571875973) (lf 1026926275271098432) (lf 125907571875973) (lf 125907571875973)) (node (lf 860261) (lf 137999850078246) (lf 860261) (lf 860261)) (node (lf 3285391) (lf 7231871355800711905300) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 8560199058696801173524) (lf 1597573)) (node (lf 7046750245) (lf 1035922479140732972) (lf 7046750245) (lf 7046750245)) (node (lf 13893181639) (lf 116561655349320) (lf 13893181639) (lf 13893181639)) (node (lf 1630363545428901930) (lf 1103489672657010736) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 253969) (lf 112162400288779) (lf 891813892429758502) (lf 253969)) (node (lf 11879702699) (lf 119859250151476) (lf 11879702699) (lf 11879702699)) (node (lf 1062963875027697804) (lf 126458871365734) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023655) (lf 138004682096728) (lf 2023655) (lf 2023655))) (node (node (lf 1253523) (lf 136353669906443) (lf 1253523) (lf 1253523)) (node (lf 136901614297241) (lf 8486367065097252634678) (lf 136901614297241) (lf 136901614297241)) (node (lf 2023623) (lf 1103512759717183496) (lf 2023623) (lf 2023623)) (node (lf 3195157) (lf 7305703361494888349704) (lf 3195157) (lf 3195157))) (node (node (lf 35736342700049) (lf 7379517368183718068248) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197744817) (lf 1035947773545726010) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074085041039229092) (lf 138001058627616) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227973) (lf 8560009903114404757516) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 123155503054855) (lf 855785094605422618) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 837764097147093036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 9150620998433449492552) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040902862) (lf 138001461477438) (lf 16040902862) (lf 16040902862))) (node (node (lf 927837191354318986) (lf 123157785034759) (lf 936839987864404006) (lf 927837191354318986)) (node (lf 401453) (lf 116561654906932) (lf 401453) (lf 401453)) (node (lf 14966989007) (lf 1117018066946818148) (lf 14966989007) (lf 14966989007)) (node (lf 2105595) (lf 6124985639985762959368) (lf 2105595) (lf 2105595))) (node (node (lf 10268876937) (lf 126458870415371) (lf 10268876937) (lf 10268876937)) (node (lf 105015911276715) (lf 119860995997750) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956382669815962) (lf 1130507969470382092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326247) (lf 8781505937789120135176) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 837753102030815256) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 8412616123096857378880) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 138001058660388) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244369) (lf 6051225691885624573972) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 94565113888779) (lf 8560036937906308562980) (lf 1122313)) (node (lf 1351104630041640972) (lf 112161729626156) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912455598217) (lf 14631403646) (lf 114912455598217) (lf 114912455598217)) (node (lf 811059) (lf 1130517868430622782) (lf 811059) (lf 811059))) (node (node (lf 10805715081) (lf 116561117970443) (lf 1071957878195994672) (lf 10805715081)) (node (lf 3557187603) (lf 14228111412) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 1130480481410842632) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018049) (lf 6125039683181291503624) (lf 17249018049) (lf 17249018049))) (node (node (lf 981886983751221386) (lf 126453166194790) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823350956087) (lf 123157517156406) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709957996704) (lf 138001058529300) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375413) (lf 6124985642184786214924) (lf 3375413) (lf 3375413))) (node (node (lf 55528894275619) (lf 123158993764376) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940559313576148996) (lf 116561118478400) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 134702523793446) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 7305631310497920057364) (lf 3457381) (lf 3457381)))) (node (node (node (lf 221195) (lf 15033524276) (lf 7674737337554715590692) (lf 221195)) (node (lf 8707709976289488486564) (lf 1026915281496997932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8043708269824413548682) (lf 125359359688804) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 1103509465343000646) (lf 1859763) (lf 1859763))) (node (node (lf 1728659) (lf 123158724673543) (lf 1044949475108126800) (lf 1728659)) (node (lf 1396180759832092722) (lf 136347495776308) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1794259) (lf 1103486371437723656) (lf 1794259) (lf 1794259)) (node (lf 3178761) (lf 828753600028393480) (lf 3178761) (lf 3178761))) (node (node (lf 6375612447) (lf 9150359763266782461976) (lf 6375612447) (lf 6375612447)) (node (lf 7084410014100092207262) (lf 918844287629197370) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1876069) (lf 1130511268944838682) (lf 1876069) (lf 1876069)) (node (lf 3162431) (lf 828747003226963980) (lf 3162431) (lf 3162431))) (node (node (lf 1368103) (lf 1026904285038542872) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 105561572851776) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032777) (lf 1130534359494672422) (lf 8121032777) (lf 8121032777)) (node (lf 3408241) (lf 8560054943508725055508) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 792714904183635988) (lf 155653)) (node (lf 100617059360931) (lf 83571340296216) (lf 100617059360931) (lf 100617059360931)) (node (lf 8412670172895966150788) (lf 1026932878649098312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608659657) (lf 1130511270018580522) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1400971) (lf 126453166161972) (lf 7305676356389798494246) (lf 1400971)) (node (lf 1433647) (lf 900819985864507444) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1035953272848695396) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007253) (lf 138002265997386) (lf 2007253) (lf 2007253))) (node (node (lf 3556974613) (lf 14631403659) (lf 7674737355146901635140) (lf 3556974613)) (node (lf 105015777091751) (lf 981886985562439734) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 1130512367248523272) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 7674593206973476683784) (lf 3178765) (lf 3178765))) (node (node (lf 1319071) (lf 112160387006488) (lf 1319071) (lf 1319071)) (node (lf 860289795624386718) (lf 900822188511789114) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603336999258325028) (lf 1130525562596212762) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3326271) (lf 693631314334793740) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1597587) (lf 3441023) (lf 828750302701420570) (lf 1597587)) (node (lf 7046832165) (lf 7379517379178834346028) (lf 7046832165) (lf 7046832165)) (node (lf 1646665) (lf 1117012567778066504) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 1130514568956166192) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 1116992772475125814) (lf 1044936279760633894) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 1116994970222805044) (lf 12819226795) (lf 12819226795)) (node (lf 5436465223) (lf 125358956167268) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161192) (lf 5682227753418909384712) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1499283) (lf 126458467762187) (lf 1499283) (lf 1499283)) (node (lf 1116998273120780440) (lf 981894682143948854) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1549304248486395928) (lf 1130491476795719692) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3326235) (lf 8781442887394336833544) (lf 3326235) (lf 3326235))) (node (node (lf 123705863905425) (lf 819738703521300504) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115288670369) (lf 1117015865373425722) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 1130517866417356832) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 828753600296828940) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 837764098019508268) (lf 6494001599448057430048) (lf 13221568645)) (node (lf 837765199746654346) (lf 8412580083304722071596) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 57730333810761) (lf 15034122444) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407076245678) (lf 134704134553680) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957261) (lf 1035930178205564986) (lf 792726998811541546) (lf 5435957261)) (node (lf 106114751783085) (lf 14228750388) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 15033417834) (lf 14966972615) (lf 14966972615)) (node (lf 2105533) (lf 7305577260705321746440) (lf 2105533) (lf 2105533))) (node (node (lf 88520954912905) (lf 136354475368568) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227824150620029082) (lf 1117009268035223606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1576329145188204574) (lf 1130525561656688652) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3162411) (lf 7674737322161552801800) (lf 3162411) (lf 3162411))) (node (node (lf 11476967587) (lf 8412580072309605793816) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 119860459208768) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 1130514568150859812) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277145) (lf 7231817312605183361044) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4899151881) (lf 94567329153068) (lf 7010555471708161441828) (lf 4899151881)) (node (lf 103915460059301) (lf 1117009267364134956) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560226109437932765320) (lf 125358016643172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2007267) (lf 134703328460868) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 1026926277485690944) (lf 8781695110963702595632) (lf 14027202705)) (node (lf 12550824099) (lf 136354072559668) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 1103469878763061256) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195139) (lf 6272631650169745866760) (lf 3195139) (lf 3195139))) (node (node (lf 1812111373) (lf 136347495776267) (lf 1812111373) (lf 1812111373)) (node (lf 69823216672815) (lf 1035927978309894198) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913040483) (lf 1103509461987557396) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 7231790286609372577804) (lf 3522869) (lf 3522869))) (node (node (lf 6778429477) (lf 1035944472729141272) (lf 6778429477) (lf 6778429477)) (node (lf 117111747289283) (lf 1117012567241195584) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121032807) (lf 1103490771497566246) (lf 8121032807) (lf 8121032807)) (node (lf 3457383) (lf 6493992585651732906004) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 909828289731313684) (lf 286739)) (node (lf 100067236438178) (lf 864785690750517292) (lf 100067236438178) (lf 100067236438178)) (node (lf 98531217785703672605851654) (lf 112163608838216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093924) (lf 138000118513706) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112711552868493) (lf 8456142859) (lf 7305703377987562766374) (lf 112711552868493)) (node (lf 7449485359) (lf 123157516566580) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 126458065141862) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 1130525566220091472) (lf 8121147447) (lf 8121147447))) (node (node (lf 83572884127876) (lf 13691076619) (lf 936857580050448454) (lf 83572884127876)) (node (lf 12819292339) (lf 9150422830154240180278) (lf 12819292339) (lf 12819292339)) (node (lf 134154714382484) (lf 1130517864806744072) (lf 134154714382484) (lf 134154714382484)) (node (lf 3162383) (lf 8781397851398063046664) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 1026904284635496472) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028256) (lf 123159530913850) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474425509) (lf 1130493677161185312) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440961) (lf 6272613637970259607564) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 774702708119928856) (lf 7674566195271317061658) (lf 872488965)) (node (lf 1333122666856742920) (lf 819749697295401004) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 40136939708425) (lf 1117015866312949832) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735143) (lf 138000521166896) (lf 8523735143) (lf 8523735143))) (node (node (lf 1695889) (lf 864793392365174842) (lf 882796792335859750) (lf 1695889)) (node (lf 16040583343) (lf 119859652853812) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 1117019166055792742) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315284712) (lf 6272523563778688778248) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143619751945) (lf 136354072559627) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 9150485880549023481910) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 1130494775330652172) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 909828288926007304) (lf 3244321) (lf 3244321))) (node (node (lf 1008894837821472912) (lf 954865385784950808) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9445602264933595545776) (lf 1035930177333149754) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214782563847118798886) (lf 1103473179177041956) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162443) (lf 792710506137124876) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074183301) (lf 123156845395979) (lf 855785095008075808) (lf 11074183301)) (node (lf 26941055131685) (lf 918844286689673260) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 136353670594680) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047094321) (lf 134705745166440) (lf 7047094321) (lf 7047094321))) (node (node (lf 3288604689) (lf 1116994970222805003) (lf 8781559999676346351658) (lf 3288604689)) (node (lf 97318457409680) (lf 13691240500) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 125352782151780) (lf 1712209) (lf 1712209)) (node (lf 1153058959936815292) (lf 5903651732698609958920) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 828750302635262088) (lf 125351439925259) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953559227) (lf 1035947773277290550) (lf 12953559227) (lf 12953559227)) (node (lf 15101321375) (lf 1130491477332590612) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 8781587002582412951560) (lf 3309867) (lf 3309867))) (node (node (lf 12013854883) (lf 1008916277894905880) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 112163071803456) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 1130525563267301412) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277151) (lf 8559982885914686996500) (lf 3277151) (lf 3277151)))) (node (node (node (lf 83572548509828) (lf 105557411659787) (lf 792723700276658212) (lf 83572548509828)) (node (lf 103915728511141) (lf 1035947772606201900) (lf 103915728511141) (lf 103915728511141)) (node (lf 1486230763019452426) (lf 136353133035626) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023651) (lf 1103512763743715396) (lf 2023651) (lf 2023651))) (node (node (lf 10109185075051814354963) (lf 1116998270033264704) (lf 1044939579503476798) (lf 10109185075051814354963)) (node (lf 169328347856916) (lf 15033253940) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008921229187940496) (lf 1103473177297993736) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3326211) (lf 7305649318299359805448) (lf 3326211) (lf 3326211))) (node (node (lf 270357) (lf 136348771008632) (lf 270357) (lf 270357)) (node (lf 96114251527134608588390430) (lf 7379562422871689527354) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181492323) (lf 1130493676758532122) (lf 7181492323) (lf 7181492323)) (node (lf 3473719) (lf 666609716570521612) (lf 3473719) (lf 3473719))) (node (node (lf 125905692565637) (lf 1026940572009267224) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 1117015865776078912) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274569) (lf 1103496269055787046) (lf 7047274569) (lf 7047274569)) (node (lf 3441003) (lf 738671708655091732) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 7305793440084505690132) (lf 1138821)) (node (lf 1035927981531652258) (lf 119858310578220) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113812943986883) (lf 1035944475950366792) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030076604459) (lf 134702523875376) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046280383705464964) (lf 864791193341919286) (lf 8560081975002093977638) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 100064014286900) (lf 4228243495) (lf 4228243495)) (node (lf 130305886822541) (lf 14228111466) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130791) (lf 138003608223832) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558232961156) (lf 15034122379) (lf 1071971067906162768) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 981890284097372214) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716423) (lf 1130525561388253192) (lf 16577716423) (lf 16577716423)) (node (lf 3293455) (lf 828759097586614280) (lf 3293455) (lf 3293455))) (node (node (lf 14966841503) (lf 83571339853848) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 116560715825210) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474179749) (lf 1103478676466827296) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 7305631306099873546252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 900803497686532120) (lf 6493992588950267789338) (lf 2483134469)) (node (lf 58827831877675) (lf 918836590108164140) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745223) (lf 9150611991234194735176) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438324327) (lf 1103512762401538096) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433759) (lf 116560715931706) (lf 891803991590617126) (lf 1433759)) (node (lf 4362477615) (lf 105560230330420) (lf 4362477615) (lf 4362477615)) (node (lf 7449862223) (lf 136354072608888) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410180968632) (lf 5682263782215928414216) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1261056276323049492) (lf 14630871166) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 1414164371814563866) (lf 123158994010166) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1126021967331868826) (lf 1130500272888872972) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227943) (lf 1071957875511640072) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453030032) (lf 8486340027006813945880) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 9445602263833815416992) (lf 954873085050814528) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608643239) (lf 1103478676735262756) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342667) (lf 7674737324360576057356) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 1026915282369413164) (lf 6494001601647080685604) (lf 73735)) (node (lf 11068262641749675245580) (lf 116561924161580) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912455614601) (lf 126458468597862) (lf 114912455614601) (lf 114912455614601)) (node (lf 974947) (lf 1130511271360757822) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 900825483422728199) (lf 936849889374634032) (lf 10805715085)) (node (lf 1466419) (lf 126458065109044) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 1117019159881777254) (lf 114912858317001) (lf 114912858317001)) (node (lf 1720444884563509310) (lf 7305604282303086018568) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 120409073868947) (lf 125352782102539) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 1026943872557416502) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 1130496974890811412) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440941) (lf 5682263784414951669772) (lf 3440941) (lf 3440941))) (node (node (lf 8338730055520019054755) (lf 900803496814116888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1035944475413495872) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 1130496976098770982) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375461) (lf 828750302298767380) (lf 3375461) (lf 3375461)))) (node (node (node (lf 109961364504713) (lf 14228217908) (lf 936849888569327652) (lf 109961364504713)) (node (lf 130304007577741) (lf 1026943871886327852) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813212455107) (lf 14631469162) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056403) (lf 1130517868967493702) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 112163608944712) (lf 1044943977549987910) (lf 14161191059)) (node (lf 1499191) (lf 1117018059967332404) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 1130500272620437512) (lf 14698586323) (lf 14698586323)) (node (lf 3514795) (lf 8781388844198808289288) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 954857689203441688) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 864793390150582330) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 134702523695130) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 6051225687487578062860) (lf 3440955) (lf 3440955))) (node (node (lf 125355399856260) (lf 1117015863091724312) (lf 125355399856260) (lf 125355399856260)) (node (lf 125908377247941) (lf 9150611986836148224064) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738633) (lf 1130525563401519142) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309935) (lf 7674593213570546450452) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 8781695095570539806740) (lf 1204363)) (node (lf 3288653833) (lf 1116987273641361452) (lf 3288653833) (lf 3288653833)) (node (lf 15503794375) (lf 123159933681736) (lf 15503794375) (lf 15503794375)) (node (lf 1630361895557480490) (lf 1130511270421233712) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647185) (lf 119858982379574) (lf 909828290939273254) (lf 647185)) (node (lf 11879702695) (lf 123157785034804) (lf 11879702695) (lf 11879702695)) (node (lf 1062962225558880396) (lf 15034171498) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577781943) (lf 1130534363252768862) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302681) (lf 136353670062200) (lf 1302681) (lf 1302681)) (node (lf 136902151184537) (lf 864791191127326774) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254830104774) (lf 1130534357481406472) (lf 135254830104774) (lf 135254830104774)) (node (lf 3490073) (lf 7674638242969750470664) (lf 3490073) (lf 3490073))) (node (node (lf 10625612834976808763408) (lf 918834389742698520) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 141300197744801) (lf 119859250544698) (lf 141300197744801) (lf 141300197744801)) (node (lf 9003074083391570215076) (lf 1130507970812559392) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260741) (lf 6493992581253686394892) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 94561490010119) (lf 1044936278955327514) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 7379562415175108132908) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874309) (lf 1035937873914544200) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040902830) (lf 134703329247300) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187857) (lf 123157785698362) (lf 1071947978161979430) (lf 1187857)) (node (lf 4362477613) (lf 123158724673588) (lf 4362477613) (lf 4362477613)) (node (lf 16040730831) (lf 125359358984292) (lf 16040730831) (lf 16040730831)) (node (lf 2056429) (lf 6493920521460625080328) (lf 2056429) (lf 2056429))) (node (node (lf 12416393365) (lf 126458870718566) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276699) (lf 123159530881078) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 1130511268005314572) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 7305793433487435923464) (lf 3408169) (lf 3408169))) (node (node (lf 2886000675) (lf 7379562404179991855128) (lf 2886000675) (lf 2886000675)) (node (lf 5570601027) (lf 900825485704495168) (lf 5570601027) (lf 5570601027)) (node (lf 135805324288199) (lf 1130507971080994852) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342673) (lf 6125012668180596998164) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1140924421) (lf 1116987273641295879) (lf 8781397866791225835556) (lf 1140924421)) (node (lf 1351106279510409228) (lf 119860995915820) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 128106595131529) (lf 125359359623268) (lf 128106595131529) (lf 128106595131529)) (node (lf 679987) (lf 1130525565012131902) (lf 679987) (lf 679987))) (node (node (lf 11879456905) (lf 116561118584896) (lf 8781541988576371720240) (lf 11879456905)) (node (lf 3959873587) (lf 15034171444) (lf 3959873587) (lf 3959873587)) (node (lf 114912724066449) (lf 1103463281693196296) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248821441) (lf 6493974564656153624584) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043618172539877081226) (lf 1117019159478976523) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956079) (lf 1026920777712959542) (lf 69823350956079) (lf 69823350956079)) (node (lf 140752589668512) (lf 1130507970007253012) (lf 140752589668512) (lf 140752589668512)) (node (lf 3391797) (lf 6272559594774731063308) (lf 3391797) (lf 3391797))) (node (node (lf 3557138469) (lf 1117004867975446552) (lf 3557138469) (lf 3557138469)) (node (lf 1459221259681832964) (lf 123159933616192) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1908841) (lf 138001058676774) (lf 1908841) (lf 1908841)) (node (lf 3539301) (lf 7674566191972782178324) (lf 3539301) (lf 3539301)))) (node (node (node (lf 352267) (lf 125351036878855) (lf 891802892078989348) (lf 352267)) (node (lf 8707655931444491223180) (lf 1116987273641803820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 927853687049044106) (lf 126458871316582) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 1130531063107223622) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 123158724673547) (lf 127555697705048) (lf 12013756563)) (node (lf 1396180759362289702) (lf 8456585268) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1728707) (lf 1130507969201946632) (lf 1728707) (lf 1728707)) (node (lf 3211529) (lf 7010510420318724866056) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 819738698689445912) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299327662) (lf 954873084648161338) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 57731139018789) (lf 1130512368456482842) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211583) (lf 7010456379322219577356) (lf 3211583) (lf 3211583))) (node (node (lf 3691372583) (lf 9150611964845915668504) (lf 3691372583) (lf 3691372583)) (node (lf 8412670172896167502018) (lf 1116998269160849472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 991337) (lf 1103478677137915946) (lf 991337) (lf 991337)) (node (lf 3441009) (lf 8781415872393642328084) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 8560081965106489327636) (lf 286725)) (node (lf 127005338427555) (lf 1116976278928293912) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412670172896167501956) (lf 1035940077903855688) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136904835915977) (lf 1130512369530224682) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1663115) (lf 7113965579) (lf 8781415882289246978086) (lf 1663115)) (node (lf 3288719403) (lf 112162400288820) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323595) (lf 125358553514084) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023543) (lf 1130525565817438282) (lf 2023543) (lf 2023543))) (node (node (lf 10182836929063844724740) (lf 15034056715) (lf 891820484265033796) (lf 10182836929063844724740)) (node (lf 12819308727) (lf 1008908583326662710) (lf 12819308727) (lf 12819308727)) (node (lf 134154714497220) (lf 1103492968507588616) (lf 134154714497220) (lf 134154714497220)) (node (lf 3195149) (lf 747672310840082440) (lf 3195149) (lf 3195149))) (node (node (lf 12819112095) (lf 116558433517592) (lf 12819112095) (lf 12819112095)) (node (lf 1581121) (lf 119860459159610) (lf 1581121) (lf 1581121)) (node (lf 1603338648727093284) (lf 1130531060154433562) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3350935) (lf 8559982881516640485388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3473791) (lf 7010483408616565243930) (lf 1597603)) (node (lf 7046733833) (lf 954863188103839788) (lf 7046733833) (lf 7046733833)) (node (lf 44535120453701) (lf 119860190232648) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960551) (lf 1103496269726875696) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187979) (lf 100064014286859) (lf 1071957877524906022) (lf 1187979)) (node (lf 16040452267) (lf 900825483422728244) (lf 16040452267) (lf 16040452267)) (node (lf 6376005711) (lf 1117018066544164964) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161176) (lf 5903588682303826657288) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1499295) (lf 126458468065382) (lf 1499295) (lf 1499295)) (node (lf 136352328261784) (lf 1008916279908171830) (lf 136352328261784) (lf 136352328261784)) (node (lf 1549304248486395928) (lf 1103472078054785036) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3490077) (lf 855785093397463048) (lf 3490077) (lf 3490077))) (node (node (lf 123708011454617) (lf 7084387477402337886232) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695665) (lf 123157785591866) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273252903) (lf 1130525562998865952) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 7305658327697637818380) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 864785690750451723) (lf 828753601639006240) (lf 10000375941)) (node (lf 837764100167843978) (lf 864785693569187884) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48933703852041) (lf 125358554316900) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944145) (lf 138002669437008) (lf 7449944145) (lf 7449944145))) (node (node (lf 2214731785) (lf 102261695397895) (lf 1044936280029069354) (lf 2214731785)) (node (lf 106114751766673) (lf 14631403572) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 136354475262072) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 7674512142180183867400) (lf 2007277) (lf 2007277))) (node (node (lf 101715631349909) (lf 15033417739) (lf 101715631349909) (lf 101715631349909)) (node (lf 9224227824150619963546) (lf 116560447389750) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101321435) (lf 1103512759985618956) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 891787498916200456) (lf 3195179) (lf 3195179))) (node (node (lf 12013838499) (lf 9150449835259330035736) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 123158994092096) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 1103496268921569316) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293529) (lf 7305604288900155785236) (lf 3293529) (lf 3293529)))) (node (node (node (lf 79791760533807327459983364) (lf 100059182432267) (lf 7231916400593078714404) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 116559776301100) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044945627757707400) (lf 1117018065604640868) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007251) (lf 138001863344196) (lf 2007251) (lf 2007251))) (node (node (lf 7674638256168252833928) (lf 1035933476740448320) (lf 891817192172601406) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 14630764596) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 1130491476527284232) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227907) (lf 6493992579054663139336) (lf 3227907) (lf 3227907))) (node (node (lf 221205) (lf 136348770959466) (lf 221205) (lf 221205)) (node (lf 69823216672799) (lf 1116992771199942710) (lf 69823216672799) (lf 69823216672799)) (node (lf 7181475939) (lf 1130531059751780372) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 7305577262904345001996) (lf 3359031) (lf 3359031))) (node (node (lf 6778298373) (lf 116558433959960) (lf 6778298373) (lf 6778298373)) (node (lf 125907840311491) (lf 119859653361728) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047274569) (lf 1130512369261789222) (lf 7047274569) (lf 7047274569)) (node (lf 3539303) (lf 828752501322055700) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 548883) (lf 3424633) (lf 936849887495585812) (lf 548883)) (node (lf 126455515504802) (lf 900814488306352172) (lf 126455515504802) (lf 126455515504802)) (node (lf 12027736542807803314182) (lf 119860996145224) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108541542600) (lf 1130525563669954602) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552835717) (lf 9329164340) (lf 7674638259462424887334) (lf 112711552835717)) (node (lf 3154468903) (lf 1026920777309929524) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 1117019165653139558) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523800679) (lf 1103509466014089296) (lf 8523800679) (lf 8523800679))) (node (node (lf 954846693886673028) (lf 136353133035531) (lf 8781587036667273412678) (lf 954846693886673028)) (node (lf 12282388647) (lf 7379562420672666271798) (lf 12282388647) (lf 12282388647)) (node (lf 14967005383) (lf 134699301928968) (lf 14967005383) (lf 14967005383)) (node (lf 3211535) (lf 6494019600652427411464) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 1035911484024455192) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 1035944475010842682) (lf 175926222913568) (lf 175926222913568)) (node (lf 125909316706469) (lf 1103473178908606496) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473729) (lf 828750301761896460) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409359877) (lf 864774695634010119) (lf 720660608680460314) (lf 1409359877)) (node (lf 1333122667527847944) (lf 819749698637578284) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 48933703852103) (lf 123158725115976) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927727) (lf 1130525564072607792) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302667) (lf 900822189384204346) (lf 8781532975879558823974) (lf 1302667)) (node (lf 8781505959783715651750) (lf 123158187737140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731147) (lf 126458467958886) (lf 7449731147) (lf 7449731147)) (node (lf 9445854497302812360888) (lf 6493884492663606050824) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 48930482233365) (lf 136354072715384) (lf 48930482233365) (lf 48930482233365)) (node (lf 32439015923739) (lf 900819989488533558) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 1103475376589717516) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 936849886690279432) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453079192) (lf 981886983549173784) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595545760) (lf 102263037968442) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108203214755541699262988326) (lf 1130494776941264932) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195211) (lf 8560081960708442816524) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 123156846174252) (lf 1044936279357980704) (lf 13221666949)) (node (lf 26941055131661) (lf 8486403088396713525292) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147973) (lf 14228750462) (lf 128106595147973) (lf 128106595147973)) (node (lf 202317522337872) (lf 138004280049768) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 5436088337) (lf 1116994971498381370) (lf 882806693846089776) (lf 5436088337)) (node (lf 864788446912544912) (lf 14631469108) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465225) (lf 1117018060370149476) (lf 5436465225) (lf 5436465225)) (node (lf 69826438225983) (lf 6051225685288554807304) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 125353654567012) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 119858982109238) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 1103472078591655956) (lf 14967070927) (lf 14967070927)) (node (lf 3326251) (lf 999873890375893000) (lf 3326251) (lf 3326251))) (node (node (lf 15235080355) (lf 8486403077401597247512) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 119860996079680) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 1103509463061299236) (lf 135805189808295) (lf 135805189808295)) (node (lf 3318163) (lf 6051252713483388846100) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900803498022609028) (lf 105562444922932) (lf 8560081973902582349860) (lf 900803498022609028)) (node (lf 97318390243469) (lf 119858311020588) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175328513094792527882) (lf 15034171604) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023635) (lf 1130534361507938372) (lf 2023635) (lf 2023635))) (node (node (lf 1220755) (lf 105561572507659) (lf 936856486981271620) (lf 1220755)) (node (lf 1387137825643986964) (lf 136354475212852) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 7674584199774221926408) (lf 3350935) (lf 3350935))) (node (node (lf 270349) (lf 774702702281457688) (lf 270349) (lf 270349)) (node (lf 96114251522628260181950494) (lf 918839889582620730) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504023779) (lf 1130494776270176282) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 8191020978444014092300) (lf 3522871) (lf 3522871))) (node (node (lf 94569074278532) (lf 119856968843288) (lf 94569074278532) (lf 94569074278532)) (node (lf 125908377215173) (lf 123158188245056) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032805) (lf 1130517866820010022) (lf 8121032805) (lf 8121032805)) (node (lf 3457387) (lf 6494001592850987663380) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 7674728321559367811092) (lf 1204357)) (node (lf 3288653861) (lf 123156845461548) (lf 3288653861) (lf 3288653861)) (node (lf 13490512067) (lf 116561655185480) (lf 13490512067) (lf 13490512067)) (node (lf 1630363545429098570) (lf 138001058758704) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 918828891648401546) (lf 900819985864507399) (lf 855785095410728998) (lf 918828891648401546)) (node (lf 7449468967) (lf 900822184887795764) (lf 7449468967) (lf 7449468967)) (node (lf 1062963875027697860) (lf 136353669955704) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2040055) (lf 134705744511064) (lf 2040055) (lf 2040055))) (node (node (lf 116558434312324) (lf 126458065109003) (lf 1071984262045827160) (lf 116558434312324)) (node (lf 106115288719513) (lf 1008911881861595190) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827015) (lf 1103509461182251016) (lf 1827015) (lf 1827015)) (node (lf 3326223) (lf 7010555456314998652936) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 6863008534118911098904) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 123159933567034) (lf 106115691389089) (lf 106115691389089)) (node (lf 130307497435301) (lf 1130500274231050272) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178821) (lf 7674566187574735667212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 112160386777099) (lf 828752501724708890) (lf 4630618117)) (node (lf 58827831894059) (lf 981886984891351084) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933166964745) (lf 1026930674659786824) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324303) (lf 1130534360165761072) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695903) (lf 119859250151435) (lf 8781541983078813581350) (lf 1695903)) (node (lf 4362477613) (lf 105561572507700) (lf 4362477613) (lf 4362477613)) (node (lf 14027448523) (lf 1035953273654001764) (lf 14027448523) (lf 14027448523)) (node (lf 2056411) (lf 5903624711100845686792) (lf 2056411) (lf 2056411))) (node (node (lf 10330573015638421438472) (lf 125359358771207) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1414162721943142426) (lf 1026932877441138742) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1126021967331803290) (lf 134702523580428) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260711) (lf 7305766411889671651336) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 837753100688637976) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 981894682815037504) (lf 1597507) (lf 1597507)) (node (lf 135805726957799) (lf 1130500274499485732) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178833) (lf 8781695091172493295628) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 1035922479140667403) (lf 828753601907441700) (lf 319495)) (node (lf 1351106279510458404) (lf 119860459044908) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 128106595147913) (lf 14631403626) (lf 128106595147913) (lf 128106595147913)) (node (lf 974899) (lf 1130512370872401982) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 112163071459339) (lf 101166881636400) (lf 11879456909)) (node (lf 3691421747) (lf 14227947572) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573325) (lf 136347898544234) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884026638398) (lf 693629115311538184) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 837756402512576650) (lf 125353654730852) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244535) (lf 1035951071812173878) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345375905) (lf 1103478675661520916) (lf 141302345375905) (lf 141302345375905)) (node (lf 3457325) (lf 5903624713299868942348) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 116561923997720) (lf 1351717) (lf 1351717)) (node (lf 1459205866317692932) (lf 116561118314560) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9076843046387410583718) (lf 1103478676869480486) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391845) (lf 7010483405318030360596) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1138699) (lf 15032811527) (lf 101166076330020) (lf 1138699)) (node (lf 103915460010125) (lf 1117015864433901612) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 136354073313400) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056371) (lf 138001997561926) (lf 2056371) (lf 2056371))) (node (node (lf 1269907) (lf 116561654906887) (lf 1071965575314260038) (lf 1269907)) (node (lf 1396149973036711974) (lf 125352782102580) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 14295916739) (lf 134702523547656) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 6272640657369000624136) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 981879286967664664) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372719) (lf 9150449853951027707962) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 138001058578458) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 6125012663782550487052) (lf 3473723) (lf 3473723))) (node (node (lf 1026915284114751620) (lf 123155503890456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 1035933474525855808) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032805) (lf 1103509463195516966) (lf 8121032805) (lf 8121032805)) (node (lf 3342703) (lf 747678907909849108) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 6051252716781923729434) (lf 1335435)) (node (lf 7046832167) (lf 94566456131628) (lf 7046832167) (lf 7046832167)) (node (lf 15503777987) (lf 1026940575230492744) (lf 15503777987) (lf 15503777987)) (node (lf 15906676941) (lf 1103490772168654896) (lf 15906676941) (lf 15906676941))) (node (node (lf 385035) (lf 1035927979182309430) (lf 936849888703545382) (lf 385035)) (node (lf 12819243183) (lf 1026922976333217844) (lf 12819243183) (lf 12819243183)) (node (lf 1062963875027648652) (lf 136354476015736) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023607) (lf 1103512766159634536) (lf 2023607) (lf 2023607))) (node (node (lf 1499289) (lf 14228111371) (lf 1499289) (lf 1499289)) (node (lf 105565532897432) (lf 9150449851752004452406) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526426767385) (lf 1103463281961631756) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195163) (lf 792708307113869320) (lf 3195163) (lf 3195163))) (node (node (lf 123705863954585) (lf 954863186761662488) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557171377) (lf 119859250708538) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074085041038983332) (lf 1130511269347491872) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 828752500785184780) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 94561490010123) (lf 6125057710773940551712) (lf 9463472261)) (node (lf 102815948431523) (lf 954868685662060588) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120437257) (lf 109959619362888) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407076245678) (lf 134703463465030) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1140957193) (lf 1026922976333217799) (lf 8781695105466144456742) (lf 1140957193)) (node (lf 4362477585) (lf 1026930672914726964) (lf 4362477585) (lf 4362477585)) (node (lf 13893198023) (lf 126458870448230) (lf 13893198023) (lf 13893198023)) (node (lf 2056381) (lf 828743704423596040) (lf 2056381) (lf 2056381))) (node (node (lf 10805780617) (lf 15033253899) (lf 10805780617) (lf 10805780617)) (node (lf 105015911211163) (lf 1026937275487649846) (lf 105015911211163) (lf 105015911211163)) (node (lf 192420910841886) (lf 1130512367516958732) (lf 192420910841886) (lf 192420910841886)) (node (lf 3424553) (lf 7674728314962298044424) (lf 3424553) (lf 3424553))) (node (node (lf 3422871587) (lf 918839887300919320) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 9150485886046581620800) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288167) (lf 1103489671851704356) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342675) (lf 6272586620770541846548) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1677795333) (lf 1116987273641295883) (lf 7305676355290286866468) (lf 1677795333)) (node (lf 97318390292645) (lf 123159530799148) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 136354475901048) (lf 128107132035209) (lf 128107132035209)) (node (lf 1666396739890462770) (lf 1130531062570352702) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940553) (lf 119859652853771) (lf 936845485422542896) (lf 14026940553)) (node (lf 12550856883) (lf 125358956118068) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556881) (lf 1130484879457419272) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303889002688) (lf 720650713075810312) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2214813717) (lf 1117019160754192486) (lf 2214813717) (lf 2214813717)) (node (lf 69823350956063) (lf 9150611981338590085174) (lf 69823350956063) (lf 69823350956063)) (node (lf 1153045214564843680) (lf 1130511268542185492) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424565) (lf 6493920523659648335884) (lf 3424565) (lf 3424565))) (node (node (lf 3020201989) (lf 119860995751960) (lf 3020201989) (lf 3020201989)) (node (lf 112713432342723) (lf 1026940574693621824) (lf 112713432342723) (lf 112713432342723)) (node (lf 7047274597) (lf 1103486373450989606) (lf 7047274597) (lf 7047274597)) (node (lf 3359079) (lf 720657310145576980) (lf 3359079) (lf 3359079)))) (node (node (node (lf 614411) (lf 125351036878859) (lf 936838888352776228) (lf 614411)) (node (lf 8707709976289488486540) (lf 1116987274044571692) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 981897982156300426) (lf 15034122346) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9224480056518695862450) (lf 1103512763877933126) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161240211) (lf 1035937872303685643) (lf 1044957171689521246) (lf 14161240211)) (node (lf 1396180759832092710) (lf 7084387493895012302902) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1728659) (lf 1103489669972656136) (lf 1728659) (lf 1728659)) (node (lf 3227913) (lf 7231871349203642138632) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 837753097467363352) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299327646) (lf 981894682412384314) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1603338648727339076) (lf 1130514567479771162) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244351) (lf 7231817308207136849932) (lf 3244351) (lf 3244351))) (node (node (lf 6912598055) (lf 1026904286380720152) (lf 6912598055) (lf 6912598055)) (node (lf 7822338331541218279556) (lf 116561924390984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 860233) (lf 1130500274902138922) (lf 860233) (lf 860233)) (node (lf 3457393) (lf 828759098391920660) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 8781442893991406600212) (lf 548869)) (node (lf 127005875298467) (lf 819749693805723692) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 112163608674376) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 1130514568553513002) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 136347495333899) (lf 828759099599880230) (lf 1155085)) (node (lf 3288719399) (lf 116560446799924) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 1117018066141511780) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523817079) (lf 1130534361910591562) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235091) (lf 125358016593927) (lf 936856480538820676) (lf 117108257235091)) (node (lf 12416639143) (lf 8412553067204515938358) (lf 12416639143) (lf 12416639143)) (node (lf 134154714497172) (lf 1130514566271811592) (lf 134154714497172) (lf 134154714497172)) (node (lf 3244301) (lf 8191102041038283653128) (lf 3244301) (lf 3244301))) (node (node (lf 14966595743) (lf 119856968400920) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 123158994042938) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307766132963) (lf 1130534358689366042) (lf 130307766132963) (lf 130307766132963)) (node (lf 3375425) (lf 6051252709085342334988) (lf 3375425) (lf 3375425)))) (node (node (node (lf 873787397950750852) (lf 3539327) (lf 7231844337501482516506) (lf 873787397950750852)) (node (lf 7046832137) (lf 981884785868062764) (lf 7046832137) (lf 7046832137)) (node (lf 48933166964805) (lf 1026943873765376072) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523735147) (lf 1130517867491098672) (lf 8523735147) (lf 8523735147))) (node (node (lf 1302673) (lf 100064887291958) (lf 7305793449980110340134) (lf 1302673)) (node (lf 12819226791) (lf 112163071459380) (lf 12819226791) (lf 12819226791)) (node (lf 7449747535) (lf 125358956331108) (lf 7449747535) (lf 7449747535)) (node (lf 206716307046488) (lf 6051162634893771505672) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 100066162573458) (lf 14630600715) (lf 100066162573458) (lf 100066162573458)) (node (lf 1531963) (lf 8412616117599299239990) (lf 1531963) (lf 1531963)) (node (lf 1549304248486395928) (lf 1130493675819008012) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3522845) (lf 882806691161735176) (lf 3522845) (lf 3522845))) (node (node (lf 123708011454609) (lf 7379535382582227583000) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197630113) (lf 9150611983537613340730) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029808136231) (lf 1103509462792863776) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 8560036924712169029644) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 864785695783780396) (lf 8560036935707285307424) (lf 11074117765)) (node (lf 837765199679471754) (lf 9150449846254446313516) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 57729796874249) (lf 126458065944678) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944113) (lf 16443179096) (lf 7449944113) (lf 7449944113))) (node (node (lf 3288473609) (lf 102261695397899) (lf 8781505956480817807402) (lf 3288473609)) (node (lf 864788446912544912) (lf 15034056756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040845519) (lf 9150621013826612281444) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 666607517547266056) (lf 2007229) (lf 2007229))) (node (node (lf 101715094446217) (lf 1035953265466703883) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224218816401005428890) (lf 123159933534262) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025195727) (lf 1130534357749841932) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 8781541966586139164680) (lf 3244331) (lf 3244331))) (node (node (lf 15235063971) (lf 918844285347495960) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 1026932878112227392) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 1130517866685792292) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162463) (lf 7674539170375017906196) (lf 3162463) (lf 3162463)))) (node (node (node (lf 110510650499205) (lf 102258474123275) (lf 7305703376888051138596) (lf 110510650499205)) (node (lf 103915460059277) (lf 123159933452332) (lf 103915460059277) (lf 103915460059277)) (node (lf 1044949476249747592) (lf 125358016807012) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2007219) (lf 1130525565414785092) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 105560230330379) (lf 936853188446388286) (lf 1204243)) (node (lf 837769598262853778) (lf 125359358771252) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008921229322190992) (lf 1103472077786349576) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3252619) (lf 828752500516749320) (lf 3252619) (lf 3252619))) (node (node (lf 221197) (lf 8456585227) (lf 221197) (lf 221197)) (node (lf 96111964126363120197550110) (lf 100064014712886) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778806339) (lf 1130534358286712852) (lf 6778806339) (lf 6778806339)) (node (lf 3408183) (lf 7453151215494289850380) (lf 3408183) (lf 3408183))) (node (node (lf 55528894341157) (lf 1117009266021957656) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 1026943873228505152) (lf 125908377182403) (lf 125908377182403)) (node (lf 860263) (lf 1103492970520854566) (lf 860263) (lf 860263)) (node (lf 3359083) (lf 7231862348601457147924) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 1044936278552674324) (lf 548899)) (node (lf 126456052375714) (lf 112161729183788) (lf 126456052375714) (lf 126456052375714)) (node (lf 12027736546106405347334) (lf 123159531028552) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136355080093896) (lf 1130531061228175402) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 774698310208405636) (lf 837769590141796363) (lf 792724799788285990) (lf 774698310208405636)) (node (lf 4228243499) (lf 1035927976698888244) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323589) (lf 126458065305702) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523800631) (lf 1103512764549021776) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558434312338) (lf 13691240459) (lf 8781695123058330501190) (lf 116558434312338)) (node (lf 12819292327) (lf 918839889314185270) (lf 12819292327) (lf 12819292327)) (node (lf 1827027) (lf 137997836812296) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 828755799051681800) (lf 3244303) (lf 3244303))) (node (node (lf 1564831) (lf 83569997676568) (lf 1564831) (lf 1564831)) (node (lf 106115691421873) (lf 116560715661370) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307766132933) (lf 1130494776672829472) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506497) (lf 7010483400919983849484) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483101701) (lf 900803493189844999) (lf 8560009910810986151962) (lf 2483101701)) (node (lf 1333122667527831560) (lf 7084387488397454164012) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 57729796874311) (lf 8486529204579442917448) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523735119) (lf 1103509463866605616) (lf 8523735119) (lf 8523735119))) (node (node (lf 1433739) (lf 112162669420602) (lf 7453376409769309945894) (lf 1433739)) (node (lf 1450033) (lf 1026926274868150324) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 136354072559722) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284664) (lf 630578720528236552) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 48929945329673) (lf 14630764551) (lf 48929945329673) (lf 48929945329673)) (node (lf 1414164371814629418) (lf 116561924243510) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 120410684874907) (lf 1130496974353940492) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 101164197281800) (lf 3162407) (lf 3162407))) (node (node (lf 1008911880453079184) (lf 1008908581313396760) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595480224) (lf 1116994970625966138) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407277777123) (lf 1103475378200330276) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 855785093665898508) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221798021) (lf 1026915279751708679) (lf 8560181050895361425440) (lf 13221798021)) (node (lf 24741897609229) (lf 900814490588217388) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 15034171596) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317522337840) (lf 134706147819630) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 5436219409) (lf 102263037575179) (lf 891813893100847152) (lf 5436219409)) (node (lf 105564995960976) (lf 15034122292) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436416017) (lf 1117019159479009382) (lf 5436416017) (lf 5436416017)) (node (lf 1720444884563640414) (lf 6125012661583527231496) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3959676955) (lf 1117018059967332363) (lf 3959676955) (lf 3959676955)) (node (lf 12953559213) (lf 1117012566570106934) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 1103473178103300116) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375405) (lf 1071931485487562760) (lf 3375405) (lf 3375405))) (node (node (lf 12013887651) (lf 900803495471939608) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 123159530963008) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 1103512761596231716) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342687) (lf 6125039689778361270292) (lf 3342687) (lf 3342687)))) (node (node (node (lf 109960827576452) (lf 13690634247) (lf 8781442902787499622436) (lf 109960827576452)) (node (lf 130304007577765) (lf 1117012565899018284) (lf 130304007577765) (lf 130304007577765)) (node (lf 1486246156383641610) (lf 125358957035620) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2023603) (lf 1130514570432561222) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 105562445430848) (lf 1044942878038360132) (lf 10403094675)) (node (lf 1387137825643986964) (lf 15033417780) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 185823035670546) (lf 1130496974085505032) (lf 185823035670546) (lf 185823035670546)) (node (lf 3449251) (lf 738665111585325064) (lf 3449251) (lf 3449251))) (node (node (lf 172045) (lf 7084324427007554584600) (lf 172045) (lf 172045)) (node (lf 106115691405495) (lf 981890284365807674) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789635) (lf 1130496975293464602) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 8559955859918876213260) (lf 3359035) (lf 3359035))) (node (node (lf 125355869642914) (lf 1117012564556840984) (lf 125355869642914) (lf 125355869642914)) (node (lf 117111478853765) (lf 8486529200181396406336) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258185) (lf 134701315194918) (lf 7047258185) (lf 7047258185)) (node (lf 3539307) (lf 828753600833699860) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 7674737328758622568468) (lf 1335429)) (node (lf 2617548809) (lf 1026915279751774252) (lf 2617548809) (lf 2617548809)) (node (lf 127007083520195) (lf 1117009269243183176) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545429098538) (lf 1130507971886301232) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 918828891447050372) (lf 900819985864507403) (lf 882806693175001126) (lf 918828891447050372)) (node (lf 7449600047) (lf 116560715268148) (lf 7449600047) (lf 7449600047)) (node (lf 936861435992506508) (lf 125359359737956) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130743) (lf 134706147213400) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175635) (lf 14227947531) (lf 12282175635) (lf 12282175635)) (node (lf 136902151184567) (lf 8412580088802280210486) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023647) (lf 1130531058946473992) (lf 2023647) (lf 2023647)) (node (lf 3490067) (lf 7231916385199915925512) (lf 3490067) (lf 3490067))) (node (node (lf 4362346521) (lf 7084369463003828371480) (lf 4362346521) (lf 4362346521)) (node (lf 106115691323553) (lf 1026940574290968634) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074085041039229124) (lf 134702523744288) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195205) (lf 720652912099065868) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 116558434230296) (lf 828753601236353050) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 837764095804915756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 1035937872572366920) (lf 57729259986953) (lf 57729259986953)) (node (lf 110621361574202983892762670) (lf 134702926594110) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695919) (lf 119859250815034) (lf 8781559997477323096102) (lf 1695919)) (node (lf 3288702993) (lf 112163608395828) (lf 3288702993) (lf 3288702993)) (node (lf 14027448519) (lf 125359358820452) (lf 14027448519) (lf 14027448519)) (node (lf 2056379) (lf 6051198663690790535176) (lf 2056379) (lf 2056379))) (node (node (lf 10805780629) (lf 125359359090788) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559979) (lf 112162400714806) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126020317460381850) (lf 138001058463756) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309863) (lf 855758701897170952) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 9150422813661565763608) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1008916280579260480) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 134702523777060) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211601) (lf 5903651739295679725588) (lf 3211601) (lf 3211601)))) (node (node (node (lf 581639) (lf 1035922481624170540) (lf 747687704002871332) (lf 581639)) (node (lf 1351106279510458380) (lf 1026932876770050092) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 128107132035269) (lf 136354073247864) (lf 128107132035269) (lf 128107132035269)) (node (lf 811091) (lf 1130514569895690302) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 116561117970439) (lf 1044936280431722544) (lf 14026940557)) (node (lf 3959857203) (lf 136353669906484) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 1103458883646619656) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018081) (lf 6051252706886319079432) (lf 17249018081) (lf 17249018081))) (node (node (lf 981871590588432522) (lf 126450951569419) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956091) (lf 1117015865104990262) (lf 69823350956091) (lf 69823350956091)) (node (lf 140752589668560) (lf 134702523645972) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522861) (lf 6051198665889813790732) (lf 3522861) (lf 3522861))) (node (node (lf 6778298403) (lf 119860458881048) (lf 6778298403) (lf 6778298403)) (node (lf 11953940559313576148996) (lf 1117009268706312256) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 1130500274633703462) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424613) (lf 7231844334202947633172) (lf 3424613) (lf 3424613)))) (node (node (node (lf 106507) (lf 15032811531) (lf 1044936279626416164) (lf 106507)) (node (lf 6936768500368374268044) (lf 9150611975841031946284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410282221763) (lf 14631469182) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 1130525565549002822) (lf 1859795) (lf 1859795))) (node (node (lf 1466515) (lf 116561654906891) (lf 1044946176573243466) (lf 1466515)) (node (lf 11437512784544503578662) (lf 126452293746740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 138001058430984) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 6494001586253917896712) (lf 3383707) (lf 3383707))) (node (node (lf 4228128799) (lf 8412490000317058220056) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309487) (lf 864793391492759610) (lf 105015911309487) (lf 105015911309487)) (node (lf 1035953273856082082) (lf 1130507970409906202) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522875) (lf 6272586616372495335436) (lf 3522875) (lf 3522875))) (node (node (lf 125355869642884) (lf 8486529178191163850776) (lf 125355869642884) (lf 125355869642884)) (node (lf 125907840311429) (lf 1116998268758081600) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258185) (lf 1130531060959739942) (lf 7047258185) (lf 7047258185)) (node (lf 3375473) (lf 8560036929110215540756) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 6125039693076896153626) (lf 1597579)) (node (lf 7046750217) (lf 6863008545114027376684) (lf 7046750217) (lf 7046750217)) (node (lf 15503843527) (lf 1035947774485250120) (lf 15503843527) (lf 15503843527)) (node (lf 15906676909) (lf 1130512369932877872) (lf 15906676909) (lf 15906676909))) (node (node (lf 385031) (lf 100062672109579) (lf 101166210547750) (lf 385031)) (node (lf 16040468655) (lf 1035930175722176564) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 15034171518) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 1130534363923857512) (lf 2039929) (lf 2039929))) (node (node (lf 12282224787) (lf 15034171403) (lf 12282224787) (lf 12282224787)) (node (lf 136352328261814) (lf 918844287360761910) (lf 136352328261814) (lf 136352328261814)) (node (lf 189124053770312) (lf 1130484879725854732) (lf 189124053770312) (lf 189124053770312)) (node (lf 3244315) (lf 8191147077034557440008) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454623) (lf 8412535036313332006936) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171361) (lf 1026943872825851962) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 1130512368859136032) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 738667310608580620) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 819749693805658123) (lf 6493992592248802672672) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 981890283426283564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166948361) (lf 1117002667207360584) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040706222) (lf 138001998348358) (lf 16040706222) (lf 16040706222))) (node (node (lf 2214731789) (lf 1026922978950807610) (lf 828759099868315690) (lf 2214731789)) (node (lf 532529) (lf 1117002666804314164) (lf 532529) (lf 532529)) (node (lf 14966972619) (lf 1117019166458445926) (lf 14966972619) (lf 14966972619)) (node (lf 2105589) (lf 7010429355525432049672) (lf 2105589) (lf 2105589))) (node (node (lf 12416458905) (lf 15033524330) (lf 12416458905) (lf 12416458905)) (node (lf 102816351084699) (lf 1035944474742407222) (lf 102816351084699) (lf 102816351084699)) (node (lf 1576329145188204574) (lf 1130514566540247052) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3457321) (lf 882780299661443080) (lf 3457321) (lf 3457321))) (node (node (lf 3422904355) (lf 954868684319883288) (lf 3422904355) (lf 3422904355)) (node (lf 13356277955) (lf 900825487046672448) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 1103490771363348516) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178841) (lf 828747003763834900) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1677860873) (lf 1116987274916986924) (lf 765702102512386084) (lf 1677860873)) (node (lf 97318390292621) (lf 1026937274816561196) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044949476249747652) (lf 15034056830) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2023669) (lf 1130534361105285182) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 123158187737095) (lf 1044931877553242160) (lf 11879587985)) (node (lf 12282388643) (lf 126458467762228) (lf 12282388643) (lf 12282388643)) (node (lf 123709085524113) (lf 1103466580228128776) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162371) (lf 8560009900915381501960) (lf 3162371) (lf 3162371))) (node (node (lf 2214813709) (lf 126452293746699) (lf 2214813709) (lf 2214813709)) (node (lf 69823216705591) (lf 1026920779055136822) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752589553824) (lf 1130512368053829652) (lf 140752589553824) (lf 140752589553824)) (node (lf 3473717) (lf 828743704692031500) (lf 3473717) (lf 3473717))) (node (node (lf 6778363941) (lf 123159530635288) (lf 6778363941) (lf 6778363941)) (node (lf 117111478853827) (lf 1035947773948379200) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755045) (lf 1130507971215212582) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408231) (lf 8560009907512451268628) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1155211) (lf 125353654517812) (lf 8781695104366632828964) (lf 1155211)) (node (lf 8707709974640019669132) (lf 837769590141796404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 981896882577490058) (lf 136354475966584) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2040053) (lf 1130534361642156102) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 1117002668079775816) (lf 1071984267011932264) (lf 1220629)) (node (lf 101717107957927) (lf 7379535399074901999670) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 1130511267736879112) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 7305658325498614562824) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 864774695634239512) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299262110) (lf 1008916280176607290) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1603338648727339044) (lf 1130517866014703642) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277119) (lf 7305604284502109274124) (lf 3277119) (lf 3277119))) (node (node (lf 6912663591) (lf 1035911484293300248) (lf 6912663591) (lf 6912663591)) (node (lf 8412634141899923931268) (lf 119860459274312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121032777) (lf 138001058709546) (lf 8121032777) (lf 8121032777)) (node (lf 3482023) (lf 7231916391796985692180) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p40146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47bc66c526f816a0e0a936c6b5010a462423e8d3d090e39ca935c0cb018e3392934d1af0d45349e1258d26a4cf1d6c17452659bd2169c737470590321c12931c6b51ada35f42d391891af5498689187d2a4bf39cc28a8e8aa4bb34f428a8d42a4b71894658525981ae47f292bc8190e89495638588170e05078603f81e0a4a71adc5d58627175147be25a91eea4a312b42588e6e8ddb1ea405186ed0e29493e38780a2a49b1924704524b876e4926051840b0e1e491e40387a28e6f1cdc3e687a6a48b015402b8de4a48706d412352419c3e48fe2d3923ca3df01fc35a91eea47b0ef4208523b8042091a91cc6b5095a12c491bce232312387a91ac613077a11c2919d1891ced48b691686bd0d721adc91983b3061e0dea919c2a70d6e0614913515b8082456a722c6491c8948c601f806aa45f021425a80b8a45b0a9c35b830323a948ae22985cea4531adc913c30f070548963248d0aa44719246bf522180f201ec6b7521f819e031c68541e580fe477a0f0c03d011d07760ee81e503c2285a8f1c0a323c61be290bc2a70606082a8f9c7f10e41475e35b921e86fb1af435d86b723ae485c03f837d23ea0a9c8f98279243f0724123521d88960ffa903c59f0821480e35b839306060dea8fac37d1ba2485c9018df9042e346c72891b5807a47621bec18f242e475c1368e35240e346c1be821b236a37e21bec37d1b521adc8fa837aa40f0df46d49217008e457472852058c0607ca1bec37d240a346c90e81950282481a902d21723ae48141538df904da472a90ed217008e480c035472f902e1cba902c195242e475c1368e35008e480c35e86b90d6e0e0c1bf83b3062a48140358d1aa3e70a7435b818f23e60dfa90dc8190e39485e8eb9215053a1adc90b9219831e0dfa90bd1d723e6485635e86bb0d6e09f4140808305464842901d1d70d7a1aec35b80a5014e02a41bf82c5240609f4909c2812423070c1235203a3ae1adc05380a906fe0b1471a91d30d7a1ae406980d10766480c68d520f902e1e7a373c0a30e1e1b9c3d18408a41b2064386520b830a1adc14e839706fd471e35e86b90d6e471a904d1e30e5147868f0815f00fe351a903c6bd0d721adc1bd8383053a0eca902c18f0d6e0e0c901c3032403086c6fc51ff831646da8fec047011d47ee0768126a3f3051c035471990321c628ebd1fb1ca20e4c71a818f23ae1adc0f78dd1042a37e48fc8303070547ee0c786b706fe47e68eb82a7053a37e471a821503de37428fbc4530a3547d61ca8e50a3e70e4c72851f18d6e07de04181f6a3df121c23e516b810a45aa374c6e90e6d47b601e806aa3d720843f4c81b0fd107de151824283df07bc00b81f6a3d31adc182839506f5479e35b86b523cb020407a815aa3c7205c38551e182ba057c6b38d4723bf011404751dd8d6a12bc25591db9cfe462474351d786fa474c8eb82a7053a37e471a821b1a3639448e291d9828201aa8ebc37d0d6e47560c78382a3a71adc8e8c0a701520e0a8e7c2a7239b070410551cb843638d28e4c1c104191ff6412864f0de31bc43fe51c78152036c1d9837ea38b1aec33886610082010c2cd51c38d0e1b448e0d1250d4146fe00c802503d946f60219138a377034403751b9899612528dbc6b70d6a02040ad51278d0e449a8dac3031ca10df61828e5086f70df4059837a8edb1a0c1f485048deb1bd43b6519da33a1dba8d9c6830d5d07360e581cd0cf946c633f86050d551b4e34386d2a35f202c8d6c81b0eb51bbe40686ef0f160e228d5c0ff05d546a634b867f0db20c5c35751a78d0e1a928d2c1c7004d468e34786d28def1bdc3c3838aa3430e2c17c87870ecb207c3b2475d8eba0e2c377878aa33f20748cec81f0eb11c6e16a82ea8de71bcc38d519b8dde1da417c5199a32a19f28cbc80f0eb9465601080230aed464e0e882a50481464615082408dbf18741f9849489d70f540088795102e1b7a270c4e1015613aa8c7c68f06b20bda8c6c34322f6020c0e182a30481098e0e18263047d462e06d806a88f30f1c23c5189810a12f41e38480a30f04dc8c2c0ed0215460e2d8867c98c331848c0c5dd0bda31a2630cc650bc63182359c6d70d6545fe085802103e545f636b8610868f1adc1a68346a2f71adc1a351798d2a1ac23bcc8170ef145de1a786caa2eb02ac05a81aaa2e71a642105171884216ee2d885bb0cf945be0588026838f07140e3867ca2db0214689916b897e12028b4c6950d55459e06c8183027a06a28b2c4c70171458e36c86b2a2c31a4c358515f81b2060c09e81aaa2bb03640a4806a8f8f205c3e341b3826e03b408641ad8366029c0d6515b88ba01ba8acc67f0d65455e2a99155897213a28a9c6b717594546308860d0d261abc35c867ca29f036c037514d88b601ba8a5c0df22930e8c167514789a21e7c8a2c8170f69450e14f864088f3021425e8478a283155436545518aa21b2a89fc187035206ac36d86caa26302141e09130a27b12dc225913b877e108289cc0dd08b201ba89bc1870aa612e42a75135896e114c210513381ba11640365131890612d423c512f8d4615fc896c80b0fab206c3ea512b8ce61994894c6210d95135e26b84df0171449e35186d1224b2024891c81f1039448607e8156a23f1a2c352511d89ea13dc013511b8576194288cc1c90542084a88bc1ff0451) (ReplayFast.packedGroup 6 0x1dc2548c7f10e911d6e05382ce82b305645488d710eb6338410d92ef1ae91d6e9418a911ae21d6c6a4803f00d602a406e92b11afe19246c35283823a0562548c75b1a922a4401f80db1b0304e40354a9199c236049698a9085df46bc1774a919b021d6c6a48a9101da4bb46b6821725054b7e06a92dea5e7037c167529d8f7648663c287089b03360435b829d243136063ad8d4902b219d43348d771b0247f41898d6d042e03b409d92839ad6012c0854d818d721adc07180df0abe2e84661835717d11d6e3ad8d75027e36028fec29b059d36060b58d68954301fc06a826d23f9280e0d2855e936b20343c5498f86ae4a0a3adc75b01fe1984339850725c11d6e3ad81590d6e2a8457d8ab31aea0d5c1828d768eb705646ba89b5131e1d6c6b58a03074635a40968d80936b040c4da4a039ae20854977475b8eb633846ba80ff253a280a4dac75b19c235d435b89b525da35b49798d6b25060d4c50152f383c608544fc8d71238a462a976cd75060e0562974c1c90542091a501c6bd0d724ba48ae918b075d1d6e0ac8d75062e1adc9768a03136a263c500875b1036202c978c5fb25c91d6e16b81590eb60ba410b92ef860e35b2976c12b1ad20c1c1d192eb9ada086c6b852e981fe1984339804f0a124b9e56a92e182062792370c42b1af105660ac91d70dc24b9c1af86610ce64b82973c1590cc219cc2838b40a5bf09b416552d78536082a961c75f0e7f1ffc39f51ff8cd219cc28d415982b247fa94dc7f10e2147fe370835316124b5454891fea4ef029c91851ff8dc203b409380b3016a060c0c88d8323fe49dc31f8d86a4ef1b3466151ff8d72156a8ebc6b50d6e2e6a548c6bd0d7204ec09b83ac91430a7c95e476f85364732370d2db0d6e1dbc55088c90dc21adc33086730a0e2e3a370c6bd0d7647fc6ba88a11ae22a446b581db042a1b846b68279054e475a548d1ff114235c48e991cf009635b410d91f919c1228635b839306f51dbe961876f03aa4a0c548476fa5b61adc96f92c30ede22840c5838305462c6c1c986bd0d7609e45488a2b05ae076c93b48a196360e4c1ca91d311422d9c6b892ad05460aac6b78d510376085494d8d6a8edf4b0c54892c305ae0cc43b7881f0eb2202497392d716c94b9e5b386610ce21aec34386a305d2176c2fa81d50b322d6a972c6870d454a862af854ea5370df46b48d711ade032c10d8ce12542010494d8249049a023c69052c3a5ca4b9c9618766a5cf0b6c34782f8a587206c3b892c2a53b35241ca8d6902563384020929ca5cb0b6c198876f103e1d64330867315f60bac07f92e18a0e324a96fd2e105b64b7a971c68b0d460bdc10e8388a5c32a4416b92df86621dbc40f878725bb0afc1c446f78dee1dba406c80f10191c4e38980a2a5b74b146bb52d9a58a35d296bc6610cd21ae435752d185ae0baa8a9c2d706612c261c286b725a22c248a952d58d6e4b445b952d3872635d2968d2d106aa0d7c5fc52d196ce0d5c58d4b0986b22c22967c2d705d14b3672b84ad1cbd4b2604086b725914b2e0c58382a59309141218021016646da963c5df225d4b160c491e682b3020435a86b701de0562961c2db06be0cc2960c0d303c94afe15592bd897618fa40ec81f103a1b4a95dc2d706621dbc40f88090d454a966b786131af9393615792a5245a0df43708ddb042a086c10e8db919ee393495d91c7814e03648e352bba2b6391295cc0d9027a01aa952c6e1055e1af435c86b70556063c1bf83b32572376c10a821b1b7233dc020813d25494ae635b82ab031e489a95bc4c70c7d4ad625d80b8a5670a141438dd28dc30abc3708d50a56300fc95252afa5460e0a93cc4af095649e2956c6b7031e0c141c152ab844236b2954c0d103c14a06155863ea3ff03bc8ff51df814e02b48ef4d4b9a964a0468f815d1a414a060b4815f1a91352e6a58d6902c6348a370c6e125024a9c31183530d6a29bc35a821d224e29c2953c6b706360c641bd5281a5021b8415592a5002a4a7a952c06b015618fa940d281002a4a7c37082ab0d6e4a92940c6e105561adc94092a5831e0e0c18a837ea5034a0494fc18f253d4a8e05a863ea503008494051e9893e18fa370c6e123d24a860b9929d002a050494fc305024d4a760a0830523a601aa941c2d724ed4a060f69288a3d31b848f4817323ce4a040ba92828dc31b841be529b850e015403d86270c5e4a6611c920d814648343a24743902e1d0a943c8150d45349e9438d271a5d4a5e068806aa52b19247405293896212b4253849f24da494469f8e8108a646ee01e91baa5231ad470391891c094a3e0dd85a704014a364038732a517031c0608cd8a513085410d8ce8a50f09441268db08dc31adc0c7830523d20dec8e98383070a0a8c37080cb018249ac8da8d228dc3479c91086e0a50b1cac37ec8070df91b868f386e1250a05049405285a3ce049c00a806b2503086c67046e18dc2049c00a80ed00d64a0410d8cdca503086c0ae8ce48dc304a40a092810dc21ca40cd928384363392940c05505161c2c05184ad0962086c93fc6b51a0e46246814d51a45a063c8f3830523d235b46c7927f024e04ec6a8527fa3ce35b46c780ed1aa305746a8527d8c9237b293dc6b5095a12c493ccde92312379293bc2e9233a0cc293ac81f0edd49ce2d185a71cf549c606380c1243e)) (q (ReplayFast.packedGroup 6 0x102c2cf933f84220b1c179838506cd4c9602980a30e221fc43bf870f100e1e8c38688190e8a10ac1db840b0b3e083410881b505e608dc9928366a67b150c98392c526774a0c9528d8688e3184c2385339a6de3832701c28f267d36769999351258a150c983922102e602d405980ad00a61ad423e8481090647bc6ce8e111c060a5c99b80a29b3b4ccc9628543260e48840b980b300a60a3c05193371af234ec0af81831b394cde38788070f460ed4012805308564cdc2055333a6a212c425781911d354b5637e87b897f32fe496a818f1c2d4b565fc80b501664b5491c863f1c694b562a1930717f237f49628d71065602d405986b50d6e4b5470f91891c464d0c9ae8e34a63b0cac0068150a5ab4b142a1930724422fe46fe828f02e6014c051870f100e1e8c05a80ad0d6a4b5471884372666102c1da83bd26394cce05a80b30b3e16849a452d5a58a2fe46b88543266638d496a81911c594b5698393651bf92fe605a80b30c7e2fe28ebc6ed081d2fe65fc91d7030636a28ebc053258a150c5fc922d260e4dfc96a922102e602d405686b523ae4e04309933d01461c3c40387a326724cec6be9189090235ec370c3b507821b842045339a67a02d405680530d6a1b343199339030e36848c484811b3e0ed41e0840b0856367299cc0b5015a014c35a8e852312120473b83b507824ce299ec6b5265612cc99e533b86562fe49628543260e48840b9805301461c443f8877f06da0bcc0c193070d7a1aec35b933b1b1609e49c3c24b1471475e0ac91d72703060c6c851d78656475a99ec4b1030e48ca990d1891d094b560c18d9a97f30afc2a180b5016618fc91686b90d7a06541d782b9260e4dfc96286bb0d6e4e045fc8d871c224e0c13c81c10a8602cc10583071ca12fe62a180b5016602b435a822117f2082c99e92d5004a0704309932097f34b142a19307244205cc0298bf901461c443f8877f05e60dac1b3862702b20cac1838dfea7034e042a14bf98c5218bc5fc538184424e02928d2511cfe12a474353858e16028a9c1c387065628ba9c0cdbb1c720c1c99d537fa68e0a247004543816a02cc31f8542a6fb0cac5b8537b9c6216dc70f536786562e529b1d1891ca9150e0c7854323bb477414a82971bbd47766fc82931cbd150e9b18183031e064405980ad0d6e150c6fc8da91cbe3a6c8ee8e11048e070c10b8dd0a3bb4b146c3807902e6014c8ee80a30e1a20643a280a7065606ec11b824923c1150e9b1818f03224b1435a85431be6396c6c193671c1a0cac9bd84ad096248ce9198e84a6f74d9c70681bb258a360c03c8173016a02b402986b501461c343878819100e1d143d1823b0c263a148c484811cee0ed41e085a726734ce47335367816602b435b82471b97070c10b8dca8a87060c0c786bd0d6a1ae42a183af26ce4dec6c78ddf1bae4dde3669376a6f702cc10d9379842e48429bbc38717c94d9e2a192c526ce4baa2a1c4b326c64b140b980b5015a014c35a8543250635b49bb92211ade4a9405186132312120438792631af60ed41e088071af21e8c99c5377a58a4dd698182171ad5150e25993630306063c0b9805300f2028c38887f10f96150c9b78d9a8a8712cc9b1817300a601e405193670e221fc43e5818f26ea1b342a1537581663804989937382be34e22a1c1730a854dbe3668542a6db1ad4700936b8d9a32b29b3c4b326c605cc029807901461c3c40387a30306063c05a80ad0d6a4d9c8c48481076a4dac1e091ef26da4dc49b7815f1a794dc60af8d2aa6df014c2d3840b0856057c69d536d80a6363c6cf8d9d0b4e4ce29b5c19103061ae42ae86b5031e12cc0b9805300f2028c9b391890e16205c3da86b726d61b341958ba4a6d7396472a9369886213429b3c16126c14d9635a86b70d9a0cac5ce53618d6a1adc9b08d9aa6c7060c0c792c501661ad435b80c5018e02f40648d691b3636a46ca8d231b464c4c8f78d9126c336849afc32b26bb184c5cd532b8d6a12b4258932aa6b737fc9818db8a6b3184c70048059036201432e5357849208da996c6b50d6e4cb41aa835917394d5635a86b716262f941af8b6ea6a70cac1b35351816a4d3e059863ea69b167c321534b9c224c0c6e853498c8638d29a3c28f050a385a9a2c0b5016612a42568e771d364d0e2e58642a683184c74252798d6a49e299fc2971c214cf69838db1267702cc8e653398856102a99bc59f04194cd61c282cea66702d405993318b72190a997c4b323b94cb635a86b716a20d5c581532b9b4246246cf53298fe21dfa904c0a32412066a993c0a701660b3a992c38504920b1a991c4ab01452c265848b728e971f343a552118d6e36d46fe808324214c7e98f8d86a607070c98153218902370a98fc32b1c214c762408e228f33201c3cc531b838609f298cc2991ba54c5e076929ea62b1e143d4531380fe1adc12f8242a6230a7c31f530fa4aa028a986c04704ca070c0f6530b8e1a028a8a2c0a309a2451438553099bfa0cac70b530781064ac2982c9b5071934de0af8aa11a6d4c0e35b808304ba0912980c303075d4bfe0e09216a5fb1bf438352fb865608da97cc07b046d4bde114873f1021499e40d9266a5eb0ad41c652ef81be0e8c8fe52ed86ae0e22974c6bd0d761adc140827f25a70a6412352b18d6e4ba2941d2c502b1352641087719036) (q (ReplayFast.packedGroup 6 0x1c3c40387a308624ffe1de8408a7fb0a2c14a8dd6a49b49346fe53fb8a2a367a9fcc4b9098639ca9fbc29b01714ef67408e910c264ef29fac6b51b2a44dc71353f38d6a4fc489b8d912626348a9f8cd41262638229f7ce112626351a9dec4070ce219a435b93bd1bd94fb625393c51b394e3e04286b5097e12041e085430a9e11f4195823106a61af435c86bb0d6e4c449c791ef226e136413e83af27d6399451882bb16d54fae699815f1b294fa621e84d0a767021435a8481078211f435d829b27624ecc05c4e65886a10ac732534385524d0a9c8c4070952128c9288e8127224af2942d28503354f9e14d863ea6f718e410d821f26f54f9626184c71cfd3a0e21a8e82a7c702ac05b82caa7c3499492953df80a64f742048411086a167c3218e98a7bb12e42638e90a7b71ad42349291094638248f7913727b334bc0af8d90a7af4c1c1de8053081210d470553d58a2a39ba9e9c5151bc94f4604186b7048e070c95553cf8d6a1ae4261854f0172038c06f855ea7970a5c03c817b00a6028c38788070f46381c6e993cb279b145470253cb80a648fa9e4c5151cfd4f1e21a8e98a697384404192b11bf2085c9a553c3898e4f0c9e2c2a90c7d4f0e2638e6724064e529e0c4a90946381c99e8e80a66b0a241498dd69ccf131c9884d3b9a7601e40bd832b1ccd34ee05e80c91a75399e74d82910d6a462473b84b100a6028c38588170e06399c71686491d1647bc9dc8d429ccf1ad48c48e671d3639dc258829100a6028c38788070f464f0438887f10efe1c3440c87450a860a6c9d88e8b266a4e7c2cf820d042206d4179823b0c660db299ac29b0522021435a83b5001e120411d80ab0c4e4cd29e0ce9b1cee12c40298df30b4e103a733c6b5231239dc21584311cce44c474553bf9be63a6c33886690d6e39dc9dec5d90b4e2ea2989c29926254eee40387a3247d4ee612693aea76f18949c44d519aa2376a9d8c08527614ed61e093b381aa12729d8c4b501c602e272fc37d1cbd472e8e58df8a66b4c1c701933506d14ebe0158088a7170314063938b1b414eb625b91fea75702ac16753a99d0e19c433486b70bb249945d553a78d721adc2ae8ba4a74b086c72083931c454e8e71693a1843637ca9cec4a100a60ef49ce539f80a64e76218840aa737028c38788070f46102c9ccc59f0c75372e35b92b11b954e5e06380bd1a654e566fe93938436374a9c8c2a9053e4e329c7cded0436389a9c6ce23043637a29c5d20b1c454d5e35e86bb0d6e020c12182470172070c9ab538980a610c42075369801a10229b0c24b1c99372e1238dcb1be54d5e06b8280a6931adc04182a5048e009435a84c109014cf625d9203854a18fa8edc6b71c0e020c95882a5048e37a40e18bf9842e370a2a1c0b3016a4b145fc80bd0192150c6908d7f23de18fc99e45438306150a69dcd4323de3a2a2a1cbf9018e03142a18d951a76480c6cc4d3b97f2031405e8d230192368c8f78543260e36449a893611b512fe62a192c5016a02cc35a8d3b17f235ec8c4934326792fe60c1819117f1357e73f8d9f24a2129c0af926c97f3150c9838d5f26a202cc05a8d3b26660df41488bf9240637fa6afd3510a862fe469d91db258a4c1c910817300a6028c0c787110fe21f2c38688190f5a1d1438e92211abd4cde38887f10f964cda6afc173014e1ad499b91e11abe39549a2d1891cae4d06309846e9abf1ad435b832b1abe2e745cd918926731b349a051e19b52397c8f0832b049205440058236a66f3804706936f1c211c5638a80a2a3bf4c1c702934323bd4cce999828f052239549a18e5ea6674c1c7008e052686380a8efd291095a38426aece031ab9357e6cf815d02be357c69e8aa123be4d5c6e051db816a02cc35a863f265e39dc9a293209b3b1ad48ed4d5d9c020a4472f4d3b9a764ccc9a892c50a864c1c910817300a6063c7008e5f0522028c38688190f5a35746c5d2351cad35769628543260e4884999817300a634ec9a88e5f1c020a4405180b5016602b435a8481266e0f047294d3b8a864d44962930724424ccc0b980531c06028c6ae81831a75357699993510a864b1405a80b3015a1ad499e8481266e0f046bc4d3ba58a150c9839221266605cc02993511c06028c38688190e8a1c745fc80a7016602b469d8d4b1b160cac9928151001603a411b8d5d049201240474d8b9b2205746a94d3b9b3a4b142a1930724424ccc0b9805326a2380c05187110fe21dfc38688190e8a1c745fc80a7015a4da4195933902a2362c006800b1a7608dc124808f269210c46a053699b3a4b142a1930724424ccc0b9805326a2380c051870b102e1ed49b48e08a6af06e49ab4d8b82be36446c581b9049e08da69dc543260e4d44701933317f24b149108173014e02cc02680451a5e4c9469d53398a864c1c7018173014e02cc0e0938a9b3b4b142a1930724424ccc0b9805326a2380c05187110fe21f2c6ce8e1103224ce26ced3511b3a4cf49628543260e4884999817300a6380c051870d10321d14195938d046e09249c4538da6a2367499e832b258a150c9839221266605cc0298e0301461c443f8877f17f2029c05981b5260e380c9c5c20b05e64cd41b3538997f24e0605380b305954d269628543260e4884999817300a64d4470180a30e221fc43bf870f100e1e8c5fc80a70166) (ReplayFast.packedGroup 6 0x4c7c5be4d3d8d6a34f49978e9b096212b4990925a9a7b127c9884bf982f61ea403c805317f237b498891dd01461c3c40387a323ae37c49e98bf90f5237b40bd807900a64c448ee80a30e1e201c3d191d71be21ad429d925f226e14546cf821702be37045508d3ca3af014c9e493c723ad37b635a86710cd212e426184c727ba4fe4a198dec97f31ea42a186b50d6e2fe498892431be637b46fc86cd01c62e7449980b906564c62921c17b00f2014c3d48bf92622477405187110fe21f2c35a86b72486101c8c4943928760cac5cd9339173950ee2a1943b287f3a2c706943d81c64d6aa1dc17b26dd50e60bd807900a6028c38688190f5a1c749a58e751b39490e8ee87a90d6a19c433485d924b6490ca1bc5a72855490e38688190e8a1c740bd80791d224d2c071832b0376054411b91e101d209246b381672582351a5fcc7a90d6a1adc5fc91dd248650c425b8e8b1bda3a443668b9d0656382498182171b8d490e0bd807900a6028c38887f10f9619c433484070bb250fc0bd807900a6028c38788070e6602dc05886b50d6e500c2d38b99195a0cac1af86cd1c1a490c1005403a75a3a4273ad31d08d52fe605b817b0f5201e402984c1097613147408ded1ce60ef414980a30e1e201c3d1939908211ea673a8bf91bbe1ea4a0193111cbe5084a1ac6b50ce219a420394338b4e1764a15ccad0c4e32a2a01c0790986131c25f8e551cbe395c2d383bd28564e729e5c7a126d320643d64bf997f239d624f84a3094e12849888d9c97f31ea45fc931123ba145473a535b81060a6405c4e75a62201e40bd805301461c3c40387a31ca61c2c40b87b51cea11142684e93810a11f2729c0530862475a5fcc17b0f5201e402984c3098e12fc8ee80a30e1e201c3d18bf91bca500c6f44bf980f205ec02980a30e1a20643d6870b102e1c0c25f84c3016e02c435b8bf908624f94737846f08d6184c003943697f301e40bd805301461c3440c87ad0e3a131c26184bf17f239bca19846a97f301e40bd805301461c3c40387a30e1a206438e8bf90656372e9b4815097f301e40bd805301461c3c40387a326964f2c2d39303273a2fe23d4c4cb00f2014c35a87a91b963a647498e5b1bbe39540be91891cae4c448ee80a30e1a20643d68e5308d53a6635a84a5094248ca749c17b1b961ea403c80532622477405187110fe21f2c92d943f0d6a462403c817b00a6028c38688190f5a1adc9ad84451d2650e41958b9d287a3a62749c07902f6014c05187110fe21f2c38688190e3a00340a8832b1d264d2a9adc6b523121c3440c87ad0e3a1c2c40b86f902f601e402986b726b650ec1958b9d02a2000c0328129286a50f62389442a86b150ca1694351ca150ee35a918928731c443f887cb0e1a20643d6817b00f250e49a5535b8e1a206438e870b102e1be40bd80790a86014c003800d00ca0544094821706564d6c9a5943b286b037ca1e525b8d6a19c43348e771cfe1764366925b1959372e3d4807900a61ad405880b7093e372c72d8e5502fa46242628e5723ba397c051870b0e1a205c40c87030f5a11ac0039435288b4d0470054358d6e4c4c12194351a71394e35a91891cae1aec1da83b91ca6087c10b8e5d1b7611342c9804f154212641ff54438d9a3a12a1cd36f08d63a126e5c7a900a650e424f807902f64774051944128621c443f887cb2886372c222817b093e3a4e9b78e92a8831c3440c871d02f601e49a5931d2881510e0bd849f287f37cc9b78df89b9750fc6e554418e1a20643d6849f00f211ac6ce4dcb8d6a462438887f10f961c3440c87ad0d6e372c9a5832b08322df26e5c17b093e02dc058807926de372c74284711c1950fe38688190e3a1c2c40b86f902f602ac03c854300a6001c006806502a204a410b832b26b64d2ca1d943d874606a2a1dc4cb0d6a1ae42ae8c9f0c4e326aa18c6b50d6e39dc6f28e7f0d9a2e741959430a87305ec24f80b7016201e435b84c1098a39bc6f2829301461c2c386881710321c0c38e87ad08d6001c98e94379c0a4c4c1218d3d286b0924044543382f601e498e94319c0a085c9818dc08f5301e402984a308621ea498891dd2866396c0be9430a8671ea498891dd0862128c03c805302f650c6051870f100e1e8c8eb542f9ba64c4c695542d89961ae42ae86b50d6e4d9c9a551d7880e102420783b5077a50449328e868f5310c4251807900a61ea472d8ddf02fa50b472f91dd0b4e475aa16c0b7094601e42608e57077a50ac9cc939ca8571e8490cc8190f5a11aa8edcd39262638023d4c4a300f2014c0bd87a923ba028c38588170f6a10c425184d08f5313040bd80b7016210c4251807900a61adca1480a3051e0a4c8ed8dd3077a4c4c12184091a5609243d49219275d50a6029870d0e1e2064403871d0f461024a13c17b00f200341de81510656476aa12c4b90171508e9408e5ea843145472a541f81461c2c3878817100e1be43d18065000e1022a0ec5a724a5506e35a8e59226e366aa0cc63f0556505e6ef821b1c2d505635b8175244e366aa09c6b5226e482c72c4df18962101c0298df1076a0ef4a0892651d06103aa08c6b5281f02142404df18962014c2048411086a169c6f854078d6e501aa06c6491c3d502e10d8deca813192470b5407a4a618ac5d654058e1e201c3d194038862014c9ff54018146)))) (q (q (ReplayFast.packedGroup 6 0x32a4309938ca3bf000c6c5924d016e01e42a180530d6e028c8ef870f100e1ccc959838323ea0bcc9478d50a567000c6c5924d23be08c403c80530146101c33486710bb24acc992821b1be6377c6fc84bf065650149f05325880e19a433885d90d6a1adc6eb93091c6a4c662d38b98a567000c955821b1bbe4d946fc52ab9c2e4d9471a524da3ba4ff48fa51df800602dc6c591df0c92472a921d24d1c21362e00184c71b1605f49d14d8b8006490c1188d8b25660a346eb4d8b8a8602dc35b8d8b06fe130495593a51bd14aae03c80532801490e35b80b70162000c03c9395048e070c9219319050e4aaa98cc0b70006477a921c0b70982014c051870f100e1e8c90c863b0b3e086c9ce8de8a43302dc8efd3791bad362e2608003282e1ea6218800300f2014c99a87a89253000c03c80531bfa380414487a9a852028a001c5430d6a1ea4983829b0006127c6c5921923be18fc9218e5f095a367407180b9126618d44945243a65e150c35a86b71cee0cac6af88b7279d48666c5849f0536101c2548d9d27624c449284d9da7663a026c5c49f0946129c2508d9d26864ecc73740038f520a6c2a180031b1605eca0a920b282634f26c5c7a90536150c35b92271b16000c3d4829b260e150c741863f1cca4c9490c91d69ccb396472f80e32762399405c52198d6a1adc90c51d78d6a38447008e090d9a038c49980b89d074fe4741913123ae48a49b28e76a453396425b8e54a3af3a0c74884b71cfd44c670484b71c093a0e25d84c51ce538fe71f80a29b1748a46c54e3fa6d21c326c5c0030f520a6c98380790a86014c71f863f1aba028c386870f1032201c3d687a31b16475c99f8d3b276644c474183bd246a4f7a8ebc07900a61ea4983829b000638fc31f8d5d0146150c35a86b723ae48661958b9d116e1b3405c80e31d2138fe00187a9260e01e40298e3f2432357405192431cb212e472d52438e1a20643d6800324321ea49838079248634ec25c84bf27ba48d47405219898e12ec7454e3f80061ea414d930700f2150c0298e3f1aba028c38688190f5a48646c5ce011cb2397c9d88d8aa43301e402980a30a76000c35a86b723ae0cac5ce86cd280538fe03c84c109763a0472c8e09077a0a3c051814fa4321c32001c7a90536150c35a86b7000638fc0bd941501be02e40a788b69c7f38fc914c7a90a860a6c9144e3f80061ea414d85430d6a38fc98c93c5264a397c72d8e5523124f3c732ce651cad4c9614d93070a861ad435b8e7727924ecc9e6832b173622dc30993cf1cdd39de35a86b71cee383474d918906564d74742531980f2014c00187a9053638fc99980a30e1a20643d693070d6a4c6499c93249c7f000c3d4930700f2150c02984311c7e3574051870d10321eb499f8e011cbe48d49d98e56a67f1c3c40387a30e1a206438e87a900f2150c02993b308124c748984d3b80f23a6c7068d3b246a3a1299cc0030f520a6c983814d0a861ad435b933901be02e445b89330d9a4c7a99cc7110fe21f2c29d936f28594c660018e3fa7ce1ea2001c7a90536150c35b922700050d862628e3e8007000c1b0817b1a7a130c72a436180061ea498383611aba01e402986b501461c3440c87ad26324c9670093219caa4d1472f53198f524c1c1b08d5d00f2014c05187110fe21f2c00186b50d6e51049b7877f065639b65cd862717391dfe70684c31c09000e3d4807900a610c4001817b1a7a12fc72b83bd08d61ebc40387a31cd9000e3d4930706c2357403c80530146000c38688190f5a1dfc72d84bf1cae0ef4235477f8f524c1c1b08d5d00f2014c05187110fe21dfc38788070f461c3440c87450e3a000c055829b24860cac0a8800d00164e7c11b859f04924cfa921d3071c1a12fc898c70f100e1e8c98393d71c0d000e21883610f5201e402980a30e1e201c3d180031cdb44c471c400380f2014c051870d10321c7438588170df2132c203853b099210c405580b10f520a6c35a86b723ae0cac5ce932516fa05443668e6d01ce000c07483c100ca359c23f8129009a0fa408651d78e221fc43e5936f269544c614d83070422167c20743618f524c1c03c8053098e13042628d3d06c239547028e6f051e3706051870d10321c743d68e749a7b05ec0be8e5a86c301e40298d3d01460d846e0828f1c7137063d4930706c237fa11ac4cb0d7206542ae82349a7b0d842608431285238e21b0c4c1098e02ac3d4829b260e01e402983611a7a028c8a48d9b051e36421b0c4cb0f524c1c03c80530d7206542ae8d3d014608d635a86b7172a327c64d823506c2380269ec7a905364e6469bc70f100e1e8c38688190e3a4e749cf94271cad2fe62a1829d0d6e0dfc1c9920b1b311ea63d486b7053a150c1bf83931bb6150c3d4829d0d6e0dfc1c9920b042e366469b8db88f531ad45fc87a9093e4c449668dc126c51ea63d48bf91cb234f472d84b926223704a104d3d8f522fe472c80e300f2150c02986b502fa34f498891dd1cbe028c38688190f5a370472a91891cae399405c82992889399635a808326b224a26e0ce5f286a377a69ec7a917f239646ef86b50ce219a425b84bb1caa1764a1b8e5e97f31ea45fc849f1a7a4c446e08ded8a2a357e35a849f1ce644dc6af4dc18d6a127c2a1854f029a1adc20384b124a23a44042847d276244c426c82991cca) (q (ReplayFast.packedGroup 6 0x3546196800b06c21ad472c8d511ce6462474084ab24bd3546005849f278a0d8425484af1d024e3c74547a98016127c9e280031c2e0cb40058d511c3e1ea425591de9acf4cb49aa4d5180160d8400184a9095e388c9c78e2c865b002c1b08003065a4cbc4f68d51096212b46f68d618d6a48ca6a8ce1101064ac49004d3b80164cbc1b086b51d223a2c25884ad1abe462474049eda47238d2196c00b065a27b494884ab278638324f6c4af27824f6c706432d893e480a006ce271bfa0a949ab400b80060cb4005922d1aa1002e1968361000601e402986b51a6e27b4983937f01461c3440c871d0e8a1eb46b08d3b001a4c84741937f1a6e01e435a86b706562e6c45b81511b5a002c074823704920934125926d1ace4d9430993d51ced003669d8d6106c234dc03c8053065a000c4f6930726fe028c38688190f5a1c2c40b8703001a396472f92351cae47bc9dc8d38801b34ec6b083611a6e01e4029832d000627b4983937f01461c3c40387a30e1a20643a2871d0d6a1adc1958b9b173a22dc0a8800d001603a411b8249049a092c6d68d670c6610426b3cd671a8e37440258df09b5b1adc35a8b9d1736189c7484d3b9ac20d8469b807900a60cb400189ed260e4dfc05187110fe21f2c7008dff1a7638449e6936f1ced34ee4f6930706c238247008d611c2234dc03c8053065a000c9bf80a30e221fc43e5870d10321eb435e86b50d720c1c9969355075e44dc9b78d3a9ac30d8469b807900a60cb400189ed260e4dfc051870d10321d1438e82a91b5a358472c84bb0c8616e41138e5c9ac30aa41b080790d6a1adc19588b702a2002c07482370492093412592bd1ac235046e393c5009602ac0474dad85524c1c70484bb0c8616e41138e0e93db0cb46c58dc106c234dc03c805313da477405187110fe21f2c6d68df927a639b26e0c9ed065a101c6e08dcb0cd219c42ec80030d6a1adc5cd8b9d173218cc8e54df181ae023a6e0c36113da34dc03c805323ba028c38788070f460cb46d68df91ba637046f84e6da6de37ca6e0c0b727a136b610d832c93db0d844f68d3782f605d4a0d8d3c93db34dc4f68003268e0cb403c80530d6a1adc051870d10321c743a2821b1bbe0cac45b8151001608dc124824d049634ac92c8dac9a6f0cb44f6933d272527b6196836128150cb61b080030a861ad435b8e271a6e370471a922d1bae29ac70f87a9096e38ac6fe8613173632c4196821f042e38c470a84511842018c4f692a715c232bc1748e538d0e49a2715c2a326ad29ae9168dd71c6a1af435a86710cd21aec35b84070b4e17646548b99042e38ac11886130466388c53591ef04f938ae6fe82a32421370669b835306c2000c71386230976508a69bc00300f2014c70b817b1b8238d414b80a30e221fc43e58d371c3e385c71a817b0a2a4dbc7164d378006385c0bd807900a6370471a829701461c3c40387a306c238ac9838d369c5738d47139339097237c26e0c00306c2389c25d93c506c2000c71384bb1c2e05ec03c8053266a028c38688190e3a1eb46e087a9240639d46fe4dc18006385c0bd83611c4e4cf469bcdfd1a6e10d4715436180060d8424f84a309423a649f687a90a2a128c72947a98d6a48da1b0c00306c2370491691f50c921ea26a8c21b1aa11ea63d4800306c2370491691f5281a493403c80531bae39b4051817d23bf14547164e6d8e1a20643d68e6d1bfa0a8c9bc4e6d8d6a46247118079268137066e0864906c2477c9838d5d00f2014c6e092b302f6028c38688190e8a1c740a68e6ca3bf3704324836124023702736ce11263e48626e0c00306c21ea470b8e1f1c6a1454716817b00f2014c14b892981461c443f887cb26dd0d863d485430d6e24a415583831b824f1418183609b83000c6e08e6d2501370670f84c5250124a63d4800300f2014c49491df260e4f149bf84c70982131469e8e6f1caa370470251df8f52477c0bd94211a79477e3d489291cda000c8ef937b1bbd477e03c80530f5224a414480a30e1a20643a2871d23be0cac90c51df8f5224a4736863f054a4e4a736c4c51ca7086c6f249298006387c262934326f6375a3d4c0030d6a19c433484070f5224a491691f50bb21924a1b8dd69253000c3d48929260e39b499987a912524c1c00191de9253000c3d4892900f2014c8ee8e53014605eca048e5e9ca71c3c40387a31ca54ce620386690ce2176435a8e171bae38d471693258d9a169c65647a992524a040018929278a1ea40bd94188f5310c4001807900a61ea49a380a30e1a206438e87451a6e48646e5c32b1b17086c6ef4d3780f2014c001934701461c3c40387a30e1a206438e82312612372a3d4c0030f5234dc99a82871bbd34de3d4892900f2014c051939326920a949a68d368f53000c70b8dfd26921ea2494c0031b164c1c494922d1cda4c94999c17b25654c960018d8b260e24a491691df9cda357403c805301461c3440c871d0e8a477c90c832b2567192472f521980f2054400582b9046d39b635a86b7261239b471a51df9bfa192470849299b1602dc2a186b7098e24a49138d3c9253362c05b85430d6e489c260800300f2014c494934701461c3c40387a30862014ca1493ff1cad24a62608d8b260e10c44944d8b880e000c35a86710cd2362c2ec91df02f605f472f86491bae38b490c85a7097e) (ReplayFast.packedGroup 6 0x381c4508e090942374c02a800319de150c91084c50dc2028c490c0c31a5e1b9e01e92968dc3381c70283bd094248840a7463591420a7c0018cef01b61ad435c800b1cce02e42ae89208a87150c147828d1bbd150e69d8e0080c30a7c16740038a86479c03086350a861adc15383830606000c6ba46359b3a18d403080030a861adc14e837f07264b6223ec49f09524d0c72a4061800601846ce8d7680c3018400185430d6a11f43739307090230843708177065a12fc2a792c51ae2361c6b4855324451b8635a918900062fe40018053258a35c49108d87018e12c4051870f100e1e8c6af86e12821357e0018d871ae212d49114c2189824f1223ec47d0dce4c1c6ce8d5e94d7388c6fe86131c6911f623e93c50dcf01842a191e70c6b000c9754481a68e4dfc6fe447d80c24b1400184c7065a12ec53584c5093e014c6b88d7d1afe35ec144807d2801056e1de86e680c3000c96d80610a861ad435d863502b64c1c14d91e71b16357c265808508fa12049da93f682b718d400185430d6a1adc6bc8c21010a46242408d7b0046056a6bcc0610c6a000c2a180530d6a308423480850902008c1da83c1236e35e46c39263006210ac25884110f3f1e7c40b879507a9357e001933a8c6b18d46af80b700c24c1c6c58d9d8a86479a6c5c0032506150c6bf8d8727624a926afc635016e000c2a18c212762357a610c0610a86479c00192831b0e35b49ba92a48c6b01840018c210c6a0cb46ce93071c06362a6cec003184218d4196806123ba362a31ac0b70162000c941854327ca4f3c25f86350c2639ba6c5d2c50192127c05b80b100064a0c02986b50d6e35ec6c39189254a35f49819313048601f46b58d210492028c01792550111308603092c51841360e70885a71ba53086064849f00064a0c0298d87052e30849839221254a12fc19680a30e1e201c3d193b69843000c6c392831ada360c95284bf1841360e00193749843000c6c38d6d0b4e101c33486710bb20a5c064849f00a60cb46c186cd12be028c38788070f464e22030c0030a8601848f38d7680c30a7c31f88a1000630840308d5fa58a35fa610c003098a2fe69628d7a80c3000c2608c21258a2fe49838003098e0cb424f88a114d60a7c6b7828f00c12fe600184c117f230869628d7c97f3000c263832d093e02c414f85430d6a1adc5fc815b0042091c610828f1a770a4c6e94c21877a01f421888a114d6014c3734bf98006131c196849f114229ac14f8d6d05260182535c0030a8603248f38d7e8f53483c37c46358006150c35a86b71af6381491d815a865b05fc9628d8280c34e64006c05300fa1bb49ce40038a861ad400180bb018e0324006832d272e389c03f91ef27160d841be922d14d6375c70f84b71c5637f43098061043e18d4610436185564ad2196c00d000603145fc400d8006032406380c5001a0d8419693f5255638b2196c0790006026c1b0800d1a76397c06485430f520a6c7329229018e02f419693b11cae48d43d788070f460ef40298061081134ee1b0832b0a86000c06380bd0192003419680bb0f521adc35a88b727ee12dc25c91fe8f530d842a18003018e02f4064800d065a1ea469c8e5f1bbe47bc72b861319520d840068e5f0a86000c06380bd01920cb469c91ef1cae184c35a8061043e30842288e5c9953377c72f86b50ce219a42ec8e550b4e32a23d4c3610462150c00180c7017a0324006832d018a1ad435b832b17361ea420391891a764d943098e77226e368269dc7a906c20cac0068d3b1bf135464008d418f261e441c64d3b8a86000c06380bd0192003419686b50d6e018410f8b7d08a23a7a3d4c6b70d6a0d84195800d0ce219a42ec8b99001a1ad435b8b9b173a18cc00180c51b52017c4d6813f1ca10d862a18003018e02f4064800d065a03141b0939727ea385c71a8dfd00fe38b495886cd1bae4ce470f8003018e1ad4030821f0c6a30921b0c5430006031c05e80c9001a0cb406293f323b60d84983829b1c1a4eb48eb4361800602f4a1780c501924fcc00693ef0a86031c19680bb0d6a0d843d4925b287e1b3449980b90532000c35a8061043e30942288e0e8f531ad43388669080e169c2ec8cad0d9a50fa1b0c5430006031c05e80c9001a0cb43388669096e1764a1885a70d6a50aa196c6b50ce219a435b8e271cb23a449f8832b26ca2e6c5ce8e8b0c2618cc7408b99231212fc6ce85d8801b000c06480c70176150c19684bb262200349cb8e1700fe0cac05c82a91bae0d8470f8003018e1ad435b8061043e2df431ac4511c610d8619684bb2622101c00180c7018a03249fa91fe865b000c06480bd018e02ec2a18e271a820a7c03f80b90017131c26291fe8007000c005832d06c20df491689ed043649ea1b0c32d0016127c940432d8016000c35e86b50d721adc19687a9265e27b469d836106562e6c5ce86351d3644dc1d78da91a870e1c5b7436180161ea499783610d6a4b3472f8e5b231212c46af47a980161ea415491e88f531ea46c58d431aa21ea419680030d7a1ad435c86b70656370489b83af16de0e1c9fd4dc19b824e843d44dc180161ea410d92789a8735443d4832d00160d8425484af1a86396c72b941b23de4dca6a1c00b095e12a41b080030656350c9c793909a8708c435e86b50d761adc74291ef04fa350c6d6c24d1469))) (q (ReplayFast.packedGroup 6 0x28cc01e915d1bb528ce6eb8dd30d7a1aec35b827d093234ac1268a329ccb2eb46e9832b0016375c35e86b50d721adc1d78d431b1d2eb60058bf9178a2eb2718c5d50c712f165e28df1807a362e6b38149252d2f1635d8499178a0cac6c54ded8d7a1aec13e86b50d6e34cc51a8d271ace368e020915c9acf1af433a86690d720c4c1d58d669b171ad435b8b84978b1af435d827d0d6a19d433486b71bfa29545c28c591a4e0d7c020915d06262cc25d6c00b17f24cd435e86b50d720ebc5e28bad01a201540bd80791a420cac0dd8d790e1a20643a28237049207826bccd791c4e368c74580cb264535e625080a3019e03346ca4d218d72157435a8dfd1b2232a61c38bda978b1ae435e800b075e1ad435d8499175a1ad435b8bc506562e125e2c6b90aba37f46c8838717892fe699a817b00f2000c6768d0b19de33cc02a80cf09420cac0dd80a30e1a20643a28237049209341258cd919d201fc0238bf901a6023a5fcc32b0d6a1ae45fc8bad898e4a82005c6b7001602b40598173175a35dc6be8d6d00fa015414993512676361c9819313048612b46b58d21049200cc26480bf030635a25d6c00b016602b400186b7175a32a467d8ddf1af2380498182471b7638c410c8e5c9af332a46bc8e5f0016395c5d68613014e060c0c88d609613184c5844ca99af22eb4203800b016602b435b8183032232a46f284531bda005c01e82471b1537b6053806e9b174f6473b93651b1636a26f2c0031a36344c672936519de4c4c6e0c15f19b132a60058191030604946544d9d8d9a327a6bcd351001532a635c855d0d6a1adc5a38c9f06be2e525fcc6b90aba1ad435b8b94975b002c5d68e57016a4c4472f81831b3632a4309815f23b52eb60058bad016a4c4474392650cd219c42ec86b503224dac7424bad8cd2002c05a9311016602b435e86750d721adc0c181911b822eb419682471b3a0c4c1d68d66865b2fe4706400b8016000c67086b7065a020c14c82471b3a35d2005c00b0cd2000c67d832d0d6e020c14c824700424c4c33a8de4801701e400586b7065a020c14c824304924c4c981817b1bda37dc6f88d789c63036c00b8e2b88aa01ba6bcc0031af2341a6fbc0e3096e02e26f8c32d01061adc14c82471bda005c06d80b9083201ba6bcc0031a3612b467680551af1367606d8d9c9bdb05ec03c86690016494492286b7065a020c14c82470042090c1249313260619d48ff8dcb1af2379606d8d9d0626049c09c813d1a95372e07194249b8319a433885d900061ad46768d1b1a064c94689400b865a002c14c863e9b3b005c8ec4d79800633b46858ce919b20a4c01980c309934c3c044432d89920cb499d817b1a7a395c7008e5f0a2a38aa196cd791aee399c1964d799cce34f26b0c00319f637042298d5f80de34ee01f803d1a952ea60a481a88c6b00f403744c98c6a35e499d8d9d1a7618d46bc933b09922ea428a8d9d1ac2395c6cd8e5f0c2637042298d5f26e5370635a86b90aba326a6b0c515080e4cec6e08dcb26ca35826e5c32b0d6a1adc9ae4dc18a2a36a42a184531abe362e0af8d468a871ae42a14ba99b3a2ea469dd167027a19d43348d8a975336745d48ded1cad2ea633486710bb20cac5d48de91cde50747434ba9865619a433885d901b61ad435c86b7175a153c2af8dc11a76184c5d492731bca16846fb4d3b8cd219c42ec86b50d6e37e473f8e9f0b4a2e625d6c32b0d6e34ec3098bad0d9a4efa69dc6690ce2176406d86b91cfe3a6c6e58dc10a8715746f844c99af218d435c8d9d0a86132426184b71a7513266ce84c90a92457a705c613280d150e31a8d791b3a1ad433886690d6e382c28a85d90a86395c6f48e6f1d0e0cac98c4e0f828201ca2a1cd79244218d46ce8e0b0a2a12e429d85431c1e37b2715c6131951383e922849f01561ad435b832b1c1e2e6c3098da9019a028c38688190e3a1d148f04e0fa77a497a705c4c9096e382c72b8e851d0e0cac36693a69c171ae42ae86b51be2397c3098c9a9be31ad435b9366899302ac33886690bb213242658dc11be2395c7428e8706561b349d44df19be2396c74d832b0c264efa6f8c6690ce217647418dcb1bdb32a43098e5e9b971ad435b832b26ca2e646fc85a51d3d370622e860d238a01ba6cec0030d6a1adc67d8d0726be346a6c5c3a30626360e093801525711eb63d6871d000639d467d4d7980164c42490ce59019a366a3bfc00319ca033468546358a86488400186b519de381c6e980550c6a3844256877f027a1b840518921000633bc09e80db0d7238345fc807308a634ee2ab915e8dc3381c70884ad1ba601543878711100e1fc43d187cb0dc234ec70646e19c0e1b847084921a26e24847044bf99c2219c43348e050bb2360c9b6477f9c0e18d470884ad1ba601540018cef01b6150c91086b50ce219a46c8877f17f2028c05f80cd1a5e382403f803d1abe117422985d124e64db4706854f09b202426afc03d229d2fe670884ad1ba6015438788070f462fe469dc5151c0a0ef46c1841097f3384425693368eff36447038e11095a374c02a85430ce219a43bf80a3019a382489884b9096e360c70685d926d91dfe70884ad1ba6015438788070f462fe4706877f09720ef46c18e09081610b47054bf98e221fc43e586e1895a4dbc7004635800633bc31a813d2622) (q (ReplayFast.packedGroup 6 0x44dc0c38237119203645d44237a66a05ec03c8e351bf23a4402a84a1019e028c38688190e8a08dc72880031a86346a11bc0031a36036403c8e11263e06ec11b8249049a07846a342ad8d721ad489b86bd075624a41568a6b9a6623240a486e71b46052406c80830d7a1aec35b8d9e855b1ae435e83ab12521ad489b82ad24fa1ad489b88c91b46371a464c00324490ab61568187000619c433486b719e629ac98480d9119202e4a03892f89861762494c0031a36348c71a432d84860adc0058003065a341c7438e850d9a24a46a18e409253000c6838bc51b463902196c92904860adc00580031b1e2dcc196892f1a2639246a1c0d901061adc0a48da31a8601aa497c4ad266a05ec3668d67030604fc8b38079125e034c0d4492f8d6a24bc9458d8a865b002c15b82431b1e1ad435b832d26be3832196c00b056e090c6c793651ace374c0c1832c9b33000c67793651a252dce5b98d331acd363e0018d1b1c6a37e46b38da31b1d24a6121800b00061af435c83ab1252341c6f48e231b4636e25e2cdc31c461af435d86b71c0e09e4195938692531ae400586bd0756090c15b80030d6a2f146cc8dad19da37cc366892f1d0224a26d6cd991a6601544948e81261a4a22494c4ad1a66020c99a817b00f21af435d86b71be202a449481491b46367e1408245002e01aa494c0031a264a2c4944d999a66000c68d8d239b46348a699c08300061adc67980d90292368c6998d43802e00f497482449a67000c0358cf2978b1ae400586bd0756090c15b8b731a662f141968dd326ca37ca5e2c18304851b8613c81e0865b002c15b824316e634cc12184ad0dc2034c03f82b700160ab435a86b701724d7c0018cef065a12dc5e246e180aa002c1218b73056e4cd40bd80791bda34bc06086e1014534ce00186bd0d6a1aec35b8d1b1c224c7c6d182791ba2092c51a4b73800633cc6fe8e831789090e121819116e5348e6c78df896e71ae435e800b075e0adc0018e651a8633cc6eb8d9513da38d471680551b59090e35c86bd00160ebc15b933502f601e400186b51a46341c6f48e231d0e368402a838701962dcc0418d331d0a366404382430a9e157c6e0872d0fe21c4494980a29b33368469fc15f1a7d34ce7438b778d6a39b25b9ce231b420e1c74386b90d7a0ebc35b8e0706562dcc3138b769a47002c15b8e651a66350c6918d9f1b32000c6728d2b807a34aa6cfc083266a05ec03c80030d6a1ae41c380cb1b3e37e4676927b1cee153c2af8dc10e5a1fc438880a30a2a491273bcdf9097249f26cfc0cb070e020c0bd80790d6a1ae402a8d9f095a028c38588170e5239dc121854f1b82157a121c0830d6e02dc25c824304ca371e32482151b8d39de0bd80790196015425680a30e1e201c3d180030a2a48fc6814d9f80aa032c1c3808302f601e400186b50d72346c6cf854f0abe370439687f10e22028c25493c89b83034401e819b0252024426c806c9b3f020c35b80b7048609946c7c2151ba1348e29d933502f601e46e08d8f1b524cac69180550182028c38788070a2a1e8c91f8d9e9b83032c9b8817b00f201540af8d47095a028c38793bb24b9350e35c86bd00160ebc15b8dc11a86000c35a8d1b19ca4ddc6894e6d8d9a2f926e0cdf1015237046b38d4b1c6300fc8fc4dc1800637046724d338d721af41d79335000633cc6eb8d9513da38d402a8dad1c5a39b402a817b00f234cc05f80a30e1e201c3d18515248137c604186bd0d761adc90982429b5b4cd40bd80790d6a1b346b38be5028227c40cc8d8b8a7e028c94d87ca99531ad435b8a6b26122e6a15bc6bb0d7a002c15b8083054a1adc121824703860a0465480171be2362c35b82a50106091c0e18dac9be3000c6c58cf299530adc35b82a50106091c0e1800b195237a47118db9842a370a654c00b056e0a9495186bb0d7a020c15286b70486091c0e18281036a00840018ca9098e02e40688dad19e532a635c86bd075e1ad45198dad01a202e425d84c50aba49146dc8ca91b1d36e603c817b266a35e438788070e664e6410082f3042a049c0a08db89b5b000c9448cec9467000c35a86b90d6e33cc06880b9097615745ed8b9506ae327a15bd351056d1eb6229806e856f002c00182b71a0e381c19587ad146600f48ae8e409467381c71186bd0d6a1aec35b827d1b5a34fa3d6ce070656388c35e86b9075e36841c382bc8ef719c4334845308ba38c215ec6b50d6e2dba15bc00b1466399473b8e831bda37c419586b5226e002c99a817b00f2000c35b8ced1a2601540dd8d6709561eb409f88190e1a1dec05182b7057a2dba15bc32b02f601e41c2935305e6049c07381510e421fc43a482b7046d37b6195800b0d7a1ad435d86b704fa3a2c6d68dec9d17000c35a86b71b5a3362741c32b01c21ad400186bd0d761adc3398cf31ace22dc0a48da304f236d451a824f1a6600f4049806d0eda2e2273bc6b5226e4cd40bd800319de37f46e98e0d00aa12ac6b38e771d0300f48ae4e778d6a44dc70680791a5e030473ac0a30e2239be3f887cb0a7939b60018cf3007a34ac70a4e678e22028a732c6b90d7a002c1d78bad17f2350e01e8d671a57050494b4bf98d7a1aec13e93d906564fac35a86b716de28d41c3824d1a452eb600186b50d6e33bc6798ce50656350a519c00b17f22eb46e9832b1cca) (ReplayFast.packedGroup 6 0x1b0c1d4414fa58a002c14e86b723aa11f406d814f010608dc00b811d00d5053e23e800b0e22036c0f0800b031e0a7406d807f017200f433a86710ce609b494b806f03a6045c013809108260f741e840a381460ef40a7475b8f0a1eca388c0db24161c346a5470f8082462a386c03f1b0111f611a800b0d6e0cb614e83930eb60dfa15bc27f055b035416742378d6e4b4a11ac00319ed002e962800b260e08d46be933b065a35ec25483bd046e0ab46ba800319c2036438642ada60e48846bb8d6902ee0cb46bd80571ade0a3c6b880cb01461c3c40387a305520ab40e0920704190ab66b882a91ad618ec11185b91b0908de11a8d7d00164c1c99d832d1af60ef425482a91aee35bc147800319c2488406d88a1046e35fc6c2842f055a35a423e803d00d605246ba42ad80ae05dc066939a846b0ab471c82ad046a000c67d80d9029201ac01f803d1ab6058c69c42ad846a0adc8b38235056e036400582ad0d7a1ae41d5870d829201ac00a863583060c1c09342b7856e0cac156823500164c1c00186bd0d6a1aec35b8cf30e2218d45b782b5146a33dc13c81c10e1918d600586bd0d720eac38680170c691c460018cf30d6a346c5b98d988c6b4c1c31a80d300fe1af435d870d038209e4047470d85521b86183820a8c6b000c67986bd0d7609f474542b7846a002c9838dff000633bc06c814900d600fc01e8d5302c634ba156c23500164c1c35e86bb055a0adc31a854304fd18d606f829b05950ab606f829b055a0b3a2a1c03d257111f606f829b260e1af435d82b711890af60c180b8856f010495c42ad80060e8c67b4237853616e431d423580164c1c9108003046a08dc67d8e57055a0adc06e8d5f1cbe385c0018cfb08ba1dea15bc2371cae002c9839221046a0adc156c47d1b3605d470b80cb260e12041968e5500ae028c38887f10f964f14263853d1cb508de35c86bd046a0ebc0059307046e388c6d08e07070e0cac15e42378d721af411a83af001608dc2a180dd1a761eb400582350d721af41d78237055a150c31a8d3b0e1a08dc69d80dd260e1af433086710d7644e4037845d0b2e1b8438ec1c103e51c3635e93070d7609f419580dd0cc219c4334913900de11742e785970e16382c35e86bb04fa1adc71a8da91a4e4e0a385c1c103e118d606e86b90d7a0ebc98384811c221c2c229863527b11c2e9838dfd1b220e1c5bb8e0d0972032c256817b24421ad4702805701461c2c40b872927b201fc6e081910a9d150e00582350d721af41d78237260e0ab469d85430e1a1ad435c80a701564a82386d3070d721af41d7924300d6050408e8b091ca1150e2a18d20855b002c15492bd00160cb415482350d721af41d7823702f64c1c2409221278a02c405580b5098e2fe469088b9146600f46bc870d0e1e2064403871d0f464c7431d9307065a22e42cf85b9055a108c03742ad855a102c739864b1cf508de9838bac846b08d40058003046e33ea11ac2350006341c11b800a846b002c11a8921046f036c14d93070d7a1ae435d82cf05960eb411b91b504fd248698380030d6a1adc68d935f19dd08d611a800b05364ada156c4a9094239ca11ac00b260e488400186690ce634f41568cfb1cae380406d82351cbe184c6b0851a846b396c2558d9b260e22841968e591242395411a855d80ae39d2156c00b05364c1c00182ad1a0e3a1470380db06562ea474386cd274e0b3c0058da10006341c35e86b9075a157469f42ad80160a6c5e28de501b60b3c06d8d3d05364c1c91086bd0d721aec1d68237055a1574462c27f0595157606d829b0ce219a401e91ed00de0c5422e84530b9e0842156c55d1952369406684a1055915762a18e08855b1ae42ae8e030d6e0ab46548e9b1c1a0cac30981b9118a483411d4ca98d72157435a85431b3a38425e2c00b17530cb48ff48b98d72157435b80571c0a0cac45c432d898a4d0a156c6b50d6e4d9c6d842378082462c18a876e80170ab411b800b1ada35d46b8800319c2368c10a8d6a855b08dc6b68d7d001635dc99a8d711ad20ab45d4832d1b0e488c6b84ba99aee35b45d484a90a2a35ea5d4c0cb02ee015403e80a30e1e201c3d18ba9065a35fa5d4c4c70c9618e46c2859f0b6e48f46bd42ad801608dc6bb86b90d7a0ebc6b68d711ad20e1c156832d8006338406e8215043a35ac8ad8d84855b1ad435c855d17b508de0058237055a377c1968e388e8b010c899432d9c2e000c67d8da3042a36ea156c2370016395c03c8d9b02ea0ab49668ba91c2e366c0658ddf00aa0a1c051870d10321d1472f800319f60adc06e845d178a01bc700801306592f16143800319f606ec3098239049209340f08d389753397c70b877b8c8e3972196c0dd0d7a1aec35b845d22b601bc00b803d0502091215bce5f1c2e192472c42ad9c2e377c0018cfb055a0adc06e877b065929ae15286428ef7131c3bd4929808201ba196c00319f6085403780411b750ade263934f0d6a1ae495042ad9b3605d403c8e17019601541438e5b048712ac73a423780161ad415b8243065a44dc11b8e23252a3a1a11bc2b700161ad4121832d226e08dc15689291c8a002c15b82430d6a0cb489b823714d60ab25b9d137119124a66998e14855b002c15b8243065a1ad489b82ad046e19d43348ca912520c4c6ff8b098d6e0cac58449298d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc03d888111821d7c3ac875524ea39b442a81db04b1230696882f11182076c73d4405a2f203fc47e895b0cfe0f4c484840510aa188448a83f3128e24e436b89570d9639b41a68773118244c4440495791fa256c33489570d56159472c85db232315f48c6c7d10fd510164849179122a0f4c07f83f3128e220403b807b03ce09643a991970fa20bb432c858287f70fec00c8404a317012424583c107f945fe355866b0b3145e689c8914a2db19642be516989e61422199c3570665459603b807b1ced458e2798506a2c313cc8adc3f30a11455e1f6850aa29f1b6c2ab514d85aa0d6417c513989e2141a491c7cd0e9d23f648a892309e6257c343890922721a8c282876d07e623f42f98946a27344e4405513b87e6166a89cc7e912be01f403d9128a2671dcc898d19725a144a64ab86198c4e1862890c3d30a093a7e2b880268f471a043d14e9b89e6141274cc3d30af93a462b8856f004d3a2e27985309d0f13e42994e6d80f201ec1a68e6c9d0b01f403d86189d070d343654e7b869a21524dac9b5071539de15d82569ce70fb42824e6d91822204732c2d7066939760e182409cb301f403d8e589cb720343f54e598aca186a72bc2a3067a4b2a72ac07f01a602e2724c01503d9391636484949c8301240484e399d26503c1e0849c9c6b012c0f94d8381c2360a716c18701c25092711c289070e0d9a70ac68103e5384638983a906cd3836018842b08161ea63d480649c1700f40484e0981ea1cca2a6c54d09f214c2703c18901ea0552702c621093514ae2958cec9c0702ac054863e9c0333cc35981ae9bff036c021914c9bfb04ec0934df98a0e100a6f9c4f90a8a14c26f6c14b024d37a60778de5830205526efc0c3006a02226e9c2cb1ba302dc2724dc781c60b2a2e3c5c10b8e19f22bbc5770cf9370e05981a89b8309c43654dbb87960f2433e4db9853a0e4c6d443a7874e0e843654db1896e10826d6c4f10a090e5e14e80df072e0b1a6d4c0e3059d369622684209b4312943d54d9f831e02e26cec39d0d95352e0c18d4a9b3706440934d4b8746352a6ccc141253e00540354d9182821c3a6c7c29f0595362e09b81a89b0b0e5c14e92f29b07154c0d7439987321b2a6c0c38105ba45ea6bfc393053a0b3a6bcc29d0326372a6bbc1931ac135d6278876c9ad70edc2044361831e0d826b4c3c30801359e00784089ac30aac8b24d5f85ae0cba6adc2e9235a1e241c44d53838e07ca271c4b709c5352e09f81a89a8f00941ff4d438556190269fc2e5021534ee262913a9a7301040354d33876e102a13dc4c5017109de13d86c904ed34be1df844d0801349e3da84d09a470efc2004d218f220e2a1e1c3c5078619f268dc17d0f55345e15583809a270ba417b8d0f8eca1d620a1c0d9028648c2494c4551251342e076881f8276042a40dc69d06251cde39b840a8e931d249948366899301dc26448198d164aea006c4a90019205e03d92fa901f03249f4447180fa11c2403c07d2469200e259936e8fff015c94747f58cfe45e23f9c04b22fd1fc635b918c8fdb128c9cf47e780ee4eba3f1c6b522d901960298064811301dc044423980f608e20a8c07902a1103602b840c8817015c205446d80fa11b2204c0570811104602b8410881f015c207420180aa0802235c07d08d511be03e846e847701ec11d47e18cfe45a231ac13f0c691f5e40787e08ed3203c3b4473d901e1cf23e8c80f0fad1d4640d87508dcb201c37247c1900e1f023d5c81727091e4e40b87aa8f231e4c3c847778f261dda3b1c7930ec51d5e3c987568e831e4c3a047278f261c9a075c7d101d51c963e887248fbb1ffc3f647d98ffe1f8a3e7c7ff0fb1197640f865c8f9b207c3f34785903e1f72277c78509dd1f2e3c287f48f871e143e747bb8f0a1eea3cec7850f391ef63e687f28f2f1fc43e5472d8fe21f0a38bc7f10e591b8e40c86e28dd720643cb465d90061972277c7bd09dd03ae38b80ea80231bac00846e58dca0042371c6e30021341e34991b09a071a548d94cff8106464a67dc08323211ace33f86b299ef19fc8b042638106098a679c67f22c533be0709156812f01fc04b409380fe024a2ccc6810b3111ee042847a88ff021423f42478106091a11fc083047d09060418240848b020c12243438d6e0d0a355c67f0d55141e34185068a671ad429945358d6a14d229bc6b50a6d14c635a8530812301fc048408f80fe023a04ac07f0129165e34085968b3b1a042ce459b8d02166a285c6830a15141634185048a131a0c28446ad8cfe1ab2358c67f0d611abe33f86ae86931adc1a443458d6e0d121a0c6b7068133b6040912082af02040ab41558102055229cc6b50a71053e234814e99d3000c93f4ce582764c5a670c041229d337606e915a99b3000c68d4ca98006344a5fcc0031a1d2f160018d0a975b000c6834ba98006340a5bbc00319fd2dce0018cf29613000c6774a91800633b251ac00319d128ce0018ce49243000c66e48c58006336245cc00319c11ece0018cfa8f5b000c68b47a38c3a1b2a3c0c183027e049a3bec183026e47ea3bdc75f0eab1ffc3aa4733830604f409347218c4209e2388c183027a360a23ec6db069e44a2209c02308410f4603c815107a208ea1eec54f09f214da1e8ca910e410ec607084e487531f343c042378e66201c3be41e18762) (q (ReplayFast.packedGroup 6 0x85c78e53759cf64dce93282e8a6e31bac1ea536f8c7e175a741c6b71d054db631586cea6d70d648d1936787124d963c88826a6c70854790535f843a3b929aeced9043a3b6a9acc21f044e410a9abc34b075d4d5610d821720c14d4e2b685d4a69f01ac00b820aa69b1bfc3d284310812001c0324e2382ee388a9a5c6770cf6074a9a3c24704824d1616e9343869a0d0a9a0c3b7084e102299fc50502214cf601e80d100d94cee250933988d60f5499bc7990f5d45be8b78420a66b13142105049a092086c8235227854e489a999c28b0182493a997c1cd04154cb6069808e88f314b423c532b851a0802992c04d08ce0ffa23ac4750a994c8e03e861303760ae411c925705824c2a990c3f90096166a98ed31d0cf94c7e26b8556a63b13041e7847aa2f30d2c8bc531995a2040c4f05317841a007405c531390161f542be53118d6e0d2c365530f8d121a82984c4f126071a7433e51778db645da97ec03f00e14bee34b92eb8c1a1aaa974c5650af90bbe2f692e90f9e15fc329865905de1a8a974c75f10220bb432a86a2a5b706148fa52d98c2a47ac36752d386fa0aac31d52cd8d0e1a8294bc56d252d4b2e34e851aa323189c2b291910c294aee312856b0c290fc61f083f1004d4ade1ac838aa5670abc32752b1a102426c30990a4a5571f443fd52a78bce2572952c56d2547106c2ea52a18db21ab294dd0c51f62093486b52978c06165a94ac1df0b094a4e0579291803a082a947c1a507654a2e26c855ea50f448c368528386be431a93fcfd31f7e057c7af527d901646b4968527b85d61d8c40a86a4a4f30d3c939c6810c3e1b2a936c07f010609f413b861f233549963e7875ea4c70b5408182ea9fa30b547e882e8a4bf3f340af8f56a0970d7c8935039901646b49674fd18ec620547de487f83b6077c43f4f8b8aca15fa499c08312663e2c0af81631fa13e2e499807f01063d6c0ae8f8aa04302bc05680850706002a7dec5fb0d453ebe2f8857e90e702140408fae906f20dc08188729f5f13cc29b4f8f8026226e00e81ec86f302bc05683790706006c0568127113601fc0408faf20721df48254f77859e09da2d7c5af0cf9226e09f813b1f1d0de61bc8f9d113524ce03f808301023ddc81081691f79226e499835f1135497613e91df815e029416751a18ada19f28cdc013208300740f9502fa05e1a8a7d7c07f01023eba81ac5650bda15fa7c7c07f01023dee7bd925f1faa058c7c75025a336208a7bdcf7b204940be37a88149f8313a424c4f9d810a02047c0c4f90a6d22ce015806525fa1f9a448c68b05b60d548d048698d2a1aba421c16902ba3e021bcc8b306f2210c36d88ba9087224445983791f0a2334345884306a617ec35188090eca0be416a88689f3302bc05282ca908722cc1bc80ad0036049c7cc8843034a22ea421c869002600741d6834f108607b40ed90409f3301fc009801d010206541d6834f10d2210c0f681db1f3a057c81a4f858d2a1b6435748b3803602b409388b3119a0c6c92e88aa91672244345886905aa006c05681270276050409f80af00260074040820b1f0a3e647e0816311663b2c80f850b042e087c80e91df205d3f0675a82eb1f823f3a7ccc07f002600747528f89042e087c4598f871f32477c2854f8590d201fc7c2815d02be0bac7508fc11eb13e16434807f00260074040926302d222cc7ba8ea30a16085c10f8f7323be3e12931c0811d660bac7dd8fc18ec6087c9434f7b9f8205a47bd525f82ba057c7b04f9782c63e5a92ec89110d2497446882d500fe020c34782f90ece1da48d6878b05d20e240ea81db055e09dc42143799156224405680af06f2497c4558891015a02bc1bc807f01021df446883591f5f40e47d781632011497e03f926324be412e7d7815f2095498e040903924bf0d5492ec35911a1496e15081c90419496614d91c8a4ab1afc35c81d1839e074433e525180f60a143894da5877e3692208c4ad077a169c20852438b4e103a920c07d09561eaa91fc227214548f606a825f012548ee0c5833d02a948e634686d0a46f037c91ac185017148ce1d182c8a463037c914c1870171489614c82caa44712dc27252218532097490cc1c3047d34e606c8d38a427207440452118bda1614896d12d0d45160e2b285829ad3013c6b451ffa3fe0c8a906ce5b0c2d482e32792078de220428ffc695030a47fa900c7a9081147fe0d886d7063a1aba17ec0e101a63da217ac2f50caa0bf28fcc04b022147d604182a3017147b6153820aa3d30cec1bd51e7853a0e028f0c04f23bf164c0f951db809e009a8ebc59b0c3a187c04b51d5850a06e41258238a39712c42d0840aa38b02dc055820d002e01ba42ac4bd10a946d630b91b386a608c41a042d181aa024a164c2d101520b228c9d1970f15431e1198627218d45e61b782dd068144c62fd85f115e544a614e8382910306944404e7b8ac615fa736c5ab12bf1e143e9495b8db21b2a08ac0ef02a9043e08a8015021d255e31386d0928f0fa428549398dae1f8248ac6070fc1242628286770b2d23f6279876c91830a8c1c0440591fa256c20286d7127121561e38420880b101446088549103157c2ad83b31af20eb2202c88111fa256c33f84050d9618844844405880a19cc28289149183257c03e807700f60ae412b874f0f9a44a2440d17901fe) (ReplayFast.packedGroup 6 0x52ee32f86630b9d36060ab8d81068952e640581030bad4d3e06d934ea96f005c96b54b58d2e0c5c18954b38f0a2022963c5630d124b1a74fc59d0b320fdc74f54b1a4ca0bc2a57d36728e54b2e27c92caa3431a748d04ecb9d96447aa56d19305e146ce8d986d0a9571a6420d851aa953065c4c44097808e025aa53c1a50ab552960f394a385aa0ba2a50c1e705e1527e2b586330c2952761a582dd06de0d0aa4dc0470121526693282eca92f12d42ab546386b2518a8d7d1af0d41525628081530a65524e0f18e7aa92312d423d548f878e12f423d4d219a42209a6c0c1571b01523659c835918ed3b2e16a8ecaa9171a6433e5489890612d428284f509e6503aa43c4b509d15216055940ea9074b4417582d5160d5206a2686a4a8ff503c25a849ca8fb0d3c4ad547b81de042a6f4cde90ab551e6814859c89b7136c05c54778cfe1b5c3655305a60a1a92a3ac3251b6d51ce34783590da10f3e1e7940ea8e31a6428d519d8d3217626afd19d1abd394e72992d0a8df13041528247004a503a9f8c68927e24aeaa36c5e326da50bea178822a61f178c987546b87d64a5aa34c18928cf03d40ab546583aa166aa31c75d0e3551862f6864ea8bf18042b69450a75318049d4545d8fd2516e3fc864ca6db1a349b654598aca2212a2bcd870c9e515610a85aaa8a71a5428d54518d26173a645c62b1915513e8cb82f0a89b175c405544b804e0b94a24c4fd0cf9511e1a99212a88b464c1c654438be6484aa20c01903e550fe0f182ee92b719fc4ad543b8c4a323aa1cc357174d470e31391c2a86f1d8c175538fa71e447aa1ac6190c4e1f7441286d0a8670fdca18c1eb0b3550be40692e4a85b18ac91c542b830202e2a14c687225d509e14c82cea84b396c30c54238d2a1b72a10c1c90542091aa0fc4510bb2182aa0ec181035d4e9e0e181f2a6eb1a1c3458a92a62717749ba4ded832237b2082c039020939b62ee8e6c8ddb12bc37645df8bbe4c4a9acc68d274d4d36064934ca6770ee499d5049a6b24122999c0772665506e2528540801b03240064cff8cf233fa6b0c07f1ac14eb601993ac8dc70154371534f85364d3aa0cc17d02a14c263419308a48712c4921540981c6488a91bc29d246d205e1478816a79312b423848078952201a401c17f10051ffe14887fe85ff072c17f53c189424f229a4c29b2781489e0c693b09c570a7c8a54d99831e489a6c3c5dd1cf5360e1ac91a29a2f064c68b4d7d830e360a6a5c0df1a9535ee06d8d989adf036c71547e7817a1f9a3f1c0030fc535b603c86b500fa35f48c48d7b00f635bc9838d6d2692361c33886692811505e36b8868a82b0c6c7c2452b831a14aa810c6b72041504e749847b09e60f042844e6580f201ec732540d815202ac120802508f5502e26382a5017150262d385d90809501e0f38258a80b216430f894aa80703fc17854018c021aaa7d7c2dd062522160f18fae90e321c44428621057220f29ffd2cb0ef92216442888b0c4e4ffc41e807d00ee01ec12b874f0f9a186444553ff8c3e21f44428e590be21fa43fc864ea7fb17840ef8e7aa7f70a6c1085201804200540f94009a83e0004004920099ff0d0c1a4834d19fd4fe60768015004644e420042ff85fe083a9fac1c1041d4fce0048408a7e3396c35253ef8cf217529f6c651240e1a9a8ffc39523fd10361db840ca7d7035c04a53e9898229aa995c1bb265540b602581129f2f43dc87f861321893e0e7c18f9720594f9e07180df0ab14f962f785e50bf2331a9f0d3e11876189461e53e18c56189c61b53df8d3615b42e753dd81b60b3a3f8d17b04ba1fc2619c5fd0bf630ca61cc5dd0bde17b461c4c2f9866178c61753db8b0a4f66955864e9ac303446b04e0b81a2382a9ebc03f01da04e408641f1838607c29eac4f30a654f4e0c68114a7a3030c25384c8a79f19f41e193cd8aea009a8e0c68723821b3a9e4c3b908d54f1e1c18381069645ea9e2c5b7266933ee0e48cfa9caf0c1472b53c385920a6413f4d8b8306034c6c553c18b7208429dfc0f5253d37f607683011bf918ee34c85ce8c7318e405b863aa77b18ac36888230ed21f5c17b86590b5539b62b18e7b0c5639b23cfc439006a128c1db879f26811bb603c805702fa1bb49a053bb876e128c6ef87072773491c20453b78086116c03653b5835645dc0d453138d12158c98986a2a76703fc89c46ef8dde1a9a9d8c52d02ad494697c874b24a13e0e0b4815d1f051b8e03d81bb0dc54ebe33b8508a75b094404453a98ada165a6cec8110d4d0e961d28d9ca74f18ac2d453a58c560d6491c53a38d4646bc17553a183ce0bc49328584a73f4b94343862f224a1b3a909d21325c94e6e10a8ea8a73349a438d5397849a09447715395806a09342645361a6c22c229c9c14f17594e462118610a71f202c8d6871aa6c715b42cc4f09a6c63c22814c6110c1e15b42cd4f938ac615f22ebd1ad05e1174e2eb866b0ba53dfe7bf902902c63e4a7bfc16902ba3dfa9c6c6870d9d4e2e1ab86d2a4fb0ef42354ecba4ce202a75ac1e3259d3ace93e86a69d473a8c752ceb51d42057c7594ea39d463a940b18eca9d4705a40ae8ea2a70f079c2c25013886210f480953859d86109476053838df2483c204537f8d2e0c5c9504d5b85aa356a9bdd1ad0f124de615f838c9c1b0edc7065377842a))) (q (ReplayFast.packedGroup 6 0x39fc1be91890015220636d8880a8031a4ca004433806e10cc1db857b07b1584e21e803100c95116a2292d0ac230b1416180b8ac1f00fc03649b5936a1a8a93dc10324f5583614f9230aac7558caf1560b850209fc1618246ac1309741c98344ac0f010c038560586ae541ab01c07f010a126ab00c081010a14daae8cf1f2ba122de19588b6abff15bc1f38596abfb0d5c54a45c98b9219f2afdc53b0ab557e634d85d4abef15c40f4859896d32da45fd554f8d3a553a12ac23304a957b62a28e869c9b2dcc72688c4a8930b5cafb50c387ce13d4284505f8d325122424c081010645ea415c82b00c621227d5c0852bd93ea60c983429f3f3e7c8618fab049e41aa7cfcf9f049609447d44f9f9f3e093482f4a1f86b20d5c50f55f786ae0cc20fbcb73001607dc51a55f5814a02bc16355f386260474192530389f24c0a29ac3dd0a6957c61a99126a3e3013c2cb4e4da3e239341268b08abdf062407a81269c93008472455ed8782009aaf5c1ff18f54d86151824683ef07dc9b055e98c2608e2a08d41100151d763ae82e8abcf3cbc86a821b213d5796153820ca29b1a3c8a64b69975e0d545b455e386ae0e2aaf0c4770929577ea9b85369a1f528c687914c963b1a6c78f867c96172c2c58e55dd86ae2bfaaedc02d00c94d561df916ea1234244773935520a957660ed8228abaf076c9674b9197ae0d5c5c855d58152029c1bf55d3885e111c79455d18d3a512278fc2df1e3d571e05a8420a1235744ae34f1f85c2009a783cf1f2122089c7834f1f843a087c78f5323855208325bac29526452c765ba835f1639574611082151df1573e79895cda1ae086c85155cb87e2572634e84fd05c219f2ae3d08726aa3c4a004c05700110446026811096170d641ab8b0aab8b03c4079867ca85f50bc843821f1e25570e18c83129abf4b3c1ab8d5ea07340e49725575aaea51caae0c2bf26d556fe07b867cab7b0d5ca1655bb8bae1fe2a91c6a325ca548aadcc3551ab550be10e82271df129fe0ff8a7ea71b50bc9c655b7a246255aadac5ed1552499c5ec4473893238e4239916aa9bf13c4a6f55b38c4e0d6489355b190421f5497455af8d321742ad6cd9b0a35557e40587d52abe4ba2ad5c61121f556a605480a70701569e2b28614ab4b1304abe55a38a76360aac6c4d92b19499e0f39266ab430d641c452cd8c4e482c966545b8faa516aacfc1df2b0556760ef8a10a3634d9436844dd8d261b5c8d844d589ba135405c559b8ad6185aaccc3e30a0953aea75857eab2f1a6433e93cd8ae64f32acac3e30a11564e2f6942f2a1952fe2b294be9b3b36742bf537387a64dcc2c154bf8bea52faac8c38105560a9c2e9558f8c4e185aac6c41b08bd562e15c822eab1319e431d4d9d8f9e3672ac3c1bb24a30a1492851178fb61d0488b5287a50e1fdaa57c3590c4e52baac2c063045d560e2f882bf27b23e2aac0c5db0fc155fe5a38359193d55f604280b8aaf7079c50e52618c4e17c436792611f1528760f18a1caaf30c6435654d99b5a536489c5577857e17c43275575a33e528aab9c5650c2d55b60f1956caadf55bc7c5557186321abaab7c7570fb555b6a5192651f1555ae0f39569a6e63e2a6a8cd510ca1559eaaa8388aacb4aac3285563a3260baaab0c56b0d22189426dc1ff0b55134e26984daaabf0f4c6d6555d81b201caaadc1e305aa4c4aaacc0450221555e154932eaaab1bc43c65553857e28ea8dcc4692371552632787f92a921fdaaa8c2b90c9d553e27d867caa9b189ca81554b88d20f4c24a55498fd2448c8da4cf3863633caaa3c3f10b2d55163139472aa870c64358554199f60c0c1a048c1a2f623041a1553f8576193a3c2c7850fed290615f8a40aa7b18e486c553b8c4e1a3c367553989f219f2a9bc4bf08f554c62b69530a5471a6495155358552082aa99c41b08cd54460e19510aa63106c31d552f8c4e19328d0c6812341483690686a2aa5b462428d552b8d1e1b42a94c2b92a05549e15c8254a77b1a3c9de552585aa1a2c17b55238d122bda7e0c07f010a02940588fc0aa43545c1a04b638d0e1a2c3448b62aa3f15ac3128616aa3b17e455d551b86860d140419516aa3302040418344aa2f0b8c1728026aa2b15c40e9547fa8fe126aa89c2bb0711544614c8240aa1f0f0423d550d8c4e4e328e0c6270a3a17e48e0550b8d021adc17185710cf954266ba84e8a36b15ac31991b5247146ae30086b08cb713b432d91aaaa0f4d9c368550583b60ba2a81d20b25c9540631585e30c9951ae30e946aa35746ac28454ff838e07b2a7ec6270c2a194c36854fb83b6528a9e7c6b7004e0b8c9e754f98db24c42a7bc1e70bda499e3439266a9eb13cca79c3f30a0911fe1e0847ea9e313c4a2954ef8d0e1a2c5b354ed87e636b2933d2e5225f44bc405865924cd53ae32a9372a9d351343535403a806458aa73c103032e518aa72c69b0aea19f2a71c3f5093953868bd834305460902a6fc50507a644b2a6ec3c1009a0ffaa6dc0ff0e3553661e980ff29af52c42c154d581fe458aa69c69b279d5346279804f009614228f5c633293e47ac91c54cf8cfe1adc16e86970cf9533633785d4a9970b741a4512da25a4ba2a60d49f23d65302a64c1e31ab5531e10585d4a98b013c20054c3871a06542ac54c18c661a3436754bf83be44baa5ec1ff20b5) (q (ReplayFast.packedGroup 6 0x5a7cb64969f2d2e5b04b688681008207cc0e181ef19ba5b2cb6756d18d0201040f981c303de1b1c36291bb19c209f2b67d69f0252108c22d81411c76390c71e84a30a424d04b66d20f0f7d5b2e36386c508aa35bc8dd827cad9305046db56c38d7e157cb4f96970d0219fcb6186112d815b0eb4f969708ba5b060a08e4aad47078c52f569fad2e1b1c35f867f2d8204b4097969f1b2e369c671832506420c141d78d9101b6362403996c708ba157ab4fd6c12d2e5a7c34086c70d061b14b5186e71a72036403996c32d8e4c640c196a9035202dcb64961105015b2634181032b395b1e340868318f25b160f18acead87036403996c32d895a8eb4b96c1025e3454b51851d0cbe1afc34186652d8e146c0818acf157211442ab56c78d06040c567854515995b160358d39008636f2b61c6e71a7234946e6845d08aa37143cf8dbead835b0433f868313cd5b0634189852d2e5594340868313c15ade32f86bf0cca146cb5b855689df121c06b84b509c90eee9ac936d080e14ec28d4011877613bc00856a98d7e5aa405c531f8d7e35dc155931ead5b39a402796acad7f483c3ca56bd8946451cb1556bb8916100ab4dc46508ce5a6cb5cc4911c815ade22584511cd15ad6725844d1c755ace0649612ad63152c2ad49b58d1626d23c9c1830cbe19943c980b8ad5f010c69156ad8d021a0c69156ab8bda3042b54c549263d5a9e35f855b0abe152c26b56a59322079c4fd56a38cfe1a0cb50cad70206279ab4fc683106d5a7633386c710920de2b4dc0d701a2119ab4cc6810cfe331ab4bc6810cfe1a0cb4ac5f12d2717ec64356918d7e137c0d1855eac4f00e4b13433585ae08cc19a568fab5e4674b46c41b0c21136e34884daa41b15ac31285e324195a2e96195d8aadf55bc12a561b855e586ab44c1df1f1514a6153932e879b0f34294940ea7a714dc9e98530ac1b079c8975079847a0d1a776ceed086a41e26a3c0171a8d574620d85ceaacb078c89750b58c3e166282cd5d1004d3ea6263960c9f4b55942c24f09831a3ea217bc1ff05ed3bc67d28f091de13e967d2821b042e41b27d2d0590442424a237d0b1216a422c2378fa483ef1af435d827903ed436e25184a721b55a1e02980c7050a399a71ac1c11c695a1634196838d6a1b2a99bc3b908da4cdc1eb5681a8220f04005481f89e244e440f8504acff1a1c896567da2720134282432f86be0b6c19751098d163ef2811c4c725013de688490231ef159ee30e859ca6cb03bc0798532a21305a47bc4f7582d205747ba50e5a1ca169484a50b783820c3c8f650af82ee033438a5027854a091a7eecfdd20ee435c10a90a29fbb3f741118219210d3f76830821d20a93f669b292b69faf155c070855a9f233e4485785a1216d3e462d285a322113df67be816302ba3e427becf7d02d2409a7ddcfbb1ec93e367c68f589f9300640374fc59ed63f240af8fdc9f873f0c0af8fd69f773f640af8fc49f1b3eec0af8fce9ef33e340ae8f78a047058c8114cc78bf6331ab3cc1db03be2bca903d2070ca159deb3b8a8d03b628a2b3bc1e303be281ab3ac35f1ef559ce02094fe998f17c42f38cc6a5234a4405c4fa784363e9ab38c02f00c94e5e724810aa0bb021c7cf905d1dca10d4833505d849a4e5c21a905cacdf0084085566dab8a042ab35c1c71c69207e076804d103d59a6076804d0215599e0e8823eaccb07242dc820cacc70a2490456618b6619f2b2fd2c511715976b2c86feacb70a4c3d556598e5a1482b2bc3bd0952102ab2ac02b00c9594e05380b509c9543e25a950eaca311a4298564f82aa592e00a964a86630b6c198564d831a05527d9c4a709623ecab25c02307fd1e763ce8708ac9301040f981ed0c3e165a9e1c6ab0d821b0c9e182ceac8f1b5c2af56458ada18042cc564383920a84105527781da49dc0935641a39a0104b1fc0a900d558f6b17821101f258ee0598126ac73036c8fe5367a85a0afc9b349f597da065c4fa5637853e4eac8a15635885a1342b0cc3c12a6d53ae02a82faa92f0aa410845478a8e525c298512fa25e194ca75512fa25e1a8a742c6890c661b3a708c64d255615f23a4d1272a060d4cb0c45a982fe12947084329a23a1412051c6270d0e15ac9729127271a540c405881102fe0ac416087e90fb23a1495d85a90956015c05141bf865206fc3a492f8ac3715943e787dd2c3615faaf8c6272be20ebc1579502a8bb517430a552da2d654b2b19c6d70d55573602c942f2b99343e3478d0eac63169c2d190f2a04b1a3c81291a28f2738b425b851a8e071884164446f8c260a2c256846f049a001c002846d04721d2c3d8446f849a184c06784ad01121c0c3c9846eac5f0734107562d895e4d02b15c4a9077a1022b14c0f5244d0e6e0c1813f03550e461cd83910d95589e1db842707a9454e8a98788a627078c989562587da187c94b562385260d9a8cfd19f25a158869b295e2a2a71dc48a942f785b60bda903d2070d45587e16b865cac3b46b416b865b0cb939ee3ea87e91cf6586eab981d5046209e2b0cc2af0755515e2b18821104620943ea87d70de2515ab0bd3af0b3554a62fd9528ac2b0fb474d5347854a07449a34e6d8d1a39b29a6c4a3269950ce3109432a277187489d4d61832635829d6c0c1275950262289408abef187cafb55718d2e1b5cab84e7f8d6a) (ReplayFast.packedGroup 6 0x20c36086c30dae09f431f884d114e218c4b48355057614e2426c84d06ae020c863893e908f176c423886d0dae22ea436c5db108e179c355869311850bde2ed884712360bdc4554847810602041a296cb0d921b0c43642f79236224c2ed82f7108e23a405880af010623bc31f928290db004c00e81ed22fd0bde44982db00fe020c30f827704fa21b40ea86c305d21aac3ac88ef0d0a1a4c3b2835f05ee2392471c91b11c623aa48dd5f506f1238e45186810bb60e1448d88cd06aa238a48dc0ad0162029405792912042020c04083492d960c7c33d866f2ce63f72471c385015a02c405280af2522176c42b895d063e439242bc0a5015a02c405792910c7e174a29cc233218107d60fa88570a7122fe1a6827c8a7314e478648ad8cde4fba441c5d3010602041a48cff299921fe03f80831eb63d5c1258f5c8a7302c405780ad014a004c041801d0102176c948806b19e60e0416785390cde21fc1a4915d1c6207cc4a689328a73176cb1985390a3d14d605880ad010a020434a96330a6921fe34985db0d66147a42bc1f50bb63c34429c697014a004caa1806a8a3f24ec2ee893683eb22b428f80af015a176c0fa885312ba2584461937f06fe23941ab80af0026007410681f31df60864774485383ea22b428f8f410bb616942f080af015a00744a88955117e4dfc1bf88e306ae083477d41f5915a147c7a080af0026020c00e808105ba0d1c0fa88570b4a1784429887f041a3b8242bc013003a020c04082dd068e07d48bc80af014a2524441885703ce0834163935f1dc122b628f8f41111a1694456867b1235249636c958092375804492488d815e02c432080af003a084c0428f010106223478585a112b122b605780ad010602049e3834906f1223677a86131e1514e605880af26dd147e29c888d1e8202c4056807f003e004c04085db0a1e3e742a788ad12a23b8c48d850522720ffc6729325084644dc28f8eaf1dba057c76a451f810a147c3df920f2c563caa771c5db0bde23fc26c84668a73176c44680af015a021400d808301023b8cac893c7024e505433d853912593b8e05880af0d360c3c9b7488d911a3c32468d315215d22b605880ad1272153a446c5db111a1a4c05880af25264dba446c0810106532c2ed937f2d9e223446888bf0bee22b426e88ba91a3004c00e81f3010602041ab88e31dc621b2446c013003a07cc041808112aa23444468ee383c63b8ab67c013003a07cc77480af014a088c1678f149dc73b341958ee2abeb020c04095f4ad97020c040834d068957d61a58344929b01fc04182770be225344298233117d3c362f889509d573aac77182511e193d06afa8f409e6b0cac79a4f4192ca020c78880851e82184c7a396c3816202bc31f55f580fe02bc0528013010600742ed96c326fe07cc7758f772bea088c78c56c3815e00741058eff00265b0ab63cf470b463bfab61c21903e63baaa26c0831e2202147a08f470c262594a2f89589d3f187474f45f58bea078ca2692e4aa53189ca9456c1804a008c17356b78c3a165a9d7c3f3275e44eaa1bd2e9225a1f6c32a9436ad6b09fc9ad8280ad5b008c27f964d8a6e593429854e381160d34310827f050208f407194e3004d5a9e2fa9564ad471db41f484f528fd5a7e1a6969f047a5482b4fc02702a6546ab4bc3e308ee3812a18c61f07f250c2b48c27f2b3b035404854678ae207a489d51b1867e19f216cc3572362578a080c2d902020baa8a9c35722a6578a9c8c6810d0638646978e1ca6831afc2af4d739a2a35cc746502f886210f4b568e789ae710c473c47938192031c71246f5a7ee17420dec1b7037a0ba20d0c6f52d3e5a5c09f8e4b26825a7c37a813f027a33d401681290342390c064941e83435a7c37a8d73034204fc09e8cf50d021a0c08e969d0f264e440f78db7205e567456853918d8e1afc16183ab1c260a9c10d8dd8a6831a0433f93909ae71bd4b4f813f027a33d401681831ae604a40d780bb01c2390c22280650dfe1cb437a969f027e04f467a8445025214826b9c6f52d3e04a4b4b86810cfe06940ce81a3027e04f47258cf5005a04746b9843f0a421efc396920f0dfe019404d80c92682390c98f8e3ca4d31a2c93494a29ae75a7472586670d8e38ecb6484232d6a5aa4b5b84571c7a0a0c2a28e430946519c06480091ae623040bd837b1c6d597657981df143557ae57381df1429369e0f181db14e51f9632c82e88deb5a7c07f96c102965a5c6d386f50fc940be0ed86810d065a8a489c6810cfe182a3f2c6810cc6197c36386bf0cfe1a0c332891318fe31e4567811b023a146c18f8b3b05aa1a2c81782fb05f207e4af58353233a0ebc26396112c1a297237acda72d3e03fcb60814b2d2e1a0436386bf0cfe1a0c203811b023a0c7cb4e8c7f18f22b3c59d868b05aa1bd420f902f05f20d4c1d79611190253dc52e46f598f657ac2b185ad05f61bd43f2531f88a218426d3c6bf0ab61a0433f8515263e1844b60969f02525a5c6d38d151cf200b40628435283f5974032531fad3e03fcb60811d2d3a19fc0a5831f0d7e156c28a855f09720644094969708465a44b5385210e5a1bfc98f8da71a2a00b40628064a63f1a0433186c70d7e19fc305931f075e4fdc14f919ca63f1a04331865f0cfe4c7c153941ead835b0cb6396c0ad931a0433f8610ad83)))) (q (q (ReplayFast.packedGroup 6 0x380c6bb405b80b6490c00387a880b712c42d3807b052a015468f8d1d0816086c10b87a10f4e491c98a8f5d1eae1ba438087ff05e6016c9278d91025204fc70680651eaa3d8c014817502f205dc7a98f6d1ec2020407a85170a1e0e4c0e391e90786009a02dc0c500b63d5437180e70f013646af78f5302ea352e6a58f548e6f1cdc7b78d7b84323d5c6c88f5e8e6f38c42118dff1ec6115422e8f651f66169c1db87371af538c606d8d838b6a01ca6bdcdff1ec6036c03d829500aa169c3ff84b1076e0bcc3888f551ebe35ec0a08f6100e6108c22e840b11a23da22dac1411ebd16be2da85ae9abf11349e24c0f981e3cfc2189106981f10942158f4896d331fc524cc0f0a3a277a51ccf7924fd28bea1c8bf2943f287c5108a2f06be292250fca1f145a0d5451c4b0b96162da269ad11f16bd23fe1a688fe9a2725cc0818a1099ff1c3449fc93f1c8d33ce340871c960b006421049f59b9206846a6496ba4ae205a459c0bd116525a633f83251a69259633f947492bb0114089494d80921a04341894c92ab0134089494d87825aea4a4d1f9128719fc1928d56927f06846ab493b83423a5249bc6630cbe5742499cd0d0342336a496c67f064a33d2492c91b20ee428c10b8f309237246c10f82191dcd246e82a82251df123fe1a3818b068106760ce855891df23bc47f8ead043a3aa247fc21f044e3e82477cfad1f4e3ac2475d42f2b9d23a6824935d1dbd239610c821f1de522de1ab8359160922b607d815490bf3bc445b885f115a3bc445b885f1dc9238e06e960e919b109c4e448c386b2577245fcb4517260d545ec48b79de2088c11282191ded22b610e8ee090ff1a5cabc486381b6211e021806e9057036c039453589e2522a28fc34f01020c54b04837886ff18741bf43dd9f063f121bfc3f32c0504362fd810c83eb3f646c1410d821a218a0d7c3ed1b59043645681f5015e02b400f801b0026020c00e85db105645bc3fa87e10d721b0c36c85351b0206bc086831906f106be278850507da147a086c0af015a176c009801d003620ac05887e10db21ae429a80830d8622b46c0837f014a06bc042864101020f743fa810d106e233445b89f5063a0834423806b10fe3c1c76486cd1d7d20ae4928693015e02b4042801b010602042ed882b0d561ac436183191f0222ee6c0837890571a4c2ed882b103e1ac2415c925014a02bc167882a916f02047ea88b71f6d20ae49288ad0026006c0868837119a22fc05280ad035e00742ed882b03da49b436187e090ff087c1138fec9057004c052806d00fe020c13b88c3105622ec43f48cd815a02940d78932918701fc0408ea4917f106c0fa48bb849e09347f148ad8bb624e4431486d86962122431d2a703ea106c2fe88fe8ebb05843ae464386960de2237c2d72ac507d60fa80af014a11bc32188ad10c60b3c936486390da190c05280af058e08941138013003a07b4431830720c122b636195809157497c7dc48a79f0e40740b18fcc9127065c0818fcc90c702bc0528013003a218a436c0ad0162029405792910c86004c00e838106f25b2c431c2c710c5190e2ed937f06f202b405880a5015e176c9bf92910026020c00e80812bea4f1c33792a10726190c431c1ed10bf087c113822520a5190e03f80130106007413b886303e511be0fa8225044e087c05780a50026020c00e808108de2334321885f2996215c16381ed20a60c0c830485f83ea087c112846f119a190c05880af015a02942ed9291063e0b3cae6464391120204a4e95f511460d4c4b582d50d1e344a237c96503ea089411380031e1a250c321885310be09543a9919708dd214e340861f22ed190e4758889259e46b43c4864310a6263c4b5485386560e22321cd5f12d511be967888885ef491cb1541f58c8621b417b81f50bb64a9c34b96330bb6214c05880af0c7a11bc446c61d112511be00e80af041a02c405284e7127611bc4468f0a91273f041f5960288df020c44980851f2201fc2d185a108dd224e44985a30b42420a449d0c90b4a4212446c5a51e8d21b6321884705ed215e041808105ba0d1a426c1631f11211e05780a50bb60b3c9bf92a68c870bdc0fa85db2d864f7a17bc5db10ae0bdc7cc82f7108e020c04085db109a0de4b6583470726190c33792a112b921368ef82f6908f02bc052801300d60b3c2ed8cf3254d0bde0fa85db05ee211c436884c91073dfc7dd486d86f2218c05780ad014a004c0358381003a004c0f680af042602c46798d4311462594444885f12d625740ed86332979218e03f80830c3e22fa426c84705ee07d405880af015a01fc04180810bb60e049e38d430c8619bca26895d111a4a841ca821d1d5a3b440af8eda908f0bdc057801d0bb6082c05780ad0106020445693c68a733aac29c8ea704963ab229cc24d049e3b9217bc1f50bb6246c17b8847109a0de4057808301020d1444186c90a71213647588a3015e020c00e808112ba084c42688cd069219ecb00892c909b21341aa85a51df5211e0fa82f71236176c42388630c862392431c0af003a15b434994c6908f07d417b886310da190e05780b10c86007410988472d8d21b605780b10c86258444e89590c4e0d6479c4863816202bc31f945e909b020c0408f111e6a3b4a423c5a5111914e68e6936285ef238c17b85db108e1f8405880af00fe) (q (ReplayFast.packedGroup 6 0x3a8402984a5218e584c95a86fd1ec23aa43248f890a523dc2754c423218e05f40bc817f1ea63d547b080811d52584c38087bb24fe12f491b8f5d08364ad2754c1291d514ad625e86491a863dc2953c053094a431c3d587b5101d4a861478f5aa3d3129c14b924e9b8f01547ad807b0df21eac7af8d4b9ec205dc6a546e38df2483c37d84231b72114422b8f611eca3d8c14983b723d23d6c0dd86e301ce371c14f8f71252712c42d3840a9b8f47a47ad8db91ec21be43a1811f1b8e092497c88171f214a0e0aa8f52a3d30a648f44e6f82f23d942518e6f1ed618ac8a44e6f82f23d941db84a30846102c73787a4a4ff431c7b384a109a1492e262811f053e3e9c009810d1ade3dba718c45d1c6148ce14f92b4a3bf085410e8f5719ba3dba8a0c3b70962109c2cf840b262a1c0401891071eaa45047ac8d831d7e3d728a0c3b70962109c2cf840b262a1c04923805722823d7406382211eae4bfc1838f612c86016c7c48f5aa283109c018910725de3d52883c0c5026201926c1c3091d42038c08f8d1f1a3a3d6410b8f5f1eae48cc1d181b184de09ac8a0813f036135ee8638057061237fc7aa8f6302f2109492546e1852257a20b9c0dd1b05047e6bd8f69023e12940c88f6c823f477c6bd8f69218e4a0c0c18f55023e3d6402a81730526399c38b91070dc2066a883c0a701660e141c382cf1eb91b860c886e11ed9431e06480cd218d35ae2128d6a9af7047c7ac91071d4249fc7b792931af63d72949d27f1ede047c948c21d1eb14a0e03c81891ea549fe8838ea108ba029c6c15107a20e477e0c78f60a20f477c7b7811f1eb205cc0598293031206440c18f531eda3d5403c80c5220e49fc7ae928325221ca40cd5291823e3d6402a817324821eac7b384b3095e3dc47b28451078e4f12941c3851b5149fe08f925f84363d628ffd1431ee147a612e8dc6a3bf047c10f8f58a3b7120c272516f8196031c863cf5506123a8208fc0a70166431c08f8ee70416005c2dac5b500d5431e05380b30252441c750806b002e3b9c105411f81663a8408f91c9218d047e8b78f6f1d42014c0b980a70166167c2dc85bf0b7a3dc47b284b1031e06240c18f611ea63d5414b8079018a38349858f6324ae047c1059643036a3d6c40b824905723e0e1658f5c823f02b468f8d1d040e3e0c186811f1efe3d5a8b7cea101660894376cf571ebe0c1c8e646e1814e02cc09491071d4201ac00b8f5f0dda1b847ac46ed9ed6441c75083091eaa06247a98129014e01ac0208f5705261bb410c8f6ea29358b42a091358f2e1e92376c1311d4204a49db8f6300e6115422e8f651ed2033437651079ed604c40c18f54a1cb097416550c99dce590a863c2111f063d5a860c2251eae3d7c183876e9f93037c15e4ef189420ee42364529a7d23d6a184cef10a523dbc06c8f5f0292368c7ab82231eba4d3c1d1830927860c927a0c4531f9244d277ac6451ed13bc67ac85291ede3bc47b88f411eba3bd4387908584323d5a7a0c5291da53bc67ac8ef11e823d72841c64b1ed13bc614f80d91e6a0b3a294c5291ee23bc47af8e2b1eb92dd62568b74a09305dc80ec30f1ec13f662dc8f6f0156029c05480a51fb23a8406e8fa71e033c047b44fd98b7208947b74fd581c63da425184a51f9b3aac7b24fc58252049a7e0cf6901ba114475082271edd3eee7af92ff1ead3ee60208f57042a38c47ae4fb788aa360a7d9c4550b7e47142104fad80260214052810d1ece3dbc037845d1ed2115477d8f649f4f036c05c4fa182ee0a243d54f919ea60c9c0aa4f8980f60a3c9274f87850e0a347ae943d1eb53e0e10b8f5f060e3d627bfc3c323b53de63258f6e9df73ba406684a11ed658d417b87b89a8f0a0c142828705163d6c7ac96651ee11d1e20585a51edd072e0e481c1069a09fc31081cb068e09dc1028207004a00840ab87471ed2038ca48854d25211d1e0e4834d038209fc30f862104923d6c2cf8327036a132c2518efb1ee20a443a38423084a351c7b14efb8392070413b8f57040e4d247b7896b044a3a824b5c1c9038209dc7b484a300ae09247b78efb1eaa03347bc834f04fe1b044b58e0987263d7a3a3d2f90f521d1a4b5c1c91eb601ec0e581b500423d841a083ad1c120a3c0aa930b12d63d4a7bcc1c9038258e413b4f499eae088c7ae4ef19de23d647a0cf5f1b4608547ab4ef18a523dc415485b9041a005c77845298c4614a279fc6491ed114a606c813d0a523da479cc45d00e514a67b880d9030614a47ae92b900263c3405b92f31e6b0e8c7af4f118d9a506a786d3f726b63d64783c7371eb53c063258f5c9df73d7c77d829f01b2452277dc6451ee13bd60a48f5e9de345747af4ee9885a3daa704c17702f63d547a983071c113b9e1838f5e9dc712c42074edfa96e01ba1e6c4bf07993b761de83b91eca3d8c423c44f108d3b5666e8ed38c8e3dba75fc21d042a086c7b78f571d42192466e8f689d63120ca874eaf8a5a4622755c5151ed93aa69df8f5e9d4b05d4b148f529caf016c7af4d9184423d5a3d4d247081d0bf675084351ed5016e02d8f550f0204fc07a8d911ea63d740be817b1eda3d841ca91ff1a2e0bf4294c6491ee1016e0ba817902ee3d4c7b68f610a1e145c68f8d1d00b614a47ac405b8a2a395c7ad8f652bde05047508f6b086a04a4040805b1ee2) (ReplayFast.packedGroup 6 0x18ea318c62302e60c042e990c90b911736145924e8b9305cc7b785af1ed246f47ab83011eca12c47b18429076e102c3d0925701ba043408f8f5b1e9206e49fb829b096a3d9c2ddc2cb04921b82180c301096e3da42d7c1730b5d0c060b98f6f021a017c1808f5d043a088c7ac8f570082070401383bf07965922180c1731ede043408f80db1e1905ce1808f6908ba05ca180c3091eaa0c040bc8f6d0a2a3d9477d8ea51ecd0c061848f55023e0c047ae80db1f5a16ec2de85c91ee23db425f8f0c8b770c247aa8f671df616ec7b245c986023d741848f551f5a047c2de8f710b9211546b783c71f663ee47ac45c9894a14ec1808f5d1bfe3d8c26583091eaa3d9421283b708121e943cb85411cde18ac3188d7b0ab223ea2dec4c1053e3e9a2ddc3011eba036c7db430180be047c68f8d1d0b763d947af84550282383c093807101561444180801922e116ee2dd8f630086116c7af814100e116ee1db84250946351c8638f5f00ae0c247aa805f023e0504093929f05e63d8420487a5248e4ca49278e2300f23e422dac4a3084a34ca2d7c6451edd104677393fa87a337b47b640e781ce0c1c9fa43619eb605dc7c443119ede0d8406e8ea106223d7425d925f01524cc21b0cf6f06223d7425d811f06923d6410d91df1d410d2615485b9262d0cb61df8d5e86233dbc25d8d1f1a3a038c14f8311065a139419bcf5f01c636a41d2862105950cb62dc8f591c623a8421184571ed63d8c0188f5f1c563d5488386e3042e3d5a188c4bb22850b1e79a8f54848f05e4920415b81c648ca0a8d1cd1b21039e75f8f58814303ec07e8336813b0194002c0050401017e050805f1ee20aa47ac801501520a7c7ae821b0b6a3a8202fc15b014203d47a9807901f203dc04e8d1f1a3a091c7ae829905363d6c7ac80e700be1cdc750821f1ede05442dd8f6482a33d6402a84b12616431c0628f691b063d5202fc0e70142091c7ae829b1eb2015407a8f53053a3d8414c8f5b065603dc1a4815b00f202742e6930b02a23d942d387371ebe3a84062805f1eaa04fc4d941518142091c7ae829b1eb201540ad80f51ea601e404e80e70b9a4c2c8638f69053a3d8414c8f5b065603dc1a480b70046108428a84511eda3dbc36685a31755039e07a8f530142091c7ae829d1ec20a647ad832b02b6039c90d8150848f3afc7ac82471d42008407b80f91a3e34741138f6f1ebe0c1c10785bd2cc1091e05080a9002a16d20adc0a1016e03d47a9801b02ea05ec7aa8f61061248dc1538ea124be3d72050c01b023e056c05c82471ec202847ac82c71ee23afc7ae8f5f060a0e4cad442c7803602847ac815b0e8e3dbc07c80f71a3e34742d7864082b7091c7b080a11eb2015407a8f5300f203dc04e801b0156127c208831107a23d941638f7106c2131c260815b1ed10b1e75f8f5d1ebe0cb41c98347058d0f460508f5908220c447ad81bb093e02ac1238f6100aa03d47a98079013a039c26184bd098a3db47b38f7102fa184c38a83d10eb60c9c9e48edd1d42086c7af832d1eb9056e7b68f6702fa3ba40ad4411848e3d840508f59218e10447b48f711d7e3d742e3cdb91ebd0c461238f6106223d7c182805a8623127c05582471ec202847ac805501ea3d4c03c809d1cce47cc1888f711d7e3d7470482ce8623039c01084c71eda0c44a0c424781ea3d4c07b80e700420d4c12385c723e617242638f6d28320cac38f45c9848e02847ac80f901ee006c68f8d1d0b9216bc7b78747823e087410f8f5d1f4e3a822e4c641048d171e123841101ea3d4c0bd80a11eb2015403c80f901ee0274011801b023e399c24f80b90b8e3db43a384a30b911d1e01180f701f2091c07a8f5302f601e404e80a11eb201542088e670036047c24f80b90b8e3db47b48dcb01ba3d74391c21b1d41171e68f8d1d094a12bc7b48f6501c6171c99a8fc11eb9104600d811f0176431c05c84bb1ed1091e0508f590036047c7b882470176431c05c8f69096e12e425a8f651eda10447b3471f84823d6a208c411226a200a372c8031ed9091e7b880f51ea605ec1a980a11eb2015403c80f7013a039c01082411eb60cac2e682471ccd173625984b11f99172628a8f64848f47cc0a84241848e4d0c12040a19dce028219bc5c50b9a19f2188c327048d0286010820a813b02741418021041602740508f71052e4072050c021013a0a0c05082131a3e347407a80f906220c3c7b09347254102862e484c51eca13047b383bd098e3db425d8f69013a02840738023002a006c68f8d1d0b3e16e47b7842f08161e8490d86e5064e545ca0c833701fa3d4a372c09d050600841238f5b051e36647b045c9813a0a0c00d8021023e02e42e482471eb60a3c7b0820d1fb23eea2e4c01b0506027401180150042347c68e951709fa083419bc5c30b91027e9a18cfb069102761418f59052a3dc431f8f59051a3d6c1418021048e0a547b884c11ece13147b283bd098e3db47c38f69051a3d6c1438f5d05263d84050809f013a039c011801500360c9ca8b833d066e3d4ca0c871f0e46491c3ad93c11ec61fc47ab81b70dca00bc7508dff1dd21d1a7c3c2951ee2047c25d8f86a3ff05fc02d83051ec114a642a8ea1094a431c2948f5d23fe3dbc2268f632c263aa437c87c70a7947fe25e864523fd14a625e85291ec636947bc452990aa))) (q (ReplayFast.packedGroup 6 0x114422b8f651ed63d8c8a080e6836301841548f71001a3b4c0068d1f1a3a06c47b285bf1b620f2c0e593f52a9e0bfc7af41cb82e6364475041b182e63a840d8806105523dc400682211eae039c7af41b180c20aa47b8800d040a05cc75082211eae3d7c8f08f6322823daa030c00d02e63a8411086ec801b3d741808f6f001a01847ac85bf082101860d88f691eba047c1638061094e12847b88f67053e55f2030c2cf058e072c7ad828d00f605cc7508f5f03623da48638f5d06d6014c08f924f251a4cac179823b1ee20a7c03080b906f20e4cafa423b9eba072c7ad828d03623da486381731d42014c167807b0e2a1f0c163800d023e08ec7b3808501720a747b085151e223db211dcf5d06d6072c7ad828d03623da486381731d42014c167807b249e4a3499587130e961c543e581bb04d6184c14e863704760d7c7b042cf9ebe3d746bf8d4a858f072c7ad81bb051a05cc7508f5f03623da48638f5d001a014c05b849f098612f42628f6d1ece3dc48ff826b80f61c4c3a585ba839705cc7508217085106c67ae811f06023dbc00684b703963d640d8935b1eb606ec22884e906223dc4a04836b059e0b24381829d04923d8413587310e6a495c3cb86e1102e3d9c7a98f711d5e1b92135c2c902e63a8468f821726563d5c179826b1ebe51dc18f41cb853616fc98b41b186023dbc00684b708a2347468f82fd06223dc408f935b1eb60a44a04836b03760b2c14e84bb1ec212142478f671ec612b430983b908da1ebc3d8928d0e961ef4995823b06be18da006c36b06023dbc68f8d1d1eca072c00683111ee206c416384e506920cdc25881731d420a647ad84bb090a123c7b38f630c2610ac23693cb08150d261de83b71ece0c247b142c788ae3d8c1db81731d42115c7b180311ed6108c258840b262a1c0416342fd89ca11f427441b18b420c047b7800d03963d940b98ea105fa3d9c1848f6308563d941808f6f0396003417e8f6706123d8c1db83111ee212c41b581731d42014c20592470b8e06c41678f611eaa0a6406283608613115c8ed41b1801a05cc750811f1a3e347410b82c91eae06c47af42fd9eca0c0400683111ee212c41b583bd05fa102c3d09257059e0b2414c82491eb606ec37042fd82e60bf2006c1cb023e00349ad8f5a801b3d941b581731d423da41848f67273a1e9c37490c706923d64146932b001a0bcc72b43499eca0dac0b98ea11ed20c247b3939d0f424da40e583011ede047c1a488071ee116868fe8f5886133d947b484a302e63a8421890c703960dac02983090b423d6c1678f5f053a3d846a587a91f11168608f935a8613072c08f808527ee3d647b283091ee20a7c05c4309894605cc7508431218e0dac029805f023e0a5410b8f571ebe0e8c1c98f551ec205dc1848f5b1b8e3e24923928d08161ffc00382f31f8a0192130d6430ede09fa0e5cf65016e0b2c24f80b702e63a84029805f023e09242d082cf04c209bc7ad8f5700f606e410b8f591ebe452c1c98f551ec203140bb8ee7051e1c4c9fd92d70e96072c40b92828b4302dc16784bb9a3e34741d28f5e86d712ec7ac859f06023dbc1b580611ee2169c7b285a110aa16bc7b49409227a381416445af86d6509c1808f6f06d601847b884bb1eb2169c7b2859f0b4221547b381731d423d6c2d78f631b4a02dc16745af8c2612b4018843d266e15e430645a189763d641808f6f06d601847b88295023e11447b485a126b614547ad8f6d00f6174a2d0c4c3097a3db47b3807d0ba50dae25d8f590b3e0c047b781731d420dac6c782cb1ee202dc141829d0532169c7b28da51ec600c42d0860d10aa16bc7b494090c3a126a2d7c1731d4210f49f045a186023dbc0b98ea1084611447b48f6b218e129c6e382c7a20e0b1a1b5c4bb1eb20c047b782c30b5e3da41b585a11eca16f47ad807b051a3aac2e9c44d1ec605cc7508ea9254d16f608f841926b5168625d8f590b3e16821b5c4bb1eb20b0c2cf836b1eca16862d386391ee10dae180859f09763d642d78f69023e21542d084c306d613147b8436b9eda3d9c250807d218e0e140b98ea100a60a547048f610d9a05fc38983a903fe0daa2d0c5a1017116be2cf8f6f023e0c447b885a71eca12dc6fb84510b43007c21044bb8b3e104213dc29f04f50c060b98ea1060243047ac430182e6087c75041738b5e167c0b985bd1eb905ce2e983011ee205cc7b7810d023e18c47b484bb0b4118c60b98f788b5f16bc7b281731ede18c47ac85a50b7a08747ae45bd8b5e3d941808f7102e63dbc086811f02b616f47b48f67218e128c21783bd228e102a38fc7b909a11b8e021806a8c6316bc7b283011ee205cc7b7810d023e0aa499185d3017212ec7b4896b0c963e0a2e9c1731ede036c06e8f008b5f05cc7b783011ee2492c7ae85af01ba420a2d7c3011ee2492c7ae84c502e63dbc086811f0b4302e41549290860305cc7b783010b3e16847b285af1de9172603791c5160916be06e8f40860305cc7b783011eb242142d78f6906023d6406e8ed51eba0c2478344299eba3d5c184c29921c90c062e9840506023d9425881731ede16bc7b491bd1ec610a41db840b262a015c1848f5524b63d6c148863120921c548b78f5d24b21722318c1731ede4fec9fa8f488ba70c040b98f6f0c46043402f85d30c6201040e080270ae6) (q (ReplayFast.packedGroup 6 0x1f2c65e8cb7173e176c3dec2bf0c4e0d5c3de4d0785ae330e0f19568997b32f45d0898f83c61d7616b83570eba263a65ec1e329b255a416b8b8a8f9732ec6618c8103c6536223ac6c31e7a32f423a8edd0d2a13e42108f370a3614ec7038f81179e11a47038c810f962e3ca608b8c8f9711a479f83570f96530463e47cb90d2304c59f87cb060a043c0d68f431ef532f63618f3d197a14ec7804cbd8fc2176c68389151aea3d347a782bf197a2e2c16b8d42997b3d54315862719793d563de8f5386ae2e2a7a7cab3057e2bbc31387bd06ae2a5a7a6cd75179d3d261ab93669e8b03042644f43a67a121c8c583609e83040c4d54f3f86aa0b6c8124f3d8a8a3c0279dc08d02153cde40f8d029e6b458c08e80ed1c213c46149828f21013c3676f91389e0f390413b4f019c0e3a1a77dd19f27153bd60ae95e29dd32a6c556938b15dd37a6af685451bd13b9e6f285589dbf041c08480269a671a3469945358d0614d276ec4772d5907de35b81f69db701ecb434ed9843648fa76bc4a924f93b5636d94a69ad7128c6b54ed381b63b7a726d2151c993afe05e96549d5f04e493b4eab89e259f2754c6690ce218e42ea84c50d6a4624940800a9d4b035cb5c4ea1884a4eea739c34f2c152dd602a8b749cdf1ad49814e5785be5392271c44b09c538c6278853102ad38ae02591a49c470a6c9184e118216043c0268e9a91c7051c4714e0f80920f0424583fe873312d48ed41898102062426b438f871e0e62607c2a51cb90d861b08c0f086a10b42138f3c86c30d84707843f08723d0a707d103088a3cea1b0c3612209382636b85569bfb187426c83eb092937de15382109b970efc90e4dc7878a340a6e1c5790c1536ee10692590ae216626dcc75504b5368614a82009abf04241f7850895d7496c1a04ab395662baa0e9c20703a52ace6af8ab29b23132cb234d8f8c56515c9b64afb87be141257cd20b0d452b562b6913a95672b5457d86d715f21a1c36d8ab3057e3ef42fd8811102a1bc43c886510996530a570c41b0d3213c428d4ad58aae2b8456a8e9b1d623a2a6c1c6211d0535fe2b184da9af72eac89c4d5f8a8a2b821b0c361221533de3028cf69a9718049bf4d479fae13942ab4d43991e4c4c6444cd58afe49944b54ccf8c4e18ac6674cd399a6189466a4d338ad618cc2d545d38572174a68fc62728b64ba268ed2870c990cde3158336987301ec94c4c2f89e621cc35a868322721514af68df32cfa03bc75885590efa381c9ff82dd29a621525d5c77d0ab52d56b608dba95a703b4ad64a6b8bce55824f1c67f29f125ae16b82ec91f752c46c348e583c652c44424817857e35021e2c4f12272141402683ff00460f141e083bf0a36064409d929f024e37f40059308900f0734991480386b24d9a115c73b04551ffe0f387d5235a1f942bf47fd8c66566a3e5c31910d11f0e2f785ed187d1ef63fe86d48f5f16e4a4b47a987d659ea08fc4ad023d1e960548dc28f2f278c0818ad2812b034c04a476f8db64c423a3c6272ae51cde25784090e6b5b34290409b8f421bec204809b00c91c8e361855a8e2b0d541af8bbe8a7b12ac29e4703895611aa376c2332a3d1b965358d43068119b6069866b808a0242073d3e501cd11f632f866908f918de31b866b1db6085c821466b8442085476c4637a07e3b5c10d903c8c63010403845d38be218ac9ec93fc8b9b173485e907f042e3d422e6c8e51e16089482d45c795ba284c9fe8ade8b7b065c08194448b7704745a845af8d0e16865728c77227203fc294943f194d14a6a768c588977018c798449faace193a238c49d09320f04a07442980460064085441182062b321e8c085097e48a21e5c4d909390dae7a68f4f0d9a3cda1b0cc0f087a3d121a4d02306f90cde2ee85631c210cbe16a927a8623187c2cd43098cda39ca180c233065d0b3e1ac9512858f035c047426b8d061b2a11dc6790cd60c4a0fec4a502fe1eaa0fdc2ab2469072e245847e836303bc0ab4173819617320a8c0cd1b41047e1dc847081cf30e4617405f81aa097c912405b8152082a006c1c11efd002600681731d42039c06f8f55001204c47b5400980b63d6400481b1023e003407380df1eaa02ec0b98ea100a6085c7ab8f5f060a3d840bb82930f5601ec7ad922102a20e1402f41b1801a3f54073415180b63d640b98ea1042e3d5c073825d0591017e02d8f5900120bcc08f8779001a039c06f8f55064e0dbc7b081772c45016e773800981ce00247ac84110d320542004c00d01ce037c7aa80091eca14547b6817901c63da42528f6b02e63a8422293e7023e02ec029805b0362106c59288fb00bd06c65aa840500bf07ec3d5405b801a039c06f8f5501c63da40048f650a2a3db408f80bb02e63a84029859f0a523d9c0fe82468013047c907800d01ce037c7aa80e31ed202ec0b98ea100be10c425192432c56103c7b88f670b3e4fa47ad828d001205e402d83d082a3047c907800d01ce038c7b480a902e63a8468f8d1d0822167c99785111eca3f549c4411f8f7e003407380df1eaa038c7b481731d423dac22281310a41039e7ae80e700be047c0a88ee7024d054608e8f5d001a02a40b981511d41018625a8308801b003403080e79eb205cc3914061801a01841548f711e7e01841548f71001a05cc75081b104423d5c1138f6f1ebe) (ReplayFast.packedGroup 6 0x10403580a9239203e40e085c50b72170cb2445c58e1617242e2470bac82010403580a9239207047a781f28b8b010403580a9239203e40e085c52c9103e622d8041038207cc38580f90082029403582a9023a473207cc3e10e160aa48e681c12646170c7ac804119e60fc485b80f900162c72385c04119e607047ad870b041a579405780b72d0207cc2c695ca9eb707049fa844f008207cc2c6863a9eb307040208c211eb2082c05b81f31bf30f046fc4f5987820704020870b041a02dc0f98df987d611ea38ec4a11ccd1c2e34d8f59089e01049ef871d0b9e1c2c31086770ae637e27acc04103821c3405280ed07e207ca38ecf5900821c727acd3df089e4a5a7abd051209e169c8234d438dae505c2a28d4286930d240054f558d46202c3f48af90496185a7a9c6892419068e02381f281cb068c072423983760a3411c4f4f8c064f7a2e4c4551f6616fc01285c90152083268dc08328150cee03c8d1a8317062c19d88ac89d3029c05a84e88b03158c0f185809e9b0d2c1a04f37a23e4494a394e5ba61e396ca8f405b80b601ba780c6950c1528760ef8a1c9df7444c32390dc9dd30deca8b88c099a701ec142924e999f333c6694ec3a58608ba690cd2128591b4e0ea92ce8b0317842c04475a9e619dc89d427588ea09d43698c9d04ea11d43618f3718d938e60cb93789bd3158c47244718d9211c237bc3550dee1f2a6bed37b05e12fee15f94c8953b1a2c9d1481da35e4b42369ca9d0da6207416b84750b5e17ec9d14b9591862e0a54ec47504ea2b6a4d7c60326c5224608189a6903b11d41a6827517291b4e07f827508ea44e4636427588ea3ba440e8bfb04ea0d543698a9d112226ba551c6c30aae157c29d8e38935f2a7407f9139135e0d5416d8d7d0ece1e2440592e2935f2b641aa8891935e1dc4198815d11212a7607f913918e91b4e5fd8ee904ea0b6c40e84750da62b8c17587590eca453465946d397f63ba413a84750d861b4c2fd8a9c935f1b0c3c48821071626bc9c54a9d8d160d544da86a3032a20242ad91230a764e2c57246d386aa0b6c17587590ec646b43b288150f124b8a13acbfb08ea0d343618275103a3ba46f48aa31e022e7489c8bab0a760d643699213104246b42fc85ed1d8606bca418a9c9d871c6c54a4baf8a92156a551cbaf1546518c38d81950eb2156c89195a29bd30d3423a80ff1bd12fee7748275069a11d440e8b0316a22fec29d8a891d863bec5a74bfb8d86156c0ca8bfb1d8703fc89c8b3897f711bc544481d84ea11d440e8b51103a3ba423a8bfb15ca0d546be878925b935f616d91ad05d603fc89c8c7697f72fec40ec34f0d86207429d8d7c903b505c40f8ee92b822072580c43f084e3b0a40ec34d04ea3ba423a881d17122a2496891ad0f123cfa40ecb01103a2a2271cc19503e92c5603f827684eb047423a8b1504ea31da36ac9e902062b6213acee904ea1b5458a8e392d423d3429d83570da6209c3c8816b2bc53d361a786c31e9938e613a8ee9069e11d436a8b150d8638e429d8f4d824a2faa71ccf4d1c7226127a6cefb13ce065c2374e3986ae065c57196210da51b5671c86d49e87006c08546d588ea31dc23a89dd1dd21b0c1a78d7d0a7609d42de83570daa3cfe15f92ec8dab1e1c89186d50c4e2aca2dec2bf0b7909d623a834d04ea38e45c44d7d8aae35f42ad4e39903e505a6bed4171afa350a13ac11d04e92fb60118019022509d61a78325024a047458a86c3069e04745f58549069a11d48f286c70d7a1b24124810f152e3efc79f8ebd00a609d42af900d276a0324aea80d301be40240048ffd02f60a240158bed1c72402a13ac34d152e043c2a98fd302be002413a82711fca08847fe4f3f821e0d3423a91e5152e3efc79f8f43007a00240af8fd29e871b0c2af8f4181ba01aa79fc6c70d7a1b2406c93b49e7304740854ee99e721b0c1a7834d08ea3ba479b913901fe2f8c5b78f3f178635d4a768bb50be62f7279fc2d717c616bc9d14f39869e11d45554d438ab604fc6a14f35abee551a780c34d08ea2e22774c475069e2f326f4d139171134be02785931a5d090e03c82429a93047418f44118822277254bca971e8225f254bc103152d350e0c18bea997b043c755918497f711d41a68b9c97db12842644beb9fae06a42ad4ba581ba3ce25b8c18327692c567559185227126be0ca95fa88eb0d3479e8474916f37a489c481d82d605948a9447588ea32041a78475227203fc79a8bed15de0d345d28b5925a20d543ac91ad24ea1e241988161071511d627c8bfb0a6611d41a7834d103a22dc5f5853b17463cfc79a8b56916f11d463f481d869e22dc1a68bfb179e2dc427c85330a76458c07f8f35155a0b5c58a82eb06be20743ac48b789f22fec299853b069e0d3445b8ee9104620345638acf1aea547497248b789f22fec299853b116e4e2c1ab82d7197a208441391ad0f220bac0ae838a916f13e45fd85330a760d345c58b871aea2dfc4d788b7288653cc5cf49af869a13e45fd85330a762e1c5d08b8b1aea2dfc08e91c1135d32f69c58d4928912fee1a68e0697d30afc5fd47cb86aa0cc223ac34d1e7a11d43618f37188511d634a86c308ea1aaa3decf53179d11d61a7834d08ea18047808f3d0a76176c3e58ab3155a2bbc3de8a9a8f971f2c5f48be703c653645e747cb8bb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x294a7152218d6e512a6e3c6951b8d45262f894569b1f17c46c74dbb853636ea197c68b065d14f60bc853c9f43032c7d0415182f205422a0c1790a8140be25791488bd3111c817428f894658d20dfc28f037d028e2f480a2a1c35b2cb4f4d81aa32548200dc083003602b405788731b0112fe0cb92b6822b438423d80b5022a12fa8b7d2e5172a2042872c0b521c93e7628e89e89edb10742ec4efb8d6a3e748b744fb8046107427d49fd8bf62cbc6248bc12b6631324fccf6d1df5270e4fc89c32a8a27f290ec35f12ad3cde3138f36a437476ca9a9530a41b1b04361827885a309b4168520ba79a4342902ce9b11fa13cc2a391af07be11ea501c6db1405407e27c854529553e3636d81a525153dd60d2814a9e771b6c8e644f787d218843b6894711fa13d427b8f3b28fd2bee2838afb1dbd24263338908909b3e347ba884d203d47fea478eb108c947f65998ecb158d47ce34c841b09e22b4c89c51e5804613ee27d95aca3bf012c01351db8d324a928e6c5451af54716190863104690be634f82f8a38330bc5ff4b81aa1a186429d8b80a35f43848b151a58c4209aa7b8c56d0d3213c47558dad07ce3dc28a3d3b3271d43c62b69146a0a31a0c8284437aba63cb421b90f0a3471a1c368519f86b2255a8c9c10f001145be27c9596a2a714744f0514d87ca5ada106d25b041944168829352a28f0fccb5b44ff89fe14c244bcdf3291e225a618d11d18614506a4f853b2ca144d66f9854708f53cd630f8f34841b083414d8278a24b02a405b84e6a23f048c085511795360d5c5564aeb8d862baa889cf1f2611442e31896070b39441602d8464912b458c44a8e9aa207074413c44bfa7aa12fc8705101acfa042a872d1692c9e4f52870c4f327a5437605380ab0a9d434634186b509e619f2726d3931c994326b3e8026a18f00fc2844b1d8d06447458e50c182820c4a85ec31306ef0ddc6cf50b784ea09fa823cfdb0a0e14141f18ede9fb713d488e8edf07ea142a2b9c5750cee15cc618cedf0a0d30a613c81a304f92ef633b85112bf12ee60b592d0970311a47454b2b89ae411c05c48c3a8d2527244bc545259522561ef8ede8f874b3c8c992ec85f33d7c17c45a989f6565a17cc2f916561f0c461880b10221f543f486f10b52293c9338ab28def05b412d42f98f86230c404912310221bc440587e90faa092459581f50dee0d2c1c286b7064e0be444a8621172a305461486db04d5225660386870c4e564c7c5874712ae518432684a503720d9406788f124a116a63438627225a3e2c32695a700764cea17cc327112a225c17c9461224e4e343268289019e16a2595cf5f0f862af459382d50d0e4e8c07f913918211f0e85b8c348def1bdc3e18b2b0bda1a2c5dc8abd06b2304460e916301fe1c6c3ac95b718612cae972880b235a2cac552871b176603fc8b18bb496574b9440a879110121d94891868b06b2255c1c48ab324d20854a9247c38f862b0416a90c718312afe8d68819a9b644e237bc1f5165a2c9c7ed8a8325ca53dc4088a23163e0d3417c862120122ca217cc62716510b6e38d8aa483eb206417c8c3f1702308c61581f50db622da0facb2b177a0cc43ac82db03ea05ac1758abe86630d7c8919275234614ec85e833083eb07d437b853b217b05349ea42f99ebe206485e90c105b60be4863c68b15824e8c07f91631849430685e8b2d1506394ca6a8b22a17b2bfc54a868b05aa4e8ca6a8b7c85f30d7c16d868b118620243b282f8a16f5a9c5604819982e2dec60c8b212d562ae41af881902cb059472950858db64a3a5cac62720111f0e3e18c3491871a8c972868b16591c561aa8b0d06aa1c545b54355972a0d544618b2ca10709f40e381a2a0b7445c9fe50598fa61f34ab9505189e2565a827d11d0a0d38469b28e109ba302a46e841a9815602d40d442b7856e09e2824c6111ebe3a52823c1a70abd16069328580a087079ca5692f4a07b065c1c6501d83aa3e2a806c4691be5402e310947ca0131bc4b0d864e9fb717b45954fd981ee4a7a7ebd2f52aaa54fa7eac66d0216043c079876c9fa7038c9fb4fcd876e0f527e2c2d501fe4e8a7e0c21519d53efe0ff85e727793eee93982ca9f73040c9d14fb79fda3aec10b8fe29f67181c49c4fad8c4a54fa7cac4a308113e463ea91ad0fca221254ec2d515393e1e312864c9f0708847824f7b8ac617742be4f798cfa0cfcb334f73999e4402484c6790cde19d433d85d52aae56223c2c60707da1aac36089088c5329ac3c2864e899b18a4266864c9ee31a0435b950b2895369e34195c50a0638aa455cda72bd5229e45388aa9edf3dbc0b1815f1fb53dbe004815d1f293db6322864b21c13dae30990d09ed30204a1548a7914e05a40ae8f729ecf1afc2ab4f659ebe392a7b1cfb102d241327b0c6db0ab53d7e2f88c32880348b400543fda27210041fe861d26c5170e21285c281f30edc2da96bf07ad016e02080f90382016c08e86309ebb0d341a04f5b8c263bc22e4c4a109a24a7404445c5a23a14222e1c3b71eb1045eaa7905881f303e40e085c30b8a17240e0804127ea083408b81f3015e3a44b244f5980ae12c49244f4f9dbe14222e2c5c527ea04742e143d980720f62385c039076e0f622e2c0410b89140635a867d09ff140427f80268b9301040f9856d2c9117160e092048b87) (ReplayFast.packedGroup 6 0x35d446ccc2f1b59076634581d90d46202c8d69240903327f42fd881906c753b434586a310221f644cd868b0d46202489188110de2236446b8bd91766189ca9d8957099a2be4326836506c6033c73a499ba8d6266a40cc9fd0bf6188413a868b0d4620440ec881917a12a4e301921a93fb2a4c4fe868b0bf61a8c4049123101646b489c80ff0e3655145654a93978244e407f868b0bf64e645534a8daa8a2e4a510c6c92c2d27fe34f860e93d33cac79986131e1d26d68dd8dff050126861188e5a897f0d3442484bf1dbd266e5358bd291ff0dfca338fdb29e520665ca8bd88bbf0d3425fc2e3047a45ec47f81b0865f1874814967a820313ccaef93d4806f0cbc01b8101134214745948b411b5a47cc0d783d316c2177c5ad4101806e040440c89e4820300dc2fd810117aa065c4da835919250406197851d006e1a2c2fd81010d4620543c8899b097e30f24cdcdad07a61a2c2fd86a3102a1e448f981af13fe177c25f8cca820300dc5dd91f31b5a2fd40d783d30201206601b86338d1617ec27885071f8a2aca080c5df17e100de01b8633133a00dc319810129da266a080c0370c6617ec4cf84f122721414080897a8c6700dc19785fb0a3a20645888b3b16422ce42a284f9168a52ac3198b3e90330cbc28e8037103253b40d78b1e90330cbc28e80370bf636b41e98819164e59fc59648199b5a0f4c6ba91f316c644b459a4633a5ca202c3f48633293e449c2348df3291913de89694370d0e2a4a16dd1631d36040607f83d3286d00de2fd868b05b613dc01b810089ef17ec16d8abf02030b6c080868b0bf628f4351880b235a53ec55442db85b613dc27894ed13ae06bc2828c2f13b113de16d868b0bf61a8c40587d5235a13c489c850501fe0f4c38d8a8c85b71a2c19785fb0a3a13dc16d86a3101620248d69123227203fc38d81af14410b6e27b832f0a3a1a2c2fd9139035e03fc351880b235a0b6a27bc68b0bf613dc35188092246202c8d687d5065e14746d6913907a603fc974871b157a2bd48f994730c662bc227bc5fb03b31a2c351880b235a1f546d6913907a603fc974871b155d04062fd84f7103226fc34580378d46202489189e880231a2c351880b235a1c6c934803710121d9416a94eb0fd2159472c912d03b22014080801090331a2c2fd86a310161f5440c89831b5a53b455a48198d1617ec51444f78bf613dc40c8abf8d161a8c40a8791157e065c95b8ad8957f1a2c55f48198d162afc55444f790320cbc28e84f71b5a06bca7691c089ef1a2c2fd86a3101646b43ea8dad22720f4c07f92e90e362af427b8ac890331a2c2fd8819157e2b3a40cc32f0d1617ec351880b235a20644cb4abf85aa3ee24f4d19f13d12ad61e98a8da5d2262a540c68b14532afc3514a21aa8a2b0240cc51d035e206455d49978d161a8c40591ad0faa13c489c850501fe0f4c38d92e915cd0cbe2fd832f132e268458d86a7102a1e4440986f3101646b40cb903d13862aca50fc23d1b01278640c8ab2932f0cbc55989970bf61a2c35088150f220cbc8a382bf2b42324a4d1c8411909265e19785fb0d161a8440591ad132e2acc38d94a317aa03fc0ea93af1795265e2fd868b0d42202c8d68bf1156621060f194a2865f17ec1978841132e0afc96689a29387040c58782f090832bf4197869f064617ec51089c3156a278451285fb13c2210450f49e18d4e20543c888110e7e28a2420c69f10822782514c2b525ea076c117812b29d128862fd89c3150228840ed85fb0d4e53a440880ff0e7e2c448ab8b0d00c6562a4e1c9c30d4e202c40888150faa46b439f87912cee3e2c5148a8d056a4bd4178812b045d270e54089c3162d2bf62fd8afd24fa1a9a587c22102692bf619785fb1502040c4e18b170c3e53a47598b1103aa2bf41a68b0f15aa2c6255aca93057e4b324e1c56503c636724b7d2f502d61c6a197c96f13860cbc79b85fb0d161a8440a8791101646b415f838d02d61c6c4c94ab182d64de2197c9bf065e25fa4b7c96f0bf649fa4b7c5fb15621a2c350880b235a25bc55a4ab1938617ec34586a110221f6440591ad0d3e2ac434586a1101646b49318aa895630c8c5358ab12c4a498c5f74ab1a4c62ac271cc56d0a690ca61f38328956b282ca948ab497df2a94031924a957f2afc40549e1835e3dc430790fa938749dc4e189e10bf61a2c35088150f2238e45e849c3a4ee17ec34586a11012448c4e1927f0d161a8440887d924be29ac5f752778bf61a2c350880b0faa3e2c93b927b03c6261293dc5fb24f649fe34586a124fb20543c88e38a4f749dc2fd868b0d42202c3ea8f8b03c62aa293bc5fb0d16557c350525f8d3e0c8c8f995aaa49744e497e8f2ea493040c4df496fa9f625ba921c1e303be282a58ccb19261e189472d881104621bc49598278a38736b41e992e9166a2d246ba8c2e99a336b40d794ed185e2cc250fca2d143e470a4ffc9ff097e334288bd11715dd49065e88a3d294a2aa24b7c71b020625ba765c42b1e6139165438b3d2c1a28923d2c7a51ca926f626c85050d8639141e68556865f3b2c9c7832f03aa03fc9d789bca47f05ac97a523591fa5a8a6c7c68d1b1d150625285408bd3108c2f4428f819a0a3a74fd14d1d3d476e30191da912b21cc44a419d8a9606728a6c56f229948ce27a95949ae305d49628d70a453)) (q (ReplayFast.packedGroup 6 0x8367d584fe8407080c10645c98186172204acdb901293e660a984f69e9f13c47a74f3b823a351a04ac0951886225c6204f2f82460fe41f3896e822b46bc8b18e9b078204526dccdb90129388e283967d28f50b7e7e1916883a70b7c0e94db99a8e047404a4d47a2722cbe755911e94a701440134a45862a42122c7c62715dd025604a8b2f012a00442fd858f0d160b54351880b235a291436d8c412a0a1ad493c8a5296671b6c34f95f10c4e1d260d283210e91291604a8c428b1f2b0c04ac0951666163c04a85fb0d161a8c40591ad0e3603fc8b18c4e94430abc32848819b721d7a2c7c095158d0e8683a8f2f0442435204ac1af01290e5e30f8280812b02540088a031daa12e427291390212594c05280a901c6342c0d2888103c20d2c1c14095835e1a7c19080110db602541a792730ce608d4b038504812b1a7c19080110db61a0404a858f1f324f8c5228d470abe069c1cb83a11c4601cc58c86cb1f8a24922c7c0110db61a7c1908a210bf61a047ed8f3b1f723a6c8b1858f0ede3f0a7edd07721ae08847984fc58b1e36b2510d60700e64bf406c8a2107653cee5628f3b00213f0e21481149f732a045984f9d852a4f427c3c69924410ade0ed92688407496c10182b69f071a7433e830500153df6a3493429eef3e7460c4f738db65a0a7b8c6db226931361649090988f311c62680a31891134e269849c9ed7020c03f80a5015e3dda7a5c6e70e1e09f204ac09527d6157a795c2bf1e553d1e82c8f8a9e6f1b042cd4f2d87ca0cba168c04705a13cae15c8a469e4f03fc2e24f0fa21252cc53545c5a2c21712782c2b915f13c0e26a84989927324cb25964c9dff3df47e18008879f51fc02282c7011e125405583ce9d33158474c4efd88b6141277acf8723724fc2777c5630b553ace16384949d27193440cc4cb1031396eabf8bda9c8b1274a43849a992711fcb0c90e52825322e64986271915374e05480ab0c81324ea1d8c929b3b367421684451e8d36767a58435221934763138c9497df5a4413c46098c12039c7b94b938bf22e4a58cc6b50d76002cb408b1893d327a49584b6197de1082484c41d12112cde5b08b3699a305d4b2f4ccba31256b4011952c909b21347514c2f8d32460c56945a9a0be16a4013442ba0264054215901697eb4e147624bf19d6e085475c4bef816a47ea5e5c47f001648548e9949a909b229c10b884c96bf2d7c77c4b938bde27ea5b1ceff084e3bf25b0cb611e0610fc8544b61888a10e477e4b5fa13210c484e4b5b83fe21325a6d2d723da0eba5a0cb4126ee3bbc10d906a9683423c7c19056967f3bbc83e843120f52cde78290ab087a42e2594c0bf241127a6594821b13d12ca685f8f6b21b12c9e5938f03085a3bfa593c435088a42c258bcb171e092c6e78290b3086242e258cc49d1d252c5e855842b21652c4605480b303552c3e12e951095fb0aac9574af1805a00ac00448ef818a066a474c8e902da23ba522c0e31ba5268e5e28b77084a2ea221dc9a3148a111c21d8f26948b3cc421e90ee886f10dc5224abf8c4e347255ec61d04d52a3606e807293f327e488a90df0c924442522cf3121f210c487949fd8c424ed24f0c0b724dd26f687a90a50b4a43fa4d1d0f91e5a1104876496f9d22444a2e2d3af06fe0fcc30e90c328fe011c2e29467011e02ac06b940f0dbd22fe4cd889690331f543f492e92a96569a37bd2f5056a076c37b47cb87d226f227bc4f302020f0429b403785ba3b7478f401189ee004401b8b4129da2cda319d4491dea4b4227bc011006e2d6ca778b670bf62acc972880b0faa2d045a691631d3603fc1e9916d274512fe2b09464806f00442fd803716222d143138160806f004425f8cd1006d12fe01b80110bf612fc5af92e510161f548e18b3c897f17ec00884bf09ee3914310827522de2d1227bc5fb00222cbc25fd1391b5a03fc1e984f682c30afca81403782c200dc0088b3b07e63a6c5a342db86fe4ebc89d810702123a420b0c0110bf6058459e96a7151505865a98a8b05b62d1a01bcb3300230d8c01b80110d1617ec55986a305aa4e8c405881501fe46b43c894a303aa05849d784bf247e298225fc01115660b542fd868b0d46202c8d680372a0a29121c5c08303b301fc92e403782c2004434580370bf62acc16a836311fe0e2c0ec93a2871700dc008816106c623fc5ea436380222acc34585fb0d46202c8d686331345076634585fb0d4620543c8816b256e324a0b0c01118921a2c2fd86a3101646b400889e080374ebc1f9946703d61712008c1d9003600444fe94ed0d1617ec35188150f222024891880b235a5514532896f15b100464fe81d90bf6206425f868b0bf61a8c40491232a8a004456c401b93fa006ca7681d90bf61a2c35188150f222024891880b235a551456c8ab10e35006e00d89fd03b217ec1b1868b0d4620543c888092246202c3b884bf151a1f2c0b0838a897f1a2c351880b235a13c46ba85071b5a03fc1e98c2f0e3644b456e401b93fa188413a868b03b217ec3518811006e0d8c00d801115a22e5456c40118d1617ec35188150f22202c8d6871b02d6004495b8c88803709d42788d750a0e59f46d6801b07c630bca8b84be87170e2c95b88be956b020c03f827e932f46ec77c48198bf60d8e4cb8acf002231e20ecc9fd0bf620641b181d89337) (q (ReplayFast.packedGroup 6 0x3748e88b1892131a7c7968094803f007c48485a89ebb07541974aeb85a63d72357c6af23562baa356c6930d5948562788695242736b428383e716c22b4a908c601127148262f382b903fe5a2ca7d520585ba3d728e1c5f12aa1470615c877aa37317ec7824eed83c6549c3a991970fa2541432c88849dd717eca144ead8bf655323bdc1db04aa1decaeb4a43857e290a59fcb3f1dda11142168eea94870ae4521400d801a5912753cea727363ab28cfc7910ec61ddc3194a4d94462d6c5265199abfa2a928c1c1eb03d2009a8b6c31d0d2e0c92578caf100c9370e2128dc2a2c319f42c592009b871c1c3cc9247076e16d41eb859f1b8544d607683c31c5544c6360849ca25b490c55781db1485447e22d9606a23b180485a4fd194be076c5684f6180fe021424c4eb5a5565a222c0c5811d6929261bd800a8f471b6c3d1423392f208cc4db43bb9ec22b3c7b08fd1167632042fd92e51012448c40587e9235a13e435a911d18f20eec52e81db2bae54141788b8b05a60d2c8d08c7b236a4b821ddcf611902447463c85fb1492187c1dd8b8b1ca640e40ea89af18f6028c97043bb8d023d847e88b3b0bf632049728809224620443ec869d09f21ad416e8e6f234215841dd8c7aa23b17ec972880b0faa078c7c592e10bad3f467b08acf223a07543458fd0a23b0bcc1988c790d1629242fd84ff28d631ec35188110fb229ac63e4f618a8a3d82889c50f0a2e071a888c5130a1a071a886c4a1101d441615f82b9147943d605b93aaa1db01cc5d280d92c8d43963158fd6a1ab014c02b8f28a18f0b848cc50bf87e659ea85cd3af012942ceb528978925f131c49750b18bf6449a855c6d50c561e5a7b7c0551edd42a603693b7218d1ab630086aca057415c814850483a708f40e94fc782460fc27b7c1bb051a30e2421cf6f20563dbc4218fc6a11f496caf28340a10b14141f38edea0fb15bc83a507babee009c0f58e9ea0ef187c00b81eb011a39ca83ac123004d416630f81eb07f251e282bc61f0ae207a42cd50298cee50c488e5017a376125a570c1c715c13bd635a900a86530ca461848fd990e329447e8c648d431a8440886f11de9405616d80949fab13cc7ea501387e60cba7eac6b50d065344a7f4fcd8b2e166402781169f8b0f941fb8f1e9f87331c305906c9eab0b247af861120d93ace0f181df14193a4e0f181df14252fd60ef81e312d910ae2158bf498c310a49194b678d821b241d94b598c4e1b442f795b0962b4a1ca9f4ae183a22fba565ceb309352b26b5f8fcc957f037424e4a858d6a3842516c67b2cf928ae3138e929453020c58a4a25a23a2bea40cc62712ae2afc40c8820941f1d2c71548058c223a523a5c02528810ffe0f784fe86630cc400842398e9608e2198c5ed06610f3626c83e90aae1414285855f079a4b0424b433186620ffc402868b16b120161ff8a2b066228a45168565225a0f4c351880b235a196c40282d516b10ffe1ff8a2b0d0628a419886db144a18841a78d831ee62b945ce85af141d28965128a2d94564054514c33114562acc5b394ef145128aeb538a2a944b0cc4512957b24d128ae1988ad8944b58345164a09869e1b6c895850486634b945038331069e20441ff86211729281eb538ab2907746b44204331a5ca202489188110de2202c3f487d50d0e0cc41938a85140e15947c586272b2655344ab958f0c9a033c0bf81b9094a4944a2c883a940f2a14972880b235a2acc4208a2a86634b94404912310161a1c54283310aca44b41e98a09243a2894b0e8a0694134b9440587d528b22822198ca3714da28ac1988a60950b4b9440587d524ce2acc2b28f8b0d0e189c7aa48bf819e45121ffc5ed07fe2a1434583c103aa48441e98fc515850ffe1e081d5225d0f0604a8acb18b62b2c04a8c4518a222fc04a8acb18a23114564869f1faa36b47558df30a8a3f0c1e083ff15c231827eac0ff227231127e1cacb012a2a7459a4f79953a2d4a74cc27506a1395e6d68e992611384634184f31cae2252565ce112d4e2b2a708cfb92d4e17ec3438ac5156644b46dcc3d31d3535fe0ef8258941f1a8c8968565141d324e315857498c7141cb3e85052c96042a2bac5e11afd074e2ba81d289eb13d4acc430986121e12599c6032209295e9648f78848705f41214a21808a3f52508ce1122c513fe2fd84fe941f202c40483d32c3913fe27f96a714ad13fe5078db914ae025436d8a2109fe405c50896a718a1284627992051f86324c16f44ff94ae13fc04a90132d4e4b94404912310161fa41a78c63166645e45088c50a027295cb53901294431b6c97288110de213fc1a781a51daa280c29d84cb24260d4c51083aea02f5a9c6224a5794ae2b2a80ad37529bd295e04a869f226213fc52b8ac725ca202c3f487d5069e1b6c5618ab325d20f4c59990152be22b140d282dea02b2acc8bc82310e8d295e04a8ac8942308c45c044ff94ae5a9c5658a5709fe17ec80a44ff94ae284427f85fb25ca202c3ea929507a63f12508ca57158617ec9338a10a02b499c27f4a57812a319c04a8a57202617ec972880b235a2b2462881db2805404e04a8c449fb749949c34fc59d362b12508d6a714213ee6b538ac29b7336e4b538ac69b73025462d48d191a21022507c09518cd13feb538a0e89bf37346fa82171a29039626f806901c9) (ReplayFast.packedGroup 6 0x10bc0d68c7f05560a1c63c42ab835a31fc2fd8c4318da1a04446856d19020aac15c8a5d286600dc737442f990231ec0518c7c8557553463e4287ad4e2b3a0d6c1ad26fe0a1c6408bcf055631e21a8c1ef059241b20d6c28718f219fc0d68c6d0d6a310c1a886a9062e1b2c5e7862118fa2974acf862719010d461a891a914ba0ae41438c7903be0b240f7906086a30a1c63c8c6d0d6a310c8058bcf19020aae63e86272d8a560a143cc6d0d6a06b4621861d1902256c5e7888d050e45341558c7b26ce0d4c3de8acf05ba0d0c1a8815320f62972155c61d0d2e19fc35a93a90ada3f14a9c42878cfe31b435a81ad188618743658c8112b62f3c34b86010d5231ec9b383530f7a0b743578fae835b2b3c14381ad18f60d44155437d83b60ad41be435183b60ad42f3835106fb1fe44008751235a1e4412d82f102d24bd21a8cfad18f90aae0d68bcf069e0d2c5678b8b05ae297463d95050ebe1f743768c7c835b06b45e7834f06962b3c6408b8b14ba0aac63c8d4b18fe17ec0ed903885572e2c16b8a5d29ee31fc9bf85db2ad631f20d6c1ad050f09d452e41ad8d861a6c124838506a206b4124838506a20b743638c6d0ada39ba0d6cacf03b609241c28c7903de5a9c63f82870bb621fc08781ad1126277a143c2b50ffe1cec3c495d9071240f40fc835313be0c647d7425d9392040c55c42398b9a58dc42f41fbad421e5c7a992e683973c7c40d417d8ce250cc30f817d229a42d42cb83eb03962a8424891bb16e62f1432587ac83971af40e5806f10c602a46f8827c83971ad433886690f5a072c23491890906503c6748bc5098210bc2e793e119b1072e0058e4d25fe08d20bec6b50d6e187c12481fb284205f40f4825d0b2609949b090271c0a12748ee84692312132c66e8ce9248a2ddcb2f8b73118a336425880351a6e3d120bec6b703f650849628d6d0d7a1ad433a86710cd219cc30f8249164e0fac1f289b52cbe28d4548805503960a0446293930066120ca3787e3178a33640be8f9c83971adca108a9100aa020c35a81cb0116124412f800b175a2f145b984a1019e0a1c3248cd9278a35dc5d48ca9077a1c0c0be8e3e83f719c4a1986bd0d6a1adc30f81fb04fe475c39081cb1bfe002c6cc939283f71af435a86710cd2187c2c99603187207ec13e8e05093a22848c484b501c6337466c8ba901723f4cb2f8b09053a2a442ec87b30b4e0cac92941fb8b261ad41248aa1055607ec8f78cdd226e002c5bb8b09175a32a495f922d07721c0c1be8a910f62184c11c41fb8556022c550861f0b26580c33894330d7a092424a84810b8607ec8dd915d28d64b4c1d589ec83f71ad48c4924508d2597c5848b73178a33a490f8a9119b2128c0dd84c103f61ecc195817b24a112061558aa10a8623245b942ab81162a8461c867128661af433a86690c3e092464682ab075e120451991bb00d6016c860946b0c0e27b40088cce89031af4550861f0ce250cc61c808b0492323415583af0d6a164c24a918908d212042e1924513da1dfc5b949ed8cea19a435b91bb00d64304a358607002218e45858e5e8eff597c58487b3178a1dfc6748a910656128cac345c39842016c66c44819542120435a8593092a46249628d6d0b8632ac02d88c88b87188c5b98e1f1c4e365470d89ed1c2e016c02b83b7084a42bc6eb931525250aae35a8593092a462455092c51ada0aac1be922d249a32fc70f8e271b2a35c470d8dd70b4e03342e14cbf99560df2519ccd114650aae15595a499571ad42c98495231219c433486730c46176446491bb1dfa322a646caa123de3374005965f16122dcc5198bad257e05d40658cd9245a184c2568f6f152130e6059861f0b26580c33894330d7a30e45508183195632341d992ad075d32ae05a80a7016647bc6cf800a991b164c5508183016a029c05996030d6e157c6cf8c8d2cbe2c245b987b314660e1c9be4c8d814e046c0354c6983fa349a61cc0b30b261af430f827d093a3374462965f02be28cc8a58234945b13d41a69343145a546a5fccc69197e32ac4cd8c8c91030ae4a7d81db11012d363058cc721fd2c9e340859b0d7619f258dd31906625a8257ec51b09fa1e024d1c5b90552472219bc98b066e264a45cc0172cdd1ebe5938b1a8e2b3a44b5b4401a1565a8436a85fb2a0507de0fb967914ed07de0f1965c829f006458c82350802006458c86b70046009438a814f0c723aa457e85b700162ea47d587ae829f1c5420080191632008c01281f72726053c45c41f780322c6438a8a9119b20a5402a84010d6e00945b989a300162eb41bd9361072a12b458481f7146649ac0dd8613237e33441248c3893470064011802508d222e67d58ce90f5f2ddc2138bf88e2b100400c8b190d6a008c012930725ae47b41058b0916e612043d9800b01660aa4938846923123eac8db8cd919d2268c5bb88b900ae12c4277817b272a2312200c01916321af435a86b90d6e0ed401180251e5a3db4983820f0f5e4b5c8f6820b0b7e2c246ae859f19b22dcc20087b301662ea403d864924e21c548db8bc51eb22d3445c91371a793db611a86bd0d721adc0118f6d15fa4d4470187b30016569438a829f0f020eba7b6c6710cd233647b693e09e5b19c433487ad1e5a3aa466c85d127c13cb696b820b16e60aa43238cd896331adc8dd806f0156)))) (q (q (ReplayFast.packedGroup 6 0x7c684f806701ae42740f890970f3e1aa20f8c0a50156019c0548675208a48c4843862d1df21bb41e188b30492094412690552102013c0f8859304cd1abe250909a878702940558067015219d482292310c5a3be484f8dd91bb604bc7f780ed0a2e143c1e18e2b212119d63168ef90056427c03386ed220e1c043dd86ed01ae427405d80a702d213447f784a10ce919ce3398fee8c5b18b484c851500cd18b606b909d01b2411484f8067051e1edc2e4d36901a23e8c06c85c9208917360d890368b93029c0b48ed70d5d12ce0688ef921321bb405d803100ca1be406b909d050b483c6b5426781ae42740a8c64b2145019e85080672132099c7d18151208a036477c80df210e12cc06b909d094a1bb405d84d10f6e424438287e7049209342e7415180ee015c06b909d094a1bb405d828502a2349a142c4b301ae4274252862d1df2036c8438289050a425484085c90f6e1c149d690550386409c19e85cc8c5b035c84e84a50dda02ec38f859b80561bb437e877289674294259908701b6037c02b859b01ae427425286ed017618b438f86ed0dcb491c771459b9df200ac822807701ae427437681510df21dca133c0672132428413390a121360ef4069904502f20354843805701ae427425286ed0176166c84093b919a5166e06a80d1015242441328e5c84cf035c84e84a50dda02ec26880d3208a015c06b909d094a1bb43dc87b5248e099c9f9815084cf035484380d11df2035c84e80ab05160a1485290810b3611eca068025076a099c81387ed0b3e1b922cdc0d5210e0a14840828b214a0344381406780ce166a381c08b181e4242033c0670e0e1bf419d908701be036c3bf8ef880cf4284033870321360f1c05287b31df2036c06c9087208a0a148409189275a05a482a8fef26ca070c8ef47b38676421c06f80d7213a129437680bb0efe1ec638087ad8f7613423bfd04500561bb43b9470381ae427425286ed0b921ee43db86fd0f324da43828703210e035406f80db1f46411477c802b0ee7441c84f470381ae42746ec8ddb05160a1485290810e063e8c9d6905503864f0484b832d009e3b6477c80d90ee6169c8224773815602941df844f004e10848b985c12b891c0e15780d11df223ac85286ed01ae42742ed832d212e00c41dc8ef107ae08847a345c98dda035c84e80bb09a1019e033859b9f460354843833b81ae4274324864b214a428c2db8dd280cf01dc06b909d2142129405d80ab01520294033904501b23f2477c80530b92426c1e38703067607f481b909501ea3be401590870dda02ec05290910ee63afc37d87050b351dce07a8dd91bb604a4af7869d0a22427c715812f1fdd1c0e37680d7213a02ec69345c99df200ac029908700ee035c84e84a50dda02ec05485c909a2092412687b52122420419d81fd243240dc19e909480cf42840bc807701ae427425280bb1cea065437680d7014a37646ed80531df2036c381845500d2019c84f8559107204b47ee84150a3214447f781c720ea3aba381c55911f11bb606b909d213e111421c842d08863be484b90992146036c19686bda10e192485246af9fde19d6339909a8967035c324909c8813192484340d78176038c06b80dd1f463be40158409214a12cc33a80650d5e579a33ac409214a037477c8675213e1abe21f8449086a425c851832d21311aa628a90988ceb1bec38284b30812429406e8ef901ae3e8c0718669210d19ce0af903701de4ec2334c8b3275a092412690550b9f303c84044b381ba3be4070904508f304c484f4409a13e102484b80e3210e0a2c06e8ef900a6035c7d1802b00ee038482280bb087e441c37c8479214212cc0bc87aa88f3037406b8fa301c2411420490971df200ac21f910708f217360af903688f31bec38286f901c6421c06e8ef900a6035c7d1802b00ee038482280bb08f23e8484a80f50b35170eb14909a8b370224126923b210111e605380a9014a12c42569099213611e429684d521b9102607190870516037477c805301ae3e8c015807701c2411405d8dd91bb6166c84c84b1213e10d488386f9241e3e843d5909502f205d48509037212203d406e80e1014a10246f6869d0616444c7bf440981ea029428b850f08120ed471545a782d23fba2cdc51501ba3be4070904501c6421c145805301ae3e8c03b80bb214212cc0bc8e748983411477c812b23f63fba24ac729018e120615f819a885f35946b186ca87cb1a441ac862b2a0d0c0615c81df20b50aae15c81df0be255ba143c6972b8506b60d683e5190106b60d6828718f20cc463f8c6d0d6a310c63e82ab179e402c52e91c30be23ad2155cc81035a2ceca3982ab14ba09d46218c81035a2ceca3982ab14ba18841438c7918fa20942f890088557209c3c88c81035a0b3c59d42878556310c30e8681050e31fc36c9311171631b435a8acf2016297464081ad167631f41808773232e53ea143cc81050e0f963138c7c850f310c30e8c81035a2cec2178c6d18fa17ec1f28acf24d24b940ea880b0b361fa433b856d050e31ea1f2cc6d188632040d68b3b09020d7c5c583530d1e0f941fb90e123722972240c1ad16763204347842f12ae31f2217c1ad1676208c4069108855706b4155801118fd0aae5e781ad16762b3c640835918861874687936703aa591463d4287a2823a120d6c1ad18fe) (q (ReplayFast.packedGroup 6 0x3afc475892515423e8a0f8d2df1249073e3088f5f214500d601a81ac83174f8431c90a4806b00d484f818b213a00040e784390886111484b90a31df2140c09c90a8839f00d403389cb02723be484f818b213a111406481cf213200d403385152142272c2908137023a1efc3e0872d1576411459287c70e561bfc0bc85412ce2343c47741cfa13e062c84e842d006a019c4e5852102721cb49a68ef8806b062c0e78299213235d4211909f213a019c000866b1f4600d484b845b03e23be201acd6b006a2b2214cc44d1b59073e211909f0316019c00081cf1aea19ac7d1829906561cb437f8ebf1df2113c6d6432b80ce148214cc13908cd073e0c58dad07da073ca9987f5198e428a0e7c1cf1b590a162ee85e313f508feb5983b903674dc437d418b9b5a062c00081b3096a139a0d9c1b30846062c00084e32132427c84d823f214212e4273423f877a019c39b41fdad9a148a0d9c4e1031700040c59099096e54220c5cdad213e019c24884831f46426c09581390e8904ae77c80d1886a0ef425493831d7d019e0338ef9213e04bc7f781291979019e068909d00ce41140c585532142427c0948745212e04ac22e845321464264b1687a10dd6050c69c8fef08664152079c10f021603cc282418b80ce457c82240fb9c1627f495440d181a204a437380fa808b01148c340fb81a2019c82280fb1fde4b04022866d1df2062c09480010306362c0d98a090355062e0688067208a00046ec8ddb03fa062c7f741fd825219b4960849316e1073e00086e281f7062c77c40e5a336283a068c0d1212e000409486e31df2427c09796691fdd0346094800101a2108c21e80731df103467d183d30996019c82280d101ca073c0578d8501f64bca0e7c067208a035c77c81cf0492377c38487bb101d073e03390451b0a425406b8ef900a6030c03b8001101e1edc3da936905960a0c14c829f0f5607f484090a502f642847ad85c3206d03ee84a808101060214afa90372102125c19588ae81cb034477c90871f46039438387e7275a1924124824d20aa173c85240e59df20f4c09492472122062c7f7804b01ca35ac84c8511267d03960768fee81a33e8c06880130082415407290a30af63f7401a8067208a035c07d879907b504ae09480ba81f7030c38f40f1850a1e52072c129000201cc22a909f0f3e4262068c12901a1035e25384a5214a3ea485040d1800201aa033c0671fde04b484f40bb800201ca033c4791df200ae3868001805641140728fa301a23be4000812902563fbc0229184800303947d180d11df203548438001214200ac82280d7213a02ec078908100ce099484840f182f2129476d87170901019e0728fa301a23be402980d5210e0004850802b208a05e406b909d094a019c33c866f0cf602ec0548dd9039e08fc52b8339206e425403c83872cc503960728fef0056411407d80a702be1732072c02b02d24112015c0ab014e02a472a80df1f46421c0788fef00560394185c163206d00ae1858707014e02a40558e551f46036477c802b01760222185c0f11fde029c05480ab1caa3e8c06c8ef90dda1bf475f818b825e427a078c0a7015202ac72a8fa301b23be401580df00ce19bc33d86ed01ae42740528dd91bb603c40c5830b038a38ac1da88eb03e607b42bc85930492425c6ef879d07ad0c2e06c80df2121062e06f80d90096424207dc00100ce19ec29980d7213a000485084a500ce029c07d818b02aa425419f82dd02fe42041858fa301a203540698ef9210e411476d83870e2e23bc09484c08617019c0c5909501f6029c0aa833f21020004850817f01ae427425280bb0616421c06f80db208a3be4029859b1f110c2e03380fb014e055419f9081031642547888001214205fc05d824d06763be406c904506160e1c0b4819b1fde04a401f8d3e8677035c84e80012142129405d805300561322185c001214205e406b909d094a1ca43e3853f0d9a380c852426782d219ca072c0670cf219bc33d80a91bb2092412682668003035c84e80e5212e00041858ef92d661be49078d6b0d510c2e35480e5212e035c84e8d6b0b921e82000c12901ca425c03380d7213a145484c84a301ee366c84f830b0f3e42540008fa281cb035c84e80e509461aa2133ca572101039684f80e500ce0cec77c8267026204bc822830b0efa3fba19dc0d9208a03447d180670cde19ec18580f70a2a56b409c85a684cf1bb406b909d1df2145484c81f1acb24d32072c0ab01520294072904501b248c477c908700ce3b6484881c523c1039684a819503e23be406d804303c2427c0f88ef901b6421c1c3828902ee00047d1807700ce1bb406b909d014e02940728129025a3fbc28a91fb21323c7c02b83b511a1039603b8b2911be234c072882c83e305dc0008fa300ee019c37680bb00a600ac84f91070df21eac788815f206e0cfc70340018dda02ec06880d501a63be48439045070e05dc84f81f100020cea0f8c131250a441a033c0d7213a019c0f88fa304ce425c1e18dd91bb6129c25184a1214a426484d850d0a26122c98e43c383e23e8c84f862d1df2034c82280d7213a1bb405d83c30f62441a1e1c267212e18b477c8067014a37646ed802d005e3fbc82a85170a1e44d219dc13100a605dc7d0849484cf427c3168ef903e23e8c069904502620354843833b0965) (ReplayFast.packedGroup 6 0x1860038fef214201848528d610125018600380f12142064c0008061097247d40ca81051af2020403f8a38820b00f484d90810c26425c843810519ba41548ea874d0eb6047a082d0870c8e428a078c0071fde0184074cea5012705a47d14061a13e428401e909b000e3fbc0338001213a04dc0668fa300fe35dc85280611df200b40158445220e425c37c87010c9201243a187bb210e0cfc049923d05a20924840905501af06e43704061826e3e8c84f909d2142001c7f780d72132018484b82672c4d018684e8001214204dc7d1807f1aee429432290a308b604dc03040d7800201fc6bb90a50326130c05c829d0811026684f842d0d5101868dd8fa2807b06247d1803d01ae40dc0038fef02ba03a201ec03d214206247d1909f08d23be4030827b018e4274843848701320b4484c843500ce3a941e0909703fa58b201ec0071fde06247d1909f00ce0a3c243848b213a425c01e8ef92d661bec37596270d5100f614781891f46122c84b8487213a427c0038fef007a03c484c40e98a86411201ec28f03123e8c01e808d0916121c24680d7206e0f1c074909d000e3fbc0ae9045030e041422a8d6f278a1af2082c0071fde05748229055212e142c00090a30b3a38042bd969281d30a3c0c48fa3090e42740008aa112520544843403d800e06247d1828f0916425c0008fef01ae40dc0748487213a023c0038fef213e00e421c8067007a011c77c90552d661bec375871907b6078c082428f851e0064a9b428f83123e8c000809081e303c4b1340d781ae58a485042678f321ee414740d783123e8c2348267213a09ec01e909f094a02140038fef00ce0004705848b212e00e421c80d709a21ee492387990f8258b41ea83db0a4e42641da8331097a381c28c8f1f2179035e133909d08d209ec06680d7208909ee77c80c900c1099e0c48fa3000212d42438091003211ea123c001108d079684f800700ce000409e806d0086425c28588cc831717ec2914189800e05bc7f740d7ac52459c8a7915e817704f405d4099890e13bc228845321463be4063908705a2246a030d09f2136001c7f78ef9005a019c030909d088a019437f872d0655018684f8ef9000212d403084e7096a001c7f7802d00ce00046ec8ddb090e120c2428fa3212e10fc03286f90df605a40b187790e0a411481b8f69283a0a0c1c283a70722381c8439095064e19a40bf83690d9a4292030c4cb213e001c7f78ef9005a019c03084d9090e120c2858fa3212e10fc03288b313921bec37f81691eea1bac3968bb307b6149c15d85ed1aa1018677c8001031201841cc88eb124a112c16890991f46026406b90368313427c0038fef005a019c84b843f283d057e89c918a82ab10b484f4099895e12d4042800700ce00040438137208a06047b4909f0506057c04c817f212a0a8c91b80f52102421c1268155064e0ddc3998ef9086a2bc437c8743241e359c97c415fa13e01dc25a808502be0304843815b246e429484a86cd205e3ac484b415f895e157209bc0070b4d035e00381631fdd00d608680010c961914843827b214900aeb5992d52219001e00380ed005642746d693d71df2035c0c5402b800e00ac6d680ed000e425c84f93d71df210fc0f2402b8056426425b8007212e427c03386ff0e5a057c0c48dad27ae3be421f8525006a17ec8514035800e425c84f8035005642646d693d71df210fc28a842101da16c4816810f026e04742ad8f3705f106260159099000e0f242828bec82bf1bec375802b2132001c84b80350846114c26c84511df2428c359803102be0ed420b918107ad057e015909908a2428c086845301da37646ed815f0cf619bc715892482bf00ac84c84531df2000401a84d90cd63e8c05e84512146043402986f904ce41140af903728d20624141851521420af4123852f21350af601a946900564264228845309b247fc2984267896e060c15e877d026e154c2aa8beb0a320dd41894265896e11448b841e580ce3afc0c5c95d1f4504ae0189106805700ac0038dac805700ac19c8fa2805704ac01a802b213a1364003909f212e109c03393d703ca3be484d80bd095238342cf818a8257427c03380010cd63e8c132909b27ae04aa132c0010cd63e8c0f2c02b213a427c0039097084e00d403393d71df23afc37c920f2c5a42842a9819104ce4112015d09f000e1e7c84b4007805642740039099213e46f477c8435005642748de8ef91d4a3e8c0338ebf0dfe1cb4195909e8057001c84c909f00ce0004216802b0f721bf40f2909b04ca3e8c75f870d1df10996245866a8057001c84c909f085a128c0158ef9019213420f2d09f085a0bda0e7d3ff0ab1001e0268001000e3be4227813900d9001e0768035000e4274225941712aa140c0f294f3039d079622584b700021392003c0071f4603b406bc067213e111475f87010f761bec38280bd09a2129425384a12142429484d9227010a19a481b908702be035c8224007a13e019c00081e50cd63a94245909d213612842218ef90192111421987b90f6e1bf49b4967100ca41540038aa104ca11b4475832d13d1110e0268001089e01ba219cea5213a0004335909f0192111419f41f18916426c2508423089e113477c90a301920cfc3da87ab050607c4a1743c3887e427a19fc48b06771abc268433981da257214ccef900ce))) (q (ReplayFast.packedGroup 6 0x2bc0e0925b24b200d483e811d008e012c0f59157018617ec2f38bf88187403c94d8d12817f3f947fe82211d7902ee33d8ced278d026e42f8807013602ec7a8822120fd02ee11382231de5026e8718f23044a41ba01cc03901271ea404a8035035e312a030c275072d00e602d91db0082024c04d844f0b2a00e404180af0162226c320827524da076428f811d06f22124afa867b05a619bc1a9851b0a76018444e902512c100f62ac81ac807300e404d83ed0126116450181ac8073016c04d809307c200f48c1844f23b600d408e82c900220c7c5fc8f2b0072435c2d290ce8137024c04d8041003a020c44d82750c3e0764b248679023a21b41bc409b807a016c8ed8041006a3a4438a8f35035e026c0d691bf292237cc6238c7481371a04020803d1d22165c0d7845f082a1b0435d8041004e44442ab81ac812700f4020806b014a3a440498597035e1b0406e8d390abe06b2049c03d008201ac05280dd0156029c69c870f00b6476c01a844f07d60fb41f881c3022202ec6e98df901262fe42fd809b0f2e40640ab879720363fe48028fdf1fee3f2c0ba8b74812701ac6e986e7188e333c2f38092817700d4020806b007a0c941f68111089e34e4373805b23b6374c0308bf90bf6019e826900f02d23ec201ec05b23b6010401a803d089e048c03380bb023201ac1918dd300c102ee091801117f1019e3408041007a113c091859507da016c8ed8035023201ac3878d3900ce0c840f091d10ede31ea04dc3bb13f1019e2c685950d02019a049cf57203605a47da4067808201ac6e9805b01521c3c3738e4904ea3d2c6f895c90642018601c8049ac6226f201ec11900b600f48ed8041006a1b9c035870f015202ac72482750c3e09f4118863d035e03cc0248ccf2d424042024c5fb03f6403a01ec123006a046419040358d2a00ae3c289390359001e054829f0de9000603380391df2000421180071fde00b4030802b212e112c84e80c900ca1c043dd803d067500ae0008423000e3fbc01c8ef9005a018401e909b00ce08fc84e845100561bec14c402b800e3fbc01c8ef9007a426c1dc8001005a108c9b8400180723be400090970786001c0008fef212e00e401e909b006a428425583b91df200b499c40018002427401e909b00c200ac19690a5095a00e477c909f088a012201ac51500c10006000806101363e8c01e80071fde14542888531012500ae01a802b2139026e24892228057018489e90a3021a00e477c802b208a060c28a80bf0fea026c05d815b11d502ee84a90a1214a56bc366856d047630fc1988c348137018425b90a3021a00e40159045246e23aa01ad0a300c200ac8228183006900e60308247213e026c84e8061007a426c0038fef00ce425c01c83b908720f543cd872d017611540c590a28177425c01e809b213a427c21c80bb202e2ff205dc0070a15026e0308453005602ec8224093a8d20c2a030c061213a00ac8228183213200f484d80011bb2376c049813d01f63e8c06196bd08460792049c061213a00f484d909909523be45af804880c342640159045007a426c0338061213e024c09e8ef9086a1cd4b154093807a001c7f791391be61042030c02b208a00f484d9099077a001c7f7806722be3be4016909f01a210d47d1809b1d4a1bacb1390968093001c7f78067005a03243d88064805704dc7d180cb0056014c4cb402b80c2024c84e80cd007a426c255817900fa001c7f780e9249e4c2c92b815d206e047c0159097077e000409b8fa30056425c024808f049201fc07a94691c0e009c8708327067a06d497c908081d304dc7d1802b212e0124065807f000e00046ec8ddb050603c408f8105214a0a2c0749086823f024c84e909902aa00f484d83bd248e024c7ca909c820b0efc69d832d098a1a642e080b90a2219f4092812107fa545c0e282e681e3024c09b8fa30056425c024807f00c2427406681790a7600f40038fef00ce0004395819b02ba0acc0479037210e097c13680f528d208349a5853081d30a0c09b8fa30056425c02480011bb2376c14b8291212a420491e825f09260e3c166402b8196024c09b8fa3213a00f484d80670056265a065c06101264274066803d213612ac0038fef0846032c84b80390772134407887b88197032c84c8093026e3e8c030909d02f200f484d807d0002113c77c805303e23902065c423007a426c1de80610126427406684ab09a21ee49238f94812700f484d80610126425c25583b90a7a1f249b4846a817f112484f4093800e03a47f74061a14200f484d806109521aa2030c093214a018484a90a1000202fc06581051e22064468d40cba142015c35440bfa142033405f80cb213a3e8c843807f0322056a082d0a1012642942638061212a05dc01e909b00fa001c7f7806700021eac39481371f4601fc0ae9037031a02e414f9087070e066a04cc05302a1024e04981371f45024e04990972142041404c811e82a3478c88341058126425c0309095052e428428a909900ae041408fcea52139041601e909b00fa000406690af0f760cfc720409380c2425414b8177213e00f484d807d000e3fbc0498ef902d23e8c082803d21360ee40038fef00724ce2082c423237503c63cc83d48127014c21f80c523c604aa030d09f007a426c0038fef01e2425c01c83b900c23be421f81b30255) (q (ReplayFast.packedGroup 6 0x24e89d8094805b260c01689910126262ca768984805b26144c9869513121b5c49c94171b5a176c1e980c3131602742658e090abe14ec0ca8d8f131a13741e284f5031200b4329868f0afa25ec3ed91a90f224de44bf41898a8a45aa016cab3130a262406194170d2a264c4c5809d0996382429d8d8f131a13741e286d70059030e4c294ed130500b631380c324c20d248d2802c806b181c01a4179a05253ca01cc325007102762bc89891b5a02741e984dd066e263204ec9810bde36b41e98d1f1565024e2f6869f1566024c2b28993013a3bac1a781d522de188427f4093932626444bf8ab30aca0cc42fd809d25ca202c40487e92246189c049409d93221a1c04e896c82eb15d44af8f9282b70fb48ab804b01e50556b2191cf04f105460259396829747c42cc413785ba3df2090d2e5101646b41788ac4823f296c56682b7167104161b9935681f7287453c81db15e903e60fb8db6805b2fd401640f18d96199c1a040e989ea4322068d04718c10336b5091928197040c54340c5a8fe023ca428aca818726244c287cb11b2261a04ed4bf1565024e8d180930c2e0d4c4be82312409026621f84451f49024e1ab90b0810b189415f862881030ad41ac9506801f10fc2229065227a41a2002c2c903de024c04c82b920c20c9416481ef012602640028081001e0ae4830831f05e63d54211906d1f864b1c09480850b0a41949ed8fa50fb6113422d84a70e82419c772840f019208a43d39315052a1ba4380809c810b0ae404285690afe1f6c3a08757045206eca9340858252418418f82f320da030c329857f0fb61f543a087f928c21944042822e818704a4830831f05e641b457c9207010a05047724099812607bc164809901860c94882906081870014040800f012644bc0f780930592282c15f8d4920c102660f780050102003c04992c70132030c18f912f1416286415f8f55150a284a061c1ef000a003c04980810592418415f912f14150266164832520c20afc50593b305dd024e89682bf000a02040078093225a287497288151a82065426588ab0ab215147494093a40e1a1c50e40858b3e129c0648e0d2d66419c37c85bf0e5e3684829400f800a02040f782c914860214049860b0c22167c0078099018a030c09f903e81870014040800f148644b41c687890f16203497286a30caa030c7e89163194d030e8d680c2818b290c0f782c920c244b41c687890f1646b440692e50d46195406280c381fe030a062c1ef0782251c644409983de0c94830912d005a0e343c4878b235a203497286a30caa0264789812f01870bac57a40998846116c5d284550131003e0498611010a290c0f782c9001e0c94830802d02623f44789845b1b5900b64bb81db1315003e04986110846182c2cf80851486020400281ef0592030c06580d1063e0314772802d220e1be437d920f0e5e1bac183813b060a414c7f190630526080400783d920ca115c22690690fda419a016c02d02763f8a062c1dd084603442cf80e9060e0c1406680c5220e085c37d87011fda1bac3dd80f1211a115c22890890e16422a078c195084607bc26580f8819b065421181ef1d763bdc78a81b70526080439887390dd61eec06680f11e3603e64558559078214ec4a38c89273e1342078c42308ae114478b870b1e3103360668f1b08ae142c7e840e9884604ec068c59f03de4184789802f220e085c37c8001241e16e42df90d91dc6433a065c19503de0bcc345831f0d4641840a58f131022205489680ff00a600bc06291070de21e4454e86fd0712285c43e81771e0a47a488d40c381261844211860b0b3e290c0f782c908b6117422a81410133418486690d3219e00ec07c40939486020416490d7064a0c7c04990d702823c82049d0d703de41b418382172125021652180050102021489682c90126184486f409388461a9c40a8791071a1bbc0bb88110de21cfc405875127da193c25382970126459404c80552bb221ea04cc0cd2289024e066884f10a24512042ca4303de0b2483540818bf6001679581ef03ee3d5400285f111f9001616481ef1e5607dc7aa8fc301023cac164906120d60c7c17984230b3e021450d8a4710ba216c53e8f910e761e243fc822f04524de41c4864f0ca2031414981770c5e47a404c928d0009021679582c920c20c7c192906b05e604a4211859f1b6a149c3e286e9010a2b5c7088ae2810b1ffc776873b265608a2040cf2b03de07dc47e8f5480933b34818821b206500e602480c3000200d48ed85fb17f216942d1803911d6087c7948f330832450a024c0c3007223ac02482350d3a024c3408081002e0094afb81c703964f8c288829d1b3e038c23340818092048c049808103d641f479a40818186476c08e800100723cc410d8093006a07b402581af0802403a024c0390186476c065800101060434862828d1e6201fc7d880bd010240ec04290f700aa03440248515048643f2068c0b1015e030c8ed86408197021408680b10106256447591431f2d030e049803908460704061859f08362a4c86a80cb0102020c03f8085021a3ec479890c521ee43cc81d80bd2cae12a4923830f21d605ec7c440cb8d02030c2b6809303822a4c01c82352b921a6420d83f11665030e04993f5007208d48e480af03823f1c34080c30d3a0c3433e851108c9030e04993f52392) (ReplayFast.packedGroup 6 0x4f6214bc14b05171b5c30386ab22da456204dc02d135226b44d580351d36458c1e983f301fe26c49d0809a81430fcc2e284750096028204dc09b029508e65b9817d059100d601a85f1136100d60a585fd006a007a0a5c9a91356052ca7689b0829726dcb53802c822b20347de40f389e61db408a40858bce0212050c0f30a15026e04d867f0dae188434a941704ea51dc89596830c4215e40db81e3146a1d2c900952d253e002a04dc01f0bde2fd405083d3013502862c287db0ec60bc49d98972813736b44b94081ad4e076200fc9cf003e25c40a5809b133202844dd808113a5028605085f103b2007c4b882b9052e19fc36c802d0ef6269c988861d138d028604d89990296007c4b895510ff246b4a7d802c8137052c04d82970bb624e44e5409b803e25c4aa888010f221fe43a88297235226ec37b802c803f0a5c04d86d9069e02840a5801f062e352c31c8e5124e5007e00f814b8c4e274a00fc01f0296274a00fc9990136028401682971066208441191ad0fae29ac4e6801f04be1b4c4d3414b9332026c050861f052e0a444f189a6803f180400f40a1805a0a5c0ec94590fb61d8c8d488411331026e4dd809b03b20aac4e9409b8136176c4dd82bf052e18044e686250c9e1fe440091ad0f2200b49bc80a1069a2ee44d340a181360a5c30089cd1376176c15f86250c9e1fe43f492bb08d2127c1a9800b0c3e20cca3b828b0359026e4dd82bf052e19fc05089cd0bce15ac312864f0ff21fec3ea91ad0fd21f5c95d861714d611a411889990d2e00b4a2c849f03b20d4c30f910b0016026c0ea92cf05d22bac4d3409b8c3e42d411c86771b76026a050c9bb0142188c15989bb13a600b414b825f03aa0afc41987c3003e269a050c2970d260afc33f883313a6189c15b85d128a2101c73f82ab03b2187cafb825f2752052c0ea802d077e009caba87c3014226644d382dd268a0d343f892ff21b10aae31382aa856f274c313856d05670764155d5830533078c016429793a220c441789d303fb17ec97286271d5a2044893938d05121bc40fe864c852b0afc756429186be54aa147c9d502062b0a146d2d100590a2e1848dad1e5e4852141c1d501fe42e213dc475012906060c087a481031a3c040426d87da40aa133c68322ed04ae21f812a84bf15b488e401b86fe006a123c6390c11090e36d8b2a847f1ad45e5423b89f23dc2111d60309a5007e35b856d0d02187cafb814b1f0e16a416e801e82fb1ae40be41cba59e587c0ea85610125062697288110de218ac893946d0312072ca8041fd819e129463441fb963e076459083f31d362c8a0f8d477035907666138c031822266c60e41cb82fe129414488be81a32acc0f880d1039646a457641cb83962b9c0ee81f1069e17ec563862122de2bba0e5c0d105e607c41c2887510ee072c6a58aed0bf60764193917904622bbc313954d224e4e3497282c1056205fc405881106ce1fa437893290c321c7432641d981a207c40e58d4b15da07640ee41cb83ba187c06881f115d218940e58aed062e18e4728947c81a306b41118aed15163c3c57481fd15ce07ec30191091012448c2b6868b0bf607740f8834f10f241640498ac700362bbc06886270da2412c8c18353031603bca8d41fb9516088c57681fd15ce3c3c0fd8ae8844706b40f886d903ba07f4573861f069e2b1c0be826a83fb0cc45768a8b03fa2b1c55d81f10db219fc0ee8621035a4c446d68aef03160f4c1af868f16b107f61118ac683e32b1c0fe81f115d217f42f88abb28d62b9a111cd75035907f65568aef03fa2a2c15f820da95e2aca0fecaef1566189c0ee8621155a07c4574887903fa5534327849f15da1fe41a991170cfe1fa435b834d05ba0d04118823d2ae6563c57385610c023f320fec2bf155907c62f381f115da00442cf81f115da548c404912310161fa45778aad03ba56f40c5834d05ba46d455941f1835a2bbc55681fd15164e9441187d703e22aec1848c9315cd07c60f8820c83fb07f4106cae729da2b1a0fecaef0c561a3455681dd057e4d9c8a4864f222e1fe41a682dd15661fa48da41f18ac618ac4108823104a1f543eb86f11ef64d64212864c83cb1a4431581e483bb077457681f10bfa17c455d803515cd07c610681fd155a0d2c35b81dd15da1b640f88a1505722acc32787f90faa5a240d68ae7157a2b1a106c20d03ba2bb40fe8aad142a2acc0c582ab15ce1b64a00420d95d2179c0ee8aed03fa2ab40f88ab3142a46a45458a6b0fae1fecaa841fd83e2285415c8ab303ba2bb41c282c903fa2ba42b585e71f5a3f5c3fd87d709b652a454583192a7907f65598a1503e2567c57381dd15da18040fdc1ad21e22b1a0f8c58f156507961ac8b1483bb2acc577952914290346563802510f2034456741d9831617ec57792e5102a1e440ec8f3f155907662b68879158e2b6c0d690770d6a3b74a338b1c83972ba457780a3156505b60e581e70576096c0b6816f05e105b68d6878902da4bd20e5c1e70ea61d548cb878d247e0bc20ddc52b236106e61b78136836f4cf40399607157d06d615c81db1d8654120d9c5f103c652642c2418b83162e7c54d81e3153606b4a6c8ba08337078c15f822f1f221cea0c6d25504fd062e0d684f129e62e1a0c4c62b0bc6540a061c4f30a6e122427b409d980e2de452591c1156d))))) (q (q (q (ReplayFast.packedGroup 6 0x220c1ee8eff0f3e210a028cf8523520d2c18d80912bea3e1436c891503de0c6c08791a900c20d2c3f086950cfe0144047405f811e08f402f8a5281ab479419c95ad0cf613e4a34834281a70d2c587808e81970ce494f4091abde0d0a028c67b0cf20b9417195ad08aa113420a82cd2442017c028408fabde0d12030d11905fe37dc7a6404983fe2a1a01ec6d9001e1f842ed89151f0a0c6c8d480ff007a142c3cb8059263207fcaad83011a2609d402483270daa42ac7df8e6d1926363c1b281d70fbe1f5c3f487fb0c9a193c25282af05824b9c73d95730c4221bc92840499f0a0c6c8d48059152e1b54023c35f1f7d00f636c800f0fc2176c48a8f85063646a41e993b30f2e016498c90ab02e9003e7c2831b0db246a433f86950d5600f407f8091001e18c4023850b0f2e097402c81ff15222cdc17c84b71b6246fc97382fd0c4a374c85d8f0b087e42b2023c5930c19003e07f86d90d2a1aac7c2867f001e012413a8047072609cc3068061062219c41d2406182be002c4ad404781fe44e40488f850636003c02491a90f2e0974023805981962672023c6d90d2a1aac7c2831b0dce2d0413a85db235219fc0ff86911522011c31b83af025a0d4c94f802d05ea13f407b87670ed619f441d87d90ac24c642d68589080e0be2023c27501a61e041cd8015008e09a4a3b40499f0a0c6c00786e7012203fc8d48059168244e403086370092344a030d32d002a1e02024d5ef025a00b40ed815d009101667c2831b2352035404780150545003e02c8f85001e0e4c1ce8695063646a4af78061068a0d0c33d80f72b5a0e5c91240619f0a003c18d91a900b21b6434a86ab020a18347c2831b07261b6434a86ab235219fc9c093e3024e008c27e9411070619f202ccf85001e0e4c1ce86d90d2a1aac18d91a90c1a187c85b80591ce63e1436c86950d561834162831b10560e4c04891a90cfe008401290571b36049c31c80b528220bf46d294f104ba1b5485587af167e367410b836a80b357bc11e83430cf619e407b95ad06220e449aa400f8db21a54355800f00c21832007c00f01221b647c2831b235201641208781253e4d5a120d1a91f0a0c6c048800f00b20d2caf7802101ee538202cc0ff00b200841224059abde0af2007c09101fe1b6434a86ab1f0a0c6c8d495ef00b2090400782bd8f02049c05380731099003e07f801500e22d0415e8d1304ba14e4007812f00590af627e8506848357bc07f809b048200540388b41025e0af40b18ea684831e0409380a700e60dbc31b41058cf603dcb60838f2b5901661a5917b1fb20d12007c1db1f3e176c16b82b9036a3e6c02c800f20b902467c2831b2352024201ecf85063646a401e8091841e0844010963a808f023c04882750e4100f636c86950d563e1418d91a90cfe0cfc1bb8375124200f40828361008e56b407b83b4808f011c8d48f85063613f4120834f011e09fe0538126848346a47c2831b0d2a0ddc490895a83234a7c1d74105807a46a47c2831b0d2a0ddc1ba82cd020a0b347c2839d12421b64355831b2352049c05980d51f761832082c0d51f0a46a418d869506ee248436c867f002a567404786211b8100f634a86d90d5618348d48f8506361a541bb83751242041419d839307460e7433f83990c3e0b14161827f048256b409384f1016a0bf40c8803c8483008407b95ef04810e668d48f8506361a541bb83751242041436c86ab0cfe4e0409382630707161c1d2433ba3523e141ce839306760c6c34a91e50db21aac33f860d0b16098c8c182a3a702049a131c4fd2b7d04168d48f8506361a541bb837512421b64355867f059a0e9c1b082630546146c33d810485473e1436c86950d560d848d4831b07320a8c7248d9a85471b6434a86ab0b16164c7c2831b2352479433f827524da415c0f5827d075e4884151819307050e6636c869525d5098e34a8f85063646a433f826315f90d862c8860c84c70e7c89f41058cfe1a5436c86ab23523e1418d837712420ed4278839909fa0024af7850f024e1e0494f80b3016a04141d7834f0e46098c274864106c24f845269007049a3fea1dad1612b590e9e1bb82cd1242029c09384fd01ee45821ccc5931ad10dd60398071014e0054093433f9f0a0c6c8d4839906ea0cfa1ccc42916c10cfe34a8f8523520cfc13a91a91f0a1b64355833f12421b64939860c867f0c6c49086d90cfe0e640938781016a108419f8b548733008c724842127c60b321cbc0a70156104c0934391802a00641c7d5c7024d0dde155810e86eb01cc03880ab16090dce7f98ff508723fc21b7cb41025a0b321b4c781069303dc82f433fa702041219dd51906f10ce60108015232a488219bd201253d0cb66d684f10a0e1134155432ba40247e2186cfe71fd610e47f4430bab76554217ccb1716c610fc21a90a6829f053ca0840c591fe13d42e283f30c3a042474d80c485ef4b440c542ef98c20f3a142c28513ee17b45fc42d186422c6c80742cd9f6e2fc4110821b1fc10af60248ed1042a3b3a15bc0b1279a24ba159c2b92aa50aae2788ad2853327dc5ad899e852f447c97e850a835340d455941818352060204dc18b006b26e40a5809b09ba26cc01a91a9132a07fc14b860713620a6473642979272052a01ac14b013613744d982971362158c01689a5137200d43158885057e) (q (ReplayFast.packedGroup 6 0x46444a802706f202cc89c4069a27202940348457031e0fb42788d5f1e7602a405989e106f6280c2a740b38bbe07ca054c10700d20f7c1f6806d09e21a0c4398f011c550296034809107da53c43054069a2720294034870c814b0fb42788091020e1a0c03680e50cde35d423391ff07da13c46af81f30386466c083818f07be01b46ba8f3b04ea1a0c8898e311dd24f1c76a912481230fb42788d5f1aea523c6e58091014a0fb46ba84f11abe372ca4783df00da3cec13a8683208202a401091111c623a2c7748a03189d02a62788afa814b113c226841b1e760294054801d015e28a4109838107262492054cf3b1aea106405280a709e2357c5128d7509e2357c13a844d07be545c1e08f3b004208f45f783470d82055c3f091cd18b9029e8e891291c8247d413b40a59aea0fb42788d5f1b96523c048c19d03263a2c627406d9aea3cec13a84f10d6e1aec35a85071b5a11fc00589e123a601b4335818f2d6901b635a847f00161adc11f818f225101ae0e890b680bb01ac0d78671286205f435a805d09e2141423f800b09e21a0c08e8091046a471c03640918ce23e0a035c61f1b5a017413a93090b1a2ad4797405f8c1a1fd202ec2e122723aac79c40599726007a028d3010765010e021805f00ba01649a7805100b6000cb2186e70e4201ac059946b01761b8c88f80a50152029c055824305a217ec04840bb80a21c44373934f03c22d9c8f6849d002e3d02059c6e72c0e2a34aae9131076501ae28583e92c0d010e02c80b300d6082c057804280d701648b1934f2c86017c0288017040a01ac05380d903c202ec28340b3a69e016cb2186e704ee000c02884ff00be01640598017003a08140358071014e02ac06c8b67048626bc04840b3a69e014402e91ed07561b6c6214091963603347fe8fe504a22972047cd571ab21b2a030c69909f5017602e805f841e084400b963e80bb017400b802104fe01aa02ec34f2552190c3648059269e014402d80030086082c8f680a90166078403986e3035626bc1e58b1b09fe07dc7f240438a16010c827405980a24d3c0a181e1117247b2028c003064101266e18dde807b07040d140158a56388a007cfb30c3a06da004cfdb2949000e0048003001e034489c8f85063646a4af795ed1599003e8d48f8506361a4c36c810f0556034428a8d7a8007002436c86930d5618043028f85063646a400181d9001e0054415960700e64bf40388631151a02a400b830d04160dcc10a90031ffe10e48004015801e1b6434986ab0c023e1418d91a90cfe57bc01e810f12420124028900b03de01642af855b1b3600541a482c70b66213202cc92107460da42d982cc80a300f40d640498c0218140ec83fb1886248434984fb0c02181433f805100920da42d88afc80a3248428a8d9b0a92098c215920109ca16cc07182cc809319fc2ac9653024e13f407b826528a500f640f8f84801f1b6434986ab0c023e1418d80ff22724c62001d1a91f0a0c6c00486930db21aac30086050bb619fc001800f007a016416a81b51a260a3c77a810313b900f67c2831b2352002434986d90d5618141ba8009007a3e1418d867f23521a4c36c86ab0c0a1804001800f021e24840f18eb7201607ba01ec0031f0a0c6c33f91a90d261b6435586050c02003c08784fb03c63adca628ec103de09d476385db0bae1cec5fe843916023b1420f83b101a9003e0f185db052e44e407f82ab0fe6175c2df873b1dc208bc278913905561fccb3e85b1251259b2001c00323523e1418d86930db21aac302867f001e00f489c8f850636007c12e804903c60bb43af87cf110a159c2b486570ec206cc02e805311ee13ac075814d181a57b40d640498cb2239201ec10f055613c42d895c52201003e00186d90d261aac7c2831b235219fc00784f1227230bc07f82d3224206ca007c6d90d261aac7c2831b2352018c2ed899d2ada2792004c00f1f0a0c6c36c91a90d2a1f84196800880470154b2d4009807a003c36c87e11f0a0c6c8d4810f00c257bc01186e7223e117422a808f0011008e7c2831b2352043c01e800f0db2245434a867f124258f402481ef059a4e040938021004613f407b857680933e1418d91a9007a043c490806100a21b64007891504ea017c04891a91f0a1b6418d8915021e19fc34a89212c7a012404d80d301962e340ff8de9160d032e53f8a9e80933e148d486d906362454087827500be0e4c33f8695124258f4af780cb005a034c024810481a7034c75c410595ee59d454740cb9f0a0c6c08791a90db2245413a805f0cfe1a54490963d2bde032c0f188a704de51f202fc3af00be4a7a06aceb7045e48041578190819757bc0878ea32bde043c14c80d30196320a069cff502623f3a065c1ff16790246139947c80c33e1418d810f007a003c36c891523520e8c3c0871100bf0084900820f059901467c2803d001e1b6448a8695235219fc0288091082a017c1ca95f506721e0202fcf850636043c0288091082a1b643f0844d08aa0d2c48a8695235219fc03095f5075e0ce4069805e80c346a47c280610636043c1c98337059902468d48f8506961b6448a8695063619fc8f28091072649b4065409186961a547c2831b235219fcafa80d480a346a47c280610636043c36c89150fc207bc028839507260b34373911f08ba115400495ef011f) (ReplayFast.packedGroup 6 0x194c32c8fbd101620548d6879111162ac41754075806a01d47de80350d0e222c01a86870d16229404180350d12101434385fb01621adc16e807712a638e448e40b39e7606b2058c0350d0e233a041c0b1006a03fc3439139123901de4b381e3010501d60598075101601dc06580350662252c03b880b019602b4429893c81970d3c01a83310fd201f403d861912a6032c36d8944819702b49394077901601dc3f4807b00fa18648d68861111653ec4524077806a0cc440591ad0ea201dc03d889f12962164559871b04b203fc0ea8095275e245a03ac0b3101601d43f48e59140e00d205cc10f0d0659b203ac80b019601d405c880b00ea2aca05cc80b01961a04066834b0172501449e8f73124d02e64058751017103363b88e651e7622c203ac7e90ee246b401a807500fa01ec7a980bb0c36101432c888b1cca541446788610d6e0b748bc823d234240a448e40cb9296254c05dc03500fa01eca1292f0816701f403d80b310161fa405d40b3806a4bc447640839f16463472c40358166020c03e807b006a1d3c3e680bb91da18644734035810602cc01a8845017301dc03d82b904ad02ce01a80b3107a00d4059884b016600d403c8077017220a40cb810302e21c943c793788173032c36b80b3006a55c441f8861057e02cc01a80cb1a1e0f940f1840528022142059c0b303b6034406586d7017202cc0ea81db10ca077c438887d2c8a45fc20285db03ca222a059c0b3056a01dc03d82530eaa1e3405c8865059e222a05cc035019601dc03d82bb1cee1d543c6838d032e02e4059808c817300d406581db011902ce15d807700f639dc3aa878d071a1d4c8cb816b05e102360ee9571005900d601a8931006a247c06586d7011a1fbc3bb8035019619fc041807900f6237419988b51b062402046c035124e01f403d8618806b00d406589450dae023401a88cf019619fc6c1890e811b00d4046916301fe02e2046c91d006b023405d807d00f618643f78777006a020c059403580fa01ec30c87dd104a1fbc3bb8727019601e403b83332a8a062c447957110ce00d40cb80cc8177020c0658d431279023604680bb121601f403d86190fde1f7439388252a8a0d3406580ad00f201dc482889928ee55c441a819710e2033608181708177023404188d4811b13e4066808d069a020c17281531e12048c460408d819a032c33f8d83015a0d343109477010601d403e807b035a13d4046806921c214b419e90232846432c06980bb08090336056834d01961884a3b94950a6211dc03a80cd0d0a1a3420281ad01a70234a8b920a819b14c4a4a80cb015a0d343109477127a11dc06580ad069a1884a3b807d00f650d41a990e1011a032c056834d0c4207c2046c08d0c4248d4a6883f524523912065c92b128224644cd890c817718ac3128966817302c444540b39152399443540ada58a35b2041c003123202ec42e8963015a02cc4a78681017201e403e807700f61dbc44388cb066a1dd43aa87dd0106096425f861a817702cc4a78681017202b41a78f73125502ce05c8963015a39643f787770176217405988cb12321adc13340bb9cb21fbc3ab80ba8173258c05686db0d761b244438919121a469455e885d0172253a05dc07700f635fa05cc07700f6396449194068167399444340b1a2663992056c0031281020e03b807b280e253c1f9890c80ff1a7c002406b8bf65834068404585ee0342003c0071e7653b400e88d90022315a003c0b31336188489c8dad003a13c40038e0f090611cc8c481ce800f3cec00e80b3133644e403580450a9606c413a8eab09ea01fc7748a2d03ea152404580b91b5a124404191a50c4200445858247000e15cc191960f21d23c9422290e6800f1a6489c801d0d065714058917d000d01160598dad092244e4022855880d73cec04180b30c4209d434184990aa2004403540838d6e2922035c0b313363aac89c8dad003a3cec13a8bab27f251a435c806b010602b405788ba80d702cc27a8621003a3cec278868301d201a41bd8b0b048e1a640e3806a816744e400e8f3b1b5a537405980111be6315a059cf3b00223172058cf3b04ea13c434186990a6a0b9c0e291028123420c13c406d84ea469400e92731b8d007679d801d23e601b479d8091066236b41f6801d199e18e41908b4c8123024489c40a9a6360a02048cdad00da0fb46ba83ef07be007408580ef0202024465240a79be61514758948f039d02966ba8c5681231fcc1e0406d9b5a007479d84f100061a5489c8ad3089a0c74358401d9b5a35d403683c10122000c00e80f318ad007600e83df09e2357c13a95191b0208f46184091803a0f7c2788d5f04ea029450f8d7501e6313c89c813b282e0242052c06d07be3dac786406d803a0f7c1f684f11abe09d403693a71b0101b603683ed09e2357c3418d530d2a02466ba80f31e760fb462b833118a101a6013951720f100766ba8f3b031e01a400e89e1014d0076048818f00d244e46ba83c107da3cec13a80a5003a020c05780b1109202a431f8679000647b48ce8bf911462544aad8888814b041c0c783df07da13c46af806d1aea3cec13a8edf2a2e08f42ef905117de1b0440f91870272340c054837116ce0294162860b0a9a48bc99240a9ab52479c78340a5ac222d9a034c3df07da13c46af806d1e761a0c0348699038e))) (q (ReplayFast.packedGroup 6 0x492476441678b3e18e40c480f317ae2aa40d69571021e49248084035806a0d9a079cbd901462f52041cbd90af2167c0b380f30105059e346862b229248e2079c62b0bba03cc0b3864c81e718ac2ee80f30c9e059e0c887f881e712940bf81890d1a18ac2ee82f311ae0a2406780f307520d9c0c7875f02ce3bbc3ef81918faa01e45544167842a059a0c7c68d0c5617742b187cf0fb251546c3418982e600445eb417382e606b20bad585137d05ce6a18bcc82e348440d64167a59e2aa20b1d5ff1dbe15c42cb8da70b31057e8d68b8914b6575c566415d8c4e31ca0abc1e903a5054e0be885282870b7442b90e1004a1402096cf3b028604b20a6c1eb286602520a5c1a1023a48044a441438bf64b940d68c770bf61a9c972811d203e3dda096cfbd0d1217ec9728c8e806b0ea40794023806a008a093c0350311046601a81fc820b00d40b94101806a39d207bc0351ccd03ce01a871281df43bc76590f280fb078c2b188e51b0e05ac03e40eba052421428340e58a8a3b5206acd0300060c72069c6a3101646b406a82f11e4e034a06ac6a3101646b49678b8881a717ec351880b235a4b3c5c240cda34a31ba065c5e72aa102c665084dd192d00ae15c82bf147d003e64f85a11966003c61284dd195a1684659800f184a31dc1848ca715ca00acaad8b5080571684659802b00062f92015cae50b4232cc0078c25016232b40158ca70ac631dc2f88885057e23943ed87d501fe1e443fc8947071a194462f80bb832a3642015c5a119661a5c0078c250c0e00aa058c00f184a168465984dd193d003e0078cb30bfe02c4653956515c902c60078cb30bfe02c4353880b235a02ec06581d529462b92065c0bb001e32cc2ff80b10d4e202c8d6809515ca498c63b82db13e102ee0078cb316a202ec04a8c7721720b6c59740bb95ca02ec6568b51001e32cc2ff80b10d4e202c8d681d5259e2e740659179134232c2065c00f196617fc05886a710221cfc0ea85bb13e2018c11782bf17c902ee5a880bb15ca27c4031800f196617fc05886a710221cfc40591ad0196075411792cf173a0afc15c8be5037229c2065c56d001e32cc0498c7681772d442cf800f1966032c05d80cc81972f9457282bf001e32cc2ff80b10d4e20543c888110e7e202c8d6937925ba05dc06581d5019b405463b40cb84524b3c0de829306da08dc10040bb83aa003c65985ff01621a9c40591ad15ca4b3c4618b9c813317f40da400f801e02643008939035a003c04c860121e2316204cc09913e2018c65385f70006032a04cc00f0cfe000c5f282bf01762d4464f86d72802329c572809903c656e45ce8d8318b102eeab88c9e801f108c00780bb00c627c40668b510632017a066c00f019902ee0078ca7195a17ac211860d0176329c9bf80cb97ca066c57240bb96a22b940ff85eb1076078c115400f801e187462c400f80062f9415f80bb13e2018c65685eb0cfe02c464f86d70196132c62c800f04721b2c78e82c921ea09c423840cb93e22f9415f81971aa102ee6568c9f2ae2000c5a880bb17c902c6058811d16a2032c066cca718ee2b9416a91391b5a03fc1e981b2819714a463b40bb810a32c2058c9f10a3a31dc6598c9f0006505c79d831c81332b9416a83850af229c40f382c903de17bc15c81b5013241aa039d48908f5019e033824f04a237ea033cdaf049a36ca01fc03f01b246ec03992fd00cd01ce01f80d9237604e4033403f80de00fc03991bb201e04f47b140ad969e4824537408397a22f646c78bd280fb205c3ed407b93e601de4ed807d00ee271436d802d00f6020c0a586b706961e8c4fd80b11b06469408780ac81632804041814b0d6e01dc4e2834b0f4627ec03d802d0db625e485982f10ebe1f3cb448059079a279a041c07d140200b4193808312f208cc4f38a0501621d7c3ac87550fba49d43fe833517f2059c56a940713f502c603d828c810701ec03e8077138a00b41a786210106043c4f786b51ee6214c4fd80ad83c63532041c62100ee27141a786db2d0a27ba03ec083015a276c31096a100fa1a0c065814a80fb00b416b8077138a1b6c041834f13b644ac05680ff140201f44fd81d52d424dcc28440ad93b602b40a586b700ee2714041834f0db646944f340ad805a0754500807d13f6159466a85db12d61d7c3e789db0b060f4c142958d00b1020e0f7807d83aa01dc4e2808300fa1d7c3ac875524ea02c43408077138a1b6c056834f0c3e02ea056c02d064e28044bc8233066a058c12c407d83aa00b403e8077015a2712065c0770ede2712041c1d5005a513c03b89c501060d3c30f868100ee271436d80bbad0627ba041c077138a020c058c14b015b1adc1a587a313b5020e4bc87531402075415c825480fb4b3c04d407b81fe44e4b5040798bc2524a03bc9ef140a279c4ed8077029600b403c89fb02da25e41a686b5070a46944cd86dc80f3279ca7689da80ef0d5c01689db0eba4d9c4c781d517f227ec56a89e680eb179caa44055962238b2029c05500a608b201ac077006a17ec03a8e590fd620343e892f125d20f4c6d6891c80eb259c03b803500ea0e1400892f11016245c3ea807900f61dc419988c705ba17ec0568e5680ef00d403a8385002201dc79d891680ef00d403b87eb101a4bc44a9890f29da247203bc03500ea01f403d80bb0c36) (q (ReplayFast.packedGroup 6 0x3403986630cbe107c2ea863b257a3b4c6b9414b8d02198c33f85db25463d7a078c13b13e901e60788079029643d436286c707164c9c33f80730d02198c332829d1f4e36a415682612d1e05ac68b94aa81e301e487a80730cfe0c7c71b86810cc61b1c33086bf0d8a004458580f12c86480cb47414ba64e19fc18f868103de36dc896967723ce03ec1ac8e3680f3197c333867f00f20a7414d95f280f34bcc03986810cfe00146d482ad27ba09240a5816f2d923d7c03c416f8cfe1a0c20d811d064a25a46cb8e431c7a3a8471d8123022205a44a1414b8cfe1a04341811d064a24b4000821712ca052c723416b8cfe1a0400686111ebe3a3468a85e909bd01ce340867f0c1601ca04ec6bf03065ac2035c6810d0631e40358a5c811b1a0436386bf0d061b1498c810f011d01ce33f8681198e01cc33f8639199e3a72040c683035901e61838e4a80e71a0c2fd863919163a72029c1f71a99007e58d808e801b0204001800d00a60204349809d011a01cc36b80792c6650042ed81d90eba341c5dd400d801a0234029807301022dac03c816b2ae2007c44881971af905ae046805300f22dac04e8d0f15fd00360b5808d00a601cc0408079001a528c1788b0d020655c400f400d82d6023404080530d2601cc36b800d0cfe1d7c3e78e8302e62ed451d96331d3650042ed83d3270e07620b5c08d00a60204039816b2ae2007c081819700f235f20b5c09d00a6020404680730dae003433f816b03b23a0c0c7816d144505ae03992110101014e0298c13011a014c60f8c0522c613cc74d80ff29e60f4c0ec8c3703c6535a04ec053187601cc04092110102023404e80730dae003433f81d9165a000c5df8bfb06aa3a0c0b68a50813b0204039941700e6020418b8d43001d02365608081011a2a0c0018aa51572020403986d71af614ecae0408d9572020403995711a8d01ce039811d00e6351c0d64079801a02040ea964500f101ce0c48bb700e630b203cc1e303b101ce592835901a206b460d8c0109e653cc5fd81d880a70204001805300e6003c560800d010219fc61686d71d062e0c6058c1909e63a6ca7983d30b020762039c053177e014c56085e714a230f41be8fac80a70204001805300e62a0c0468a0d154a18ac9b382bf23320d3416e8075156501ce0238053011a283403c8a9480a7014c023805305aa0234006808100e628c44f18a3b06b24e946908821235a05ac175407380a601cc03cc00d01020d3435b947713c6200c5db4073801a020433f8b7d16fe1ad436b968316f22dec8bb8edd09e62dac55191af0a8e01ca029c08d010201e402980031475014e046805300f23d24518407980a6027400680810cfe01e40b78aff1646067c35a9177161905be2cf8f3d01022ffc60692fb0197519c1bf8178813b020436b8079832a06b2029c08d001a020433f89e300a628ec5868e830dae02ca029c62b0d1a02042f39367057e193c1a9835d06b61fe43fd87f710021f548d6873d0fae448c3c8807900a64db49bc81fb05ba05ac175865926b216ac25781f9050e007c0cc8100811b0034040809d13c6023431582490566032c2f381db0ff20c2c3a880bb82de096a04ec08d013a02ec31580810ba6032c15c85e703b607ec3fc87fb0fee46b439e91232bae0ba4aec942d16d60b4c0fc8353296902ee046862b06fa032a046c08d0c561a340408a950176000c55240bb85765812046c00d0102278c552809d0c5609240408a830bce023204ec68d03fe18ac06585e70ff61da43eb84db0cb20bea006c0bb013a06440c4800d154a020430e86211566076450686270be202367eb8197011906460068ac08177003455b409d801a2acc0068a83031200345528ac1295e0aec5068621156d003605d81d90c3a06245d881910d921b0435d80bb03b249cc040861d180e292c4798627057652bc0fd809d05ba01d4602800d0d59064605d81d90c3a302a05dc19b032229440c48bbf010217c43ff8c2d0f121fe497a80bb223506460cd81890d92067451d81e71776189c2f8956b1f160b4c32a82d70fa206445b5419d833605b452786270339067eade919f104d0676759958283371884605862103122ec4603862703361fe4abb419b8faa51620c4c003010306242fd819b03b20cc40408ab31572557c0964081831202040cdc1890336067460a94ed180d067608c88f529da23c20cdcc0b183253d400741959e762c920c9d26905062a720c8c7eb104646cc3a3418f86b22fea0c4cc17184630ac4cd8c0882eb040c06840938c3a024c16d90b907e60bba0afc15f101505c60d3819f09aa3c0c1e8914e82cf480427f4157807e10da066c0cd18a1045e08189ea81fb44e48a940f382ae15b416e88570d6e1a040a68116813f020c5e0403582fe00d2041c09f01e62f440c4868101062f4c2b6817d2b9250cc46d8bcd006f00dc77d40f3955205ccb538bd6813f03cc04f8bd1147a020c5e9818905920ae42f881df155207bc1a887ff20c2181439d831902ea2eca079c09f17a228f4ada8bd6813f28f404f8bd717b254a45ea409f810605c45e9400d8ada533c3008bbd0ada533c16e86b70d021a6c181809f2a8203f4364800d2751020e041862b17b1020e0418bd101e62f5c2cf863902ce063c0d681890d2e58ca0c7c189063226fc5548607176606b403190ed021e) (ReplayFast.packedGroup 6 0x13604486e50e0d012600f86810cfe00ec679803d03de38640148d3104920122018c01f006233c40008e25088e00342ed86451c66172c231801f0076023a018c227006100ee0278cf2806300043258d08800302d400080310bb6119420d804c800300ec0008031003e089c047c2251b6500ee000803b1a0a2534241808e807700c405a844b0bb65a6c01d8001011f339c00f8cf119ae094436286c705021a0c33f83c114c500ee05a844b1a020ef4047800119ce007c678803b084600c42488cd7275a1c1c92391cb2cae34642cf82a90c7902d606f803080af007c0338d311a4a092c696404dad3200c201dc0310bb61a04331865f0cfe01ca018c65f0cca00c425b80568063000401880c11b9100c60268001003e00c401d801f1b66019610d8daa80770884019c2171ba900c6000803b0066013406380b501da115c018842300ca072490b80e101ea1be49078e3d081a38ea07ac01f220e364c1108d8881c3038496d4065854e115c211801f0d8e1b1413c80f50df201942119107003e1a0433f86c50442364c0c28e5503ee05cc00240f588ae483c07a84231b7e10346de40f5a41e108c00f82211c3a103470c40ed9b9a007c07640c7809a000400f81110b3e244a047c65f0cca015e25c851a809b00cc4998ce519e900ee00086810cfe184468a8dcd1d2a01340aa40338076167c00080b50066108c02b8ce71b9a36fc22b80311b7a023c032c01f1b66031c33f821b00ca36ac0948db7017b0c1c19040578066108c05a803b0b3e007c32f8665017a33c468a8cf91a02115c02b8cfd076e085467585b91a3212c420592470a36007c67884b901ea04149998ce319ae061c72a893304121df207ac4b90d061b140bb817b19c6337c07091370aa603d429684e71266257424d40bd816a007c0a58033003e02f422b80ed844238ba05ec03b016a00cc060801f08ca02f41108e18817b00bc211859f003e0edc11082171c2637542dc8e330962102c98a8701220e364c07680bd0256051451040ed8962007c706812f1aaa03b431a40c1803e34341108e28806702d400086810cfe003409f8805001a007c340868302aa33c467c8d010512015c2138cfd07f6120c2488d0519ae12a401980c104a213240bb817f19c633bc6884155801a007c21a814b8442387209fcce71b7e10d46e440b5807602d4340867f263d036e68e8c90816b345474a841b009b1b1c35f86c5001a02d406d804d02630684217412b8342355205ec01f018e02f4698403b8002007c489812a806300c467e803b19cd04ae68a81119c5e01e61108dcc800301e4000408d803e087c10e8cf080030004340867f198e0004046841b0bb61192000c08d003e1a0436386bf0d8a00042288d151c5e04442178e35024b086c6fa4111811a0004228893a8003023407c800108c9015661481ee80031a049008683205a19fc340800103de480400f86c70d7e1b1402a8d5502220c7c3c083af043605546a74111803e3554183821b1a9d015633f86810002182c900919b011a007c36386bf0cca0444192929f075e52ac2a98054822319fc34080010c16167c34081ef003e04fc09283070222378410d8e18824b007c36386bf0cfe1b1418f83af02aa06840924111803e0c1c08881259bde086c7144111860e0bcc09f801f0222364c6ea812b0df21cbc99581691bf64c346984111827e1a0c18a8307060a086c04f8ddd070e363207ccd0d0d02480434181a1205a336a046d6c9001a037c68a80b50119037e340867f1ebd000600080791c75036e34086830896348a03cc04f003e1a0436386830d8a07bc3a58e15080612440544001803e1a0433f8e1319ea036c72586110c1611442cf8e3d1c8e01e410d8000811f1be4907840c80f3007c70980c70d8e1afc36289a300f2393c04784b1025e383206dc01f044e384a05ac449087e39a2046ce6308823a52018c031005e36f203cc04b19e501ce2ea8cc6803f037c06d8079003e199c046865f016a0c4c1d18123024a047403986810cc619fc34186c50cca03e48ce9471053e24bc308814b02d606840b78d891a9a04c4aac811100f605ce11184fe82df06843418217021e353a0b5cdef042e37220a5c681233658440f740f981be01cc340867f2d19037e03c801f0cce023432f80b506260e8c08e80730cc61afc33f86832546175428a855b16d2052c74a40db80f2007c333808d0cbe02d418983a3023a01cc35f867f0d06036c20d85151056156c5b48d0c81b7007c333808d0cbe02d4189812500e6198c332919d28e20a7c49780df01b647640098fa681bf007c08e86831a1a06840878cda816b007c03c8393023a1a0c05a408d811a04a400f8683060e048c06f8db723f224fa06fc0f90d0219fc0ea8611003e0c3c36380790d7e0c1c1d680df024a0234094829b0d8a0b2c55a96112d5245d2046c0f90bb6007c0fc82af0cfe0474183802d02d6078c046416b80f64bdc09640f9803e0c1c340867f0d065a5472540f18d0219fc0f780f8803f05bc340801f03de19fc341816b01e236da0b7c681003e07bc33f8683064236dc0b5c1f706623f4205ac10f127d007e0b58079058a0b0cb4e8683003e02d4b5481ac803f01e4b4e867f2c22046c19086810d8e1afc33f86830d8a043c00f416b80f20b0cb4e86810cfe18447af8e4b064205ac08d961082d7)))) (q (q (ReplayFast.packedGroup 6 0x17ec56e8b971ca63b5408b402f8002006c0198049008604b440886f110161f5400785fb005e1884515917715662e6c962816502b1006e0198049008604b440591ad01a2313c029804501fe06b400d804d192d014e0248033008604b40078c4f0c420d3c40885fb0d6e0b748bc8c9b04623d4c5ca8c99035a38e464b405180660124021800f025a2024891950d00663cec639404d83c63e42025c0490086003c34385fb01a6075404983c0809346a4019404398ea3cec019c0330006010c00680a50091010e0198003008632945a78ae30bde55b465740498066000c63a4043800600cc5718b4f05aa010c53780ad11022fe40438c5728d6003404c806300f631d430e83f305b646fca3f4043800600cc62b80030066054c64e403d83d607a430f8267204209b419491c480772cc42fd819280670004018800f0d0e00cc0d68b391882187408a876f10462e240ae8290806700c4007803b0066003201dc5fb22ae35d407f827b03aa0482019c031006653b459840338bf200c40c994ed158900c61988b490bf62b745408c6e805f0f0480e8c5480530bcc1b1401f8bca17e45fc40018052000435f803108ba007c09e855f0101007e0008663005e00a401884550cbe19fc340801f0d8a117430585d900b600cc36386e7093a0a04002804307fe0c1c0784031805200ec01780010d021b1c35f867f0d061b1401e810f0062114ca5d8cc7026100c6017801f0d0219fc018802f126e00a201ec02f0052000434086630cbe19fc0a0813d1c960204663922b268100ce014802f0002007c340867f08b6113c22c94bb0063331c01940298d0219fcb648f5f0052000401888e300761b1c35f86c5026100c6006803b0d0219fc01e80312d923d7c73484391d1900f6017800d00761a0433f96c92976039c73c842d1d1900ee340867f209200bc74b801f1c52000401d845d0c923a2201dc02f1d2e007c71486471d2900ce74e8e2f0c923a32017c0010d8a1b1c01780330d0207bc0208e15003e34ac054403380760684019802f0002007c34086c70cfe1b146e481f71a560a0201dc033005e00040a08001003e1a04363867f0d061b14373810f0502014a019c03b005e0004019814900923d9c01e8a8c809300ec01780010066368c00f865f0d8e1b14332806b0306146c1408279098a0a9472a403d8002197c33291f71ecd00ee311853b007617ec9c6403b803e1b1c362802f000200cc6d180d9030e346c13c868314ca3a0402b40338d06188c019853b007617ec9c6803d0da900ee01780010d021b1c35f867f0d8a00ec0068049028e17e4308842e809300043628631036e0f0201dc0330a761a0c017862300021b1c35f86c5007617ec217938d08ba157c640403d805e0504000403b80021a0c0a3810e8067020435f855a805f00bc040403180021a0434196ae805f00bc35f855f0002036467f402f80021a04331865f0cfe00a422e84531c9601cc000802908ba392c08682a9013a135a014c6810cfe184433f86811ec900060148031005e0004019803b01f21b1400f86c70d0207bc614801704fa480433f86830f26089c10d8deb1bea184401e81290656353c0978dee807b108c6fa859f007a3784b5986f9241e16d420d8de2807b1a0c697894d1bc6379c9ce8113262a01246a7403b80521b1400f86c70d0200bc01981ef1852005c13e92010062167c000867f0d0638946788dfb1baa384c3c9808d1c5e1844211803d1c324e444a68e291c4200ec9ce8113262a3554024c7012bb500f62cf801f0cfe106c70e84a30b6a38343d381290dd20c84179932a8077007c3408683025204bc1958d548053000400f8681007607bc0e1930d04923854027804b005238946788d311c32355421e88b3025e38a2014c03b03863854025804f00521a040f78249261a00c401780010cfe00f4113821b1bd634a46f08d4f1bea377c21e8dc31166378c09786490b6e3a5a01ec00100764c340e18e15009e00a434081ef049200c4017867f1a1233ac66b8cfd011a19246ef8d151a32370c2db8d00807700bc019c03300760194673403b84423f02019c01f19e200cc6d94031805e007c340867f0c16331c68a81251c5d00be00f86810cfe00bc3058cc724b634547178079003e1a0436386c503820152017c02f0062000401e8031009a00ec01780010d0207bc02485b900f1012634081ef009101360178031000216fc2e58e8d0c923a7201dc02f0062000401d803d9a2a16e468c86491a1100ee0178031000200ec7388e790b72192473e403b805e00c4000803d0b7235cc0068463007601e201ec249005e167c0008681009a01440338e6b0b6a1e843828ddf0442351401e8dce80cf19240174051803e1e4c33f8e8f1cc212c47068129017a390a026c03b009301241108dc4809319241108dce805f00c4000801f0d8e1b147178e250b7e3874024802f04f2590c1838e12805f007c000859f006233c471785bf1c3a16e47198e25005e34c40248db321b61a0433f81f701f6384c02680511c322534710939d19f61e846fd925701ad0146064867f1c1a04a405e404d8002007c7128cf11c3a10c4006859f08c22534710939d077a1e849b4952908d900be00f8e2f1c4a03240248db3005e10c434086c70d7e19fc34186c5010e0a0400281f709fe3d8402680670542590c0d6817100a1) (q (ReplayFast.packedGroup 6 0x2c6403780ab01ba00f427990d122e6005c89c814702ad00f6a0786df189d00b60188013008200b403780dd14060042016c0310c62004e018802b0d3e004c0168043007a054489c4043a27200c4021801302a1010e34f8007005900fe0f591830216430a016c03f002600c40ea802d23f900fe00980a10055004e01594ed103e00ac0188dad0b26004c2fd84e1001a3cc487c844521f5004e0088001005600c46d685930b2a004c34f803d0db60694501876f012e2ebc1bc84e50652038c0e088e8802f00047c781ed0c1e0714acb40138056005c009801907f23d3a018c02b012a00c456a89ff217d00c6000802b0bf6025430e8011035a054c3b78f3d023d00b6006851d13b100ae198801b8056006c03f402b803600ac014869f000e2d4a015c01b00522cf200dc00d006200ac1989153007e202c8d69319003500ae018802b06621a7c006802d0a3a03f44cf80ff00b22a72016c02d0056451c1988b48807f469c69a4031806200fc016c331005a00ac8b180ff0bf6266c7bc403f806203940d64031866231bc198802b227203fc0228b48805b0ffc006802b005a06b41988b530bfe2a02016c00100560d3c01686211ee6003a016c3310bf60f040ea9269166900ae198869f0c2200ac57a800d0bfe4b94404912301a23b5429d950d156500ae00685ff0d3e0c84016803f0975006e568871b1679003e024800f0062006c023804318ea00ac652816d000e29ba015c02b0062003c63a80c518ad003e007802b008655c40288b310056010cab88051008e1b5c024804b169650045a4898f02da2c0c0178a26809700ac021957100a2012c02380490c5601f42f3864f16920df459c88ff144d0146023800f06b2012416a80430dae012c6ad838926d61e2c3c6853b0ed21bc42ab918f09960864328404b857e011a024c047057e00ac021803115c655c4544820d001d011e00d8aab0056010c0188be32ae22c4c16a8047001a13745ef809f06124c4c5ee40478036011c0248bdc808f003c000801b0056010c0188be32ae22c4c55586d728022f7c9048a3f0c3e011c7418b6e8093006c2fe8aab0056010c0188be32ae22c4c16a8cc317c100ae015804913d6277405089d6809300ac00d89c10062010c03b800f0dae00b40b6898f12ea026c01789d6806300c4024800f052a31ca024c03100362f32022c5fb153900c601880430d3e006c003801b007715e403f4031805600c456e802d018a2b14018c0310076032c01d83c103d200ac4eb890301d500ee00d94ed0782075401d812d101620548d6879105e2295491f8bc2807753b401d40319e7600c2015c129009200340158045009635d41e081d502b600c456e94b90259012e620804500560124007800d18de2444a3585fb024e31c2022c049001a01140258d751599012e56280458056003c08185f48057012c0158053003600ac555810300a228fc024800d0086012c26e8bdf03ce23ea015c04500aa015c2bc8049032e014400680430096137400d86972c663a4c01585db071a1e243ea91ad0afe1f942e340578092003c0cb8051009600340218057127101160cb8049001a010c02584dd001e539c1ac804480af176c30380b121ca29a202ac049001a2ce46ba8b3080a3012c00d80430092003426e800f00a22aac56f81970d1a18ac69082d906a60d6454c81371511014600d80430252012400680510516040c00786d700a6065c2378b970d6e0d3406640538092003400d8bdd06122f32028c0430206012400684dd001e0144029819708de01f45cc4053803637a45ef405180861b5c00d802f1786010c36b802f0092003426e807d18a5012e62b8049001a35d463a40498086006c024804b000e01240298055194a006c5f1819700a2040c8218a6e80ab012400d805317c6065c028810300aa07546be40558092014c0258c570846404a029c0510206012c2d7851d00a601540cb93050d4a202c40991ad0de6270a02ac5af00362f742fc948103aa0f0456a83f30c3a2f7c3508be080a714742d780510206006c19885f3025a207440588130ffe175c37981d5078204cc0cb8b6f147e0d34310800f22de2f82028c04b2766012457185af0a3a006c55586a510261bcc0cb80630269012e566801b0096147400791a71016204c40a91ad0de61e4404f819713860e32025cc750093010c02486d70252012c59780d4809744e4024c0490206010c36b801b013e065c2de937917121e248d68c4105e200bc0ed8a5a809304a4021801b282e0c740948d47159901166908ade808702cc019804301a2006c5ed8045192e396c5fd404580362f6c0688045294653ec0ea8a6704be326c0428c98808b006c5ed91ad0f12396c96e404381662d1a019c01b0166004464e401b80660124021812d001e202c4048687235a006c022804b14ce53dc64b8c4f035a0fcc32d81cb1186062a025c05500a2011400d80530096296c8e08b8880ab230c019405198aa000401980510c3a1dbc79d801b0092010c019815f02590146022801b0092010c028800e80a7011400d80330092010c096880b235a014c53495d7172d014e022801b0092010c2fd8e93225d014653694f7194501160198f3b159900be0008d82803700cc461801b005e054c56280490086006c0a983c103aa003c34385fb01a500be017801b00a214ec0248043001e) (ReplayFast.packedGroup 6 0x2c53a4067801631d202dc00b17d1014e0058c4a80a3002cb50404f8016333a026c00b1721011e0058c5c808b002c5eb4041801631aa01fc00b15ad00e60058bf6806f002c5a140358016298a015c00b14f5006e0058b568033002c662401780163252004c00f0016330400580090d6a00c463540098012004c36d800f116e0042009c00b198100460058c908013002c660834b0d6e00243d18c6a8013002c5598a7b03b600142f882b91dda013464882310e761fe46359179045e19446ba8b65001a10f4004400b8022002c0d68013189d002e00881ad29da002a008c019001653b400b80110bf6006c405812d0d461a2c5a2401b8ea246b453282b900aa2b62008c01b0032002c0a98011025a20543c8802b0d3e005c13a869d006a0b74033908f2be60d4c96e8bd8806b3cf463b401b8032002c0a9801102fa00ac00b861d0ada03cc0a680471d320e2c01b8c768033003c44b800f00161ad40088853012a46fc11d8010802f003c0288011023a005c1e0800b0d3e006419783f7121209ec01f8051059200440388325021e006c84880bf0c1e081c41b90748033002c00b83c10c3a014400883eb0796136408e8034802f002c00b858b00a200442a28e87008a0b74703401780a20044005869f00a600640278041002e047401c401780a2004400585fb0d3e003408e8df3064a10ec00b84852921014e0288011007e002c7c791bf1c923c7c748804480a317ec972880b235a1d44039805b001600fc03985fb25ca202c8d6806f00a6296430e805080df17ec972880922462044378806e80e717ec9728809224620443788ab300df5434a97853b0996453a02dc2b900ab076c05d82f080a729840378a36807f002c30f803f069e014c007403f807e1a7c02a805b000e2e3a02dc69f00b5015634f805500b70a54003809e80ab17ec97288150f22202c3b891ad00162acc0378633013d00fe005801101e600fc01585fb0106322c0b0403f812a07ac0ea801101e6019c42b85fb25ca202c8d6805515660bc407f8c4918aa0ca48b48f99007d015604a81d5052a028c5e48aa701e640e45b6403b879600d62a295ed0ab2453c0c0401b801618742cc86772c02048c74f40138036002c0158d7500261a747ea827a805735d4015401b801606bc005801b00570174009401b80160254a6888730d6a006c0098e49237e25ba00dd6150017006c278803b001e00ac0058c5b005344e40538dac8017006c005803b133600a2015cc67133632ea014ccb72a5229ca00dc00b0076297c64495291909002e005801b00763222005c03b0016321400dc03b1e76007400d400b80160d3435b832700b617ec97288092246204437886870d3e5434756952f0c4e255c14a82c1056212940bf802b006a0d9c17980290db61d24af840358f5a1e0a015d2e51012448ca86868712ae05fc40886f12a5e129401d842300560bcc1b3932901ee238401889068017016c2fd92e51012448c40886f10d0e00ec005800d00560bcc02a88bd2a1a3ab44ab8295099a0b04158803480ab3ab4157803b00b6002c2fd82750056003c35a80550db6014c01881672be229146228de501860b7a02ac6b51d5a0abc14a85fb25ca2024891880b0fd200ec03a8bc7010640e43108b8104d60754118920c8017108c005834f052a01da005c00b084600ec4838118801735d426c800b00aa01ca03bc03b11c2046202ac6b5203e151434e95ed09f201547734073807631ba005c62100221b6c029847d006244ac0088f8d09b217ec8a78ccb0a76511c005405b8bf600ec49a8073069e016c00d84230231016e972880922463ab401d80a3196a0abc40587e90d36003c62d81ad0d6a18845c084f30462016a03ac03b15660a545574073807632dc14a8be680df4b3c0ea827a80770cc479d803b1f71000634d800080775a9c01d406ba3363daa01dc331025a202c559803b0bf6204431087d525d20f4c3788a2b1b5a2b6201dc03b066204b4404912310161fa43ea85fb05e60e140358a070aca3e2c50e86870c4e564c3a389572b4e14ec0bf81bf08d219742768531001d01ae19885fb025a202c3ff87d503be06a2031c6f12aa100569ea800e800b321c579806b002a2e9c03d800517e632e416b8c6511fa003c00686b5006229dc7af8063036901ae0078cb9000a2fcc50180151d3646bc2418c64802b003c00a8cb8800b00140074015800a2fcc1a58053190e00545018e9b091e319200acc87000a2fcc1a5805311fa13cc74d8a1118c600542448536800b333465c806f070a0014035835306b201cc5ae406b80d64b72039c2dd057e0d341a082311992189c03a8bf90d3601cc3fc864f11fa30ca039c7e92b1e321c2b090d080df0e14517806b070a28bc96e406b99921e1c89187890fd24034a7e40678c3e0d3416e81e9047a54548bc82028063188401840659a86003a000c001028500de000803680b70004048405980022b8202bc0010375015600090c680a700047b9405180021dba025c0012cd50126000962e808f0004ae44045800239ba021c001279d00f60008e82806300048bb402d80020732012c001265d00860009150802f00342cb843b01de15bc2b68db0802700c40098631002e00c40098ce1008200ac00881ed069e49b40754017805a00c4009804100561a7c0068021004a15c40e281e90bf2))) (q (ReplayFast.packedGroup 5 0x3c0f78011000600345a0800b14823b92006ca35021213c400886951e760124012802d015e3b7c20e8d0b20e200341d04013827641ca008c011002604ec68140139b5a1ae400e800f0d2a07bc00182c909e23cec0098cf70fea012422d9090802704ec008c69500063cec1558dad089a0c743fa400f8022003c18486951e7613c49094011801e1a5479d94010c0215b403086c10d7244e499085970b323d0c6d3400f8d2a000c00794010c0215b436086b90d8644e40b1859907163e3a007c4f129da1a546d691392cfa0f9c0838d0b10d21fd436086b90d86164c00780031e7636b427891392cfa1a5468588690fea1ae4024859302723132007cab500b2009a006c42d0019002e222800c80131b5c6e340079f02153a002c6b700ad00060008009000a01d42798028800b003c000899b00110006003800900260014029801128d600342fe856d0016019c35a8017003200c4a198045057e52bc24f803706a60004026401980260014029801128d600342fe800b006a0ae4aa887f90ea246b402a803e8027001c00981df006a005c003862700a6002403386b50062159400c84690c2a1fa43fc9577008900660048df300cd004e03386b5002e014c00485f10c4e3e2cac187d50ff2554401a8031013d004600894ed009e002403380070c7237cc03c856b0c1e003400f846910aa5174887842d2229004600880790012108c6fe8f8d08d2001c02785e725761fa43fc87eb0fae15aca2e864f019e016c34692d923d634cc9ac84af02fe008c6934011801253b4033861d00220fac26c803a802353b4006801f0c1e013c31c810f00a2406a004c1ad008e35d400680090022176c878801e802300240d680471aea00cc279915b01fe0fcc03b80111eba0bc2008c0090066011c0d680070032189c6ba84f3001a456c07f80770022006c02e806f00c61d7a008c62705aa1a3c38d875f0eb21bc48918765099a54bc32786d10d9e53ac267828906ca0402004c019035a00cc002801100ee001c004807b1b72189c2b2857d23221f4c3ed846902ea448c3b18e8b05d614ec32a86ce801300cc0d69163006606b40238013000e0014008801910e603fc0838109005601bc3108009007a438403486dd06a648ec8bc88190d1e006a015c00700ee001400881e71f161f6c3b194a08027001402381ad00e601dc6ba800d0bee341c0034011808e06b46ba85ef001900263108d7508ee5a5c1f18e8b01164554af04007802200ac0048007002500ae02080110056002401c8ab302da53b4002400b8016036a002c00b000901ee005807a80f3002c5fc407780162bb203ac00b18ad01ce0058ba280df) (q (ReplayFast.packedGroup 3 0x1c411a87f50c1a16c405c40058022003c0018f3b0016001436b80091af600bc036854906f6053a002c00b04ea041c08484f10022003c34a80031e76004c035801528e2342c08d88690d821ae4025800d1b5a00140038fab1c1e0632002d3cd04ea1a542788e07000a010c27a8bee802b000c007800b002601ac20e810702124f3427880111a16046c28a87f50042545c456801480270424008800f1a16017a006c0b7004a0ada005c00b0276505a005c00d001e22ac005813b001e07bc15c9060801b000c164400b8272003c0f7810700221a5479d84f1146a002c009800d004a00b405780e91ba1003609d90908017) (ReplayFast.packedGroup 1 0x281ad000201940018000800b000489c8f3b0d2a00141558011001e000c278967d063a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40146 : (runProg 6 (evenMask 217) (s40146,get4 s40146 0) p40146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h46 h56 h64 h75 h78 h84 h90 h107 h108 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have good : Claims4 f s40146 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,Z7123,(R u1 Z4 1)⟩,⟨Z943,(R Z4899 u117 117),Z943,Z943⟩,⟨Z1762,(R (R Z5656 u38 38) u48 48),Z1762,Z1762⟩,⟨Z2694,Z6460,Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4295 u90 90),(R Z7568 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,(R Z5314 u90 90),Z1128,Z1128⟩,⟨(R Z1923 u117 117),(R (R (R Z5773 u42 42) u48 48) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6656,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4523 u38 38) u45 45),Z7796,(R u14 Z446 14)⟩,⟨(R u75 Z1370 75),(R Z5421 u42 42),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u121 Z2128 121),Z6002,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,Z6812,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z733 71),(R Z4787 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1604 u127 127),Z5530,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2584 u58 58),(R Z6280 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3611,Z6927,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,Z7295,(R u65 Z31 65)⟩,⟨(R u20 Z982 20),Z5209,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1814 u67 67),(R (R Z5683 u45 45) u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u126 Z2818 126),Z6510,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4356 u117 117),(R Z7594 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z5336 u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),(R Z5823 u45 45),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6713,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R (R Z4624 u45 45) u48 48),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5444 u42 42),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R (R Z2264 u42 42) u43 43) u48 48),Z6040,(R (R (R Z2264 u42 42) u43 43) u48 48),(R (R (R Z2264 u42 42) u43 43) u48 48)⟩,⟨Z3446,Z6837,Z3446,Z3446⟩⟩,⟨⟨Z801,(R Z4809 u117 117),Z801,Z801⟩,⟨Z1646,(R (R Z5568 u48 48) u117 117),Z1646,Z1646⟩,⟨Z2619,Z6328,Z2619,Z2619⟩,⟨Z3644,Z6960,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4196,(R Z7401 u28 28),(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),(R Z5240 u48 48),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1834,(R (R (R Z5709 u38 38) u42 42) u45 45),Z1834,Z1834⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6548 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4403,Z7634,(R u7 Z337 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5362 u90 90) u127 127),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u71 Z2019 71),(R (R Z5848 u48 48) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3201 126),Z6740,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u75 Z580 75),(R Z4667 u48 48),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1495,(R (R Z5469 u42 42) u117 117),Z1495,Z1495⟩,⟨(R (R Z2426 u43 43) u48 48),Z6084,(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,⟨Z3515,Z6863,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z840 65),(R Z4830 u45 45),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R (R Z5598 u38 38) u42 42),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,Z6376,Z2651,Z2651⟩,⟨Z3727,Z7059,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4251 u127 127),(R Z7512 u28 28),(R u20 Z160 20)⟩,⟨Z1106,(R (R Z5273 u42 42) u117 117),Z1106,Z1106⟩,⟨(R Z1866 u108 108),(R Z5738 u38 38),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2950 121),Z6610,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4445,(R Z7729 u108 108),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5393 u45 45) u90 90) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2077 u120 120),Z5968,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3318,Z6793,Z3318,Z3318⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4708 u127 127),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1568,(R Z5499 u117 117),Z1568,Z1568⟩,⟨Z2507,Z6152,Z2507,Z2507⟩,⟨Z3569,Z6892,Z3569,Z3569⟩⟩,⟨⟨(R u20 Z878 20),(R Z4862 u42 42),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1741,(R (R Z5628 u45 45) u117 117),Z1741,Z1741⟩,⟨(R u20 Z2670 20),Z6418,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3787,Z7082,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R Z7128 u28 28),(R u1 Z14 1)⟩,⟨Z961,(R Z5194 u90 90),Z961,Z961⟩,⟨(R Z1787 u43 43),(R Z5661 u38 38),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2713 u120 120),Z6476,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4308 u90 90),Z7580,(R Z270 u38 38)⟩,⟨(R u7 Z1137 7),(R (R Z5319 u45 45) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,(R (R Z5778 u42 42) u127 127),Z1956,Z1956⟩,⟨(R u57 Z3020 57),(R Z6674 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z481,(R Z4535 u38 38),Z7822,Z481⟩,⟨Z1376,(R Z5427 u117 117),Z1376,Z1376⟩,⟨(R Z2187 u110 110),Z6010,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3380,Z6816,Z3380,Z3380⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z4792 u48 48) u90 90),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5543 u42 42) u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2589,Z6294,Z2589,Z2589⟩,⟨Z3615,Z6933,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3983,Z7300,Z35⟩,⟨(R (R u20 Z992 20) u28 28),Z5216,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1821,(R (R Z5689 u48 48) u117 117),Z1821,Z1821⟩,⟨(R u56 Z2828 56),(R Z6518 u108 108),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4371,Z7607,(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R (R Z5342 u42 42) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),(R (R Z5828 u45 45) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3115,Z6718,Z3115,Z3115⟩⟩,⟨⟨Z546,(R (R Z4636 u45 45) u117 117),Z546,Z546⟩,⟨Z1458,(R Z5450 u117 117),Z1458,Z1458⟩,⟨Z2332,Z6050,Z2332,Z2332⟩,⟨Z3469,(R Z6841 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z805 u78 78),(R Z4815 u38 38),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1653,(R Z5577 u117 117),Z1653,Z1653⟩,⟨Z2634,Z6348,Z2634,Z2634⟩,⟨Z3651,(R Z6978 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4208,Z7442,(R u65 Z68 65)⟩,⟨Z1076,(R Z5246 u127 127),Z1076,Z1076⟩,⟨Z1838,(R (R (R Z5713 u38 38) u42 42) u117 117),Z1838,Z1838⟩,⟨(R u56 Z2888 56),(R Z6560 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4408 u117 117),Z7672,(R u7 Z341 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5367 u38 38) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2024,(R Z5858 u117 117),Z2024,Z2024⟩,⟨(R u126 Z3208 126),Z6747,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z589,Z4676,Z589,Z589⟩,⟨Z1499,(R Z5482 u45 45),Z1499,Z1499⟩,⟨(R u107 Z2432 107),Z6108,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3522,(R Z6874 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z849 65),(R Z4839 u42 42),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z5603 u38 38),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,(R Z6386 u108 108),Z2657,Z2657⟩,⟨Z3752,(R Z7064 u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z185,(R Z4260 u90 90),Z7517,Z185⟩,⟨Z1112,(R Z5286 u45 45),Z1112,Z1112⟩,⟨Z1871,(R Z5745 u38 38),Z1871,Z1871⟩,⟨(R u121 Z2954 121),Z6622,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4456 u117 117),(R (R Z7737 u28 28) u108 108),(R u1 Z392 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5398 u48 48) u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u120 120),Z5976,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3326,Z6797,Z3326,Z3326⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4720 u117 117) u127 127),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1577,(R Z5508 u127 127),Z1577,Z1577⟩,⟨(R u57 Z2516 57),Z6236,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3575,Z6896,Z3575,Z3575⟩⟩,⟨⟨Z897,(R (R Z4867 u42 42) u127 127),Z897,Z897⟩,⟨Z1749,(R (R Z5634 u48 48) u117 117),Z1749,Z1749⟩,⟨(R u20 Z2675 20),Z6428,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3803,Z7090,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R Z7136 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5198 u42 42) u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1791 u43 43),(R Z5666 u42 42),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6492,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4316,Z7585,(R Z295 u78 78)⟩,⟨(R u7 Z1145 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1963,(R (R Z5784 u42 42) u117 117),Z1963,Z1963⟩,⟨(R u57 Z3033 57),Z6688,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4557 u42 42) u45 45),(R Z7844 u108 108),(R Z490 u90 90)⟩,⟨(R u75 Z1387 75),(R Z5433 u42 42),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6018,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨Z3386,Z6822,Z3386,Z3386⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z4797 u90 90),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1635,(R Z5549 u42 42),Z1635,Z1635⟩,⟨Z2599,Z6304,Z2599,Z2599⟩,⟨Z3619,Z6938,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4003,Z7307,(R u1 Z39 1)⟩,⟨Z1023,Z5223,Z1023,Z1023⟩,⟨Z1825,(R Z5694 u117 117),Z1825,Z1825⟩,⟨(R u56 Z2834 56),Z6528,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4383 u42 42),Z7613,(R u71 Z326 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5347 u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u7 Z1996 7),(R (R (R Z5834 u45 45) u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3121 u108 108),Z6729,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z564,(R (R Z4647 u45 45) u127 127),Z564,Z564⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5456 u38 38) u45 45),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2342 u110 110),Z6058,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3500,(R Z6846 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z809,Z4820,Z809,Z809⟩,⟨Z1657,(R Z5587 u38 38),Z1657,Z1657⟩,⟨Z2642,Z6356,Z2642,Z2642⟩,⟨Z3668,(R Z6999 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z87,Z4231,Z7488,Z87⟩,⟨Z1088,(R Z5257 u127 127),Z1088,Z1088⟩,⟨Z1850,(R (R Z5726 u38 38) u45 45),Z1850,Z1850⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6568 u28 28),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4420 u127 127),(R Z7691 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5376 u42 42) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z5865 u117 117) u127 127),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6768,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z625 u45 45),Z4688,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5487 u45 45) u127 127),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2488,Z6120,Z2488,Z2488⟩,⟨Z3528,Z6883,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z856 65),Z4847,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,(R Z5611 u42 42),Z1706,Z1706⟩,⟨Z2661,Z6400,Z2661,Z2661⟩,⟨Z3763,Z7070,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4271 u38 38) u90 90),(R Z7524 u28 28),(R (R Z191 u67 67) u84 84)⟩,⟨Z1116,(R (R Z5291 u45 45) u127 127),Z1116,Z1116⟩,⟨(R Z1897 u45 45),(R (R Z5763 u42 42) u45 45),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2958 121),Z6634,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4469 u38 38),(R Z7749 u28 28),(R u65 Z421 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5403 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5986,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3335,Z6804,Z3335,Z3335⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4772,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1581,(R Z5514 u48 48),Z1581,Z1581⟩,⟨(R u121 Z2542 121),Z6252,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,Z6900,Z3591,Z3591⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4882 u45 45) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1754,(R Z5639 u117 117),Z1754,Z1754⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6436 u108 108),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3823,Z7099,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z7161,(R u65 Z23 65)⟩,⟨(R u20 Z974 20),(R Z5203 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u107 Z1796 107),(R (R Z5671 u42 42) u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6502,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4327 u38 38),(R Z7590 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R (R Z5332 u45 45) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1974 u110 110),(R (R Z5818 u45 45) u48 48),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6700 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z4583 u42 42),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1430,Z5438,Z1430,Z1430⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6026,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨Z3413,Z6832,Z3413,Z3413⟩⟩,⟨⟨Z775,Z4801,Z775,Z775⟩,⟨Z1641,(R Z5561 u45 45),Z1641,Z1641⟩,⟨Z2608,(R Z6312 u28 28),Z2608,Z2608⟩,⟨Z3635,Z6944,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4021 u48 48),(R Z7353 u28 28),(R u1 Z44 1)⟩,⟨Z1046,(R Z5234 u127 127),Z1046,Z1046⟩,⟨Z1829,Z5700,Z1829,Z1829⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6536 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4393 u48 48),(R Z7623 u108 108),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5353 u42 42) u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u71 Z2012 71),(R Z5841 u48 48),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3195 126),Z6735,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u75 Z574 75),(R Z4655 u48 48),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1484,(R (R Z5465 u42 42) u45 45),Z1484,Z1484⟩,⟨Z2347,Z6068,Z2347,Z2347⟩,⟨Z3506,Z6855,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),(R Z4825 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z5592,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,(R Z6364 u28 28),Z2646,Z2646⟩,⟨Z3691,Z7054,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,(R Z4239 u117 117),Z7499,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5264 u38 38) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1857,(R (R (R Z5731 u38 38) u45 45) u127 127),Z1857,Z1857⟩,⟨(R u57 Z2946 57),Z6584,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4431 u42 42),(R Z7696 u28 28),(R u71 Z365 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5381 u42 42) u90 90) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2067,Z5956,Z2067,Z2067⟩,⟨(R u126 Z3303 126),Z6780,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4696 u117 117),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1560,(R (R Z5493 u48 48) u127 127),Z1560,Z1560⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6132 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3563,Z6888,Z3563,Z3563⟩⟩,⟨⟨Z873,(R (R Z4852 u38 38) u48 48),Z873,Z873⟩,⟨(R Z1736 u42 42),(R (R Z5616 u42 42) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2665,(R Z6410 u28 28),Z2665,Z2665⟩,⟨Z3780,Z7075,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4288 u48 48) u90 90),Z7547,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R Z5302 u127 127),Z1124,Z1124⟩,⟨Z1919,(R (R Z5768 u42 42) u48 48),Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z6646,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4485 u48 48),(R Z7761 u28 28),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z5413 u90 90) u117 117),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5994,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3351,(R Z6808 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z714 7),Z4782,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1600,(R Z5521 u38 38),Z1600,Z1600⟩,⟨Z2560,Z6264,Z2560,Z2560⟩,⟨Z3606,(R Z6922 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z917,(R Z4890 u117 117),Z917,Z917⟩,⟨Z1758,(R (R Z5649 u117 117) u127 127),Z1758,Z1758⟩,⟨(R u56 Z2683 56),Z6448,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3827,Z7116,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R Z7124 u108 108),(R u1 Z5 1)⟩,⟨Z954,(R (R Z4900 u117 117) u127 127),Z954,Z954⟩,⟨Z1763,(R Z5657 u38 38),Z1763,Z1763⟩,⟨Z2695,Z6464,Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4296 u90 90),Z7571,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5315 u90 90),Z1129,Z1129⟩,⟨Z1951,(R Z5774 u42 42),Z1951,Z1951⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6660 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z4524 u38 38) u45 45),Z7798,(R u14 Z452 14)⟩,⟨Z1372,(R Z5423 u45 45),Z1372,Z1372⟩,⟨Z2171,Z6004,Z2171,Z2171⟩,⟨Z3372,Z6813,Z3372,Z3372⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z4788 u38 38) u90 90),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R Z1605 u127 127),(R Z5531 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6284,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3612,(R Z6928 u108 108),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R Z7297 u28 28),(R u65 Z32 65)⟩,⟨(R u20 Z983 20),Z5210,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1818,(R Z5685 u45 45),Z1818,Z1818⟩,⟨Z2825,Z6512,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z4364,(R Z7595 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5338 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1984 7),(R (R Z5824 u45 45) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6715,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R Z4631 u45 45),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R Z1445 u84 84),(R Z5446 u45 45),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2266 u42 42) u43 43),Z6044,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨Z3449,Z6838,Z3449,Z3449⟩⟩,⟨⟨Z802,(R Z4812 u127 127),Z802,Z802⟩,⟨Z1649,(R Z5570 u48 48),Z1649,Z1649⟩,⟨Z2620,Z6332,Z2620,Z2620⟩,⟨Z3645,(R Z6961 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4200,Z7412,(R u65 Z65 65)⟩,⟨(R Z1073 u117 117),Z5241,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1835,(R (R (R Z5710 u38 38) u42 42) u48 48),Z1835,Z1835⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6550 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4404,(R Z7639 u108 108),(R u7 Z338 7)⟩,⟨Z1210,(R (R (R Z5363 u38 38) u42 42) u90 90),Z1210,Z1210⟩,⟨(R u71 Z2021 71),(R (R (R Z5849 u48 48) u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3203 126),Z6741,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z583,(R Z4668 u48 48),Z583,Z583⟩,⟨Z1496,(R Z5471 u42 42),Z1496,Z1496⟩,⟨(R (R Z2427 u43 43) u45 45),Z6092,(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,⟨Z3517,Z6864,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z843 65),Z4832,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R (R Z5600 u38 38) u45 45),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z6380,Z2652,Z2652⟩,⟨Z3729,Z7060,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4252 u127 127),Z7513,(R u20 Z161 20)⟩,⟨Z1107,(R Z5275 u42 42),Z1107,Z1107⟩,⟨Z1867,(R (R Z5739 u38 38) u117 117),Z1867,Z1867⟩,⟨(R u121 Z2951 121),(R Z6614 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4448,Z7732,(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R (R Z5395 u45 45) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,Z5970,Z2078,Z2078⟩,⟨Z3319,Z6794,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z657 14),(R Z4715 u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1571,(R Z5502 u127 127),Z1571,Z1571⟩,⟨(R u57 Z2509 57),Z6162,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z6893,Z3570,Z3570⟩⟩,⟨⟨(R u20 Z879 20),(R Z4863 u42 42),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1743,(R Z5630 u45 45),Z1743,Z1743⟩,⟨(R u56 Z2671 56),Z6422,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3789,Z7084,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R Z7131 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5195 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1788,(R (R Z5662 u38 38) u127 127),Z1788,Z1788⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6480 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z289,(R (R Z4311 u90 90) u127 127),Z7581,Z289⟩,⟨(R u7 Z1139 7),(R (R Z5320 u48 48) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R (R Z5779 u42 42) u117 117),Z1957,Z1957⟩,⟨(R u57 Z3022 57),Z6680,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4539 u38 38) u117 117),(R Z7823 u108 108),(R (R Z487 u78 78) u90 90)⟩,⟨(R u75 Z1379 75),Z5429,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6012,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3382,Z6817,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),(R Z4793 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5544 u42 42) u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2590,Z6296,Z2590,Z2590⟩,⟨Z3616,Z6934,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3984,Z7302,(R u1 Z36 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5218 u117 117),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1822,(R Z5691 u48 48),Z1822,Z1822⟩,⟨(R u56 Z2830 56),(R Z6520 u108 108),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4372,(R Z7608 u108 108),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R (R Z5344 u45 45) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),(R Z5830 u45 45),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3118 u108 108),Z6719,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z557,(R Z4643 u45 45),Z557,Z557⟩,⟨Z1461,Z5452,Z1461,Z1461⟩,⟨Z2334,Z6052,Z2334,Z2334⟩,⟨Z3471,(R Z6842 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z806 u78 78),(R Z4816 u42 42),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1654,(R Z5580 u127 127),Z1654,Z1654⟩,⟨Z2635,Z6350,Z2635,Z2635⟩,⟨Z3661,(R Z6988 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4227 u48 48),(R Z7444 u28 28),(R u65 Z69 65)⟩,⟨Z1077,(R Z5247 u38 38),Z1077,Z1077⟩,⟨Z1845,(R (R Z5715 u38 38) u42 42),Z1845,Z1845⟩,⟨(R u56 Z2897 56),(R Z6562 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z342 7),Z4415,Z7677,(R u7 Z342 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5372 u38 38) u90 90) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2030,(R (R Z5859 u117 117) u127 127),Z2030,Z2030⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6764,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4679 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 Z1530 126),(R Z5483 u45 45),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2434 107),Z6112,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3524,Z6877,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z851 65),(R Z4842 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),(R (R Z5604 u38 38) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z6392,Z2658,Z2658⟩,⟨Z3754,Z7066,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4263 u90 90),(R Z7518 u108 108),(R (R Z188 u67 67) u84 84)⟩,⟨Z1113,(R Z5287 u45 45),Z1113,Z1113⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z5748 u38 38) u117 117),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2955 121),Z6626,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z410 u11 11),Z4464,(R Z7739 u28 28),(R Z410 u11 11)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5399 u48 48) u90 90) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2082 u120 120),Z5978,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3327,Z6799,Z3327,Z3327⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z4732 u127 127),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1578,Z5509,Z1578,Z1578⟩,⟨(R u57 Z2518 57),Z6240,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3577,(R Z6897 u108 108),Z3577,Z3577⟩⟩,⟨⟨Z909,(R Z4877 u45 45),Z909,Z909⟩,⟨Z1750,(R Z5636 u48 48),Z1750,Z1750⟩,⟨(R u20 Z2676 20),Z6430,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3805,(R Z7091 u108 108),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,Z7145,(R u65 Z20 65)⟩,⟨(R Z969 u67 67),(R (R Z5200 u45 45) u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1792,(R Z5667 u42 42),Z1792,Z1792⟩,⟨Z2735,(R Z6494 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z296,Z4320,Z7586,Z296⟩,⟨(R u7 Z1146 7),(R (R Z5326 u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1969,(R (R (R Z5785 u42 42) u117 117) u127 127),Z1969,Z1969⟩,⟨(R u121 Z3046 121),(R Z6692 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4564 u42 42) u48 48),(R Z7845 u108 108),(R (R Z491 u78 78) u90 90)⟩,⟨Z1389,(R Z5435 u45 45),Z1389,Z1389⟩,⟨(R u107 Z2232 107),Z6020,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3388,(R Z6829 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4798 u90 90) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,(R (R Z5550 u42 42) u127 127),Z1637,Z1637⟩,⟨Z2602,Z6306,Z2602,Z2602⟩,⟨Z3620,Z6939,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4004,Z7309,(R u1 Z41 1)⟩,⟨Z1032,(R Z5224 u38 38),Z1032,Z1032⟩,⟨Z1826,Z5696,Z1826,Z1826⟩,⟨Z2836,Z6530,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z330 71),(R Z4384 u42 42),(R Z7614 u108 108),(R u71 Z330 71)⟩,⟨(R u56 Z1191 56),(R (R Z5348 u90 90) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1997 7),(R (R Z5837 u45 45) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3123 u108 108),Z6732,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R (R Z4648 u45 45) u127 127),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5457 u38 38) u48 48),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2344 u110 110),Z6060,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3501,(R Z6847 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z810 u78 78),Z4821,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1658,(R Z5588 u42 42),Z1658,Z1658⟩,⟨Z2643,Z6358,Z2643,Z2643⟩,⟨Z3670,Z7017,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4232,Z7490,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z5258 u38 38) u42 42),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1851,(R (R Z5727 u38 38) u45 45),Z1851,Z1851⟩,⟨(R u57 Z2939 57),Z6572,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4421,(R Z7692 u28 28),(R u71 Z362 71)⟩,⟨Z1235,(R (R Z5377 u42 42) u90 90),Z1235,Z1235⟩,⟨Z2057,(R Z5868 u127 127),Z2057,Z2057⟩,⟨(R (R Z3234 u61 61) u64 64),Z6772,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z644,(R Z4691 u127 127),Z644,Z644⟩,⟨Z1553,(R Z5488 u48 48),Z1553,Z1553⟩,⟨Z2489,Z6124,Z2489,Z2489⟩,⟨Z3530,Z6885,Z3530,Z3530⟩⟩,⟨⟨Z859,(R Z4848 u127 127),Z859,Z859⟩,⟨Z1712,(R Z5612 u42 42),Z1712,Z1712⟩,⟨Z2662,Z6404,Z2662,Z2662⟩,⟨Z3775,(R Z7072 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z4276 u42 42) u90 90),(R Z7526 u28 28),(R (R Z192 u67 67) u84 84)⟩,⟨Z1118,(R Z5292 u48 48),Z1118,Z1118⟩,⟨Z1898,(R (R (R Z5764 u42 42) u45 45) u117 117),Z1898,Z1898⟩,⟨(R u121 Z2959 121),Z6636,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4472 u38 38),(R Z7752 u28 28),(R u65 Z422 65)⟩,⟨Z1341,(R Z5406 u90 90),Z1341,Z1341⟩,⟨(R u121 Z2115 121),Z5988,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3337,Z6805,Z3337,Z3337⟩⟩,⟨⟨Z705,(R Z4774 u42 42),Z705,Z705⟩,⟨Z1582,(R Z5517 u117 117),Z1582,Z1582⟩,⟨(R u121 Z2547 121),(R Z6254 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,Z6918,Z3593,Z3593⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4887 u48 48),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1755,Z5641,Z1755,Z1755⟩,⟨Z2680,Z6440,Z2680,Z2680⟩,⟨Z3824,Z7102,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,Z7172,(R u65 Z28 65)⟩,⟨(R u20 Z976 20),(R Z5206 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u107 Z1799 107),(R (R Z5680 u45 45) u48 48),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6504,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4340 u45 45),(R Z7591 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R (R Z5333 u48 48) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1975 u110 110),(R (R (R Z5819 u45 45) u48 48) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3059 121),Z6708,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z4584 u42 42),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1439,(R Z5439 u117 117),Z1439,Z1439⟩,⟨(R (R u107 Z2236 107) u108 108),Z6028,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3437,Z6834,Z3437,Z3437⟩⟩,⟨⟨(R Z783 u48 48),(R Z4802 u38 38),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1642,(R (R Z5562 u45 45) u117 117),Z1642,Z1642⟩,⟨Z2611,Z6316,Z2611,Z2611⟩,⟨Z3637,Z6948,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4189 u90 90),(R Z7360 u28 28),(R u1 Z45 1)⟩,⟨Z1049,Z5235,Z1049,Z1049⟩,⟨Z1830,(R Z5701 u127 127),Z1830,Z1830⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6538 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z334,(R Z4396 u48 48),(R Z7629 u108 108),Z334⟩,⟨(R u56 Z1197 56),(R (R Z5356 u48 48) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2013 71),(R (R Z5842 u48 48) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3197 126),Z6737,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u75 Z575 75),(R Z4656 u48 48),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1485,(R (R Z5466 u42 42) u48 48),Z1485,Z1485⟩,⟨Z2401,Z6072,Z2401,Z2401⟩,⟨Z3509,Z6856,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z823 1),Z4826,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1668 1),(R Z5594 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2647,Z6368,Z2647,Z2647⟩,⟨Z3696,Z7055,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4245,Z7500,(R u20 Z153 20)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5269 u42 42) u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1860,(R (R Z5732 u38 38) u48 48),Z1860,Z1860⟩,⟨(R u57 Z2947 57),Z6592,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4432 u42 42),Z7717,(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5390 u45 45) u48 48) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2069,Z5958,Z2069,Z2069⟩,⟨(R u126 Z3306 126),Z6782,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z651,Z4703,Z651,Z651⟩,⟨Z1562,(R Z5495 u117 117),Z1562,Z1562⟩,⟨(R (R Z2503 u108 108) u110 110),Z6136,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3564,Z6889,Z3564,Z3564⟩⟩,⟨⟨(R u20 Z875 20),(R Z4857 u38 38),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z5625 u45 45) u48 48),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2666,(R Z6412 u28 28),Z2666,Z2666⟩,⟨Z3783,Z7077,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4289 u90 90),(R Z7548 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,(R Z5308 u117 117),Z1125,Z1125⟩,⟨(R Z1920 u117 117),(R (R Z5769 u42 42) u48 48),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),Z6648,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4487 u48 48),(R (R Z7764 u28 28) u108 108),(R u65 Z430 65)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5996,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3352,Z6809,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),(R Z4784 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1601 u127 127),(R Z5522 u42 42),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2576,Z6268,Z2576,Z2576⟩,⟨Z3608,Z6923,Z3608,Z3608⟩⟩,⟨⟨(R u20 Z922 20),Z4892,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1759,(R Z5652 u127 127),Z1759,Z1759⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6450,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3828,Z7117,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,Z7126,(R u1 Z6 1)⟩,⟨Z956,(R Z4903 u127 127),Z956,Z956⟩,⟨Z1764,(R Z5658 u38 38),Z1764,Z1764⟩,⟨Z2700,Z6468,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4299 u90 90) u117 117),Z7577,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5316 u38 38) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1953,(R (R Z5775 u42 42) u117 117),Z1953,Z1953⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4527 u38 38) u48 48),(R Z7799 u108 108),(R Z464 u42 42)⟩,⟨(R u75 Z1373 75),(R Z5424 u48 48),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6006,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3373,(R Z6814 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4789 u42 42) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1606,(R (R Z5534 u38 38) u45 45),Z1606,Z1606⟩,⟨(R (R Z2586 u54 54) u58 58),Z6288,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3613,Z6930,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,Z7298,(R u65 Z33 65)⟩,⟨(R u20 Z986 20),(R Z5212 u42 42),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1819,(R (R Z5686 u45 45) u127 127),Z1819,Z1819⟩,⟨(R u56 Z2826 56),Z6514,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4367 u127 127),(R Z7596 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5340 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1986 7),(R Z5826 u45 45),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6716,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z4632 u45 45),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5447 u48 48),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2267 u43 43) u48 48),Z6046,(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨Z3456,(R Z6839 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z803,Z4813,Z803,Z803⟩,⟨Z1650,(R (R Z5571 u48 48) u127 127),Z1650,Z1650⟩,⟨Z2623,Z6340,Z2623,Z2623⟩,⟨Z3647,Z6964,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4203,(R Z7413 u28 28),(R u65 Z66 65)⟩,⟨(R Z1074 u117 117),(R Z5243 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1836,(R (R Z5711 u38 38) u42 42),Z1836,Z1836⟩,⟨(R u56 Z2884 56),(R Z6552 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4405 u117 117),(R Z7650 u28 28),(R u7 Z339 7)⟩,⟨Z1222,(R (R (R Z5365 u38 38) u45 45) u90 90),Z1222,Z1222⟩,⟨(R u71 Z2022 71),(R (R Z5852 u48 48) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),Z6743,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z584,(R (R Z4671 u48 48) u127 127),Z584,Z584⟩,⟨Z1497,(R (R Z5472 u42 42) u127 127),Z1497,Z1497⟩,⟨(R u107 Z2428 107),Z6098,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3519,(R Z6865 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z845 65),Z4836,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R (R Z5601 u38 38) u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,Z6382,Z2655,Z2655⟩,⟨Z3730,Z7061,Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z163,(R Z4255 u90 90),Z7514,Z163⟩,⟨Z1108,(R (R Z5276 u42 42) u127 127),Z1108,Z1108⟩,⟨(R Z1868 u108 108),(R Z5741 u38 38),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2952 121),(R Z6616 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z386,Z4452,(R Z7734 u28 28),Z386⟩,⟨(R u121 Z1280 121),(R (R (R Z5396 u45 45) u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2079 u120 120),Z5972,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3321,Z6795,Z3321,Z3321⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z4716 u117 117),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1572,(R Z5504 u117 117),Z1572,Z1572⟩,⟨(R u57 Z2512 57),Z6164,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z6894,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z880 20),(R (R Z4864 u42 42) u117 117),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1744,(R (R Z5631 u45 45) u127 127),Z1744,Z1744⟩,⟨(R u56 Z2672 56),Z6424,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3792,(R Z7085 u28 28),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R Z7132 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5196 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1789 u43 43),(R (R Z5664 u42 42) u45 45),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6484,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z292,(R (R Z4312 u90 90) u127 127),Z7583,Z292⟩,⟨(R u7 Z1141 7),(R Z5321 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1960,(R Z5781 u42 42),Z1960,Z1960⟩,⟨(R u57 Z3029 57),Z6682,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4547 u38 38),Z7826,(R Z488 u78 78)⟩,⟨(R u75 Z1381 75),Z5431,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u107 Z2226 107),(R Z6014 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3384,Z6818,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),(R Z4794 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5546 u42 42),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2596,Z6298,Z2596,Z2596⟩,⟨Z3617,(R Z6936 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3997,(R Z7303 u108 108),(R u1 Z37 1)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5221 u127 127),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1823,(R (R Z5692 u48 48) u127 127),Z1823,Z1823⟩,⟨(R u56 Z2832 56),Z6524,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4376,Z7611,(R u71 Z324 71)⟩,⟨Z1177,(R (R Z5345 u48 48) u90 90),Z1177,Z1177⟩,⟨(R u7 Z1993 7),(R (R Z5831 u45 45) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3119,Z6720,Z3119,Z3119⟩⟩,⟨⟨Z559,(R Z4644 u45 45),Z559,Z559⟩,⟨Z1464,(R Z5453 u127 127),Z1464,Z1464⟩,⟨Z2336,Z6054,Z2336,Z2336⟩,⟨Z3472,(R Z6843 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z807 u78 78),(R Z4818 u45 45),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1655,(R (R Z5583 u117 117) u127 127),Z1655,Z1655⟩,⟨Z2637,Z6352,Z2637,Z2637⟩,⟨Z3663,Z6990,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4228 u48 48),(R Z7451 u28 28),(R u65 Z70 65)⟩,⟨Z1079,Z5253,Z1079,Z1079⟩,⟨Z1847,(R (R (R Z5716 u38 38) u42 42) u127 127),Z1847,Z1847⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6564 u28 28),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4416,(R Z7689 u28 28),(R u7 Z343 7)⟩,⟨(R Z1232 u120 120),(R (R (R Z5374 u42 42) u45 45) u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u56 Z2036 56),(R Z5862 u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3231,Z6765,Z3231,Z3231⟩⟩,⟨⟨Z599,(R Z4680 u117 117),Z599,Z599⟩,⟨(R u126 Z1535 126),(R (R Z5484 u45 45) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2438 107),Z6114,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3525,(R Z6878 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z853 65),Z4844,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),(R (R Z5609 u42 42) u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6394,Z2659,Z2659⟩,⟨Z3756,Z7068,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4264 u90 90),Z7520,(R Z189 u67 67)⟩,⟨Z1114,(R (R Z5288 u45 45) u117 117),Z1114,Z1114⟩,⟨(R Z1894 u38 38),(R (R (R Z5761 u42 42) u45 45) u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2956 121),Z6628,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4467 u127 127),(R Z7743 u28 28),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5401 u48 48) u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨Z3328,Z6801,Z3328,Z3328⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z4768 u90 90),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1579,(R Z5510 u38 38),Z1579,Z1579⟩,⟨(R u121 Z2535 121),Z6244,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,Z6898,Z3579,Z3579⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4879 u45 45) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1752,(R (R Z5637 u48 48) u127 127),Z1752,Z1752⟩,⟨(R u56 Z2677 56),Z6432,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3806,Z7096,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,Z7147,(R u65 Z21 65)⟩,⟨(R u20 Z971 20),(R (R Z5201 u48 48) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u107 Z1793 107),(R (R Z5668 u42 42) u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6496 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z297 u78 78),Z4321,(R Z7588 u28 28),(R Z297 u78 78)⟩,⟨(R u7 Z1148 7),(R Z5328 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1971 u110 110),(R (R Z5788 u42 42) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6694 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4571 u42 42),(R Z7851 u108 108),(R (R Z492 u78 78) u90 90)⟩,⟨Z1426,(R Z5436 u48 48),Z1426,Z1426⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6022,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨Z3390,Z6830,Z3390,Z3390⟩⟩,⟨⟨Z758,Z4799,Z758,Z758⟩,⟨Z1638,(R (R Z5559 u45 45) u48 48),Z1638,Z1638⟩,⟨Z2605,Z6308,Z2605,Z2605⟩,⟨Z3632,Z6941,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4007 u38 38),(R Z7310 u28 28),(R u1 Z42 1)⟩,⟨Z1038,(R Z5227 u45 45),Z1038,Z1038⟩,⟨Z1827,(R Z5697 u127 127),Z1827,Z1827⟩,⟨Z2839,Z6532,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z331 71),(R Z4391 u45 45),Z7617,(R u71 Z331 71)⟩,⟨(R u20 Z1193 20),(R (R Z5351 u90 90) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2007 71),(R Z5838 u48 48),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6733,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4649 u48 48),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5458 u38 38),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2345 u110 110),(R Z6062 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3503,Z6849,Z3503,Z3503⟩⟩,⟨⟨Z811,(R Z4822 u117 117),Z811,Z811⟩,⟨Z1659,(R Z5590 u45 45),Z1659,Z1659⟩,⟨Z2644,Z6360,Z2644,Z2644⟩,⟨Z3689,Z7036,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4235,(R Z7491 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5260 u38 38) u45 45),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1854,(R (R (R Z5728 u38 38) u45 45) u117 117),Z1854,Z1854⟩,⟨(R u57 Z2941 57),Z6576,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4427 u38 38),(R (R Z7693 u28 28) u108 108),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5378 u42 42) u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2058,(R (R Z5871 u117 117) u127 127),Z2058,Z2058⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6775 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4692 u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1554,(R Z5489 u48 48),Z1554,Z1554⟩,⟨Z2500,Z6126,Z2500,Z2500⟩,⟨Z3531,Z6886,Z3531,Z3531⟩⟩,⟨⟨Z864,(R (R Z4849 u38 38) u42 42),Z864,Z864⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5613 u42 42) u117 117),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2663,Z6406,Z2663,Z2663⟩,⟨Z3776,Z7073,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4285 u48 48) u90 90),(R (R Z7527 u28 28) u108 108),Z194⟩,⟨Z1119,(R Z5296 u48 48),Z1119,Z1119⟩,⟨Z1899,(R (R Z5766 u42 42) u45 45),Z1899,Z1899⟩,⟨(R u121 Z2960 121),(R Z6640 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4473 u42 42),(R Z7753 u28 28),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R Z1362 u11 11) u28 28),(R (R Z5407 u90 90) u127 127),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R u121 Z2117 121),(R Z5990 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,Z6806,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),(R Z4776 u45 45),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1584,Z5519,Z1584,Z1584⟩,⟨(R u121 Z2548 121),(R Z6256 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,Z6919,Z3594,Z3594⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4888 u48 48) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1756,(R Z5643 u117 117),Z1756,Z1756⟩,⟨(R u20 Z2681 20),Z6442,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3825,(R Z7103 u108 108),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,Z7293,(R u65 Z29 65)⟩,⟨(R u20 Z977 20),(R (R Z5207 u90 90) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u107 Z1805 107),(R Z5681 u45 45),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2815 126),Z6506,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4352,(R Z7592 u28 28),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R Z5334 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1976 u110 110),(R (R Z5821 u45 45) u48 48),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6710,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R (R Z4587 u42 42) u127 127),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5441,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2262,Z6030,Z2262,Z2262⟩,⟨Z3443,(R Z6835 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z791,(R Z4803 u42 42),Z791,Z791⟩,⟨Z1643,(R (R Z5565 u45 45) u127 127),Z1643,Z1643⟩,⟨Z2612,Z6320,Z2612,Z2612⟩,⟨Z3641,(R Z6949 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4191 u90 90),Z7398,(R u65 Z62 65)⟩,⟨Z1054,(R Z5237 u42 42),Z1054,Z1054⟩,⟨Z1831,(R (R Z5704 u117 117) u127 127),Z1831,Z1831⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6542 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4397,Z7632,(R u7 Z335 7)⟩,⟨(R u20 Z1199 20),(R Z5357 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2016 71),(R (R Z5843 u48 48) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3199 126),(R Z6738 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u75 Z577 75),(R (R Z4659 u48 48) u117 117),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1487,(R Z5467 u42 42),Z1487,Z1487⟩,⟨(R (R (R Z2423 u43 43) u45 45) u48 48),Z6076,(R (R (R Z2423 u43 43) u45 45) u48 48),(R (R (R Z2423 u43 43) u45 45) u48 48)⟩,⟨Z3510,Z6858,Z3510,Z3510⟩⟩,⟨⟨(R u1 Z825 1),(R Z4827 u38 38),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),Z5596,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2648,Z6370,Z2648,Z2648⟩,⟨Z3706,Z7056,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4247,Z7505,(R u20 Z155 20)⟩,⟨Z1103,(R (R Z5270 u42 42) u48 48),Z1103,Z1103⟩,⟨Z1863,(R (R Z5736 u38 38) u48 48),Z1863,Z1863⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6596,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4439 u45 45),(R Z7723 u108 108),(R u71 Z367 71)⟩,⟨(R u121 Z1274 121),(R (R Z5391 u45 45) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2071,Z5960,Z2071,Z2071⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6789 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z653 14),Z4704,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1563,Z5497,Z1563,Z1563⟩,⟨(R Z2504 u110 110),Z6140,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3566,Z6890,Z3566,Z3566⟩⟩,⟨⟨(R u20 Z876 20),(R (R Z4860 u42 42) u45 45),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1739,(R Z5626 u45 45),Z1739,Z1739⟩,⟨(R u56 Z2667 56),Z6414,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3784,(R Z7078 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4291 u90 90),(R Z7557 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R Z5312 u127 127),Z1126,Z1126⟩,⟨(R Z1921 u117 117),(R (R (R Z5770 u42 42) u48 48) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2964 121),Z6650,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4495,(R Z7766 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1366 u11 11) u28 28),Z5418,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5998,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3353,Z6810,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),(R Z4785 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1602 u127 127),(R Z5524 u45 45),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6272,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3609,Z6924,Z3609,Z3609⟩⟩,⟨⟨(R u20 Z924 20),(R Z4893 u127 127),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1760,(R (R Z5653 u38 38) u42 42),Z1760,Z1760⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6452,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3829,(R Z7118 u28 28),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,Z7127,(R u1 Z7 1)⟩,⟨Z958,(R Z5193 u90 90),Z958,Z958⟩,⟨Z1765,(R (R Z5659 u38 38) u117 117),Z1765,Z1765⟩,⟨Z2706,Z6472,Z2706,Z2706⟩⟩,⟨⟨Z247,(R Z4307 u90 90),(R Z7578 u28 28),Z247⟩,⟨(R u7 Z1135 7),(R (R Z5317 u42 42) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1954,(R Z5777 u42 42),Z1954,Z1954⟩,⟨(R u57 Z3019 57),Z6672,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z470,(R Z4529 u38 38),(R Z7808 u108 108),Z470⟩,⟨(R u75 Z1375 75),Z5425,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6008,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3375,Z6815,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4791 u45 45) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,(R (R Z5535 u38 38) u48 48),Z1614,Z1614⟩,⟨Z2587,Z6292,Z2587,Z2587⟩,⟨Z3614,Z6932,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3886,Z7299,(R (R u65 Z34 65) u67 67)⟩,⟨(R u20 Z989 20),(R Z5214 u45 45),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1820,(R Z5687 u48 48),Z1820,Z1820⟩,⟨(R u56 Z2827 56),Z6516,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4368 u127 127),Z7605,(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R (R Z5341 u38 38) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1987 7),(R (R Z5827 u45 45) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6717,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R Z4635 u45 45) u117 117),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1447,Z5448,Z1447,Z1447⟩,⟨(R (R Z2268 u42 42) u48 48),Z6048,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3458,(R Z6840 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z804,Z4814,Z804,Z804⟩,⟨Z1652,Z5575,Z1652,Z1652⟩,⟨Z2632,Z6342,Z2632,Z2632⟩,⟨Z3649,Z6969,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4204,Z7421,(R u65 Z67 65)⟩,⟨(R Z1075 u117 117),Z5245,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1837,(R (R Z5712 u38 38) u42 42),Z1837,Z1837⟩,⟨(R u56 Z2885 56),(R (R Z6554 u28 28) u108 108),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4407 u117 117),Z7659,(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5366 u38 38) u48 48) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2023 71),Z5855,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),(R Z6744 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z586,Z4675,Z586,Z586⟩,⟨Z1498,(R (R Z5481 u45 45) u48 48),Z1498,Z1498⟩,⟨Z2429,Z6100,Z2429,Z2429⟩,⟨Z3521,Z6868,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z847 65),(R Z4838 u38 38),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R Z5602 u38 38),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,Z6384,Z2656,Z2656⟩,⟨Z3750,Z7063,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z180,(R Z4259 u90 90),Z7515,Z180⟩,⟨Z1110,(R (R Z5285 u45 45) u48 48),Z1110,Z1110⟩,⟨(R Z1869 u108 108),(R (R Z5742 u38 38) u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2953 121),Z6620,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R Z4455 u117 117),(R Z7736 u28 28),Z387⟩,⟨(R Z1282 u90 90),(R (R Z5397 u48 48) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2080 u120 120),Z5974,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3322,(R Z6796 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R (R Z4719 u117 117) u127 127),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1574,(R (R Z5505 u117 117) u127 127),Z1574,Z1574⟩,⟨(R u57 Z2515 57),Z6168,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3574,Z6895,Z3574,Z3574⟩⟩,⟨⟨Z882,(R Z4866 u42 42),Z882,Z882⟩,⟨Z1746,(R Z5632 u48 48),Z1746,Z1746⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6426,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3801,Z7087,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R Z7135 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5197 u38 38) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1790 u43 43),(R (R Z5665 u42 42) u48 48),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6488,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4315,(R Z7584 u108 108),(R Z294 u78 78)⟩,⟨(R u7 Z1143 7),(R Z5322 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1962,(R (R Z5782 u42 42) u127 127),Z1962,Z1962⟩,⟨(R u57 Z3031 57),Z6686,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4551 u38 38) u127 127),Z7832,(R (R Z489 u78 78) u90 90)⟩,⟨(R u75 Z1384 75),(R Z5432 u38 38),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R Z6016 u108 108),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨Z3385,(R Z6819 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z4795 u90 90) u117 117),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1634,(R (R Z5547 u42 42) u117 117),Z1634,Z1634⟩,⟨Z2598,Z6300,Z2598,Z2598⟩,⟨Z3618,Z6937,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4001,Z7305,(R u1 Z38 1)⟩,⟨(R (R u20 Z996 20) u28 28),Z5222,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1824,Z5693,Z1824,Z1824⟩,⟨(R u56 Z2833 56),Z6526,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4380 u38 38),Z7612,(R u71 Z325 71)⟩,⟨Z1182,(R Z5346 u90 90),Z1182,Z1182⟩,⟨(R u7 Z1995 7),(R (R Z5833 u45 45) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u108 108),(R Z6727 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z561,(R (R Z4645 u45 45) u127 127),Z561,Z561⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5454 u38 38) u42 42),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2339,Z6056,Z2339,Z2339⟩,⟨Z3498,(R (R Z6844 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z808 u78 78),(R Z4819 u48 48),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1656,(R Z5586 u127 127),Z1656,Z1656⟩,⟨Z2640,Z6354,Z2640,Z2640⟩,⟨Z3665,(R Z6992 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4229,Z7472,(R u65 Z71 65)⟩,⟨Z1082,(R Z5254 u117 117),Z1082,Z1082⟩,⟨Z1848,(R (R (R Z5725 u38 38) u45 45) u48 48),Z1848,Z1848⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z6566 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4419 u127 127),(R Z7690 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5375 u42 42) u48 48) u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u56 Z2049 56),(R Z5864 u117 117),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6766,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z602 14),Z4687,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u126 Z1541 126),(R Z5486 u45 45),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2451 u127 127),Z6118,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3527,(R Z6880 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z854 65),(R Z4845 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),(R (R Z5610 u42 42) u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,Z6398,Z2660,Z2660⟩,⟨Z3757,Z7069,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4269 u38 38) u90 90),Z7521,(R (R Z190 u67 67) u84 84)⟩,⟨Z1115,(R Z5290 u45 45),Z1115,Z1115⟩,⟨(R (R Z1895 u38 38) u45 45),(R (R Z5762 u42 42) u45 45),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u121 Z2957 121),Z6632,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4468 u127 127),(R Z7746 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5402 u48 48) u90 90) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2105 u42 42) u43 43) u45 45),Z5984,(R (R (R Z2105 u42 42) u43 43) u45 45),(R (R (R Z2105 u42 42) u43 43) u45 45)⟩,⟨Z3333,(R Z6802 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4771,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1580,(R Z5513 u45 45),Z1580,Z1580⟩,⟨(R u121 Z2541 121),Z6248,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,Z6899,Z3589,Z3589⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4881 u45 45),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1753,Z5638,Z1753,Z1753⟩,⟨(R u56 Z2678 56),(R Z6434 u108 108),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3809,(R Z7097 u28 28),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,Z7153,(R u65 Z22 65)⟩,⟨(R u20 Z973 20),(R Z5202 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1794,(R Z5670 u42 42),Z1794,Z1794⟩,⟨(R (R Z2741 u54 54) u61 61),Z6500,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z298 u78 78),Z4323,(R Z7589 u28 28),(R Z298 u78 78)⟩,⟨(R u7 Z1149 7),(R (R Z5330 u42 42) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1972 u110 110),(R (R Z5817 u45 45) u48 48),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3048 121),(R Z6698 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u75 Z522 75),(R (R Z4575 u42 42) u117 117),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1427,Z5437,Z1427,Z1427⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6024,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨Z3408,Z6831,Z3408,Z3408⟩⟩,⟨⟨(R u14 Z770 14),Z4800,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1640,(R Z5560 u45 45),Z1640,Z1640⟩,⟨Z2607,(R Z6310 u28 28),Z2607,Z2607⟩,⟨Z3633,(R Z6942 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4012 u42 42),(R Z7322 u28 28),(R u1 Z43 1)⟩,⟨Z1044,(R Z5231 u117 117),Z1044,Z1044⟩,⟨Z1828,(R Z5698 u117 117),Z1828,Z1828⟩,⟨Z2851,(R Z6534 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z332 71),(R Z4392 u45 45),Z7622,(R u71 Z332 71)⟩,⟨(R u20 Z1194 20),(R (R Z5352 u38 38) u90 90),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u71 Z2010 71),(R (R Z5839 u48 48) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6734,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u75 Z573 75),(R Z4652 u48 48),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1475,(R (R Z5460 u38 38) u117 117),Z1475,Z1475⟩,⟨(R Z2346 u110 110),(R Z6064 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3505,(R Z6852 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),Z4824,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5591 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,(R Z6362 u28 28),Z2645,Z2645⟩,⟨Z3690,Z7053,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4236,(R Z7497 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5262 u38 38),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1856,(R (R Z5730 u38 38) u45 45),Z1856,Z1856⟩,⟨(R u57 Z2945 57),Z6580,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4429 u42 42),(R Z7695 u28 28),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R (R Z5380 u42 42) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,Z5954,Z2061,Z2061⟩,⟨(R u126 Z3302 126),Z6779,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4695 u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1557,(R Z5492 u48 48),Z1557,Z1557⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6130 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3534,Z6887,Z3534,Z3534⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z4851 u38 38) u45 45),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1735 u38 38),(R Z5615 u42 42),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2664,Z6408,Z2664,Z2664⟩,⟨Z3778,Z7074,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4287 u48 48) u90 90),(R Z7529 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,Z5301,Z1123,Z1123⟩,⟨Z1902,(R (R (R Z5767 u42 42) u45 45) u127 127),Z1902,Z1902⟩,⟨(R u121 Z2961 121),Z6644,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4475 u42 42),(R Z7757 u28 28),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1363 u28 28),(R (R Z5411 u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),(R Z5992 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,Z6807,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z713 7),Z4778,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1590,(R Z5520 u127 127),Z1590,Z1590⟩,⟨(R Z2556 u117 117),Z6260,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3596,Z6920,Z3596,Z3596⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4889,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1757,(R Z5648 u117 117),Z1757,Z1757⟩,⟨(R u20 Z2682 20),Z6444,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3826,Z7105,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,Z7294,(R u65 Z30 65)⟩,⟨(R u20 Z980 20),Z5208,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u107 Z1808 107),(R Z5682 u45 45),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2816 126),Z6508,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4355 u117 117),(R (R Z7593 u28 28) u108 108),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),(R Z5335 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,(R (R (R Z5822 u45 45) u48 48) u127 127),Z1977,Z1977⟩,⟨Z3071,Z6712,Z3071,Z3071⟩⟩,⟨⟨(R u75 Z531 75),(R (R Z4623 u45 45) u48 48),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5443 u38 38),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2263 u42 42) u43 43) u48 48),Z6032,(R (R (R Z2263 u42 42) u43 43) u48 48),(R (R (R Z2263 u42 42) u43 43) u48 48)⟩,⟨Z3445,Z6836,Z3445,Z3445⟩⟩,⟨⟨Z794,Z4807,Z794,Z794⟩,⟨Z1644,(R Z5566 u48 48),Z1644,Z1644⟩,⟨Z2613,Z6324,Z2613,Z2613⟩,⟨Z3642,(R Z6955 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4195,Z7400,(R u65 Z63 65)⟩,⟨Z1070,(R Z5239 u45 45),Z1070,Z1070⟩,⟨Z1833,(R Z5707 u127 127),Z1833,Z1833⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6544 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4400,(R Z7633 u28 28),(R u7 Z336 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5361 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u71 Z2018 71),(R Z5845 u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3200 126),Z6739,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u75 Z578 75),(R (R Z4660 u48 48) u117 117),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1490,(R Z5468 u42 42),Z1490,Z1490⟩,⟨(R (R Z2425 u45 45) u48 48),Z6080,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3512,(R Z6859 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z828 1),(R Z4828 u42 42),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1689 65),(R Z5597 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z6374,Z2649,Z2649⟩,⟨Z3725,(R Z7058 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4248,(R Z7508 u108 108),(R u20 Z158 20)⟩,⟨Z1105,(R Z5271 u42 42),Z1105,Z1105⟩,⟨(R Z1865 u108 108),(R (R (R Z5737 u38 38) u48 48) u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z2949 121),Z6600,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4441 u48 48),(R Z7728 u108 108),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R (R Z5392 u45 45) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2074,Z5966,Z2074,Z2074⟩,⟨Z3317,Z6791,Z3317,Z3317⟩⟩,⟨⟨(R u14 Z654 14),(R Z4707 u127 127),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1566,(R Z5498 u127 127),Z1566,Z1566⟩,⟨(R (R Z2506 u108 108) u110 110),Z6144,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3568,(R Z6891 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4861 u42 42) u48 48),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1740,(R Z5627 u45 45),Z1740,Z1740⟩,⟨Z2668,Z6416,Z2668,Z2668⟩,⟨Z3786,Z7080,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4292 u90 90),Z7566,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,(R Z5313 u90 90),Z1127,Z1127⟩,⟨(R Z1922 u117 117),(R (R Z5772 u42 42) u48 48),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6652,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,Z4508,(R Z7768 u28 28),Z440⟩,⟨Z1369,Z5419,Z1369,Z1369⟩,⟨(R u121 Z2126 121),Z6000,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,Z6811,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),(R Z4786 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1603 u127 127),(R Z5525 u48 48),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6276,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3610,Z6925,Z3610,Z3610⟩⟩,⟨⟨(R u20 Z926 20),(R Z4894 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1761,(R (R Z5655 u38 38) u45 45),Z1761,Z1761⟩,⟨(R u20 Z2686 20),(R Z6456 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3830,Z7120,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40146 ok40146)
