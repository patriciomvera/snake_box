import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s15315 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 882793492458504200) (lf 90117) (lf 90117)) (lf 130304007577741) (lf 3252619) (lf 1035922479140667432)) (node (node (lf 1155085) (lf 828759097855049740) (lf 1155085) (lf 1155085)) (lf 12953460897) (lf 3522881) (lf 1035922480349102124)) (node (node (lf 10000416900) (lf 7231817313704694988822) (lf 10000416900) (lf 10000416900)) (lf 1062962225558880396) (lf 85771235786780) (lf 1026926274868215872)) (node (node (lf 12953329809) (lf 1044943975939096608) (lf 12953329809) (lf 12953329809)) (lf 195719848542244) (lf 7114227736) (lf 1103490771363348516))) (node (node (node (lf 1335431) (lf 891806189405683720) (lf 1335431) (lf 1335431)) (lf 4362477609) (lf 3326221) (lf 1026920777309929512)) (node (node (lf 1187979) (lf 675621314274443284) (lf 1187979) (lf 1187979)) (lf 46734143692867) (lf 3514795) (lf 125351037042740)) (node (node (lf 85232590831888008332066826) (lf 7305658333195195957270) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 5436416017) (lf 105562445086784) (lf 126450682986568)) (node (node (lf 88253503491431971867082756) (lf 828759099599880230) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15504007367) (lf 819740897712701468) (lf 134705745281094))) (node (node (node (lf 4630618117) (lf 936857579513495560) (lf 4630618117) (lf 4630618117)) (lf 1499191) (lf 3178785) (lf 1026932871938015272)) (node (node (lf 5435957257) (lf 6493992585651732906004) (lf 5435957257) (lf 5435957257)) (lf 12027736546106338197510) (lf 3375481) (lf 864791188308705334)) (node (node (lf 88521223348365) (lf 7674737329858134196246) (lf 88521223348365) (lf 88521223348365)) (lf 1728663) (lf 8053751819) (lf 1026940568519524436)) (node (node (lf 88858040197222780681601030) (lf 7674737340853250474026) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1892559) (lf 85767544586268) (lf 127552744161288))) (node (node (node (lf 1368199) (lf 666609716973174796) (lf 1368199) (lf 1368199)) (lf 1414162721943142426) (lf 3309873) (lf 864785692092792876)) (node (node (lf 3422740499) (lf 936849887495585812) (lf 3422740499) (lf 3422740499)) (lf 981897982089117834) (lf 9060024344) (lf 981884781439172662)) (node (node (lf 10805829787) (lf 7305658338692754096160) (lf 10805829787) (lf 10805829787)) (lf 696349) (lf 125351036780568) (lf 16443179016)) (node (node (lf 11476942986) (lf 108863999950918) (lf 11476942986) (lf 11476942986)) (lf 2007269) (lf 8412634117704157593628) (lf 792716001010696200)))) (node (node (node (node (lf 155659) (lf 87967238717448) (lf 155659) (lf 155659)) (lf 8707709976289488486564) (lf 3482023) (lf 3892740136)) (node (node (lf 95118293082253) (lf 891813890684928012) (lf 95118293082253) (lf 95118293082253)) (lf 106115288670369) (lf 3260743) (lf 1026920777309929524)) (node (node (lf 30238650343447) (lf 6493974572352735019030) (lf 30238650343447) (lf 30238650343447)) (lf 6376005711) (lf 9060679720) (lf 1026926274868314176)) (node (node (lf 2886000675) (lf 828759099465662500) (lf 2886000675) (lf 2886000675)) (lf 128108474179749) (lf 85765396955164) (lf 134705745018918))) (node (node (node (lf 1597579) (lf 936845484885409800) (lf 1597579) (lf 1597579)) (lf 12886352044) (lf 3260687) (lf 105557948629032)) (node (node (lf 1302667) (lf 693635712783958036) (lf 1302667) (lf 1302667)) (lf 55531042086981) (lf 3539301) (lf 981896874993221684)) (node (node (lf 8043492070650799079562) (lf 7305703369191469744150) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 6107603027) (lf 9060384840) (lf 119853881704520)) (node (node (lf 125355869642914) (lf 891813892429758502) (lf 125355869642914) (lf 125355869642914)) (lf 15638249700) (lf 981870486713958428) (lf 666609712007053320))) (node (node (node (lf 10000375941) (lf 5534689831825006821388) (lf 10000375941) (lf 10000375941)) (lf 101717107957911) (lf 3195173) (lf 7114227752)) (node (node (lf 10805715085) (lf 6494001592850987663380) (lf 10805715085) (lf 10805715085)) (lf 44535120453641) (lf 3473785) (lf 918834384642572342)) (node (node (lf 720662262378037388) (lf 127553415921686) (lf 720662262378037388) (lf 720662262378037388)) (lf 6107586635) (lf 864776894657298456) (lf 126451891093588)) (node (node (lf 100066766635142) (lf 936849889374634032) (lf 100066766635142) (lf 100066766635142)) (lf 24696717360) (lf 864776895999770652) (lf 792714901499052040))) (node (node (node (lf 40134926082057) (lf 6493929530858903093260) (lf 40134926082057) (lf 40134926082057)) (lf 105565801250972) (lf 3473717) (lf 981879282807144492)) (node (node (lf 10403111059) (lf 7453376399873705295892) (lf 10403111059) (lf 10403111059)) (lf 44535388872717) (lf 105562176487448) (lf 119852807815226)) (node (node (lf 1302683) (lf 7305703374689027883040) (lf 1302683) (lf 1302683)) (lf 192420910841886) (lf 105557411659800) (lf 1103490769752735756)) (node (node (lf 24741897609229) (lf 127557308973136) (lf 24741897609229) (lf 24741897609229)) (lf 25233924214) (lf 85769960718364) (lf 909809593067159560)))) (node (node (node (node (lf 548899) (lf 882795691481792520) (lf 548899) (lf 548899)) (lf 8707709976289488437388) (lf 3227913) (lf 5637570600)) (node (node (lf 7526974222789667537028) (lf 5903633724897170210836) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 5570601027) (lf 3490121) (lf 105558753935412)) (node (node (lf 10256632915856606773254) (lf 7674566193072293806102) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 14027448523) (lf 9060565044) (lf 8486484164185122619456)) (node (node (lf 12013854883) (lf 1044931881579446308) (lf 12013854883) (lf 12013854883)) (lf 1892455) (lf 85767544438812) (lf 134703329247300))) (node (node (node (lf 7158066364012550996100) (lf 114361557975048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3691421747) (lf 3162391) (lf 1026926274868150312)) (node (node (lf 927828394321723526) (lf 6493974571253223391252) (lf 927828394321723526) (lf 927828394321723526)) (lf 1026932878448541828) (lf 3441003) (lf 125351037141044)) (node (node (lf 18143888236565) (lf 891813891356016662) (lf 18143888236565) (lf 18143888236565)) (lf 1728707) (lf 9060679752) (lf 126451891093576)) (node (node (lf 125355869642884) (lf 7674728331454972461094) (lf 125355869642884) (lf 125355869642884)) (lf 199018786078794) (lf 819740897981153308) (lf 738667307118723080))) (node (node (node (lf 13221666949) (lf 6124985642184786214924) (lf 13221666949) (lf 13221666949)) (lf 12282388631) (lf 3260711) (lf 864785690750517292)) (node (node (lf 14027071633) (lf 1044926382947483668) (lf 14027071633) (lf 14027071633)) (lf 1663051) (lf 3219847) (lf 918834385179476022)) (node (node (lf 846764701413179532) (lf 7305676349792728727578) (lf 846764701413179532) (lf 846764701413179532)) (lf 14698561690) (lf 85769020735512) (lf 1035953266674679908)) (node (node (lf 26940786663461) (lf 882802290296651824) (lf 26940786663461) (lf 26940786663461)) (lf 811059) (lf 85767544700956) (lf 909808493555515400))) (node (node (node (lf 106507) (lf 7453160222693544607756) (lf 106507) (lf 106507)) (lf 12886392990) (lf 3359035) (lf 8043699245025388494892)) (node (node (lf 1220629) (lf 7674755343157132083220) (lf 1220629) (lf 1220629)) (lf 130305886871749) (lf 119855827861528) (lf 112158239719482)) (node (node (lf 87045020344130017658339344) (lf 101165807943712) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 6913040483) (lf 8053489688) (lf 1103489670912180246)) (node (node (lf 103915728511147) (lf 1044949475913236548) (lf 103915728511147) (lf 103915728511147)) (lf 2007277) (lf 1035913684256079900) (lf 101165404733448)))) (node (node (node (node (lf 1204357) (lf 891803990382395400) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 3178765) (lf 864791188308672552)) (node (node (lf 385055) (lf 828744804740546580) (lf 385055) (lf 385055)) (lf 13624729795) (lf 3178845) (lf 105560230330420)) (node (node (lf 18143619768329) (lf 7305649325995941199894) (lf 18143619768329) (lf 18143619768329)) (lf 1695947) (lf 100064618692662) (lf 1035940071326974024)) (node (node (lf 29140078370853) (lf 127555698196516) (lf 29140078370853) (lf 29140078370853)) (lf 15638257891) (lf 7527046286976412385308) (lf 1103490773510832196))) (node (node (node (lf 2483101701) (lf 909834881834975240) (lf 2483101701) (lf 2483101701)) (lf 12282388627) (lf 3293463) (lf 119852807815208)) (node (node (lf 3288473613) (lf 720657310548230164) (lf 3288473613) (lf 3288473613)) (lf 1630279) (lf 3482023) (lf 119854821228596)) (node (node (lf 18143888187405) (lf 7305793441184017317910) (lf 18143888187405) (lf 18143888187405)) (lf 5704933445) (lf 981896878281670732) (lf 112158239785036)) (node (node (lf 30239724216359) (lf 1044943976341749798) (lf 30239724216359) (lf 30239724216359)) (lf 15906676941) (lf 819740899725983772) (lf 101164465094664))) (node (node (node (lf 188423) (lf 7231790286609372577804) (lf 188423) (lf 188423)) (lf 1515702) (lf 3522861) (lf 94566053478444)) (node (node (lf 1543675923) (lf 7674638249566820237332) (lf 1543675923) (lf 1543675923)) (lf 120410282221763) (lf 9060024331) (lf 1026920777310175286)) (node (node (lf 6375612447) (lf 7674737332057157451802) (lf 6375612447) (lf 6375612447)) (lf 745557) (lf 100059182333976) (lf 134700912082952)) (node (node (lf 1400875) (lf 891820490707484740) (lf 1400875) (lf 1400875)) (lf 2007251) (lf 85769021095964) (lf 693636807732150280))) (node (node (node (lf 1155211) (lf 7305604284502109274124) (lf 1155211) (lf 1155211)) (lf 175926222913568) (lf 3350935) (lf 94565114216492)) (node (node (lf 46732801187861) (lf 1044949472692011028) (lf 46732801187861) (lf 46732801187861)) (lf 130306155323533) (lf 9060679704) (lf 126451891093562)) (node (node (lf 12953329823) (lf 882793494203629600) (lf 12953329823) (lf 12953329823)) (lf 15504007363) (lf 1026926274868150296) (lf 134705744969760)) (node (node (lf 130303739125901) (lf 127556637147206) (lf 130303739125901) (lf 130303739125901)) (lf 3162371) (lf 864785690750451752) (lf 738678302235164680))))) (node (node (node (node (node (lf 155653) (lf 891800691847462920) (lf 155653) (lf 155653)) (lf 103915460010125) (lf 3260675) (lf 94565113888808)) (node (node (lf 80999653353768227677749252) (lf 7231916387398939181068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 106115557171377) (lf 3547567) (lf 864791188308672564)) (node (node (lf 85771907383428) (lf 7305604289999667413014) (lf 85771907383428) (lf 85771907383428)) (lf 1062963875027648652) (lf 981870490002604060) (lf 918839882737614912)) (node (node (lf 864779649745649808) (lf 828753601907441700) (lf 864779649745649808) (lf 864779649745649808)) (lf 195719848296484) (lf 8053751832) (lf 1103496268921569316))) (node (node (node (lf 1597575) (lf 101166881308680) (lf 1597575) (lf 1597575)) (lf 91880723694654925561987088) (lf 3162383) (lf 4832313384)) (node (node (lf 1187975) (lf 1044917586854330388) (lf 1187975) (lf 1187975)) (lf 46734412161093) (lf 3391845) (lf 7114129460)) (node (node (lf 120407194837147) (lf 7674593214670058078230) (lf 120407194837147) (lf 120407194837147)) (lf 14027448525) (lf 981890280943468608) (lf 7114227784)) (node (node (lf 88255274378863047984037892) (lf 7305703377987562766374) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 127008828350631) (lf 864776894657495068) (lf 134705745313866))) (node (node (node (lf 2483200005) (lf 127556636950536) (lf 2483200005) (lf 2483200005)) (lf 1396180759362289702) (lf 3211553) (lf 112158239719464)) (node (node (lf 3288604689) (lf 7305649324896429572116) (lf 3288604689) (lf 3288604689)) (lf 1035941177349128326) (lf 3408249) (lf 1026920777309962294)) (node (node (lf 103914654638229) (lf 891795195900248086) (lf 103914654638229) (lf 103914654638229)) (lf 1630359) (lf 9329115220) (lf 119854821228628)) (node (node (lf 88859811084653856798556166) (lf 1044943976610185258) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1884366) (lf 981870486714007580) (lf 675621309442588680))) (node (node (node (lf 1630343) (lf 1044916486805815308) (lf 1630343) (lf 1630343)) (lf 12953559213) (lf 3375413) (lf 8412580083304722071596)) (node (node (lf 5570224147) (lf 7305793440084505690132) (lf 5570224147) (lf 5570224147)) (lf 1679437) (lf 94567060045848) (lf 100063612059702)) (node (node (lf 10805829783) (lf 7305676353091263610912) (lf 10805829783) (lf 10805829783)) (lf 630813) (lf 7113867288) (lf 134703462531080)) (node (node (lf 1417261) (lf 127556637884486) (lf 1417261) (lf 1417261)) (lf 8121147495) (lf 981870486714220572) (lf 101165136265224)))) (node (node (node (node (lf 286731) (lf 127554086502408) (lf 286731) (lf 286731)) (lf 8707655931444491223180) (lf 3547567) (lf 105557411659816)) (node (node (lf 112711552868493) (lf 936849886958714892) (lf 112711552868493) (lf 112711552868493)) (lf 869298094524989600) (lf 3293511) (lf 4832313396)) (node (node (lf 84022336846697872777953286) (lf 828750302432985110) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 5302214727) (lf 94567328809004) (lf 1035933474257272896)) (node (node (lf 11208532131) (lf 7231916400593078714404) (lf 11208532131) (lf 11208532131)) (lf 9003056068993060733092) (lf 819740897712603164) (lf 134705745051690))) (node (node (node (lf 1335443) (lf 107764488110088) (lf 1335443) (lf 1335443)) (lf 11879678096) (lf 3293455) (lf 918839882200645672)) (node (node (lf 1302663) (lf 1044919785877618708) (lf 1302663) (lf 1302663)) (lf 125907840311429) (lf 3359079) (lf 112157300195380)) (node (node (lf 981871590655615114) (lf 7674638250666331865110) (lf 981871590655615114) (lf 981871590655615114)) (lf 5704933395) (lf 9328820296) (lf 119854821228616)) (node (node (lf 1026915284114751620) (lf 936849888703545382) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15638249700) (lf 1026906483658752028) (lf 675616911396012040))) (node (node (node (lf 11074117765) (lf 5682263784414951669772) (lf 11074117765) (lf 11074117765)) (lf 12416639143) (lf 3162407) (lf 119854821228584)) (node (node (lf 11879456909) (lf 7305658332095684329492) (lf 11879456909) (lf 11879456909)) (lf 44535120437257) (lf 3506553) (lf 100061195862070)) (node (node (lf 846764701413228692) (lf 7305631313796454940698) (lf 846764701413228692) (lf 846764701413228692)) (lf 52232909840411) (lf 85767544340504) (lf 8053932116)) (node (node (lf 126455045701766) (lf 127555698294832) (lf 126455045701766) (lf 126455045701766)) (lf 24696717360) (lf 8043645193033766928412) (lf 101165002031112))) (node (node (node (lf 79790579942186610048679940) (lf 828744804203675660) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1581239) (lf 3522869) (lf 1026915279751938092)) (node (node (lf 14161207443) (lf 7674737328758622568468) (lf 14161207443) (lf 14161207443)) (lf 5436448781) (lf 9060286488) (lf 125351037042746)) (node (node (lf 1302679) (lf 882806692772347936) (lf 1302679) (lf 1302679)) (lf 1576312102422429726) (lf 5637570584) (lf 134705744805900)) (node (node (lf 26941055082509) (lf 7674737355146901635140) (lf 26941055082509) (lf 26941055082509)) (lf 25233924214) (lf 8412697168098940895260) (lf 936831191234035720)))) (node (node (node (node (lf 77978150488493595035746308) (lf 936838887815544840) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 3288719403) (lf 3260681) (lf 125351036878888)) (node (node (lf 7527046280383705464964) (lf 6051207677487115059220) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 5033746499) (lf 3260747) (lf 981890277923356724)) (node (node (lf 819742003734659206) (lf 720658410059857942) (lf 819742003734659206) (lf 819742003734659206)) (lf 14027448519) (lf 9329000500) (lf 1035933475465379904)) (node (node (lf 15235080355) (lf 882806693040783396) (lf 15235080355) (lf 15235080355)) (lf 56631493189671) (lf 981870486713860124) (lf 134703463465030))) (node (node (node (lf 1089541) (lf 12348801032) (lf 1089541) (lf 1089541)) (lf 3959857203) (lf 3211543) (lf 105561169854504)) (node (node (lf 1187857) (lf 828750302298767380) (lf 1187857) (lf 1187857)) (lf 125357547602052) (lf 3457387) (lf 7114227764)) (node (node (lf 18143888236557) (lf 936849887629803542) (lf 18143888236557) (lf 18143888236557)) (lf 1728659) (lf 9329115208) (lf 8053932104)) (node (node (lf 1368103) (lf 882796792738512934) (lf 1368103) (lf 1368103)) (lf 199018786078762) (lf 7084369465202851627036) (lf 747674506507681800))) (node (node (node (lf 13221798021) (lf 6272559594774731063308) (lf 13221798021) (lf 13221798021)) (lf 12886417590) (lf 3309863) (lf 94562832252972)) (node (node (lf 14027202705) (lf 6494019607249497178132) (lf 14027202705) (lf 14027202705)) (lf 58829979623499) (lf 3416479) (lf 8043699250522946633782)) (node (node (lf 1302559) (lf 936849887898239002) (lf 1302559) (lf 1302559)) (lf 14698496154) (lf 85769960259608) (lf 126451891126374)) (node (node (lf 22542605918217) (lf 7674737344151785357360) (lf 22542605918217) (lf 22542605918217)) (lf 679987) (lf 981870486714122268) (lf 936830091722391560))) (node (node (node (lf 221195) (lf 7674521151578461880332) (lf 221195) (lf 221195)) (lf 1581121) (lf 3391803) (lf 918828890037256236)) (node (node (lf 29139004497941) (lf 909808494898135060) (lf 29139004497941) (lf 29139004497941)) (lf 112713566560397) (lf 125353386082328) (lf 119852807913530)) (node (node (lf 10625473221738958618640) (lf 127555698163744) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 7181475939) (lf 864791188308672536) (lf 134705744887830)) (node (node (lf 95119232770189) (lf 7674755370644922777670) (lf 95119232770189) (lf 95119232770189)) (lf 2007229) (lf 85769960898588) (lf 891797393312530440)))) (node (node (node (node (lf 1335429) (lf 936839987327189000) (lf 1335429) (lf 1335429)) (lf 35737416605737) (lf 3195149) (lf 100060390408232)) (node (node (lf 647199) (lf 7231799298206673846292) (lf 647199) (lf 647199)) (lf 15235375299) (lf 3277151) (lf 112155286896692)) (node (node (lf 18143619751945) (lf 7674584207470803320854) (lf 18143619751945) (lf 18143619751945)) (lf 1695943) (lf 100064887128118) (lf 112158239719496)) (node (node (lf 55528357437477) (lf 7305793448880598712356) (lf 55528357437477) (lf 55528357437477)) (lf 15638257863) (lf 774704903452196892) (lf 1103496271069052996))) (node (node (node (lf 4630585349) (lf 936856480001851400) (lf 4630585349) (lf 4630585349)) (lf 169328347856932) (lf 3326231) (lf 125351037042728)) (node (node (lf 5435957261) (lf 1044923084412551188) (lf 5435957261) (lf 5435957261)) (lf 56630151028807) (lf 3359091) (lf 125352379449396)) (node (node (lf 88521223397517) (lf 7674728322658879438870) (lf 88521223397517) (lf 88521223397517)) (lf 5704818709) (lf 1026932874287022156) (lf 8412697194487219961932)) (node (node (lf 56628540153895) (lf 1044949473899970598) (lf 56628540153895) (lf 56628540153895)) (lf 15906676909) (lf 8043600157037493141532) (lf 882782497342062600))) (node (node (node (lf 319495) (lf 7305577262904345001996) (lf 319495) (lf 319495)) (lf 1573049) (lf 3178801) (lf 7084369473998944649260)) (node (node (lf 1812111379) (lf 1044931880505704468) (lf 1812111379) (lf 1812111379)) (lf 8043708269824413548682) (lf 94567060045835) (lf 100062672355382)) (node (node (lf 2080595991) (lf 6125057710773940551712) (lf 2080595991) (lf 2080595991)) (lf 745549) (lf 3892641816) (lf 134701180551176)) (node (node (lf 58827831877675) (lf 936856486981271620) (lf 58827831877675) (lf 58827831877675)) (lf 1859795) (lf 85769960620060) (lf 720658405899026440))) (node (node (node (lf 1269899) (lf 828750301761896460) (lf 1269899) (lf 1269899)) (lf 12953559225) (lf 3375425) (lf 94566053740588)) (node (node (lf 83418980732527781374738436) (lf 127553281703956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 130305886822541) (lf 85770967089180) (lf 918839882200711232)) (node (node (lf 106113677893777) (lf 1044942876427452448) (lf 106113677893777) (lf 106113677893777)) (lf 15504007331) (lf 105560230330392) (lf 1103473179177041956)) (node (node (lf 97318390243469) (lf 936859779476357194) (lf 97318390243469) (lf 97318390243469)) (lf 3187075) (lf 94562832187432) (lf 747685501624123400))))) (node (node (node (node (node (lf 286725) (lf 909815090625380360) (lf 286725) (lf 286725)) (lf 130303739076749) (lf 3318163) (lf 94566053412904)) (node (node (lf 81000833945388945089052676) (lf 7305703363693911605260) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 106115557171361) (lf 3162439) (lf 918834384642424884)) (node (node (lf 10470203524) (lf 6051252714582900473878) (lf 10470203524) (lf 10470203524)) (lf 1695823) (lf 9060122664) (lf 8043699256020504772672)) (node (node (lf 1335331) (lf 7305658340891777351716) (lf 1335331) (lf 1335331)) (lf 130307766132933) (lf 119854821228568) (lf 134705745002532))) (node (node (node (lf 1204363) (lf 882802288551657480) (lf 1204363) (lf 1204363)) (lf 106114751766673) (lf 3211535) (lf 5637619752)) (node (node (lf 1302673) (lf 828747003763834900) (lf 1302673) (lf 1302673)) (lf 55530505183301) (lf 3424613) (lf 8053653556)) (node (node (lf 120407060603027) (lf 747680007824130070) (lf 120407060603027) (lf 120407060603027)) (lf 14027432081) (lf 981890281211904064) (lf 8053751880)) (node (node (lf 125905692565637) (lf 7674638259462424887334) (lf 125905692565637) (lf 125905692565637)) (lf 15503777959) (lf 918820090991247388) (lf 134705745363024))) (node (node (node (lf 4630683653) (lf 114355518177288) (lf 4630683653) (lf 4630683653)) (lf 1396180759362289686) (lf 3244321) (lf 119852807913512)) (node (node (lf 5436088337) (lf 7674584206371291693076) (lf 5436088337) (lf 5436088337)) (lf 44535120453701) (lf 3424633) (lf 8043645207327418089526)) (node (node (lf 103914654638221) (lf 1044943975268007958) (lf 103914654638221) (lf 103914654638221)) (lf 14094483606) (lf 119854821228555) (lf 125351439925332)) (node (node (lf 88859811120685952419553286) (lf 882806693846089776) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 3014736) (lf 85769960505372) (lf 720657306387382280))) (node (node (node (lf 40133852209157) (lf 5903633720499123699724) (lf 40133852209157) (lf 40133852209157)) (lf 12953559197) (lf 3391797) (lf 864785694508711980)) (node (node (lf 10134659219) (lf 7674728321559367811092) (lf 10134659219) (lf 10134659219)) (lf 44535388921869) (lf 9060122648) (lf 105558753935418)) (node (node (lf 1319071) (lf 828759099197227040) (lf 1319071) (lf 1319071)) (lf 1567302153985949724) (lf 864785690750451736) (lf 16443572232)) (node (node (lf 26941055131685) (lf 936859785516154954) (lf 26941055131685) (lf 26941055131685)) (lf 8121147447) (lf 1026906483659014172) (lf 882787994900283400)))) (node (node (node (node (lf 286739) (lf 765702099425329160) (lf 286739) (lf 286739)) (lf 8707709976289488486540) (lf 3178761) (lf 4832264232)) (node (node (lf 112711552966797) (lf 7305793435686459179020) (lf 112711552966797) (lf 112711552966797)) (lf 4765294659) (lf 3342663) (lf 105557948629044)) (node (node (lf 10256524826167014998022) (lf 7231844335302459260950) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 6375989323) (lf 105562444922932) (lf 105560230494272)) (node (node (lf 11476967587) (lf 7305703376888051138596) (lf 11476967587) (lf 11476967587)) (lf 9003074083391570215076) (lf 85766739132444) (lf 1103489672657010736))) (node (node (node (lf 1597587) (lf 108863999754248) (lf 1597587) (lf 1597587)) (lf 105564995944592) (lf 3326223) (lf 105558753935400)) (node (node (lf 1695879) (lf 6051252713483388846100) (lf 1695879) (lf 1695879)) (lf 125358017388738) (lf 3457383) (lf 112158239719476)) (node (node (lf 981871590588432522) (lf 792716004097916950) (lf 981871590588432522) (lf 981871590588432522)) (lf 12470404363979179180050) (lf 125353386082376) (lf 125352379449416)) (node (node (lf 125355399856260) (lf 127555698212902) (lf 125355399856260) (lf 125355399856260)) (lf 1908966) (lf 85769020932124) (lf 693631310173929480))) (node (node (node (lf 13221601413) (lf 5903624713299868942348) (lf 13221601413) (lf 13221601413)) (lf 12416639127) (lf 3211559) (lf 125352379449384)) (node (node (lf 14026940557) (lf 7674593213570546450452) (lf 14026940557) (lf 14026940557)) (lf 1477224663142154308) (lf 3539321) (lf 1026920777310076982)) (node (node (lf 846764701413228684) (lf 7305649328194964455450) (lf 846764701413228684) (lf 846764701413228684)) (lf 120410684874907) (lf 981870486713761816) (lf 1035947769116541018)) (node (node (lf 126456052375686) (lf 7305793455477668479024) (lf 126456052375686) (lf 126456052375686)) (lf 974947) (lf 864776898415689756) (lf 882786895388639240))) (node (node (node (lf 79791760533807327459983364) (lf 7231799293808627335180) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1581215) (lf 3359031) (lf 94566053642284)) (node (node (lf 12013756563) (lf 891794096388620308) (lf 12013756563) (lf 12013756563)) (lf 114912724082885) (lf 112159246352408) (lf 8053653562)) (node (node (lf 1318945) (lf 891813892027105312) (lf 1318945) (lf 1318945)) (lf 1712289) (lf 125351036878872) (lf 1103490770289606676)) (node (node (lf 1351106279510458404) (lf 1044943978355015748) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 25233924214) (lf 981870488727535644) (lf 82469680496648)))) (node (node (node (node (lf 1106053) (lf 101166210138120) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 3293449) (lf 8053489704)) (node (node (lf 253969) (lf 6124994653782087483412) (lf 253969) (lf 253969)) (lf 13356277955) (lf 3277139) (lf 1026926274868150324)) (node (node (lf 18143619768341) (lf 1044923084546768918) (lf 18143619768341) (lf 18143619768341)) (lf 1712335) (lf 981884783385329718) (lf 112155823800392)) (node (node (lf 1351717) (lf 891813892295540772) (lf 1351717) (lf 1351717)) (lf 65427854647335) (lf 85769020833820) (lf 134704134553680))) (node (node (node (lf 872488965) (lf 15570763784) (lf 872488965) (lf 872488965)) (lf 3959873587) (lf 3227927) (lf 112155286896680)) (node (node (lf 1140957193) (lf 7231844334202947633172) (lf 1140957193) (lf 1140957193)) (lf 1026932878448541828) (lf 3285391) (lf 8053751860)) (node (node (lf 2214830107) (lf 101165136855062) (lf 2214830107) (lf 2214830107)) (lf 14698569923) (lf 112159246417996) (lf 981896874993287244)) (node (node (lf 25841275035683) (lf 7674737338654227218470) (lf 25841275035683) (lf 25841275035683)) (lf 199018785882154) (lf 819740898920677404) (lf 765688905285599240))) (node (node (node (lf 1105927) (lf 6493920523659648335884) (lf 1105927) (lf 1105927)) (lf 12886417590) (lf 3326247) (lf 94563637559340)) (node (node (lf 936845490254913676) (lf 7305703368091958116372) (lf 936845490254913676) (lf 936845490254913676)) (lf 99739700883462732043010058) (lf 3383707) (lf 918834386655871030)) (node (node (lf 2214846491) (lf 7305793443383040573466) (lf 2214846491) (lf 2214846491)) (lf 120410617757850) (lf 94560953106456) (lf 134700106678280)) (node (node (lf 26940786663433) (lf 891809489551409200) (lf 26940786663433) (lf 26940786663433)) (lf 1666396739890462770) (lf 1026906483658915868) (lf 81370168852488))) (node (node (node (lf 352267) (lf 675616916227932172) (lf 352267) (lf 352267)) (lf 21475369008) (lf 3440955) (lf 981879282807242796)) (node (node (lf 46731190542357) (lf 1044946174157078548) (lf 46731190542357) (lf 46731190542357)) (lf 130306155323589) (lf 125353654517784) (lf 8053751866)) (node (node (lf 10625612834976808763408) (lf 7305793446681575456800) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 7181492323) (lf 5637619736) (lf 1103490770692259866)) (node (node (lf 130303739125925) (lf 909835982688829510) (lf 130303739125925) (lf 130303739125925)) (lf 1941693) (lf 94561490010152) (lf 909811792090447880)))) (node (node (node (node (lf 1597573) (lf 101166478606344) (lf 1597573) (lf 1597573)) (lf 3288703017) (lf 3244301) (lf 918834384642424872)) (node (node (lf 647215) (lf 7305586274501646270484) (lf 647215) (lf 647215)) (lf 1613893) (lf 3318163) (lf 5637734452)) (node (node (lf 1269787) (lf 738672808569372694) (lf 1269787) (lf 1269787)) (lf 1712209) (lf 7114014731) (lf 119852807913544)) (node (node (lf 55528894308389) (lf 7674737337554715590692) (lf 55528894308389) (lf 55528894308389)) (lf 15638257831) (lf 8043555121041219354652) (lf 134705745264708))) (node (node (node (lf 1409392645) (lf 107758448312328) (lf 1409392645) (lf 1409392645)) (lf 169328347856916) (lf 3162395) (lf 8053653544)) (node (node (lf 2214731785) (lf 6125057704176870785044) (lf 2214731785) (lf 2214731785)) (lf 12027628456416746422278) (lf 3391859) (lf 126451891093556)) (node (node (lf 103914654638235) (lf 882787996645490710) (lf 103914654638235) (lf 103914654638235)) (lf 1531270608053633044) (lf 119856096297044) (lf 981896877006602316)) (node (node (lf 56628540137507) (lf 127555698245674) (lf 56628540137507) (lf 56628540137507)) (lf 15906480301) (lf 819740901202378780) (lf 891789696731021320))) (node (node (node (lf 581639) (lf 7453151215494289850380) (lf 581639) (lf 581639)) (lf 172627285393450) (lf 3211569) (lf 94563637608492)) (node (node (lf 5570207763) (lf 891813891221798932) (lf 5570207763) (lf 5570207763)) (lf 927853687049044106) (lf 112159246352395) (lf 100063611879478)) (node (node (lf 6375596059) (lf 7305649331493499338784) (lf 6375596059) (lf 6375596059)) (lf 745501) (lf 105557411561496) (lf 134701314785288)) (node (node (lf 94569476931722) (lf 127556503666756) (lf 94569476931722) (lf 94569476931722)) (lf 1728691) (lf 918820091528314908) (lf 738672804676943880))) (node (node (node (lf 1400971) (lf 7305631306099873546252) (lf 1400971) (lf 1400971)) (lf 12953526449) (lf 3408193) (lf 981879284820557868)) (node (node (lf 85771907383428) (lf 5903651740395191353366) (lf 85771907383428) (lf 85771907383428)) (lf 936861435992506508) (lf 85770967253020) (lf 105558754000960)) (node (node (lf 10805813393) (lf 7453376406470775062560) (lf 10805813393) (lf 10805813393)) (lf 1876069) (lf 119852807913496) (lf 1103478676735262756)) (node (lf 130304007577765) (lf 3195139) (lf 94563637493800) (lf 792721498568917000))))) (node (node (node (node (node (lf 548869) (lf 936836688792256520) (lf 548869) (lf 548869)) (lf 6936768500368374268044) (lf 3449251) (lf 100059182432296)) (node (node (lf 81000834017446539126980612) (lf 7674638245168773726220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 106115557105825) (lf 3227975) (lf 100061195714612)) (node (node (lf 30238247673875) (lf 6125039690877872898070) (lf 30238247673875) (lf 30238247673875)) (lf 5436465223) (lf 9060384808) (lf 981890277923520576)) (node (node (lf 2617548835) (lf 7674593222366639472676) (lf 2617548835) (lf 2617548835)) (lf 130307766132901) (lf 1035953265466703896) (lf 1103478676869480486))) (node (node (node (lf 1335435) (lf 891809487940616200) (lf 1335435) (lf 1335435)) (lf 105564995944592) (lf 3244303) (lf 7114014760)) (node (node (lf 1695889) (lf 7305604288900155785236) (lf 1695889) (lf 1695889)) (lf 55531042054213) (lf 3457381) (lf 112155823800372)) (node (node (lf 711654513434574986) (lf 7231916392896497319958) (lf 711654513434574986) (lf 711654513434574986)) (lf 114912791199888) (lf 112159246352456) (lf 1026940568519524424)) (node (node (lf 94569074278532) (lf 882806693175001126) (lf 94569074278532) (lf 94569074278532)) (lf 1044962122311188646) (lf 85767544537116) (lf 16443572318))) (node (node (node (lf 4630814725) (lf 127557308121096) (lf 4630814725) (lf 4630814725)) (lf 11437512780695877238806) (lf 3277089) (lf 125351037141032)) (node (node (lf 5436219409) (lf 738671709057744916) (lf 5436219409) (lf 5436219409)) (lf 40136939708425) (lf 3449251) (lf 864791191127326774)) (node (node (lf 103914386137229) (lf 1044949472826228758) (lf 103914386137229) (lf 103914386137229)) (lf 1794139) (lf 85764591550488) (lf 125352379449428)) (node (node (lf 88859811120685952352403462) (lf 891813893100847152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 3014704) (lf 864776895194464284) (lf 747678904554258440))) (node (node (node (lf 40133852274697) (lf 6124994649384040972300) (lf 40133852274697) (lf 40133852274697)) (lf 12684992669) (lf 3424565) (lf 918828887084433452)) (node (node (lf 10403094675) (lf 882786897133862932) (lf 10403094675) (lf 10403094675)) (lf 5167996997) (lf 9060171800) (lf 981890277923356730)) (node (node (lf 10671579287) (lf 7231916398394055458848) (lf 10671579287) (lf 10671579287)) (lf 1576312102422429726) (lf 981879282806915096) (lf 1103463281961631756)) (node (node (lf 26941055131661) (lf 127556906319946) (lf 26941055131661) (lf 26941055131661)) (lf 7986798647) (lf 85769021194268) (lf 891795194289242120)))) (node (node (node (node (lf 548883) (lf 101166075904008) (lf 548883) (lf 548883)) (lf 8707709974640019669132) (lf 3211529) (lf 112155286732840)) (node (node (lf 6346382602072256233604) (lf 1044943974596919308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 5033730115) (lf 3457353) (lf 918839882200645684)) (node (node (lf 10256632915856673923078) (lf 7305631311597431685142) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 6375989319) (lf 9060384820) (lf 105561170018368)) (node (node (lf 11476983971) (lf 7674638258362913259556) (lf 11476983971) (lf 11476983971)) (lf 9003074085041038983332) (lf 918820090991149084) (lf 134705745100848))) (node (node (node (lf 1597603) (lf 111063023042568) (lf 1597603) (lf 1597603)) (lf 12886352016) (lf 3195157) (lf 981890277923356712)) (node (node (lf 1695903) (lf 6125039689778361270292) (lf 1695903) (lf 1695903)) (lf 112163408068740) (lf 3391851) (lf 119852807913524)) (node (node (lf 1286173) (lf 882806692101259286) (lf 1286173) (lf 1286173)) (lf 1794259) (lf 125353654517832) (lf 126450951569480)) (node (node (lf 1026915284114751620) (lf 7305793449980110340134) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1908964) (lf 85769960456220) (lf 720652908340805640))) (node (node (node (lf 11074183301) (lf 6051198665889813790732) (lf 11074183301) (lf 11074183301)) (lf 101717107859607) (lf 3227943) (lf 126451891093544)) (node (node (lf 11879587985) (lf 747678908312502292) (lf 11879587985) (lf 11879587985)) (lf 1477224663142137864) (lf 3187075) (lf 100063611781174)) (node (node (lf 846763051944411276) (lf 7305658335394219212826) (lf 846763051944411276) (lf 846763051944411276)) (lf 14698561738) (lf 1026906483658555416) (lf 119854821359706)) (node (node (lf 1035927981061849222) (lf 7674728336952530599984) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 974899) (lf 918820090991411228) (lf 891794094777597960))) (node (node (node (lf 79791760605864921497911300) (lf 7305586270103599759372) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1499295) (lf 3522871) (lf 918828887621337132)) (node (node (lf 14161240211) (lf 1044943975133790228) (lf 14161240211) (lf 14161240211)) (lf 114912724082829) (lf 9060384792) (lf 981896874993221690)) (node (node (lf 35736342732825) (lf 936849888300892192) (lf 35736342732825) (lf 35736342732825)) (lf 1704096) (lf 7113965592) (lf 134705744871444)) (node (node (lf 97318390292645) (lf 936856480941473860) (lf 97318390292645) (lf 97318390292645)) (lf 3080313) (lf 1026906485001322524) (lf 127553415331848)))) (node (node (node (node (lf 1138821) (lf 882796790993436680) (lf 1138821) (lf 1138821)) (lf 3154468903) (lf 3326217) (lf 100059450884136)) (node (node (lf 253963) (lf 6493929535256949604372) (lf 253963) (lf 253963)) (lf 13624713411) (lf 3391829) (lf 1035933474257109044)) (node (node (lf 13745439023113) (lf 6125057705276382412822) (lf 13745439023113) (lf 13745439023113)) (lf 13893198023) (lf 981884783653765174) (lf 1026932871938015304)) (node (node (lf 55528894275619) (lf 936849888569327652) (lf 55528894275619) (lf 55528894275619)) (lf 1612353544697692198) (lf 7084324429206577840156) (lf 16443572408))) (node (node (node (lf 1409359877) (lf 891820483057057800) (lf 1409359877) (lf 1409359877)) (lf 12282388643) (lf 3277079) (lf 5637734440)) (node (node (lf 2214731789) (lf 7305631310497920057364) (lf 2214731789) (lf 2214731789)) (lf 125358017388676) (lf 3457393) (lf 119853881704500)) (node (node (lf 15944730714125) (lf 127555698081814) (lf 15944730714125) (lf 15944730714125)) (lf 14698569875) (lf 112159514853452) (lf 1026932871938080844)) (node (node (lf 30239321546787) (lf 891803991993270310) (lf 30239321546787) (lf 30239321546787)) (lf 1630361895557480490) (lf 7527091322972686172188) (lf 792710503452475400))) (node (node (node (lf 73735) (lf 828743704692031500) (lf 73735) (lf 73735)) (lf 12886417590) (lf 3457325) (lf 981879282806980652)) (node (node (lf 1204243) (lf 7453277320681902964756) (lf 1204243) (lf 1204243)) (lf 120410416455883) (lf 9059893259) (lf 981884780365381686)) (node (node (lf 2214846487) (lf 7453376403172240179226) (lf 2214846487) (lf 2214846487)) (lf 120410617757850) (lf 3489988632) (lf 134700240912392)) (node (node (lf 26940786647049) (lf 1044943977012838448) (lf 26940786647049) (lf 26940786647049)) (lf 2007267) (lf 1035913683047874588) (lf 127553281097736))) (node (node (node (lf 614411) (lf 1044917586317459468) (lf 614411) (lf 614411)) (lf 21475368992) (lf 3473723) (lf 1035922479140995116)) (node (node (lf 46732801155093) (lf 936830092662407188) (lf 46732801155093) (lf 46732801155093)) (lf 114912724033677) (lf 9060565016) (lf 119854821228602)) (node (node (lf 10805829789) (lf 7674728328156437577760) (lf 10805829789) (lf 10805829789)) (lf 15504023779) (lf 105558753935384) (lf 1103490771094913056)) (node (node (lf 103915460059277) (lf 1044949476047454278) (lf 103915460059277) (lf 103915460059277)) (lf 16376496316) (lf 819749693805658152) (lf 84668703784968)))) (node (node (node (node (lf 1204359) (lf 882798990016725000) (lf 1204359) (lf 1204359)) (lf 4362477613) (lf 3293453) (lf 100061195714600)) (node (node (lf 81605370723245044590002182) (lf 7674521155976508391444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 42336097181763) (lf 3342687) (lf 119852807815220)) (node (node (lf 50031738724379) (lf 7231871356900223533078) (lf 50031738724379) (lf 50031738724379)) (lf 5436448841) (lf 105562176553024) (lf 125351037141064)) (node (node (lf 55528894341157) (lf 1044943976207532068) (lf 55528894341157) (lf 55528894341157)) (lf 128108608413863) (lf 774704905868115996) (lf 1103496271203270726))) (node (node (node (lf 2483134469) (lf 127556502716424) (lf 2483134469) (lf 2483134469)) (lf 169328347742228) (lf 3277083) (lf 112155823800360)) (node (node (lf 3288473609) (lf 6272631656766815633428) (lf 3288473609) (lf 3288473609)) (lf 98531217785703672605851654) (lf 3252619) (lf 8053932084)) (node (node (lf 103914386186381) (lf 1044942875756363798) (lf 103914386186381) (lf 103914386186381)) (lf 1728711) (lf 125353386082388) (lf 1035940072535146572)) (node (node (lf 56628540203047) (lf 7305793452179133595690) (lf 56628540203047) (lf 56628540203047)) (lf 130307430383788) (lf 918820090991296540) (lf 936825693675814920))) (node (node (node (lf 1237127) (lf 7674512144379207122956) (lf 1237127) (lf 1237127)) (lf 172627285393434) (lf 3244337) (lf 981879282807029804)) (node (node (lf 1812127763) (lf 909828289731313684) (lf 1812127763) (lf 1812127763)) (lf 981897982156300426) (lf 85770966892568) (lf 8486484158687564480566)) (node (node (lf 6375596055) (lf 7231871362397781671968) (lf 6375596055) (lf 6375596055)) (lf 696397) (lf 5637472280) (lf 134701985955848)) (node (node (lf 11544125578) (lf 936857586492899398) (lf 11544125578) (lf 11544125578)) (lf 134155586912434) (lf 8043699236229295472668) (lf 747680004065902600))) (node (node (node (lf 1663115) (lf 7305658327697637818380) (lf 1663115) (lf 1663115)) (lf 12953526433) (lf 3440961) (lf 1026915281094344748)) (node (node (lf 10470203538) (lf 828747003898052630) (lf 10470203538) (lf 10470203538)) (lf 1062963875027697804) (lf 85770967351324) (lf 981890277923422272)) (node (node (lf 12953329821) (lf 7674737335355692335136) (lf 12953329821) (lf 12953329821)) (lf 195719848542276) (lf 125351037141016) (lf 134702523777060)) (node (lf 103915728511117) (lf 3227907) (lf 1026915279751708712) (lf 101165807435784))))))
set_option maxRecDepth 524288 in
private def p15315 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x416046815081ff041400c80fe856f0a6416142ad855a007415b4aa3819a024a550c3e114e92a7e11e83cf07d916061978350876b01dc03a83b482fb160413b417782fa05dc05842618466098254ec07700ea0dcc1db4a9b86320f0a54cc079019202c216fc2df05c20a5c1814887818202d405f8886857f0afc532806e952f0f840d64a9594ca01b2549c31507852a460b380e9024d2a3e1de830094ef020c53b817293f70cbc1a7412b824e04ac077834e93eb034c11549f393ea0c2418789f293eb27ec18389f4828305040248104951b123415e4a8b84fa2a12544c28707ed2a1e0a283f69447061c5138a2303812a16069822e9507103418484829503017c0b580b094ff0a0c1fb4a7d84020fda53dc16b00be293a53cc173010a29de20d8442949b29340b94a718466097225ec0c909791106102844094df0e441d644d589aa1032535c483085a1034246806f000e0af2528c021034d290618d8a0c841709fc129420784160fd41034a35809603241018145011d28c6139827089ab10c408644d3852a0aca268c4351491133e025820505f6024a263c06b144a28c222ec0b9007e07ac22e44bf88a210dc08844bd94de0c9a25dc0df0221108e063842288bb01c422e440580e210120d8c05b0361071602d81c489730f9452843fb80ba0fea25ac157146912ce1868a40895b055c53844ab80c629aa086c157021912760ab849c894f01c426944a5809e069a037c05700dd01ae02b806a80db015c03641c180b60702043c071010d04860398120857f017415f408380e2020a15ec05d05790b0602e82c0838f016c0e341c380b6070a088c0590221043e02c810e8217016408542d580ee0b52042c0710109128626384a487ff12fc1ff4483899e12f21fcc4cf07f11206241848088d7120c235445989061162248c4a10921127e25c84b2893312e4256448f8972123a24ac4b9094d0f5626a83d488f31354255444988f2127a196c4b50659111e25a844687fb13441fe440389a211221eac4bb07a90d9624c8364865b125419640138806004a1ffc3ff00250ff61fe801287f30fe40094a3181be016451842db80fe0b6a049c0790125072603081c885bb01fc16e41cb80c2072a0e6c0610399077603e81dc8587018c161411380be044a048c0790121023e03c808e871f0f841c7438b87c20e2a1c6c3e1071904a603d8128824f01ec09341e180fa07820e7c061039d29d61dc83f682c7017c0b1811294e70bdc193445788d212e422b4a43817e290a537c2f907ed110610183f6884729bc21184cf0882087c0ba443d899e10f2538c0d9022a042a214c19d1409027e04f8429093712d424d836694df031c184809e94db10a404f4a6b81a60c4c0584405880a021a534c0cd02a1299e1498a2c94cb12142064a3f81be056c2004a3b85c60c9a0e2c1c5013d0b7e03f82de85c301fc17044d3806a021a216c42d013d043602b8119021912f6211809e836306c40e1445389a612f41ea441f883e114a513c05703a600e4035445f8822117a24ec119017a075410a843980ae10e424e8453038200340028a268873015c20a8439147d071651d81c494c7078c11344938026027c24983fc94c306341064a5f81ca0932246c4790919297613e822e880b101404f45e7809607cc0c681a6884b109404f456f80fa15ba2d6c41108391196269846488e7134c239441f893a107a2c0c4c508fd15be0c781e08aa315442b786b301ea16b22a8c55101e603dc2f345518b0203e42a84a5b844209d2262c4c7098910ae215809e94b3291411e449789a6125a52bc23304792956119825e94a708cc11d44b7819212da528c23304be11c623884d509820faa527c3150161093602f816b049a044a227c4bf089d29362228411897e1042521c05b03aa290a525c2410801292602c810c82e304640b8440180b2100250bca1704bd291e26a8470948b286c1f54a43806e01aa232c4650475106e268841a947728ec2274a3782fe0a2a225c05b1485101621184cf08310fee225845307f61014206848b146d109e213809e946f28dc0374487897e121a521c1890385290614982c0947f01ac001810a88bb020c111841b09a2117251ec07f062202c251cca39013d10d625f8434947712fc2134a39885210dc0854401813e109c2008435022111862028460946f001c15f44b780f2050425b4431899e10c2515c059145528d602c8039017a0464519c06b143f027c50f840c9447288c2254a3182b6042a517c4cf089512162678484945b027c2138401090e0af2249c4d1084910fe21f84b5092504ae03d812a9457037c514c09f084e100421a810c944f042c0358a258862288e267840c885f134421741df80fa077a510c40508a512be26984ae8363114c04f8405085506a60d4801b0361116e111809f08b6287e2678422896f0124047446f80c2062c0e44409881212da096c07b0259102e205846e942f285c2384a1d8322064c1ef4a1b898628662698464880f1314203847f04e911ee13b824508f611b626a846c942f13542314a15846208f2233c4c708cd284e13183f6886f12d421b4a11819e0a241174a0f8626283603182950585282e1de83d91413099c1fb4a0784ca0fda169c2d3076928161f583811407130c251c4d3094528061de83f693ff0f941f649fd846a09720e7c18f039d) (q (ReplayFast.packedGroup 6 0x228605a803500c2233402a80150042075410a82bb080a23143e8c1e3071206aa190c4cb05b60c3c27882c909220c84211449180e201dc3d482f30fa1108e248805f0f86057c02a836908590b6e27884cb00c6229458188eb00c61f3c47788e100be22740af830901820184465805508460b6c213844f075e0e2446181d3030e12d40e08aad116d108e03188ef114e22dc450806300be22743e7811911c2057c060806111960154171842310b60bcc4748ab1081a2bbc51388c28847018c02f889d0f9e0464470815f0612030402a8071006a29b42028447084605d457d88d4914f0d1c03187cf11c2017c44e815f0612030402a809f0146018c00a807100ee01cc42d88e9114e04ec179809091c3018403188cb042a235413e89a085b702b4031807100ee216c16d88e891bf076c4fe43db80c6017c1ed8344914b132c581806306da008c00a88b7055e018c3e7805f113a046405e815f00c2232c055805505c60bb417b88e910b60c3401a87c9114e04ac0978a788f93046405e87c889e32c0c4708023002a0abc17684cb11be0db424989fb160e13c41a588a491c3274458188e093a3274400a801f059204043e5436988920da24e8c063160623724bbc3dd06891f2606f87c891f702fc0ea82151073120c514840d000601aa3cfc79f05961e620d8c18903610bd605680a305e9050e10c81d5103103f600f8015028603f23f9c1270fe50aee10a818703d6101404382bb083a113c0e1428385062a12406c1d115d91ec601081e303ba20343d881e50f6920360f381eb101914fe011801507c20aca17ac2f5064d14d654280e314fd0b9618380550a6a207c03a8217090610641d780ad0146008c00a83b907760e1c04982dd10221eec41c81e905ca021a29ac02103ba0eec1d74527814608aa152c5270a6a0a9429f44cb9606132a47bc023002a0acc1dc82ae91e725bc164896c91db25d4164897691cf27bc1b68978919f2a2c4e848c7864e22e61dc83ae91530d6427848a191321f560118015055d132e03188ed11f61f5416382c909951f260998b0e8997018402f80550046005447b88cf1142239c1b682af15de22e457f82ed118e02f451384d713f623cc01c8187081e2c1c14988a901be0ff2248c0610f8e028c10a8a5d0f9110ae1f483d509810e561f782cf0922132a1c9c3af075a0ddc1c640e381460ebc1dd822a81c3085402a842508562bb41fe8a21072a0e4c07080e303820f5408384c107d213e21bfc37106fd08fe50c823e93bb277416389e295ef277c16389da93072bdc4c14aef87122bba0fdc38903f606aa587c071006a021420e8419082210d4241806b0372042a4a5cb0f129604dc43e4b0f827204c443c4b0d80c6017c4878117116d2c2e26c848283ff07fc1134b09877a02341814a2b82b628aa583c0ab003e04b2232c46509852b4656883ee960b01c403b84dd0f720bcc41742bf8022001415f49d980be1fba4d2c2cb12712266031889905920b2c471489980c61f3c16287cc8927017c44c41078212041c24949a385920b2c4ec49878776284a0dfca27081a06fc2414985844209e240cc06300c220644c281d71345141e030881b130e075c4d2446988d208ea282c50501ee141a44cc4bf11321f2c02f88b3822a1f8a44cc05f0ffe12fe25f81190236226225fc8b3022e242a0e3c4bf038d2c0e00f801502012c0608b893295ff045c08c88b895fb017c3f68809022a1f5257dc27313410416133810495f3046408d889e9343028c11744ff89ca294c27344fb89f613fa4c1c061102a26840eb898295ef07540e9898895eb07542704af380c601841bb83a695e3018c41681d313292bbe00a802103592896209848905920af4003806c821f28940874aed842a06c21fdc3fb038511ee0ad847a95d70c6c16142db85e60a5c16d4a1d943a072225dc15b09750cc602c815f08550a6e198829b07bd2ba616b89fa95cf05f41f74ae584e202c4571c181064a0dba358c267029a0544073812c879f0cbc1e6c3cf079a0d441a7811d05a2097c56183b08adb05dc1b7450f8a1e15b42a780f70bc915b607980f90afd143e2b685ab01ea1ac227fc4df09de03e427244fb8a1e13ec07b84fe8a1f03d4079850e804f01840e5802701612b861f183e895bf0a9c56ec37306fd2b6e197834f056e0d1256cc2a506fd2b5e1ba83b095ab099c1de808d04192b4e10b84828a072b24281836106ba0d5429e45038a020d641aa8502948b291452b4ad18986286452b4acf84c62b361f083bb07ed2afe03c807d041a081c1dd8abe88d312542344acb846203cc11e4ac984ca01e403d8ac888e308d41f281db08e20972564c17f02992b1e03c8025002e01ec080814e958b00d40354ac3893e11da560c37707bd2afe00b802703592af61b98380848b0f94122440b83fa08aa122c24507da102c266435580fe01ec19783549577063c0e54ab98c8e18fc1528636956f01d4109842a956b2a8c133809087f3016c0c383f8956716041704ab180ee0c3424149c782d2049a178c2f107ed14ee4b689c702ca0a041384383870614b650183ea8a4f14b429382a70a7514b615482a30a592abe1e38a9588121322068ca950579032606880c910bd2ab613f82538482094a555c0d901be212a514c05914512aa61c481ac856f0c5c15b4aa782d209c2552c46708fd) (ReplayFast.packedGroup 6 0x28c11382f9028504fe055801f027e049a094c12902ae017c0318159128507de21a80d9095a06dc1ff41438286018c40c81d3131904a60618035023602f401b80f1014600541018445082201ac0fb812905762ad426f80a300c6005401081050456069c19542bb8822046c031806100be0aec49080d909a10aee08d80bd144e108c031801500422a5c3c041f7818600d408d80f1057605440fb84de8577030c01a811b017a00dc22284110886106c05680a3051e0aec51d80848657050c40c8a2713190be600a8a5085d3028c53f822685770fcc1fa806300c2222443f8a4305762212147c0ab00c6007c09781fe8407030c01a811b017a02ac031801f02e604bc09481ff824e252a0fbc063006a030c094813903ee0b6c44741f780c61da41fb4129826204bc05580a3003e005404882f705de07dc0ff89fb025107fe0318775084507de051812f002a023c098811b017a00dc055806300c2017c02a801f03ee080c0938957129a25444aa894f12060a3c51380d90312103a061c063006a028c02f8763105a1f9c06c832b100604540ab8a49086a11141b4884105d202dc06187bd104e108c17c8a7f03fd0ba6031805f0fce055c08a876302e60ba409c84230f790da6031805f0fce055c06c8115149210d4222876301460054062817305d204bc09c87bd01222804047418980ea06241fe432b865605fc12d432b8156028c13f818286432b4c20c42e980c6017c3f38157015601541748173088a10d4256824104f609c2174c0ab00c6007c09781310fe50b9609c8a7883eb00540108441034d051e0318801100e0b14401414180c6210c41f82c5108d040e162881a81fb1efc16287ba81c320941628828808301c402a821501721ec422d403581c200d4265806300be015401081f50206051c07e883710061f9c3e7836d02be21040a083090f7a010405d82e91422209c10a840503c6079c0ee882081fb0c8402f832b0f9a1f94400815f06da03f441d8141107e1eec05d82e5007e20441c383ae86570cac1b68b030f890cae162830f00aa0cac205880702be05043df8a1110520b361b48071042a02e421641478206038401a8063105a20ac3ff8133858a0db4418410381c200d4265806302b20b343b087cb105a20ac1628831090e04cc3dc8423028e040a099c421015a028c00f80b700820c9c1718085025e04cc248c9c70fe1121e031882d061e0da2211c3f705f302b405182f9064d0b360b680e1059a2c0c16d87d68817017c3f282c50fd50b3601a80e106420b341fb432b91321f4a190c01f002a04043aa42db85b60dba116c05f0eae1f9416287eb045a1fba166c2cd07e60fd400a8021034e284c12d42cd87ea0e4c58187d6857729fc54241f581c2018458187c681c3018c03080e103ea2c0c465422d85b60fda0fac22d00760384265806303ea0b341b6832102b20cac46e879307ee0aec081c01f002a040a15dc05f00c624c405e8015004204bc13382bb034e2bc2195c0bd00c6017c581876d113a0fdc195827b150a23540ea82bb025e09a2195c06300be22743b680ab14262a1446a849d06530904138432180c62c0c45b42cd845a0b2c0708063160623aa07ec0fd07ed0aee08c8a4d00d507d611682cb01c2018c0108321057606240c381f505b62704166899c83eb018c01089c3133e07d40ee432180c623ac16d88ee857708b416580e100c6017c15d894513ee0db44c081190146018c27081d503a6275c205899e857708b416580e1099602b4031805f0046038c16d894113a6057c05f81d5057613641d7839115da0ee418682dd13e50b6e05680a3118d0b060f58086857702b41e1422d81c200d4265806300be238c3cc893902be0aec4f580c1061227b4116897501fa0fdc16d806300c226bc07189cd03aa08541608a6f03850b6e0318061135e00840c48187137e266c166c1f509490b060318061135e085402a844f1442109c55b8071137e22340fc84b6845b018c4f5830900be24e408c822c857700d4070806300be24e41b6897502320c74166848f09f20a0e26483ee81c30b24163803505060384163803500be0db4581889b023222d2141cb0311c908b60af84f909de0fbc2618497067a0cac19481bd94920d9c224843a81c313e41f784c31432139452b84e680d30db44b54035802a008c157801f002a040401a406580be05640af87da806b0b8c26582db061e13c429f80ab0146018402a832101c2057c01a87d711f2234417a82ed05ee0db447a8863117601dc08c87c911f622ac46d8a7f045a0414095403589960b6c2788321061e00d43e9849105ee0db43d487c5016e108a01ac4f109960b6c19080e102be0c3c29f8061114e00d403482f705e6233446c88f100ee0a4c032406980c2015442f885110aa0bb41b6885d109a01dc08c88fa806b14fc18782e301c2057c45381bd05da0db405a803500e2057c187806100aa0ebc1d6838907220a0c1608069023222bc15d88ac8583018402a88fb117a075c270428380c2015446488b111ae230408c84b314ca289a0dec8a111b10386171830f0a7e017c44f82f505ee0db4424889107ee05640708283112d038602f87c3016a00d44518061112a015400a802103aa085415d84050fa2224a032c21503aa02fc02a88fb084e019424380e1058200340de8400914f038c452ca7f1341))) (q (ReplayFast.packedGroup 6 0x7544dd850715de26c2020c03501e201a4249806700be01043f182c906da2c02020c03500d2045c020803501e201a42498067026620aa020c04500d200d408b876101e2124c03380ab01460db441883070082060c419815f0faa0b8c582808711ee0fda043c12f00c2205402a8021028a099c3dc81dd01760214190881c808309cc0348035022e03c4249876106da20c4043880f00ce0c1c030881502fe20cc14f815f0f7223dc544882303a20102043c069006a045c5778834808b01a401a81170ec203c424980a3007a011402187b91056203c51a838680d3019c01a805f002a008403487e301b203ec41882c5060e20d4415818902be06d44118087007a010c3dc81fb101d021e0dc82e3036e01a401a805f0fc6036407d883100ce0c1c162882b0312057c0da8823028610cc20d8137106a018440a87610146015447b8aef101e061c1fe8293105e0bcc54487b90176298c04341b980d203ec4188067058a1f5441541b780d2019c07d8831058a20ac58282e30fa906d602f87e300c220540118015042a031c5148b0505c60aba0c4c0691065050e034803500be1f8c06c81ff106504de03480fb106200d402f87e301b21ffc0ab80c509a2017c3f18157003e11140b9812f0262124207dc05f00d21f8c07d843b06da1ffc0ab8487106503ee1b68069006a017c3f180d90ffe055c52440c3815a028c5394069818602f405f80b500ce0b24163806913922714440814312c901a606180bd016a019c16380ad014603ec193813705ee01a209bc36d10f503ee03180670592030c05a888b017a23cc3ca80a3045e08ac1438a7c8187019c164806300c2030c07d8af7135627a4513820281f700d40618067058e028c03080fb0f22269c5138a43132627141158a8503fa284a07dc035006e030c03580fb026e2bbc4c1413785ea14fc0518a85142608aa07dc023002a03ec4f382ed055d03ee03380c3006a01844d68a431396289c4cc805f126e036401b806b00aa01dc185829301f610cc1b68973095a055c0fb81b9084d03ee02f893700c226b4051805507fa06240db81b5137a28e40f78157044e0a044b940c380ce0b2403180c313ba03ec4f440c3881e030c100828f006a019c164841b006e008c00a82af0156007c17182f3111602140978137024e254a147c03500ce0b2402f893301b201844d5840d006e279403b829307f2080e57789968403030c07dc36d01f600d402f840d0862019c164896f1266055c06c8a4881f714fc17a8413088e00d402f83f701f6242c49a815902e604e4098886b027e23fa07dc035081a10c406c80fb12e207fe0af8a4881f70da401a40c3881a10c403382c9058e00d402f89db125e03641b6810d12d5019e03180c301f6019c0ff89a3040107fe031806703fe278a100c36d13bd07fe01a805f00c6019c49880c3022e01844d480fb002a00841b689df018207fc2068a27155226520ffc067018600d402f80631262045c06c80fb06da277c06089e102be0c240b684310216090429d806300c226a402a81d5042a2c2a0a1c53f015a028c00a84bd05ee2ad2033c1ff006a030c07d81a3006e018c02f836d04022bbc0a18203022e019c14789288543061c10a845d051209cc20e844f04a7094c0e0429f8156028c00a8183011e024417d8a12851f017c031806112422bbc48c8187042a14fc05580a30046005413f820b0306090409781c1089a106c144886f02520e1417d82b0851307ac0414203818600d407d81a300c607fc1b6820115de050c01b805f04060304035840d08620a2457a892901b2082c12089d502be042a144c06306da080457781a3006e018402f892101b203040a1806b081a10c402f806300c2248410582410216057c4db4203818603ec031836d034601844da8af513a508060d18201022e135c08b806300c201544dc89f713ae27e410a80c11486057c541420180c6017c4a241ff8186018c01a80fb06da07fc08b879f034600dc05580a304020fdc14281830252080c09e88870606095c2768241098e25641758878840303ec13f80fb018600d41b681ff022e13e40b684e909de0fbc26184cd0946120410084e3043e09e2100c3bb09e62b7c27b41ff80c6017c4d2894083e727b416589f683470a244d041298156028c543818281f7030c01a8063025225b407d89690346149c10080630eee22920d1c06300be243c06c806112c203c4586803700aa008c00a887d00e202d414781a3083a020c04281e305c60be44ae8a27030e103c1fe829f055e25d20d1c06310fa02d4030896101e22c342088a2712ba26045778a8b12ea0b2c4bf40fb806a018c09480c30156007c07d812f03fe00d4061812900c603ec09780f1161a01844b08a43081a10542308a2f042a075405f80a3002a023c0f1822304e62604030806312c22c340d1895d03e6258c537844a834702ac1948a2281f7018c02f890f01b203c4586806112c2290c206840f080610bc20d80bf006e015407d81a312fe0ffc4ba82a3054202140c4887d12c6179c4ae83f900ee1374177897c87ff018c0118015055e0b8c17b808510f9068e030806312c20754011801500420c7416588ed13022bbc159895d06fa061c0d181e303ca07744b1432b81b20caa1c3c4cf07ed0da606c84d48657135452142bb9486085450f412982520dba101c26504ce) (q (ReplayFast.packedGroup 6 0x6b205dc225042102de0be89fe815b0aac0d2838c8157008427e4099804214a204ac0a503c200ac093408f95220d12043c319156502160608a24808b0c74022403f807e0b02020c0530081020e05a84a6810301cc03a826080e305fc1b740698796019e54a83ee80cb02fc030c2bf07f501561ac836106be177a022c2c903e5010e15482a70c6901060f78389031a06aa01ec37b006100d61cd8aea804703a41264021808601040338035008a0084163803d07ea008a01ec03d006e0db402f80ad01460fdc21182f5121a24f443680bd0236056451d82e4807b017c29f877080470b1c01b836d0156018402f80230132025401e811b02b2252449e892501c62bbc13d8271125a247412081d5144500f604a805f0156018400f890d120e245448980c301c62bbc0ae88651212241447e81d5024e04bc1504023858e00dc1b6805f00c20154011890d120e245448980c301c60c3c432890900e202d40ea8215084a120c20d8403081a01ac5778905030e07ac14480f30341008e163806100be015405e811b007a008c032893d123e24fc436830f01c604fc4938901042a290c0398a1e80cb017c030805501860bb443b886710ea21c4071830f00ee0aec43440238146017c0118015156a0abc436403d823602f41f9803700be018409c82e502e629dc171844503c6104403582e905f200f40ea81d7122d00f6163805f004600541578926804301141b6805f0086019c01a87570fb61fb4032806907ee0204010803d0f550206187805f014600540618ab5027e1f9417182ef0fb20a343f480db02620d2c16a843f024100f602f8043008a019c1b687ed00ca0c3c3ed8035007a02dc09c87ef00be01843ef805501c61f8410a842508360a2404187dd03c60be2034c3f505ea08b2022c04300d2017c4ec8067008a020457787dc8103017c02180690082019c022853f13b200d445387e100c21f7c0e8850509c101a60338043008a017c020803501e200dc164894700d2244457c804300ce017c1648947008a14fc0208081114e24aa040c04300be019c164806115ea248a034c05f00c2248c29f8023002a2bbc48d81d3030e068c49580bf042a01a41c282b107520b8c17d839110e6070c20f82c080d302fc02f80611246074c05580a307ee0a140c18129025e0a84439404580be102c16382c91275010e0338043008a0b1c164806911ce057c04240698082019c02282c70592010c04089f100d201844d88035022e0cac45389ce81030db401a8045022e135c03382c70086036402080610102055c05e808513660cac04780fa810b00d4022811700ce036418781ff087613bc224813c8103018402a897912be25ec0af830f01c623ec4b34045808600d4020806701e2011408a8081063a0db43ac813307b61ff40c482db010a0ebc0fa838c810b0db4043408180c6017c0a180670086020441e82c51089020601a80670082010c02280bb022a051c06c8081061e057c08183f7010a0a140708129042a03f412b80710172292a040c067061e057c01a8045022a010c0a381030082015450880e101020b3407e40818282028c00a8093077607e410282a5075220ec40f88110722031c03a8080817704540a3814111720fdc18182850251021e08387ae808b13e4021803501b2019c2778045058a0c1c1ac883d02be06f2022c3ef0992123c2618a19059e13bc15184ed054e13cc1dc804307b605141c64043806a0a740218045022a13e41ca8045017a00d4020811502ae03645248435088a05d4139825a808b02ec021829d00ce00d40308045036a13e457784e107de13242478409059e0f240ea81d712b5011602080bb008600d41b68aef036e045c14e84e1142201140438506836f010405d8aef06da010c14e8061059e206c409848f099228441f7882903a214220dac0f1022e201c06180e30f5e1ff4083c0610ff6015457e815f061e0b3205dc043006a041c05d81170313211c1b6880a828b065427f413d86b20d9a083c035022a02ee2778023002a0acc02f8af315b622a2021c03500860454062815701b2292421a844502e604bc27d4081830e2032021c08100ce0b2429f8041006a010c3ea80bb0f820a7c17d817f025102ee29f8aef01760e141d740bb860e02ac051806107ee021414281830252099c09e87b30f6e095c3d887ad018e085412084db147d010e0118015055e0b2440580bb0086051205dc2c90f5e0bcc402829300ee01843fd853f1016229c3fe8215018e0c1c06c8055075e0e243fc818703a206241fe8107089a0702040c067006a0204020408594fe096a040c0bb007a0204164831d0a7e03640118015055e06d41b782e30156028c1788285030604bc09e808504ae10741208435097604440af87f6836b0c740118015055e23dc17f418991ee0c1c29f80d9100a01dc45287fd018e0854514815f1011051657787f882870f641a2402180e601c403a80ab003e00840a187ad0f6a07741338126828701cc03b80a3002a04fc55a82ef0fe904de1208aa682070184081881681c7028c54280e3075e08ac1f08a1282671d6429a880a81f7055c06c80fb086a11140b98175027209cc5428882811f055c05e80a3002a030c07d8435086e1114209817302ea289c0978273011e08bc3c68441131503ee0ff88ce810f074c4c740698a7e1e6a022c21900c2) (ReplayFast.packedGroup 6 0xa62037c0e900dd03ae0ea816b01d300140e0409f82be218202dc025003e03141fe80b101660934428805b01d2212c03980eb010e00b4430815d06822174186834b013d0ff61fe84238636216a1fec42310be093442883fd060a016c074884b00e6021c18c886110ba05741ff8a668847029c0128a7a87fb030442f87a9017a0e8e1b6884c85c30b8442e434186a20b82190c01f004a031405980c101620c5442f424d87fa093214cc3a307bd093601581c8810f021c015833e810f214410b885300560782011c3090046212c1a1885b0592021c42e834b0616126c2444087849a00b4011808682d7075419040c590c6031442d815387360eb2060c0c10f510316062816b109103160a9885f02ca21340628307001e1ea20a9c1530f5100d6187803510b5054e0b2816b02d221344248aab02a607fe21b810c82a7218c430842302d2059442680bd03fe216c01a884b00e60d04428805b02a6104c513884f053229b201ac30d006a217214cc34110a2085c10a842a83ff05a4425807302ca213405e886102d621245558423068221440a9830f03fe0a7c515843710aa085c2098853144e10944274035853200d2215c85310aa10960f789f4884705940b5884d02322122210c0bf0f51107605f8328849f1d9c1278856832306441cf81ca867f0cfc0e54341883a218a127c24f0681107e1a1885a883b02bc1ce83c2882b084c42a833f08290c961928852838f002400581c68833034c207885e882b034c42f840f0f52034c42f80cf109a1054428841d10b610640e5441d819e21343d480d310be02cc00744198f52034c42f80cf109a10540c88850882b01d410b81d3096a103e184886088170464203c1131091088e10981e51462088a063c0c70f5110161fc81cf067f0e74431400d801a070a063c3ff10aa031c0eb803900de10342428319061621720c9c27d10ad06463b3819303220cfa201c0c100dd0ffe16487a887fb093c42b43fb88de213a1fcc24b10ad06c603a81b087eb09041f3caa710950f6e0eb884e8793212c0ae8860876f099c0448150836b06d455281aa867f0cfc1ef4171817a05c21c0c04d07010ec6076812685b7182c0be8630858b0b24162883e83d30b6c29e835b0a6d079e0f481e711810e561de8a08815302a42818270866b0cd41a7438f871e0d741ac85c0871f170c065c3610de5024610780cb01210e2e3b2838b0f49020e2d68082870b0b2416583850f410e2e16487a0870f0f841d7431185de03341888326870b1e7402983808513061c10a81c2831b0634144438187c2134a1abc5e901ee16ba100c20103d9080e10c8202811f023c1ab4243833a038a0ddc1bb04850dee11085fc86830d0450e437987ea0532111c32903ae088a1b4c3b9071d0d9e3268615033e181219bc19903361aea194c039065102160ea8084865709940a6422388be088a194c1d700d5097e11a825e864b063c0e4424780b2016c123420386e6125424f820307010a26029828880cb0854032416182c2049a185c30b05260af2180c30108f90c8605f806e8607047452a430188e6295217dc0f91429090e11a824285f30b1c4f84203840606540ec820885eb067411340b9811a2a3a056c3bd015900fe05c803e837f016c0df42f380b228e20aac15508f50346165803b00d90216228841300d600140e1400f823202141648437021a003c00180d085db0894058417982f20bb41b742f181e6295a176c2ed0daa146c28c86db045a05a42c083590dc10bb61af86da82f31b8c0bc86c705d705b4573418183020b92174c23301e629620bcc17f0b7a146428d818105ca05e418c812b06a60d7437042e584da02c205dc1e1041d01fe04480ba80f301e403f8300859b0b34382835f0e0d0b6e1ac835f0a710b56132817f02a10b3e0b0812c829305940a441ed83b607b20a3c1470d5e0d6c35342cd86b20d6c38142c1897e1ffc45987ca857f0d7c30742af83ca09d2144c07f055d049609282888577076c12e416782ce03a408942b182d204b2157c29700610aae0918350854b18b411cc19914a508de11b823885430d041ef4239847200c214fc05b11f50a3e199823907bd01460288100851b05dc05880890d610a2619b8350850f0cd416e42858d1a0a0e1b98ad88503076416883b684f70dcc1d8426186be1b4a12bc3590d6d08fe0cf80e381c60f44113423d847a0d641ad8738847b1d0c1af873c845b0c9419180b0807b0f7c1bc803c844f0e0424a8282840b08141f7414587ca051210dc3e9040b280c55e41038462040a101c3730765080655e8459095107f62348abc83f70dd41f381bb072d07e616b835280d3088403441f7843e0f1a0fac32f07bd07ce2648499072d06f61bb838a8037006c01782ae83730f8456041b784620f9412141b5843609d2010c02109d506ae0cc823a834b066409f41a3833e067430241a1880e0faa0c4c52d15b9050610c814082fb067c0ce85f882e70d641af873a828f0d641af86a8828b08c4215414388f21302099c13313fd05060b68278827f08c411d413d86220b7209cc299062e0b72099c23108c9036e06d83ec8263286c1f74129804214c208bc0210a3d041e08e8260803b00b400e8100820703dc11e40fd863a0f1207dc37507c610aa071c46507dd038626283ee81b708fc26140d981f203dc2a440c3803a)))) (q (q (ReplayFast.packedGroup 6 0xe000800b10ba2134076885b000e21243d4803b10a2000c2068431145e0adc1c8800d0219002e18688608007213401d8851000e21243d48119001e009c06a885500160004076885b016601ac011800310b2283c1c881ff010900ee00583fb000e21243d48119001e215400580270166031401d822310a500ee005800101da216c07481ce8063003c42a87a9000a0f6a007c0010832009a005c0010482002c428840f000e212401387a910be0324069884d093a2152005c2410136001c424802701661ea4002884f081e217c06480d3109a215408c810f065100160c5833e80030004428800500130fe40038849004e02cc3d481cd08de213c0eb885510c6034c067839f10be2134007885a800b0004428800710921ea4002811910ae2134125820a800b0174000885100b2001c424802701661ea402b8a33000600e4179884f048211ba000c00710921ea401280090002213c0028413088e215c005827304fe21340ab8171096a04bc03980d680171ea4000884f030e009c0598009000a103451781c10482002c0e180071092010455381bf02b6212a005c007109200044278187001200142068a2f0382215c01380b30f52015c08c807b109a120c13f800a800b000442781870f5200e400480071092009c05980a700d6046442b884d0192033c088806f10aa216442d8109141a0e445768aad038d000600480071092009c05187a9004a000408c884d019200ec206811110b20014510803100ea01dc429818d10b900c60138007109202cc1988860800b0024013800710921ea40008119109a032401d840d02222164029800510ae09fc12940058f52044442c8027014602840128185000a00c4037829510b500ee3d480071092000442b8119109a09fc00480270166015c517800b013e120a005c0730016212c09b81c08003001c42480270166018413980010826018c223884d02ae05d2000c009004e02cc3d4806b00ba000401d406384fe215a030c009008200ec02ec00701dd00ee01d8855000e212414f87a88083001c424802701661ea40398097109604dc21c403b8012001c424802701661ea4067884d02ae10e442b824104fa00ec03983e68077001c4248027019e21340ab80b30f52015c41c4009800e212401380b30f52015c0ea81d310aa218c427885701a6033c13e885f109a04640ab80090906103401d8003145100260038849004e033c42681570f52046403983f5001100ee01380b30f520344036885905920e2402984d310b5008e3d4803b004e02cc3d48025018a044403580c900c1002601380d310be001c42480b30f5201d400488530216010421b885908260342008c1ef0451001e0138007019e2134069885f0f5221840ac802310ad001e20f8035000e1034242805d10aa093c42882150f52009c0ea8a2f004a217c06a8307057a00440e0824102c501763d482c9010d001e01280c50226215412788510482218410a87a903aa009c187805d02b2213406483ff00de03ac0038a8d08a9017601380b30f52015c01a885f059229ac000806e804f017442d834301de009c429807d00ba216c03180c5016201742114027806a217c063805d10b603040138851042a1ea40ea842100ae01d40d88427072210440888a4110b1044601d82cb080504261a180ef813e2122063c05d10b6018c062886106120c3442f8a3d10b901ee1208025018a0424203405d810e0ae4060802710a208543d481d50842031402e82c9060e01ec429807d0162017c424809f09b2031a03dc02710a21ea406081d505720174077809f10922a0403d83c881df009c4288075060e1ea416480c1042a075421080c780ae29aa013c027010f00d442f402790c60e740c8885b018203140e58087004d030642a8193045d01be164840280c3102c426405d90b6214410a805d01820c1418c885d10c201dc14983ff145a0094062815f10921ea4185848b091a288420b806100dd021e10c818b018e213a030c241022500d63d4808710aa218c42b836d01de21440ea8215109a108401280c50ece04441c8839b0732216c1d7803500c20b1c42c8389109e061c0e18a2f081a0ca408c840b109209241504035806a2182088c3ad10c503be1ce83f90399035e4e3884a810f0c543b380d3064e215c0698a8514fe0ef4115405b81a6293a02cc0750ade214a012c05b01ae009442580ef06890096088805b109201cc06b885b010e007c01280c50642016405880cf01a61ea4426885f02320c1c515405980b621240ad807301ae216c02c8087060a0c6418a842d10ba217c246824c8223016c424815b00e6035c42d8059010e21542108111085a12340ae8319062a217442f824d85260ffc15e415d80b6212442a88610842056c043807300b204442168449005a0dac1a3834b05c1044606b885b01db0c3c43040e9873e218a06bc0d70736218a06bc02d058603a4120805b1092021c06b8305062e0c4c430885d10be057c03b80c110ae28a410587a902322132074c05b1092021c06b80e9060a0c5c189886110ba217c0af807701821002074c7a901da2154074885f005a0b0c02d884901ae21840af8111086e057408c83a282bb10841c88087010a0e9442840ed81d2217c01280c5095503a643080c1005a0b0c1c8833300b6212404380d70ece057c184840100e6071c425885101da) (q (ReplayFast.packedGroup 6 0x82404f820c82170d8c1ad85e282130d841ac85ea8203029c0578182815309ac05480c6807700ec0a740ef81de183207ec12d065501260248b0881db04fc50a819501e203b2077c19f0bf503b60828141017903a6102800c81c3099c0704003800609c204dc015013629a404c4015802a15b201ec0150079037e00a82ec818f005417240b7802a0602059c015045902c600a82368157005414640a1802a2a6204dc01502ed026600a80b080b705bc13c403586a20a1c1a94031865e0262010c12b06a5003e00a807100b6007a004c035018e003c0108009013614cc018409b8e4a026c1b085da8137005429980ef0d9e026c336873306e6076c074409b9416026204bc27503b2086456a4009818e00841aa800900632b8c07a826b015500260638021006a00c437e8009065e0f343914009802a0d54171834707d2130c26684730902025c365826f045a002204bc23504be09140aa827701be04d4090843d06c900c606380350042003c1b08031002a0d541f183e5012e09bc116809b078215b41e785d88137005405b85d6812f09c42da832f055500c61b083e909921024018827102ca025c1e24031802a0fa4264840906aa09bc116836f02da00c406a8ae70b8d00c600a835504de08b41b783e90986128c018829d03120dfc397403187860b5c0fc82fd027604aa010c0210e4a003c38a852b014200d413586cb07ca0fa426184c90982128c204846d01360354390837f037600c2010c0c7014209ac1aa800f006a02cc1b0835f0d9200842e740a1801e03b438a8725013614ac1f784c30992102406a872101421c8a076c00f006a02cc1b0835f0b9e1bec34d823f0cce099c1f78ad115ce130c078816d08e60c0c0a5402187ca0fac264840901aa008438c400f81da003c38f852f06c203ac2ea40f5802a0f04172400f802a00d435080c701da1c7c29783610baa003c077c26f045a02de574856c801f1cb438086cd07ca08cc52c84b9034202dc078811d043e05b4007866a81db1c7c1af871681d70054571807106460b9201ac6eb0dda00d434540e9846a008a063c0c70e3e1c9434e82430c6d031e06383590e4e1cac394800b0d3e08cc0c4833b14b103861de808d041d035e2048203078d010e00a826d05ca0bb402140d5802a0f0407e856c818f0d6437440ab8b02059c56d4099855609c202fc25d07a20eca01dc2cf02a100861b88ae10986128c01d833906fd007e1328a36802b0264063805f003e005412c810106c200840bf80aa81a303dc52240c983a21d72063c26b00bd03161b982f480bf096c02f40c1855e27f205ec267011a0ef4108405f80be2c0c010405f82520bac08b402180be0b0401040b586e207ca022c045108e0be44fb4045808a0b1442140b386be1c6a051c605043e18ca050c4a3095e2b741738ad6813f012c0d640658592019204ec15902be245204dc36306be1742035c1e7000100de01b80bd023601aa04bc31d06dd021e18c82dc80fb047403e408582de261203fc2430c5901f6180827680f70d642f640778dca0d643734063816a2b12003c07700c6001c03d836100fa15f42c18575023e2954070847480fb05bc079807d06ba1d0a03ec27708fa11fc50c84c5153d01ee1b086b50ad605bc573400780c6099c00380118b520d642d3400784ce02ac03b8063000e17042f4854b0a02178c1198ad100220fb426184cd143211cc240823b04ba09dc13a819503b205b408a821906de091410383150b72033413780b0802314041f285b904de2b9c1ad816d00221772003c3590bda15342e1800b000e291203bc06304ce098c03ac07500ee0d8438385770dca03cc119811f142e295a03bc69306b21a4203ac5cb06b21722039c07306ae03d407986b480e7160c2a980f90ae1018e133806280df08cc0ce81fc80db19241b0859480cf16241b0861080c70cbc1f9858100c60d3c18c8a91068a0e841e14063865e16041ef806182d20ec202ec2d906690166132807e8093086418e83ca808705ec1454041955e0faa006c6bf001a0c741b786a30d660c7c355804102da1444289818115ce1a62020cae904ad00ee11a8452806b090c311403381e603dc2e440318062190455c8031054618ea018c0431571009e0a680490295009602b81d5042a28ca011c3b315860972007c2670295002e007800a802308b41b7400f87820f9400780110a2e145436b86c504da2b94130401184d609bc29285230e0e00442b683610b9500462918525045a0b32007c009063a003603383c480170f8c1f286df04d61c441e1831500130bac1b7400781ea03dc2d4400587760e32001c1690291000600182410016214400388490002009c237884f082a0c92001c003004e001401a80d4800b002c4288001000e2124013800910a61054002884e8013002c4288009000e21243d48003109a046401380b3004a063c006884b098e00cc01c884f03de069a006c9c7076e0772005c857000e21243d48003109a046401380b30016213c01c8001042a215413e821710a60024012822903e2095412084c7109605444e3400b8002085442a827d042e0044429400980021ea40048851042a085c0e9885510a6213c42b827d00210026000809d0011000e0008027019e21541098853042a10144284001804e00040058003081e0322005c00f10aa1ea40ea803110a1) (ReplayFast.packedGroup 6 0x1c2043c3c3063227ea02cc26502f60164044837902a2039c15840838036021c13680fd010601c2043c00500360efc50383d907ae0d3c09c831905ba0f0c01781c9075e0e9a041c0cd1546009c00c82b08037043c00d80050219013615483828037090c090400582820ddc041800507760474003801b0176013409780910412022411740838282021c0de814107de1324204808306ee0f840a9810301b207a406a410383ea0cbc09f4087823a0504081812313f60a5c043410387de050c16681350226040a0a1c3ef099210241aa80d4828304741e18a9306de0c640b689fb15ce0b3209fc2510689024e04980fc804f05fc1328026825f006c0f040fd82fe04bc07e411d84d6020e041801304ca2b3408e4103820619ba08ec17f06de27d400fc259003d020e08e801302420f9411883eb09862864041813f06c6043c0d58acf0cdd04fe041801307ca0fac2618a1907c216444c3813e81070f941f584c314320484118801305f60f841af810f0356261c2cc40638106018a09fc5a70b3606942dc4133833204ca051c13f0145011618d8044827f088409f408f865e0f0c18d8319011d04fe10e8664810b02141ae83610c8904ee05982fe81b3015406c412980d622fa091c3ef00ea04d4084c10906c20d7433a410b84de2a6c01041098b360d642ce410386b219c2076c74b01da1bd2048c091041101ee03d874306ba17a2016c02d056503b60ed867a80f70d8403d40dd82860faa06cc10b02461772062c0c506c60d6c2e140c58dde0d742df40c184de008418c82dd006a02e601681268163197c1ac865c802300441b0835d0d5d02162c983590b2101a6084874106ba179202ec05d0161019e09a865480b705942d1404987720e4c1b440478486187a009c01302f2004c023857b0ac60f941f484c108da130c50c80b90019011e1f283e9098628640098047001a154450a4047808e01241f283e9099a1204260846d098611cc50c8013001a04fc05c86030182189a023c013001a099c56683e507d2130c50c801302061d1402386488093004c1f283e90986286400681030e19011e0ce813e8027004c023857307de13342408559044201a418e827902da0dba023c047002601241f784cd0902296c1f784c9081207dc2fb40498c321a0c32d83ef0986286411c86c0808f0124023801307de1334240806700b605141f7405b87de130c50c805a80cf1684042860680b7162c17886168093011c00986830b6603cc56886c0808f013c0098049008e1a2402d86d880930fbc26484090986128c3108373044e2b740ca829d00921874141861a80b704ec361404787de130c25784a306e603141138add0d0e065414e835f0281004e023801300b60f941f484c90812130c07681630aad016e2a483610aed011e023801307ca0fa42648409098603b450c80d900cd011e00983e507d2130c50c804715960592023c5c90206168a009c01307ca0fa42648409008e016c02780ed02b1016e02383e507d2130c50c855d00b615940d2856881730f9409f81a103a206da023c3e507d21324204804701da016c02383e507d2132420484c308e628640ad810303ee17f2023c3e507d21324204849900b6011c05c81fb0a1a035434b40b980b6182c023c3e507d2130c50c8231008e06ac081866080b7013c009404787ca0fa42618a1902ad004e00980b902520f941f484cd0902130c50c80470292143c1108a1500b616aa05cc01301720f941f484c31432128c55e80dd09921024076806681730f941f484c309462af40098a19029a1a4456f800880270f941f484c90812126400980b909ea15840fd80d50b0d02e600980b907ca0fa426484090986286407681498c8e040c30940138172004c1f283e9028b132420480ed84420f1a009c0b907ca0fa42618473143203b41f283e9098612bc2518add157a13042368a190026055205cc04707ca0fa426184a315ba0a7455e819506e612bc50c81450172052a076c15d07ca0fa42668481098612bc50c80ed0292184a023c0470e1105961b0869082c7286406c854705f6157a06ccacb02061642019c0d9006615da0aec15902b6040c2fe88df0c49056e2fa88df0c1105662ad84710aa9055e316855d0206182a0aac2bf0c2103760ce80dd0abe2b2c2c8401381ba004a0a6c19d142a00cc2ae414b86e6052c21482850d1d052e31582830c5105160a286310cc6069434a4145957a02f60be82db03361942024c049017904ee07b8ad081bb27fc26083e5046204ea023c3e507d2130c50c857902061a52009c047153a0dcc1f28231142a065c0a2824705220374009832d069209ea0a4c21b06e606240ca829d0171050605c8684802b0d5400a4025817e009205cc0e1050202e2030c3dd00c20d4209dc37303120ce41ea403d86aa00f209bc13706c20d642dd41378dae0d742dc4135899210240fb412f82fe0b54073832a825315fc1b0854e802b0f0400a412386ba1cd2090c1210b4e0d7c2d2412186c20d8c353411f82e61cdc1ad8740821b047c08685e4823f0d841af85e0823b047436883630b7104761b0835f0b6d045e158812304e1045657180c6807b0cbc01e411386be0d6c33a404f84ce2b32025c04b009e0542087c10f0c7e0d8c2c8410f86c20d7c2c7410182020dba086c3630e6d024e00c8092804f009c049832a813f))) (q (ReplayFast.packedGroup 6 0x1c1ac850b0cf2007c06a8676803f0fbc26184af01f60d2456b401b898628640008135047200d41ac862e802f0004058813500ed004e1f78001000a004c1ac80650d25004e0338034800f0014003801304d22a840354013803606540008131004a051a003c0050002003c00380130036065456680cd023d004e003826f077a2a8400b8013016604041e1401387820ef4137800101ae02cc04582df0275003e0098005801e2b3c1358001001e00140748092800b000400280a7015e009c06c4005801e09b42818001000a02dc00f83ef0066130a00fc26501fa012c551836e801f003c038800f007a09b4564801e807b003c036804c801f09ac000800f00d100d638783ef0986286401a803d000a1a440ca8042807b017c384403580b6017c384808f006a0f84020870b06ee0a3c056852100ea017401e405f8d2201fc387405b8e1e198437283ef09862864152869080831c3c1f1870f00820dd4386404180f201041f784c314321a4431681d10087294c372403580261c3a019ca19071e042400882390109009652980c48047008c38781e30e96087c13a847d08e612bc37a80ed00bd008e35a826b0dba08c400087430dea078c2a1874b01da0aec011847706ea127c03e82d30782045439c400d801a0092018c00d038900ae006845a8043008439580090d3e002c374823307d6296426180f1143211cc11d8195000a02440774029814e02aa010c0210cd21bfc374869f046606d400140218d3e1cac37480210ba60d8438e4021846600240748005032a08ec23584cd00160faa00ec64b0dee039c3a74019800216141ac8582801b00641f784c3003a0084261801d0019008626184730102147200ec4af07690066000854506b2150200aca610421000e001863506b6005431c4003800600240748043018e1632001c0030b1a000406340038c7a18a4004808f014617ea000c0150006010c1aa8029002602e40b68ae7000200cc02d40018b0200a402180870026000c1aa8015017205b4573826f0782028406b80bb0042018400e834d024e02540dc802b003200041de8030800306bc000859706c21982014c0150006007404383c100860d54197835102d2026405980bb06de02840398035018609a40ef802b00322a840d7802900020d8433d4035802a0cbc043835506a205a405983c106de02841de80030086026405d80950063020c10640298b8a17342d785f30bde167c10f819f0401005604383c1006a000c0608043154d000e043804306aa049400a800307ba0d3c1a882ab022e02cc128813912ed000e00e808706aa005402189fb006200a41778002806327ec0438015003a0f041aa8035017a05a41f9809a803b03fc00e8043006100761aa826f019e02cc00e813d13f5033e043801501fd02ee06780d306dd02a63b280a58f420b1c3ce404386aa02ec05b80dd06de02ec05480a515c6010c01a40a9817602a206ec9fb06aa099405d826d013602a4571836f003a04f205dc0bb062a0dba05dc0af02fe0c64010401f84d60c5406f801e814704d41f74043808604aa049c109010a004409981368123099c046809101c101e61f180dd072d01ae0d480a3017601ac03c823f0126087c10e860a80f3028c05d806b00f206a4114825b13120884071865080f3038c2fa406b8176028c03c80f9043e0fbc26184a300d60dea05dc0bb01f308a412d83af1395028e05181a901d6024a031c1eb00c503960728050812f1dbc1fb4091829e0764083408f87c2099c53a407d8df2023c38986bd0122025c07c807d0e7e0d6c018874c812f025c2f8835d02161d3204bc08f0e261af4048810300fb01f40788a5708c62864523847d012e29c203ec08d04ce04140a7816d00f9040e39f835f0e91024604787130d02087c35e808f0e2609d423e847314e2076c3a9408f81222b3c08182d113f6023c3a441038ea21d243a9810309422b7c39841038ea612c413d40f98be20d843a440918d021af43a986f90466024423a84670356193a048c233057501ae0358adf012103be38e869f01f2174a05ac3e3016a2b82000c001025103ae1b380eb066e068c32c40eb8c9a0cdc33f40e984ca2a82073c21d033207b422b8238817702ec318821d0cc5035e1e0826f013101e603c82db0d2a066433140cd81c603a2048c09101dd031e1ae8638818705841a840bd853604f2016c019005902ee110821f0bfd02e6014836e812708a41d78990812306740cd865280d700340ce800d033e180a000c00100d607ac469408f86b21d3203cc37d017900a613780b2802f005c01482b300f1011e1d78796801f003c023806d959203aa007c00f032a038c0364089805e030a036c00f032a03a2013c027012604b2026c1a9001d011e009804d011e0ef403680890122011c1f282630171011e1b0804681230224026808f04c60ef4036809107ca02e61f580d7099102462d8823303fa06742c5408f8a060134044823f02122b8c07a808e81130134281811515d20042036c00d048601b2026c089009a1a141f2801b032a28141b9800c809b0d8c026808980360654071404d8b420f9400d8195009a169a041c00704d1019609a865680b307541838064808702e409e400f84d6006c021827d04da140c00740438106006c1328abf00b20f0412c804280b3006c1328083157e021c02c80c7062a) (q (ReplayFast.packedGroup 5 0x4e02780008023001c004835b002500360068010802f0d640044013802e003c00a80e70021000600080188017006c0094005800a002a00dc00500450066002807a802f00143394015800a1ab2009c0050cf5004600286f0801f00143214007800a000400383590e9500361ad80088017000400383590e8d002600080068007000c1ca4007800a08f40018007072a19f400e86b8800f001c0028018800f0084008807b000e002c17480ca800f16a42f6800b07da130c24b80090bc6036c52c8195000e0f4c19e829d054e01242f5400981e603dc2f1400780aa1cd41b185e2800700241f0800f001a0f84003801b00060ebc3d2400380060f841d78384801f0ebc3c7400787c2005c00983e1000e0ebc3c44007800e004c00a802500720e4400683e105121134517841b081a05ac00f83af0f4a003c08883810f3900961c88013001a1d6c3bd878300b21e041cd8784802b0054012875b03aa1dea012c1d701910056004875f0efa074c3c34007801a0f841d58006802700241f083f307e206cc00983ab15761d943c78025002a1e1410481d701d6180405a85fe802b00241f083f307e2062c00a402587c2078c0d480090f1e1e140f2878a803f00341f083af0715004e1d2800d073a0e2c001400f8f0a00243c783e107e60fc4108876b00d603ac02682e3007d0036001801300120f841f983f106da006c1d7878f0f0a1de40eb8039001e0294006801f083a00dc08c80970f2e297c3b9401f872200243c7840d145e0a241d28788801b0c4c3bc80090f1e0b0c15b83430f4e00bc3d18773013a072c1868119001a1e22007c0090f1e075c1f082ad05ee003c17180630ed5006e1f08017875e1d92009c0170025005604f81a88027000c1c380a900260e1c00483e107e60fc418987650f1e015c05f81a90112078c161839106861e9c3b9815f074a1e240ea801b061a1e8c188820d002a078200dc215006200ac120827304a9005e029800907c20fcc1f881a901122a5c15a82f70029004e1f08046801f0fcc1f887650ef2046c08c809701ca1dca004c0090a06003c009822501e9004e00483e103520014075827d0efd00261f083af0011003e1f083ab001209f43cb400984b61e5a003c7a50eca000c1c58a4105961e72001c0050d4a000c38d835b00021caa001c6ed001e176c004808f000e000a007c3610e49001e33680e70e6500160038005001e013c0048007000a013c000801304ce00b41568051011a00ea009c007000a013c1338ac7000209bc01480d707520f0c5498044800b004c1f78001000a005c00d801f001619d40688566803f00141f78013002e006c11984c90812) (ReplayFast.packedGroup 0 0x40028003002e002a002c011000e0024009800506b6003400a806f001d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15315 : (runProg 6 (evenMask 217) (s15315,get4 s15315 0) p15315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h68 h84 h90 h93 h107 h108 h112 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u112 (R u108 (R u107 Z2269 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2273 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2274 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2275 107) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u111 := (R u127 (R u112 (R u107 Z2433 107) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s15315 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6785 u68 68),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1118,Z3322,(R Z5068 u84 84)⟩,⟨⟨Z247,(R Z6982 u28 28),Z247,Z247⟩,(R u95 Z1640 95),Z3619,(R Z5305 u124 124)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z7180,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,(R Z1975 u110 110),(R Z4084 u106 106),(R Z5592 u100 100)⟩,⟨⟨(R u112 Z804 112),(R Z7472 u52 52),(R u112 Z804 112),(R u112 Z804 112)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z4864 u76 76) u106 106) u117 117),Z6374⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z6822 u68 68),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u56 Z1200 56),Z3380,(R Z5096 u84 84)⟩,⟨⟨(R u71 Z318 71),(R Z7050 u111 111),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1714,Z3763,(R (R Z5357 u90 90) u100 100)⟩,⟨⟨Z621,Z7220,Z621,Z621⟩,(R u56 Z2049 56),(R Z4432 u106 106),(R (R Z5667 u100 100) u106 106)⟩,⟨⟨Z885,(R Z7578 u28 28),Z885,Z885⟩,(R u119 Z2651 119),(R Z4937 u90 90),(R Z6646 u52 52)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6864 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1341,Z3469,(R Z5142 u84 84)⟩,⟨⟨(R u7 Z341 7),Z7084,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1791 u43 43),Z3858,(R Z5418 u93 93)⟩,⟨⟨Z689,Z7273,Z689,Z689⟩,(R u108 (R u107 Z2219 107) 108),(R (R Z4583 u106 106) u124 124),(R Z5762 u106 106)⟩,⟨⟨Z938,Z7668,Z938,Z938⟩,(R u127 (R u119 Z2868 119) 127),(R (R Z4969 u93 93) u106 106),(R (R Z6729 u52 52) u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6898 u111 111),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1472 u30 30) u61 61),Z3550,(R Z5237 u106 106)⟩,⟨⟨(R u1 Z401 1),(R Z7132 u28 28),(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1923 u117 117),(R (R Z3978 u76 76) u84 84),(R Z5484 u117 117)⟩,⟨⟨(R u71 Z733 71),Z7416,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u62 (R u46 Z2367 46) 62),(R (R Z4762 u76 76) u84 84),(R (R Z5990 u28 28) u68 68)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z7751 u28 28) u111 111),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,(R u126 (R u121 Z2996 121) 126),Z5006,(R Z6753 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6790 u68 68) u111 111),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1124,Z3335,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩,⟨⟨Z287,(R Z6994 u28 28),Z287,Z287⟩,Z1649,Z3647,(R Z5321 u90 90)⟩,⟨⟨Z499,Z7191,Z499,Z499⟩,(R u7 Z1986 7),(R (R Z4182 u84 84) u124 124),(R Z5611 u106 106)⟩,⟨⟨(R u1 Z823 1),(R Z7512 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2602,(R (R Z4905 u84 84) u90 90),(R Z6442 u52 52)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6834 u68 68),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R Z1230 u84 84) u87 87) u120 120),Z3386,(R (R Z5115 u84 84) u100 100)⟩,⟨⟨(R u71 Z324 71),(R Z7065 u111 111),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1729,Z3783,(R Z5365 u90 90)⟩,⟨⟨Z647,Z7241,Z647,Z647⟩,(R u57 Z2089 57),(R (R Z4474 u100 100) u106 106),(R (R Z5683 u100 100) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7590 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z4944 u90 90),(R Z6713 u68 68)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6884,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1370,Z3489,(R (R (R Z5153 u84 84) u106 106) u117 117)⟩,⟨⟨(R u71 Z362 71),Z7096,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1825,Z3862,(R Z5443 u100 100)⟩,⟨⟨(R Z700 u110 110),(R (R Z7290 u52 52) u111 111),(R Z700 u110 110),(R Z700 u110 110)⟩,(R u46 Z2300 46),(R Z4738 u76 76),(R (R Z5781 u106 106) u124 124)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z7692 u28 28),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R (R u56 (R (R Z2903 u52 52) u55 55) 56) u64 64),(R Z4981 u106 106),(R Z6737 u68 68)⟩⟩,⟨⟨⟨Z161,Z6906,Z161,Z161⟩,(R (R Z1547 u90 90) u93 93),Z3568,(R Z5250 u100 100)⟩,⟨⟨(R u65 Z424 65),Z7152,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1937,(R Z3998 u76 76),(R (R Z5524 u93 93) u100 100)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z7437,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,(R (R (R Z2426 u43 43) u48 48) u63 63),(R (R Z4786 u76 76) u90 90),Z6074⟩,⟨⟨Z1082,(R (R Z7761 u28 28) u52 52),Z1082,Z1082⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z5019 u106 106) u124 124),(R Z6758 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6798 u68 68),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1128,Z3353,(R (R (R Z5078 u84 84) u90 90) u106 106)⟩,⟨⟨Z295,Z7038,Z295,Z295⟩,(R u1 Z1668 1),Z3658,(R (R Z5342 u90 90) u106 106)⟩,⟨⟨(R Z519 u43 43),Z7197,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u71 Z2007 71),(R (R Z4298 u90 90) u117 117),Z5627⟩,⟨⟨(R u65 Z851 65),(R Z7520 u52 52),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2613,(R (R Z4911 u84 84) u106 106),(R Z6538 u28 28)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6843 u28 28) u68 68),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u57 Z1239 57),Z3422,(R Z5121 u84 84)⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z7071,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,(R Z1761 u100 100),Z3805,(R (R Z5376 u90 90) u106 106)⟩,⟨⟨Z653,(R Z7250 u28 28),Z653,Z653⟩,(R u121 (R u107 Z2123 107) 121),(R (R Z4506 u100 100) u124 124),(R (R Z5700 u100 100) u124 124)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7607,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z4952 u93 93),(R Z6717 u68 68)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6888,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u95 Z1379 95),Z3503,(R Z5195 u90 90)⟩,⟨⟨(R u71 Z369 71),(R Z7105 u52 52),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1871,Z3868,(R Z5454 u106 106)⟩,⟨⟨(R Z704 u110 110),Z7336,(R Z704 u110 110),(R Z704 u110 110)⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R Z4747 u76 76) u117 117),(R Z5855 u124 124)⟩,⟨⟨Z971,(R Z7709 u111 111),Z971,Z971⟩,(R u57 Z2946 57),(R (R Z4992 u100 100) u106 106),(R Z6742 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6911,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u95 (R (R Z1600 u87 87) u93 93) 95),Z3589,Z5260⟩,⟨⟨Z440,Z7158,Z440,Z440⟩,Z1956,(R Z4018 u76 76),(R (R Z5540 u93 93) u124 124)⟩,⟨⟨Z779,(R (R Z7450 u28 28) u111 111),Z779,Z779⟩,(R u57 Z2509 57),(R (R (R Z4797 u76 76) u90 90) u124 124),Z6202⟩,⟨⟨Z1104,(R Z7810 u52 52),Z1104,Z1104⟩,(R u126 Z3204 126),(R Z5049 u124 124),(R (R Z6769 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6811 u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,Z3372,(R Z5089 u84 84)⟩,⟨⟨(R u7 Z314 7),(R Z7043 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u65 Z1698 65),Z3742,(R (R Z5348 u90 90) u117 117)⟩,⟨⟨Z551,Z7208,Z551,Z551⟩,(R u119 (R u71 Z2019 71) 119),(R Z4354 u117 117),(R Z5658 u100 100)⟩,⟨⟨Z875,(R (R Z7529 u28 28) u52 52),Z875,Z875⟩,(R u119 Z2640 119),Z4926,Z6602⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6857 u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1277 121),Z3428,(R (R Z5130 u84 84) u100 100)⟩,⟨⟨(R u7 Z337 7),(R Z7079 u111 111),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1765,Z3830,(R (R Z5395 u90 90) u124 124)⟩,⟨⟨Z663,Z7265,Z663,Z663⟩,(R u46 Z2141 46),Z4524,(R (R Z5715 u106 106) u124 124)⟩,⟨⟨Z922,(R Z7616 u52 52),Z922,Z922⟩,(R u126 Z2815 126),(R Z4956 u106 106),(R (R Z6721 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6893,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z3534,(R (R Z5206 u90 90) u124 124)⟩,⟨⟨(R u1 Z389 1),Z7123,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1902,(R Z3903 u84 84),(R Z5467 u106 106)⟩,⟨⟨(R u7 Z714 7),Z7378,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u62 (R u46 Z2354 46) 62),(R (R Z4753 u76 76) u84 84),(R Z5970 u68 68)⟩,⟨⟨Z1023,(R Z7741 u28 28),Z1023,Z1023⟩,(R u121 Z2952 121),(R (R Z4998 u100 100) u117 117),(R Z6748 u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6925,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3613,(R (R Z5273 u106 106) u117 117)⟩,⟨⟨Z459,(R Z7165 u52 52),Z459,Z459⟩,Z1966,(R (R Z4042 u76 76) u124 124),(R (R Z5579 u93 93) u124 124)⟩,⟨⟨(R u112 Z794 112),(R Z7465 u111 111),(R u112 Z794 112),(R u112 Z794 112)⟩,(R u121 Z2547 121),(R Z4832 u76 76),(R Z6342 u52 52)⟩,⟨⟨Z1112,(R (R Z7830 u52 52) u111 111),Z1112,Z1112⟩,Z3317,(R Z5060 u84 84),(R Z6779 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6786 u68 68),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1119,Z3323,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z268,Z6984,Z268,Z268⟩,Z1643,Z3620,(R Z5314 u90 90)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z7181,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R Z1976 u110 110),Z4092,(R Z5598 u106 106)⟩,⟨⟨(R Z805 u76 76),(R Z7491 u28 28),(R Z805 u76 76),(R Z805 u76 76)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z4866 u76 76) u106 106) u124 124),Z6382⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z6829 u28 28) u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1203,Z3382,(R (R (R Z5103 u84 84) u93 93) u100 100)⟩,⟨⟨(R u71 Z319 71),(R Z7051 u52 52),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1723,Z3776,(R (R (R Z5359 u90 90) u100 100) u117 117)⟩,⟨⟨Z629,Z7222,Z629,Z629⟩,(R u112 Z2058 112),Z4438,(R (R (R Z5668 u100 100) u106 106) u117 117)⟩,⟨⟨Z887,Z7581,Z887,Z887⟩,Z2655,(R Z4939 u90 90),(R Z6666 u52 52)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6867 u52 52) u68 68),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1363 u28 28) u31 31),Z3470,(R (R Z5146 u84 84) u124 124)⟩,⟨⟨(R u7 Z342 7),Z7088,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1814 u100 100),Z3859,(R Z5425 u93 93)⟩,⟨⟨Z690,(R Z7275 u111 111),Z690,Z690⟩,(R u108 (R u107 Z2224 107) 108),(R (R Z4584 u106 106) u124 124),(R (R Z5766 u106 106) u124 124)⟩,⟨⟨Z940,(R Z7671 u52 52),Z940,Z940⟩,(R (R u119 (R (R Z2874 u87 87) u117 117) 119) u120 120),(R Z4971 u93 93),(R Z6731 u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6899 u52 52),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u126 Z1541 126),Z3563,Z5241⟩,⟨⟨(R u1 Z402 1),Z7145,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1924,(R Z3982 u76 76),(R (R Z5504 u117 117) u124 124)⟩,⟨⟨(R u71 Z736 71),Z7427,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u62 (R u46 Z2368 46) 62),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z6002 u68 68)⟩,⟨⟨Z1076,(R (R Z7752 u28 28) u52 52),Z1076,Z1076⟩,(R u57 Z3020 57),(R Z5013 u106 106),(R (R Z6754 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z6791 u52 52) u68 68),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1125,Z3339,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z289,(R Z6996 u28 28),Z289,Z289⟩,(R Z1658 u128 128),Z3649,(R (R (R Z5328 u90 90) u93 93) u100 100)⟩,⟨⟨Z514,(R Z7192 u28 28),Z514,Z514⟩,(R u7 Z1990 7),(R Z4216 u106 106),(R Z5612 u106 106)⟩,⟨⟨(R u65 Z840 65),Z7514,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2610,(R Z4906 u84 84),(R Z6486 u52 52)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z6840 u28 28) u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1231 u84 84) u87 87) u120 120),Z3388,(R Z5116 u84 84)⟩,⟨⟨(R u71 Z327 71),(R Z7066 u52 52),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1757,Z3784,(R (R Z5369 u90 90) u117 117)⟩,⟨⟨(R Z649 u93 93),Z7243,(R Z649 u93 93),(R Z649 u93 93)⟩,(R u57 Z2093 57),(R (R Z4476 u100 100) u106 106),(R (R Z5685 u100 100) u124 124)⟩,⟨⟨(R Z913 u84 84),(R Z7592 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z4946 u90 90),(R Z6714 u68 68)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6885,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u95 Z1372 95),Z3498,(R (R Z5170 u84 84) u124 124)⟩,⟨⟨(R u71 Z363 71),Z7100,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1831,Z3863,(R (R Z5444 u100 100) u106 106)⟩,⟨⟨(R Z701 u110 110),Z7300,(R Z701 u110 110),(R Z701 u110 110)⟩,Z2310,(R (R Z4741 u76 76) u106 106),(R (R (R Z5784 u106 106) u117 117) u124 124)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z7695 u28 28) u52 52),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z4983,(R (R Z6738 u28 28) u68 68)⟩⟩,⟨⟨⟨Z162,(R Z6907 u28 28),Z162,Z162⟩,(R u127 (R u95 Z1586 95) 127),Z3570,(R Z5252 u100 100)⟩,⟨⟨(R u65 Z428 65),Z7153,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u46 Z1939 46),(R (R Z4002 u76 76) u100 100),(R (R Z5526 u93 93) u100 100)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z7445 u28 28),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,(R (R Z2427 u43 43) u63 63),(R (R (R Z4789 u76 76) u90 90) u106 106),(R Z6094 u52 52)⟩,⟨⟨Z1088,Z7798,Z1088,Z1088⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5030,(R Z6759 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6801 u68 68),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1132 7),Z3355,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨Z296,Z7039,Z296,Z296⟩,(R u1 Z1672 1),Z3666,(R Z5344 u90 90)⟩,⟨⟨(R Z540 u76 76),(R Z7199 u111 111),(R Z540 u76 76),(R Z540 u76 76)⟩,(R u71 Z2010 71),(R (R Z4300 u90 90) u117 117),(R Z5645 u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z7523 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2629,(R Z4913 u84 84),(R Z6542 u28 28)⟩⟩,⟨⟨⟨Z35,(R (R (R Z6845 u28 28) u68 68) u111 111),Z35,Z35⟩,(R u57 Z1242 57),Z3424,(R (R Z5125 u84 84) u124 124)⟩,⟨⟨Z334,(R Z7072 u28 28),Z334,Z334⟩,(R (R Z1762 u100 100) u106 106),Z3806,(R (R (R Z5378 u90 90) u106 106) u117 117)⟩,⟨⟨Z654,(R Z7252 u28 28),Z654,Z654⟩,(R u121 (R u107 Z2125 107) 121),(R (R Z4508 u100 100) u124 124),(R (R (R Z5703 u100 100) u117 117) u124 124)⟩,⟨⟨Z917,(R Z7609 u111 111),Z917,Z917⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),Z4953,(R Z6718 u68 68)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6889,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),Z3505,(R (R Z5196 u90 90) u100 100)⟩,⟨⟨(R u71 Z370 71),Z7107,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1879,Z3875,Z5456⟩,⟨⟨Z705,(R Z7357 u28 28),Z705,Z705⟩,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R Z4749 u76 76) u124 124),(R (R Z5864 u117 117) u124 124)⟩,⟨⟨Z973,Z7713,Z973,Z973⟩,(R u57 Z2947 57),(R Z4994 u100 100),(R Z6743 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6912,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1606,Z3591,(R Z5266 u124 124)⟩,⟨⟨Z452,(R Z7160 u111 111),Z452,Z452⟩,Z1957,(R Z4026 u76 76),(R (R Z5543 u93 93) u106 106)⟩,⟨⟨(R Z780 u48 48),(R (R Z7451 u28 28) u52 52),(R Z780 u48 48),(R Z780 u48 48)⟩,(R u57 Z2512 57),(R Z4800 u76 76),(R Z6226 u52 52)⟩,⟨⟨Z1108,Z7818,Z1108,Z1108⟩,(R u126 Z3206 126),(R (R Z5052 u117 117) u124 124),(R Z6772 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6813 u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1193,Z3373,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R u7 Z315 7),Z7045,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u65 Z1704 65),Z3754,(R (R Z5352 u90 90) u100 100)⟩,⟨⟨Z557,Z7210,Z557,Z557⟩,(R u119 (R u71 Z2022 71) 119),(R Z4356 u117 117),(R (R Z5661 u100 100) u124 124)⟩,⟨⟨Z877,Z7539,Z877,Z877⟩,(R u119 Z2645 119),(R Z4927 u106 106),Z6610⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6858 u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z3430,(R (R Z5132 u84 84) u100 100)⟩,⟨⟨(R u7 Z338 7),(R Z7080 u52 52),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1771,Z3833,(R (R Z5406 u90 90) u124 124)⟩,⟨⟨Z680,Z7267,Z680,Z680⟩,(R u46 Z2154 46),Z4530,Z5726⟩,⟨⟨Z926,(R Z7625 u52 52),Z926,Z926⟩,(R u126 Z2816 126),Z4958,(R Z6723 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6894,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z3545,Z5209⟩,⟨⟨(R u1 Z392 1),(R Z7126 u52 52),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1919,Z3907,(R (R Z5469 u106 106) u117 117)⟩,⟨⟨(R u7 Z716 7),Z7398,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u62 (R u46 Z2356 46) 62),(R (R (R Z4754 u76 76) u84 84) u93 93),(R Z5974 u68 68)⟩,⟨⟨Z1032,(R Z7743 u28 28),Z1032,Z1032⟩,(R u121 Z2961 121),(R (R Z5000 u100 100) u124 124),(R Z6749 u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6936 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u95 Z1633 95),Z3614,(R (R Z5275 u106 106) u124 124)⟩,⟨⟨Z462,(R (R Z7170 u52 52) u111 111),Z462,Z462⟩,Z1969,(R Z4058 u90 90),(R Z5587 u100 100)⟩,⟨⟨Z798,(R Z7466 u52 52),Z798,Z798⟩,(R u121 Z2548 121),(R (R Z4834 u76 76) u117 117),Z6350⟩,⟨⟨Z1114,(R Z7834 u111 111),Z1114,Z1114⟩,Z3318,(R (R Z5061 u84 84) u100 100),(R Z6780 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6787 u68 68),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1121,Z3326,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨Z269,Z6985,Z269,Z269⟩,Z1644,Z3642,(R Z5316 u90 90)⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z7188,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,Z1977,(R (R Z4126 u84 84) u90 90),Z5600⟩,⟨⟨Z811,Z7494,Z811,Z811⟩,Z2598,(R (R Z4881 u76 76) u124 124),(R Z6394 u52 52)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z6831 u68 68),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1222,Z3384,(R (R (R Z5105 u84 84) u93 93) u106 106)⟩,⟨⟨(R u71 Z320 71),(R Z7058 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1724,Z3778,(R (R (R Z5361 u90 90) u100 100) u124 124)⟩,⟨⟨Z632,(R Z7224 u111 111),Z632,Z632⟩,(R u112 Z2071 112),Z4440,(R (R (R Z5670 u100 100) u106 106) u124 124)⟩,⟨⟨Z909,Z7583,Z909,Z909⟩,(R u119 Z2658 119),(R Z4941 u90 90),(R Z6682 u52 52)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6875 u68 68) u111 111),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1364 u28 28) u31 31),Z3471,(R (R Z5149 u84 84) u106 106)⟩,⟨⟨(R u7 Z343 7),Z7090,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1819,Z3860,Z5435⟩,⟨⟨Z692,(R Z7276 u52 52),Z692,Z692⟩,(R (R (R u107 Z2241 107) u111 111) u123 123),(R Z4643 u124 124),(R (R Z5775 u106 106) u117 117)⟩,⟨⟨Z942,(R Z7689 u28 28),Z942,Z942⟩,(R (R u56 (R (R (R Z2899 u52 52) u54 54) u55 55) 56) u64 64),(R (R Z4977 u93 93) u124 124),(R Z6733 u68 68)⟩⟩,⟨⟨⟨Z156,Z6902,Z156,Z156⟩,(R u126 Z1542 126),Z3564,(R Z5245 u124 124)⟩,⟨⟨(R u65 Z415 65),Z7147,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1928,(R (R Z3986 u76 76) u90 90),(R (R Z5511 u93 93) u106 106)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z7434 u28 28),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,(R (R u46 Z2370 46) u48 48),(R Z4771 u76 76),(R (R Z6022 u52 52) u68 68)⟩,⟨⟨Z1077,(R Z7754 u28 28),Z1077,Z1077⟩,(R u57 Z3022 57),(R Z5015 u106 106),(R Z6756 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6794 u68 68),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1126,Z3351,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩,⟨⟨Z293,Z7009,Z293,Z293⟩,(R u1 Z1663 1),Z3651,(R (R Z5340 u90 90) u100 100)⟩,⟨⟨(R Z515 u43 43),Z7194,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u7 Z1992 7),(R Z4264 u90 90),(R (R Z5613 u106 106) u117 117)⟩,⟨⟨(R u65 Z843 65),Z7515,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2611,(R (R Z4909 u84 84) u100 100),Z6502⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6841 u28 28) u68 68),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1232 u87 87) u120 120),Z3390,(R (R Z5117 u84 84) u106 106)⟩,⟨⟨(R u71 Z329 71),Z7068,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1759 u100 100) u106 106),Z3789,(R (R Z5371 u90 90) u124 124)⟩,⟨⟨(R Z651 u93 93),(R Z7245 u111 111),(R Z651 u93 93),(R Z651 u93 93)⟩,(R Z2105 u43 43),(R Z4490 u100 100),(R (R Z5696 u100 100) u124 124)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z7595 u28 28) u52 52),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R Z4948 u90 90) u117 117),(R Z6715 u68 68)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6886,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u95 Z1373 95),Z3500,(R (R Z5181 u84 84) u124 124)⟩,⟨⟨(R u71 Z364 71),Z7102,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1839 u44 44) u52 52),Z3864,(R Z5448 u100 100)⟩,⟨⟨(R Z702 u110 110),Z7313,(R Z702 u110 110),(R Z702 u110 110)⟩,Z2339,(R Z4743 u76 76),(R Z5830 u124 124)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z7705,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,(R u57 Z2939 57),(R Z4989 u124 124),(R Z6740 u68 68)⟩⟩,⟨⟨⟨Z163,Z6909,Z163,Z163⟩,(R u127 (R u95 Z1589 95) 127),Z3572,(R (R Z5256 u100 100) u124 124)⟩,⟨⟨(R u65 Z430 65),(R Z7155 u111 111),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1951,(R Z4006 u76 76),(R (R (R Z5530 u93 93) u100 100) u124 124)⟩,⟨⟨Z758,(R Z7446 u28 28),Z758,Z758⟩,(R u112 (R u108 Z2498 108) 112),(R (R Z4793 u76 76) u90 90),Z6142⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7801 u52 52),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5034 u124 124),(R (R Z6761 u68 68) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6808 u28 28) u68 68),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1135 7),Z3357,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨⟨(R u7 Z304 7),Z7040,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u65 Z1689 65),Z3703,(R Z5346 u90 90)⟩,⟨⟨Z547,(R Z7200 u52 52),Z547,Z547⟩,(R u119 (R u71 Z2013 71) 119),Z4338,(R (R Z5653 u100 100) u106 106)⟩,⟨⟨Z864,(R Z7524 u28 28),Z864,Z864⟩,Z2633,(R (R Z4917 u84 84) u117 117),(R Z6550 u28 28)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1248 57),Z3425,(R (R Z5127 u84 84) u100 100)⟩,⟨⟨(R u7 Z335 7),Z7074,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1763 u106 106),Z3823,(R (R (R Z5380 u90 90) u106 106) u124 124)⟩,⟨⟨(R u46 Z656 46),(R (R Z7254 u28 28) u111 111),(R u46 Z656 46),(R u46 Z656 46)⟩,(R u121 Z2126 121),(R Z4514 u106 106),(R Z5709 u106 106)⟩,⟨⟨Z918,Z7613,Z918,Z918⟩,(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z4954 u100 100),(R Z6719 u68 68)⟩⟩,⟨⟨⟨Z88,Z6890,Z88,Z88⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),Z3506,(R (R Z5198 u90 90) u106 106)⟩,⟨⟨(R Z386 u68 68),Z7121,(R Z386 u68 68),(R Z386 u68 68)⟩,Z1893,Z3881,(R Z5460 u117 117)⟩,⟨⟨(R u7 Z707 7),Z7370,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z2346 u110 110) u125 125),(R (R Z4751 u76 76) u84 84),(R Z5958 u68 68)⟩,⟨⟨Z976,(R Z7715 u111 111),Z976,Z976⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4996 u100 100),(R (R Z6745 u68 68) u111 111)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6914 u111 111),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3593,(R Z5269 u106 106)⟩,⟨⟨Z453,(R Z7161 u52 52),Z453,Z453⟩,Z1962,(R Z4028 u76 76),(R (R (R Z5549 u93 93) u106 106) u124 124)⟩,⟨⟨(R Z783 u48 48),Z7461,(R Z783 u48 48),(R Z783 u48 48)⟩,(R u57 Z2518 57),(R (R (R Z4816 u76 76) u93 93) u106 106),Z6266⟩,⟨⟨Z1109,(R Z7820 u111 111),Z1109,Z1109⟩,(R u126 Z3208 126),(R (R Z5057 u84 84) u90 90),(R Z6773 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6819 u28 28) u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u56 Z1195 56),Z3375,(R Z5091 u84 84)⟩,⟨⟨(R u7 Z316 7),Z7046,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1712,Z3756,(R (R (R Z5353 u90 90) u100 100) u106 106)⟩,⟨⟨Z599,(R Z7212 u111 111),Z599,Z599⟩,Z2030,(R (R Z4407 u93 93) u117 117),(R (R Z5664 u100 100) u106 106)⟩,⟨⟨Z879,Z7547,Z879,Z879⟩,(R u119 Z2646 119),Z4929,(R Z6622 u52 52)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6860 u68 68) u111 111),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z3441,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨⟨(R u7 Z339 7),Z7082,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1787 u43 43),Z3835,(R (R Z5410 u90 90) u124 124)⟩,⟨⟨Z681,(R Z7269 u111 111),Z681,Z681⟩,(R (R Z2160 u44 44) u58 58),(R Z4560 u106 106),(R Z5730 u124 124)⟩,⟨⟨Z932,(R (R Z7650 u28 28) u52 52),Z932,Z932⟩,(R u126 Z2818 126),(R Z4962 u117 117),(R Z6724 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),Z3546,(R (R Z5225 u93 93) u106 106)⟩,⟨⟨(R u1 Z396 1),(R Z7130 u28 28),(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1920 u117 117),Z3931,(R (R Z5471 u106 106) u124 124)⟩,⟨⟨(R u7 Z720 7),Z7404,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u62 (R u46 Z2358 46) 62),(R (R Z4755 u76 76) u84 84),(R Z5978 u68 68)⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R (R Z7746 u28 28) u52 52),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,(R u121 Z2963 121),(R Z5002 u106 106),(R Z6750 u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6939,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u95 Z1637 95),Z3615,(R Z5290 u124 124)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z7173,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R Z1972 u110 110),(R Z4074 u100 100),(R (R Z5588 u100 100) u106 106)⟩,⟨⟨(R u112 Z799 112),Z7468,(R u112 Z799 112),(R u112 Z799 112)⟩,Z2560,(R (R Z4860 u76 76) u106 106),Z6358⟩,⟨Z1115,Z3319,(R (R Z5063 u84 84) u106 106),(R Z6782 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6788 u68 68),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1123,Z3333,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨Z270,Z6987,Z270,Z270⟩,Z1646,Z3645,(R (R Z5317 u90 90) u106 106)⟩,⟨⟨Z496,Z7189,Z496,Z496⟩,(R u7 Z1984 7),(R (R Z4150 u84 84) u106 106),(R Z5609 u106 106)⟩,⟨⟨(R u1 Z814 1),Z7496,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2599,(R Z4889 u76 76),Z6406⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6832 u68 68),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1229 u84 84) u87 87),Z3385,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩,⟨⟨(R u71 Z322 71),Z7061,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1726,Z3780,(R (R Z5363 u90 90) u106 106)⟩,⟨⟨(R Z646 u93 93),Z7240,(R Z646 u93 93),(R Z646 u93 93)⟩,(R (R Z2079 u100 100) u120 120),(R Z4470 u100 100),(R Z5681 u100 100)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7589 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2663 u123 123),(R (R Z4942 u90 90) u106 106),(R (R Z6702 u52 52) u111 111)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6876 u52 52) u68 68),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1365 u28 28),Z3472,(R (R Z5151 u84 84) u106 106)⟩,⟨⟨(R u7 Z344 7),(R Z7092 u111 111),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1822,Z3861,(R Z5439 u117 117)⟩,⟨⟨Z695,(R Z7285 u52 52),Z695,Z695⟩,Z2295,(R (R Z4733 u76 76) u84 84),(R (R Z5777 u106 106) u124 124)⟩,⟨⟨Z943,(R Z7690 u28 28),Z943,Z943⟩,(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64),(R Z4979 u100 100),(R Z6735 u68 68)⟩⟩,⟨⟨⟨Z159,Z6904,Z159,Z159⟩,(R u126 Z1546 126),Z3566,(R Z5247 u100 100)⟩,⟨⟨(R u65 Z418 65),(R Z7149 u111 111),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u46 Z1929 46),(R (R Z3994 u76 76) u93 93),(R Z5513 u93 93)⟩,⟨⟨(R u71 Z742 71),Z7436,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z2423 u43 43) u48 48),(R Z4776 u76 76),Z6030⟩,⟨⟨Z1079,(R (R Z7757 u28 28) u52 52),Z1079,Z1079⟩,(R u57 Z3033 57),(R (R Z5017 u106 106) u117 117),(R Z6757 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6796 u28 28) u68 68),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1127,Z3352,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨Z294,(R Z7020 u52 52),Z294,Z294⟩,(R u1 Z1666 1),Z3656,(R Z5341 u90 90)⟩,⟨⟨(R Z518 u43 43),Z7195,(R Z518 u43 43),(R Z518 u43 43)⟩,(R u7 Z1995 7),(R (R Z4274 u90 90) u106 106),(R (R Z5615 u106 106) u124 124)⟩,⟨⟨(R u65 Z849 65),Z7517,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2612,(R Z4910 u84 84),(R Z6526 u52 52)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6842 u28 28) u68 68),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1233 u84 84) u87 87) u120 120),Z3413,(R Z5119 u84 84)⟩,⟨⟨(R u71 Z331 71),Z7069,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1760 u100 100) u106 106),Z3803,(R (R Z5374 u90 90) u106 106)⟩,⟨⟨Z652,(R Z7249 u28 28),Z652,Z652⟩,(R u121 (R u107 Z2121 107) 121),(R Z4492 u100 100),(R (R Z5698 u100 100) u117 117)⟩,⟨⟨(R Z915 u90 90),Z7605,(R Z915 u90 90),(R Z915 u90 90)⟩,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R Z4950 u90 90) u124 124),(R Z6716 u68 68)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6887,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1375,Z3501,(R (R Z5185 u84 84) u124 124)⟩,⟨⟨(R u71 Z368 71),(R Z7104 u111 111),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1844 u44 44) u52 52),Z3866,(R (R Z5452 u100 100) u124 124)⟩,⟨⟨(R Z703 u110 110),Z7325,(R Z703 u110 110),(R Z703 u110 110)⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z4745 u76 76),(R (R Z5833 u117 117) u124 124)⟩,⟨⟨(R Z969 u87 87),Z7707,(R Z969 u87 87),(R Z969 u87 87)⟩,(R u57 Z2941 57),(R Z4991 u100 100),(R Z6741 u68 68)⟩⟩,⟨⟨⟨Z164,Z6910,Z164,Z164⟩,(R u127 (R u95 Z1598 95) 127),Z3579,(R Z5258 u106 106)⟩,⟨⟨(R u65 Z431 65),(R Z7156 u52 52),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1954,(R (R Z4010 u76 76) u106 106),(R Z5534 u93 93)⟩,⟨⟨Z770,(R Z7448 u28 28),Z770,Z770⟩,(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z6162 u52 52)⟩,⟨⟨Z1103,(R Z7809 u111 111),Z1103,Z1103⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z5045 u124 124),(R (R Z6762 u52 52) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6810 u68 68),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u7 Z1141 7),Z3359,(R (R Z5088 u84 84) u93 93)⟩,⟨⟨(R u7 Z308 7),Z7042,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u65 Z1692 65),Z3708,(R Z5347 u90 90)⟩,⟨⟨Z548,Z7202,Z548,Z548⟩,(R u71 Z2016 71),Z4340,(R Z5657 u100 100)⟩,⟨⟨Z873,(R Z7526 u28 28),Z873,Z873⟩,(R (R Z2635 u52 52) u55 55),Z4924,(R (R Z6562 u28 28) u52 52)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6856 u68 68),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1276 121),Z3427,(R (R (R Z5128 u84 84) u100 100) u106 106)⟩,⟨⟨(R u7 Z336 7),Z7075,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1764 u100 100) u106 106),Z3829,(R (R Z5393 u90 90) u117 117)⟩,⟨⟨Z657,(R (R Z7255 u28 28) u52 52),Z657,Z657⟩,(R u121 Z2128 121),(R Z4516 u106 106),(R Z5711 u106 106)⟩,⟨⟨Z919,(R Z7615 u111 111),Z919,Z919⟩,(R (R Z2744 u54 54) u61 61),Z4955,(R Z6720 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6891 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1443 u76 76) u90 90) u124 124),Z3531,(R Z5200 u90 90)⟩,⟨⟨Z387,Z7122,Z387,Z387⟩,Z1899,(R Z3895 u76 76),(R Z5465 u106 106)⟩,⟨⟨(R u7 Z710 7),Z7377,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z2347 u111 111) u125 125),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z5962 u68 68)⟩,⟨⟨Z982,(R Z7716 u52 52),Z982,Z982⟩,(R u121 Z2951 121),(R Z4997 u100 100),(R (R Z6746 u52 52) u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6915 u52 52),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3594,(R Z5272 u106 106)⟩,⟨⟨Z456,(R Z7164 u111 111),Z456,Z456⟩,Z1963,(R (R Z4034 u76 76) u117 117),(R (R Z5564 u93 93) u124 124)⟩,⟨⟨(R u112 Z788 112),Z7463,(R u112 Z788 112),(R u112 Z788 112)⟩,(R u121 Z2535 121),(R (R Z4828 u76 76) u106 106),Z6322⟩,⟨⟨Z1110,(R Z7825 u52 52),Z1110,Z1110⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z5058 u84 84),(R (R Z6776 u68 68) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6821 u68 68),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u56 Z1197 56),Z3378,(R (R Z5092 u84 84) u106 106)⟩,⟨⟨(R u7 Z317 7),Z7048,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1713,Z3757,(R (R Z5355 u90 90) u100 100)⟩,⟨⟨Z609,Z7219,Z609,Z609⟩,(R u56 Z2042 56),(R Z4422 u100 100),(R (R Z5666 u100 100) u106 106)⟩,⟨⟨Z882,(R Z7550 u52 52),Z882,Z882⟩,Z2649,(R Z4935 u124 124),Z6634⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6861 u52 52) u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z3446,(R (R Z5138 u84 84) u106 106)⟩,⟨⟨(R u7 Z340 7),Z7083,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1788,Z3854,(R (R (R Z5413 u90 90) u117 117) u124 124)⟩,⟨⟨Z686,(R Z7270 u52 52),Z686,Z686⟩,(R u108 (R u107 Z2217 107) 108),(R Z4566 u106 106),(R Z5745 u124 124)⟩,⟨⟨Z935,Z7660,Z935,Z935⟩,(R (R Z2821 u117 117) u120 120),(R Z4968 u93 93),(R Z6726 u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6896,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),Z3547,(R Z5227 u93 93)⟩,⟨⟨(R u1 Z398 1),(R Z7131 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1921 u117 117),(R Z3974 u76 76),Z5483⟩,⟨⟨(R u7 Z723 7),Z7415,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u62 (R u46 Z2365 46) 62),(R (R (R Z4758 u76 76) u84 84) u106 106),(R Z5986 u68 68)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z7749 u28 28),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),Z5004,(R Z6751 u68 68)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6964,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u95 Z1638 95),Z3616,(R Z5301 u124 124)⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z7178 u28 28),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,(R Z1974 u110 110),(R Z4082 u106 106),(R Z5590 u100 100)⟩,⟨⟨(R u112 Z800 112),Z7469,(R u112 Z800 112),(R u112 Z800 112)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4862 u76 76) u106 106),(R Z6362 u28 28)⟩,⟨Z1116,Z3321,(R Z5067 u84 84),(R (R Z6783 u28 28) u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15315 ok15315)
