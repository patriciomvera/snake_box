import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s24121 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109963377180726) (lf 90117) (lf 90117)) (node (lf 95119232770189) (lf 1026937271729553492) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843401) (lf 999887084514967574) (lf 1843401) (lf 1843401)) (lf 3547567)) (node (node (lf 1663115) (lf 837764092583575592) (lf 1663115) (lf 1663115)) (node (lf 136352328261784) (lf 16443179056) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101304993) (lf 828755800930730020) (lf 15101304993) (lf 15101304993)) (lf 3187075)) (node (node (lf 18143619768329) (lf 954857687458938924) (lf 18143619768329) (lf 18143619768329)) (node (lf 13356277955) (lf 90165322481672) (lf 13356277955) (lf 13356277955)) (lf 958517) (lf 3489988619)) (node (node (lf 11476983971) (lf 9150449851752004452406) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140421) (lf 828753600296828940) (lf 51132727140421) (lf 51132727140421)) (lf 3178773) (lf 83566373699608))) (node (node (node (lf 1204359) (lf 12483084346) (lf 1204359) (lf 1204359)) (node (lf 11215908654132681343016) (lf 16442064904) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 104576584825608357357895706) (lf 12348686358) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3342667)) (node (node (lf 647199) (lf 918834384642424872) (lf 647199) (lf 647199)) (node (lf 102816351084699) (lf 76969035268104) (lf 102816351084699) (lf 102816351084699)) (node (lf 13134604257418382180388) (lf 891813892429758502) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 9060024331)) (node (node (lf 981886983751221386) (lf 1008908577555300404) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97926090784102505085681668) (lf 107764488110088) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 206716307161204) (lf 100059182432267)) (node (node (lf 125905692565637) (lf 7527172404258653405242) (lf 125905692565637) (lf 125905692565637)) (node (lf 120960037978252) (lf 81369229344788) (lf 120960037978252) (lf 120960037978252)) (lf 3178785) (lf 864774699795087384))) (node (node (node (lf 4630618117) (lf 125357748158536) (lf 4630618117) (lf 4630618117)) (node (lf 837769598262853778) (lf 134701314785302) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869901) (lf 828753601236353050) (lf 6241869901) (lf 6241869901)) (lf 3490139)) (node (node (lf 3422740499) (lf 1117009263874179112) (lf 3422740499) (lf 3422740499)) (node (lf 69823350956087) (lf 909808493555515400) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859755) (lf 107764488110128) (lf 1859755) (lf 1859755)) (lf 327691)) (node (node (lf 14966579355) (lf 981896874993221684) (lf 14966579355) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 122052099571720) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1720444884832141406) (lf 918836583665713163)) (node (node (lf 11208507526) (lf 8412616123096857378880) (lf 11208507526) (lf 11208507526)) (node (lf 5704933443) (lf 828753600833699860) (lf 5704933443) (lf 5704933443)) (lf 3195179) (lf 14630469672))) (node (node (node (lf 1630343) (lf 14228111444) (lf 1630343) (lf 1630343)) (node (lf 135802102669479) (lf 1103489671851704356) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701855) (lf 87966299324448) (lf 69825498701855) (lf 69825498701855)) (lf 3424615)) (node (node (lf 83572884127876) (lf 94564845518892) (lf 83572884127876) (lf 83572884127876)) (node (lf 175926223028272) (lf 891797393312530440) (lf 175926223028272) (lf 175926223028272)) (node (lf 679987) (lf 108863999836230) (lf 679987) (lf 679987)) (lf 14227767307)) (node (node (lf 864779649745617040) (lf 123153758814260) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13490512069) (lf 765688905285681164) (lf 13490512069) (lf 13490512069)) (lf 3227913) (lf 10200875032)) (node (node (lf 12550774955) (lf 8043699260418551283784) (lf 12550774955) (lf 12550774955)) (node (lf 102762974726246480931749908) (lf 855765298430066708) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3522869) (lf 136350985551916)))) (node (node (node (node (lf 155659) (lf 123157516910646) (lf 155659) (lf 155659)) (node (lf 95119165653132) (lf 9150612004428334268512) (lf 95119165653132) (lf 95119165653132)) (node (lf 1646745) (lf 891802890870751254) (lf 1646745) (lf 1646745)) (lf 3342661)) (node (node (lf 9887797121270128132100) (lf 1026915279751708712) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11585104751532957909018) (lf 134703462531120) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876195) (lf 90165322580004) (lf 1876195) (lf 1876195)) (lf 3416479)) (node (node (lf 10805780629) (lf 1026915281496997932) (lf 10805780629) (lf 10805780629)) (node (lf 13624729795) (lf 891803990382395400) (lf 13624729795) (lf 13624729795)) (lf 2023543) (lf 112155286634507)) (node (node (lf 15235113123) (lf 954863183406465078) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939109294114947140) (lf 828755799320117260) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3211543) (lf 8412490000317058220056))) (node (node (node (lf 1335435) (lf 112163071557696) (lf 1335435) (lf 1335435)) (node (lf 1369129474381414440) (lf 134703328296968) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 121510733439179) (lf 909834881834975254) (lf 121510733439179) (lf 121510733439179)) (lf 3178833)) (node (node (lf 1302673) (lf 864793387331960872) (lf 1302673) (lf 1302673)) (node (lf 846779546229620890) (lf 76971182751752) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15369543845) (lf 7231979452087373643814) (lf 15369543845) (lf 15369543845)) (lf 10201653272)) (node (node (lf 4228128799) (lf 900825483422728244) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 122058139484168) (lf 117111747289283) (lf 117111747289283)) (lf 2039993) (lf 119852807651339)) (node (node (lf 125355399856260) (lf 8043699252721969889338) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 693635711844433940) (lf 5302214727) (lf 5302214727)) (lf 3178789) (lf 900803496814116888))) (node (node (node (lf 10000375941) (lf 116561923440716) (lf 10000375941) (lf 10000375941)) (node (lf 11363716796102272647188) (lf 134700509560858) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305051) (lf 909811792090628122) (lf 15101305051) (lf 15101305051)) (lf 3342687)) (node (node (lf 14161191059) (lf 1026943867054456872) (lf 14161191059) (lf 14161191059)) (node (lf 96114251522628260181950494) (lf 90162369576968) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7315693645) (lf 891820483057057840) (lf 7315693645) (lf 7315693645)) (lf 1105972)) (node (node (lf 53330676293663) (lf 112158642372660) (lf 53330676293663) (lf 53330676293663)) (node (lf 56629748359235) (lf 6051198665889813790732) (lf 56629748359235) (lf 56629748359235)) (lf 3162371) (lf 900825487650652224)) (node (node (lf 26940786663461) (lf 8265060184905422045248) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698586323) (lf 828755799856988180) (lf 14698586323) (lf 14698586323)) (lf 3440941) (lf 1032232))) (node (node (node (lf 9740061028098481635332) (lf 14630764634) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9076653869361651925158) (lf 90168208523300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321375) (lf 909828290536620064) (lf 15101321375) (lf 15101321375)) (lf 3359091)) (node (node (lf 116558232961156) (lf 7379535393577343860780) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691421857) (lf 738678302235164680) (lf 106115691421857) (lf 106115691421857)) (node (lf 2007251) (lf 999906875724660804) (lf 2007251) (lf 2007251)) (lf 15033171975)) (node (node (lf 8265006124671624741008) (lf 8456552500) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1663051) (lf 909804095509020684) (lf 1663051) (lf 1663051)) (lf 3178765) (lf 102264782405656)) (node (node (lf 26941055131685) (lf 9150593976835685220424) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832804037) (lf 7453376399873705295892) (lf 14832804037) (lf 14832804037)) (lf 3522871) (lf 12885426228)))) (node (node (node (node (lf 548883) (lf 12214845494) (lf 548883) (lf 548883)) (node (lf 3288719403) (lf 134700106678280) (lf 3288719403) (lf 3288719403)) (node (lf 15101141145) (lf 91264834125846) (lf 15101141145) (lf 15101141145)) (lf 3260743)) (node (node (lf 112711552835717) (lf 112155286732840) (lf 112711552835717) (lf 112711552835717)) (node (lf 105016045559979) (lf 134703463465030) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859747) (lf 101166076264484) (lf 1859747) (lf 1859747)) (lf 3539325)) (node (node (lf 1269787) (lf 918834384642424884) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 101166478606344) (lf 15235375299) (lf 15235375299)) (lf 8523800679) (lf 123154362794024)) (node (node (lf 55528894275619) (lf 1008906380545622070) (lf 55528894275619) (lf 55528894275619)) (node (lf 121509793849541) (lf 76971183046668) (lf 121509793849541) (lf 121509793849541)) (lf 3326231) (lf 6863008534118911098904))) (node (node (node (lf 7158066364012550996100) (lf 125357211287616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557187619) (lf 1103463281961631756) (lf 3557187619) (lf 3557187619)) (node (lf 999920078253867210) (lf 111056043720726) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375445)) (node (node (lf 10805715085) (lf 954868679756480552) (lf 10805715085) (lf 10805715085)) (node (lf 12953559213) (lf 720657306387382280) (lf 12953559213) (lf 12953559213)) (node (lf 1612353544697692230) (lf 7453376409769309945894) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 918817895927611416)) (node (node (lf 6375596059) (lf 1026926274868150324) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 999903577189629960) (lf 112713432342661) (lf 112713432342661)) (lf 1007725) (lf 8456142859)) (node (node (lf 56627600613411) (lf 8265123232001670463546) (lf 56627600613411) (lf 56627600613411)) (node (lf 53331750412361) (lf 720657309608706068) (lf 53331750412361) (lf 53331750412361)) (lf 3227943) (lf 11543085096))) (node (node (node (lf 13221666949) (lf 13691043916) (lf 13221666949) (lf 13221666949)) (node (lf 65425170161687) (lf 134700912214048) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305037) (lf 7305649331493499338784) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 1220629) (lf 136347898544168) (lf 1220629) (lf 1220629)) (node (lf 105015911309471) (lf 107756703105032) (lf 105015911309471) (lf 105015911309471)) (node (lf 974947) (lf 999907975236206640) (lf 974947) (lf 974947)) (lf 12885426187)) (node (node (lf 10625756967207516225560) (lf 1117009263874179124) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 109964519030918) (lf 828743704692031500) (lf 109964519030918) (lf 109964519030918)) (lf 3318163) (lf 1026937269984591883)) (node (node (lf 1333091880732508196) (lf 954868680964603968) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1728707) (lf 891794094777827348) (lf 1728707) (lf 1728707)) (lf 3211569) (lf 105564659515436))) (node (node (node (lf 1138699) (lf 15033417824) (lf 1138699) (lf 1138699)) (node (lf 106115288719513) (lf 1103486373450989606) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332690051105) (lf 7305793446681575456800) (lf 53332690051105) (lf 53332690051105)) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 7822284272944942678060) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115624304800) (lf 882793492458504200) (lf 106115624304800) (lf 106115624304800)) (node (lf 2023603) (lf 999910174259544138) (lf 2023603) (lf 2023603)) (lf 15301927012)) (node (node (lf 2885984291) (lf 7822257256844736544822) (lf 2885984291) (lf 2885984291)) (node (lf 13758980291) (lf 7453178237092054122508) (lf 13758980291) (lf 13758980291)) (lf 3293453) (lf 116558433779736)) (node (node (lf 26941055082509) (lf 9150539935839179931724) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827015) (lf 999880487445594132) (lf 1827015) (lf 1827015)) (lf 3522875) (lf 14630469684)))) (node (node (node (node (lf 1138821) (lf 116560715481146) (lf 1138821) (lf 1138821)) (node (lf 4228243499) (lf 134700912082952) (lf 4228243499) (lf 4228243499)) (node (lf 52232909905947) (lf 5369102358) (lf 52232909905947) (lf 52232909905947)) (lf 3490121)) (node (node (lf 918828891648401546) (lf 136347495333928) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103916399583387) (lf 720652908340805640) (lf 103916399583387) (lf 103916399583387)) (node (lf 13134604257418382426180) (lf 891803990382477350) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3441023)) (node (node (lf 120409073868947) (lf 100064014286900) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412161093) (lf 107756703318024) (lf 46734412161093) (lf 46734412161093)) (lf 16712130743) (lf 918828887084204043)) (node (node (lf 55528894341157) (lf 7379562422871689527354) (lf 55528894341157) (lf 55528894341157)) (node (lf 120960038027460) (lf 101164465651724) (lf 120960038027460) (lf 120960038027460)) (lf 3195163) (lf 7084387477402337886232))) (node (node (node (lf 2483101701) (lf 112163608428616) (lf 2483101701) (lf 2483101701)) (node (lf 12282388643) (lf 1103486372243030036) (lf 12282388643) (lf 12282388643)) (node (lf 999919527894007962) (lf 7453205266386399789082) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490133)) (node (node (lf 1812111379) (lf 1026932871938015272) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244527) (lf 101165002031112) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876169) (lf 101166478917674) (lf 1876169) (lf 1876169)) (lf 1026904286984699928)) (node (node (lf 10805829787) (lf 1026930672914726964) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 909835981346619400) (lf 125908377182341) (lf 125908377182341)) (lf 2007261) (lf 981884780365135883)) (node (node (lf 56628540137507) (lf 9150611983537613340730) (lf 56628540137507) (lf 56628540137507)) (node (lf 1513262256791076940) (lf 828752501322055700) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 3408169) (lf 12885426216))) (node (node (node (lf 188423) (lf 123159530176596) (lf 188423) (lf 188423)) (node (lf 105015777091763) (lf 1103475378200330276) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690034767) (lf 747685504442744864) (lf 53332690034767) (lf 53332690034767)) (lf 3457381)) (node (node (lf 46732801122309) (lf 918828887084269612) (lf 46732801122309) (lf 46732801122309)) (node (lf 105565935550622) (lf 720660604922314760) (lf 105565935550622) (lf 105565935550622)) (node (lf 1007699) (lf 891820490707484740) (lf 1007699) (lf 1007699)) (lf 13691314252)) (node (node (lf 106113677861009) (lf 119853613269044) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535120453641) (lf 7453151215494289850380) (lf 44535120453641) (lf 44535120453641)) (lf 3547567) (lf 123154362843232)) (node (node (lf 90067113590792198824411146) (lf 9150611986836148224064) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 891813891221798932) (lf 1744981) (lf 1744981)) (lf 3391797) (lf 119858310889516))) (node (node (node (lf 614411) (lf 16643981414) (lf 614411) (lf 614411)) (node (lf 136352328261814) (lf 1103492970520854566) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457250336) (lf 909815091028377632) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3449251)) (node (node (lf 10256632915856606773254) (lf 7822338316140471222316) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4765294659) (lf 999887084514967560) (lf 4765294659) (lf 4765294659)) (lf 1108019663920054450) (lf 16643981323)) (node (node (lf 11208532131) (lf 7379562420672666271798) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 720652911562194956) (lf 1679437) (lf 1679437)) (lf 3244303) (lf 10201382936)) (node (node (lf 11068532859376786292772) (lf 112158642585676) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1843413) (lf 84667764260886) (lf 1843413) (lf 1843413)) (lf 3408193) (lf 16643981364))))) (node (node (node (node (node (lf 155653) (lf 112162400469046) (lf 155653) (lf 155653)) (node (lf 103915460059277) (lf 1117009264277127252) (lf 103915460059277) (lf 103915460059277)) (node (lf 2040033) (lf 765702099425329174) (lf 2040033) (lf 2040033)) (lf 3178821)) (node (node (lf 1155085) (lf 918828887084204072) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 12349038640) (lf 1531963) (lf 1531963)) (node (lf 123709958095008) (lf 7453250307880231714852) (lf 123709958095008) (lf 123709958095008)) (lf 3219847)) (node (node (lf 18143619751945) (lf 981879285223211052) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624713411) (lf 999889283538255880) (lf 13624713411) (lf 13624713411)) (lf 2040053) (lf 100059182333963)) (node (node (lf 12013854883) (lf 9150485880549023481910) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162629) (lf 7231871351402665394188) (lf 59928820162629) (lf 59928820162629)) (lf 3195157) (lf 900803493189976088))) (node (node (node (lf 1335431) (lf 136351925076026) (lf 1335431) (lf 1335431)) (node (lf 1369121227842879528) (lf 16443179016) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 104576584816600607743361050) (lf 122058139484182) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3391821)) (node (node (lf 9961593105864873558022) (lf 1008906378532012072) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 855787295844221098) (lf 101164465094664) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15369789637) (lf 909828290939273254) (lf 15369789637) (lf 15369789637)) (lf 100064618266635)) (node (node (lf 1302559) (lf 1026922976333217844) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 108863999754248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 206716307161204) (lf 102258474123275)) (node (node (lf 94569074278532) (lf 8412616119798322495546) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 999880487445118996) (lf 5436465227) (lf 5436465227)) (lf 3211553) (lf 8265042148516679974936))) (node (node (node (lf 2483200005) (lf 13422608456) (lf 2483200005) (lf 2483200005)) (node (lf 29140480991253) (lf 16442064918) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321749) (lf 765696602269892634) (lf 6510321749) (lf 6510321749)) (lf 3162463)) (node (node (lf 5570224147) (lf 116556688949288) (lf 5570224147) (lf 5570224147)) (node (lf 69823350956079) (lf 81369229328392) (lf 69823350956079) (lf 69823350956079)) (node (lf 1663147) (lf 108863999754288) (lf 1663147) (lf 1663147)) (lf 1138728)) (node (node (lf 14966841503) (lf 1008918473160097844) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 666609712141336588) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1720444884832141374) (lf 954865381221548043)) (node (node (lf 100066766635142) (lf 9150485886046581620800) (lf 100066766635142) (lf 100066766635142)) (node (lf 6107586627) (lf 7305658332095684329492) (lf 6107586627) (lf 6107586627)) (lf 3260715) (lf 15033172008))) (node (node (node (lf 40133852209157) (lf 123159932829786) (lf 40133852209157) (lf 40133852209157)) (node (lf 105015642841255) (lf 1103490771363348516) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451407) (lf 855785095008075808) (lf 69825364451407) (lf 69825364451407)) (lf 3457383)) (node (node (lf 954846693886673028) (lf 1116987273641361452) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926223028256) (lf 909811792090447880) (lf 175926223028256) (lf 175926223028256)) (node (lf 111830139851395718072385586) (lf 999907981276201030) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 14228217940)) (node (node (lf 1008894837821472912) (lf 1117018059967332404) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512069) (lf 76969035350028) (lf 13490512069) (lf 13490512069)) (lf 3260681) (lf 94568200896536)) (node (node (lf 12550758563) (lf 8265060189303468556360) (lf 12550758563) (lf 12550758563)) (node (lf 12544308438262509764628) (lf 7305793440084505690132) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3359031) (lf 11543756844)))) (node (node (node (node (lf 286731) (lf 125356540198966) (lf 286731) (lf 286731)) (node (lf 103365704237196) (lf 1117015860944093280) (lf 103365704237196) (lf 103365704237196)) (node (lf 2039961) (lf 90165322481686) (lf 2039961) (lf 2039961)) (lf 3162439)) (node (node (lf 95117487743109) (lf 1116987273641295912) (lf 95117487743109) (lf 95117487743109)) (node (lf 11585104751532957843482) (lf 134703730999344) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369789635) (lf 855785095276511268) (lf 15369789635) (lf 15369789635)) (lf 3441021)) (node (node (lf 12416393365) (lf 837769590141796404) (lf 12416393365) (lf 12416393365)) (node (lf 14161600707) (lf 91264834125832) (lf 14161600707) (lf 14161600707)) (lf 8523817079) (lf 116557292929064)) (node (node (lf 8338730055520019054755) (lf 9150539923744552026166) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344237589254090412032012) (lf 7305676342096147333132) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3227927) (lf 774702707247513624))) (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 134703462531080) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 107757508788246) (lf 121510733373595) (lf 121510733373595)) (lf 3211601)) (node (node (lf 1302667) (lf 918836583665713192) (lf 1302667) (lf 1302667)) (node (lf 855786745484361882) (lf 999876089398525960) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1099004218327990436) (lf 7305766428382346068006) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 10200743947)) (node (node (lf 6375612447) (lf 918839882200645684) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 882809985133166600) (lf 125907840311491) (lf 125907840311491)) (lf 1040507) (lf 125351036878859)) (node (node (lf 1026915284114751620) (lf 9150503897146556252218) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 6051252713483388846100) (lf 6375989323) (lf 6375989323)) (lf 3195173) (lf 9150503878454858579992))) (node (node (node (lf 11074117765) (lf 119860458373196) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460461588500) (lf 1103472079396962336) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832853205) (lf 891813891624452122) (lf 14832853205) (lf 14832853205)) (lf 3408225)) (node (node (lf 12013756563) (lf 1117015860944044072) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405495) (lf 91262015422472) (lf 106115691405495) (lf 106115691405495)) (node (lf 7315693613) (lf 909834881834975280) (lf 7315693613) (lf 7315693613)) (lf 425995)) (node (node (lf 53330676293657) (lf 981901273039798324) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630151028807) (lf 6124985642184786214924) (lf 56630151028807) (lf 56630151028807)) (lf 3195139) (lf 918844280247222279)) (node (node (lf 22542605918217) (lf 9150503900445091135552) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916739) (lf 7305676346494193844244) (lf 14295916739) (lf 14295916739)) (lf 3457325) (lf 11543150636))) (node (node (node (lf 9740205143286557491204) (lf 125359358771296) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1107986675685277862) (lf 134701314867238) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14967070879) (lf 101165807829024) (lf 14967070879) (lf 14967070879)) (lf 3391859)) (node (node (lf 116558434312324) (lf 7527109346167288709164) (lf 116558434312324) (lf 116558434312324)) (node (lf 106115691389089) (lf 747685501624123400) (lf 106115691389089) (lf 106115691389089)) (node (lf 2007219) (lf 909835981749305414) (lf 2007219) (lf 2007219)) (lf 15033491552)) (node (node (lf 1008911880453030032) (lf 136347898544180) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99739700883462732043010058) (lf 76971182833676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3195149) (lf 105563317338136)) (node (node (lf 26941055131661) (lf 109959619330120) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295802005) (lf 891794095449096212) (lf 14295802005) (lf 14295802005)) (lf 3359035) (lf 13422362676)))) (node (node (node (node (lf 548899) (lf 105565599039546) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 16441851912) (lf 3288719399) (lf 3288719399)) (node (lf 16711950489) (lf 93461709930518) (lf 16711950489) (lf 16711950489)) (lf 3293511)) (node (node (lf 774698310208405636) (lf 119852807651368) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105016045559963) (lf 1103490773510832196) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 828755801064947750) (lf 1876069) (lf 1876069)) (lf 3359103)) (node (node (lf 10404224882845061103626) (lf 981884780365135924) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8338874188302428700867) (lf 909820588183601160) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8523800631) (lf 136348502523944)) (node (node (lf 29140078370853) (lf 1026920779055136822) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713566560397) (lf 882806691430170636) (lf 112713566560397) (lf 112713566560397)) (lf 3490073) (lf 7084369463003828371480))) (node (node (node (lf 1089541) (lf 12885737536) (lf 1089541) (lf 1089541)) (node (lf 3557187603) (lf 1103492968776024076) (lf 3557187603) (lf 3557187603)) (node (lf 999920078253867162) (lf 6272613645666841002010) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391829)) (node (node (lf 10738606220) (lf 105561572507688) (lf 10738606220) (lf 10738606220)) (node (lf 105565801365676) (lf 738671705165299720) (lf 105565801365676) (lf 105565801365676)) (node (lf 1612353544697692198) (lf 891803991053746214) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 954846692946640920)) (node (node (lf 4228112407) (lf 105559961894964) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 909834881834975240) (lf 125908377247941) (lf 125908377247941)) (lf 1007709) (lf 837769590141796363)) (node (node (lf 30239724216359) (lf 981886981804605498) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750395977) (lf 6125057704176870785044) (lf 53331750395977) (lf 53331750395977)) (lf 3309863) (lf 426024))) (node (node (node (lf 13221798021) (lf 136353133035596) (lf 13221798021) (lf 13221798021)) (node (lf 11437512784544503578662) (lf 101165808132128) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804045) (lf 738678305187987488) (lf 14832804045) (lf 14832804045)) (lf 3375461)) (node (node (lf 29138736029715) (lf 819749693805723692) (lf 29138736029715) (lf 29138736029715)) (node (lf 864796144299327646) (lf 108856348950536) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 974931) (lf 882809992917844030) (lf 974931) (lf 974931)) (lf 12886040640)) (node (node (lf 106113677910169) (lf 116556688949300) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 7010429357724455305228) (lf 1646665) (lf 1646665)) (lf 3326211) (lf 116557293076564)) (node (node (lf 1333088032240467976) (lf 954868682575216704) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1728659) (lf 81369229557780) (lf 1728659) (lf 1728659)) (lf 3244337) (lf 109962706092076))) (node (node (node (lf 106507) (lf 15301656676) (lf 106507) (lf 106507)) (node (lf 136902151184567) (lf 1103489671985922086) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332689952801) (lf 882793493264105504) (lf 53332689952801) (lf 53332689952801)) (lf 3375481)) (node (node (lf 10256524826167014998022) (lf 864785694911365164) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115624272032) (lf 891800691847462920) (lf 106115624272032) (lf 106115624272032)) (lf 1859795) (lf 15301640203)) (node (node (lf 6644080675) (lf 8264979114614571089974) (lf 6644080675) (lf 6644080675)) (node (lf 14698520779) (lf 6272613637970259607564) (lf 14698520779) (lf 14698520779)) (lf 3326221) (lf 119856968712216)) (node (node (lf 59926672416805) (lf 8412697194487219961932) (lf 59926672416805) (lf 59926672416805)) (node (lf 2023647) (lf 765696601867108374) (lf 2023647) (lf 2023647)) (lf 3309887) (lf 15033172020)))) (node (node (node (node (lf 1204357) (lf 119859250413626) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 87969184874504) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 104465953177622) (lf 52232909840411) (lf 52232909840411)) (lf 3162443)) (node (node (lf 918828891447050372) (lf 8456142888) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015911276715) (lf 738667307118723080) (lf 105015911276715) (lf 105015911276715)) (node (lf 13134604257418382426148) (lf 91264834207782) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3506559)) (node (node (lf 837756402512576650) (lf 900822184887795764) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55530505183301) (lf 108856349163528) (lf 55530505183301) (lf 55530505183301)) (lf 2023607) (lf 954857684640038923)) (node (node (lf 55528894275589) (lf 8265006138411358617658) (lf 55528894275589) (lf 55528894275589)) (node (lf 112713499443340) (lf 882782498147827724) (lf 112713499443340) (lf 112713499443340)) (lf 3244315) (lf 7379535382582227583000))) (node (node (node (lf 4630585349) (lf 116561655005256) (lf 4630585349) (lf 4630585349)) (node (lf 12282388627) (lf 81371712847892) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 8191075029336124031002) (lf 1810525) (lf 1810525)) (lf 3539285)) (node (node (lf 3422724115) (lf 1117004865827602472) (lf 3422724115) (lf 3422724115)) (node (lf 35738356244511) (lf 855765297221763080) (lf 35738356244511) (lf 35738356244511)) (node (lf 2040009) (lf 7453376411968333201450) (lf 2040009) (lf 2040009)) (lf 83571944243224)) (node (node (lf 12819112095) (lf 1117002666804314164) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172896167502018) (lf 108857020432392) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2007229) (lf 1008906381149601846)) (node (node (lf 56628540203047) (lf 1026922978078392378) (lf 56628540203047) (lf 56628540203047)) (node (lf 1513262256791076936) (lf 7305649324896429572116) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 3457321) (lf 13422362664))) (node (node (node (lf 319495) (lf 125358553464916) (lf 319495) (lf 319495)) (node (lf 101717107957927) (lf 134701180649508) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701915) (lf 7453250305681208459296) (lf 69825498701915) (lf 69825498701915)) (lf 3506533)) (node (node (lf 10182981044251920580612) (lf 954857684640104492) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015844192414) (lf 765696601867108360) (lf 105015844192414) (lf 105015844192414)) (node (lf 1007667) (lf 909834889216999492) (lf 1007667) (lf 1007667)) (lf 13690830859)) (node (node (lf 123705863905425) (lf 1026943867054456884) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535120437257) (lf 666609716033650700) (lf 44535120437257) (lf 44535120437257)) (lf 3383707) (lf 1117015861950873696)) (node (node (lf 10994466657705893576714) (lf 1026926276613275712) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 51132995624981) (lf 101165002522644) (lf 51132995624981) (lf 51132995624981)) (lf 3424565) (lf 123156845821996))) (node (node (node (lf 1155211) (lf 1032294) (lf 1155211) (lf 1155211)) (node (lf 1116998273120780440) (lf 134701315129382) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1585320401323032608) (lf 828753601907441700) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3473785)) (node (node (lf 1253401) (lf 9150503889449974857772) (lf 1253401) (lf 1253401)) (node (lf 5033730115) (lf 765702099425329160) (lf 5033730115) (lf 5033730115)) (lf 991349) (lf 1032199)) (node (node (lf 11476967587) (lf 7822284278442500816950) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 6272631652368769122316) (lf 44535388921925) (lf 44535388921925)) (lf 3260687) (lf 136349643374616)) (node (node (lf 11068532857727317475340) (lf 1117004866230616140) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1745097) (lf 101165807435798) (lf 1745097) (lf 1745097)) (lf 3440961) (lf 1032244))))) (node (node (node (node (node (lf 286725) (lf 116560447045686) (lf 286725) (lf 286725)) (node (lf 103915460010125) (lf 119855223980122) (lf 103915460010125) (lf 103915460010125)) (node (lf 1843353) (lf 90163174998038) (lf 1843353) (lf 1843353)) (lf 3195205)) (node (node (lf 1206988890263601156) (lf 954857684640038952) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 34638576050203) (lf 134702925594672) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 101166076002340) (lf 1859683) (lf 1859683)) (lf 3375485)) (node (node (lf 1261025489527685128) (lf 8412724198492798189612) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 14161584323) (lf 101166210138120) (lf 14161584323) (lf 14161584323)) (lf 2007269) (lf 102258474024971)) (node (node (lf 15235080355) (lf 900819989488533558) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 7305658327697637818380) (lf 44535388872717) (lf 44535388872717)) (lf 3227925) (lf 1026904284635398168))) (node (node (node (lf 1597575) (lf 12483280954) (lf 1597575) (lf 1597575)) (node (lf 1369129474381430828) (lf 12349038600) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 122610379350219) (lf 891817184522125334) (lf 122610379350219) (lf 122610379350219)) (lf 3457357)) (node (node (lf 1187979) (lf 100062403674152) (lf 1187979) (lf 1187979)) (node (lf 855787295844221082) (lf 882782497342062600) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789605) (lf 101166210482214) (lf 15369789605) (lf 15369789605)) (lf 112159246352395)) (node (node (lf 2214846491) (lf 1116994970222805044) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115943859833552900) (lf 111063023042568) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 25233924212) (lf 109960223064116)) (node (node (lf 125355869642914) (lf 900822188511789114) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 7305604288900155785236) (lf 5436465223) (lf 5436465223)) (lf 3244321) (lf 900803495203504152))) (node (node (node (lf 4630683653) (lf 136352864600136) (lf 4630683653) (lf 4630683653)) (node (lf 1387172460461703204) (lf 134703328296982) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321741) (lf 828755800259641370) (lf 6510321741) (lf 6510321741)) (lf 3277151)) (node (node (lf 10403094675) (lf 1117012562409111592) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705591) (lf 999880487445102600) (lf 69823216705591) (lf 69823216705591)) (node (lf 15235375275) (lf 12348686384) (lf 15235375275) (lf 15235375275)) (lf 11543830572)) (node (node (lf 999903581619609754) (lf 112157031759924) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8412670172896167501956) (lf 5682263784414951669772) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 14093884496544902398014) (lf 981886979388424203)) (node (node (lf 12215181446) (lf 900825487046672448) (lf 12215181446) (lf 12215181446)) (node (lf 6107586579) (lf 747678907372978196) (lf 6107586579) (lf 6107586579)) (lf 3309867) (lf 15301640232))) (node (node (node (lf 40134925950981) (lf 125358956118106) (lf 40134925950981) (lf 40134925950981)) (node (lf 135802505322663) (lf 1103492970386636836) (lf 135802505322663) (lf 135802505322663)) (node (lf 12913153249393756454942) (lf 882806692772347936) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3285391)) (node (node (lf 116558434312338) (lf 94566456131628) (lf 116558434312338) (lf 116558434312338)) (node (lf 175926222913568) (lf 84667764260872) (lf 175926222913568) (lf 175926222913568)) (node (lf 2023669) (lf 111063023091786) (lf 2023669) (lf 2023669)) (lf 14630469639)) (node (node (lf 1008911880453079192) (lf 125352782102580) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1646791) (lf 882782497342144524) (lf 1646791) (lf 1646791)) (lf 3293449) (lf 10200973336)) (node (node (lf 837764100167843978) (lf 9150503904843137646664) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916741) (lf 7453367392674450538516) (lf 14295916741) (lf 14295916741)) (lf 3408183) (lf 12214255668)))) (node (node (node (node (lf 548875) (lf 12214648886) (lf 548875) (lf 548875)) (node (lf 846771849111306380) (lf 1117015861346893920) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101239497) (lf 101166210138134) (lf 15101239497) (lf 15101239497)) (lf 3211591)) (node (node (lf 112709673787525) (lf 94566456066088) (lf 112709673787525) (lf 112709673787525)) (node (lf 11585104749883086422042) (lf 16442327088) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789603) (lf 882806693040783396) (lf 15369789603) (lf 15369789603)) (lf 3473789)) (node (node (lf 12416458905) (lf 864791188308672564) (lf 12416458905) (lf 12416458905)) (node (lf 15235342531) (lf 999890383049900040) (lf 15235342531) (lf 15235342531)) (lf 8121147495) (lf 116553870016523)) (node (node (lf 1351717) (lf 954863185017077814) (lf 1351717) (lf 1351717)) (node (lf 100344827939107644646129676) (lf 765688907835981836) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3277079) (lf 900803493190074392))) (node (node (node (lf 1597587) (lf 119859653066816) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 134703730999304) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 108857020432406) (lf 122610245066955) (lf 122610245066955)) (lf 3244369)) (node (node (lf 1302663) (lf 1116994970222805032) (lf 1302663) (lf 1302663)) (node (lf 12953559227) (lf 81365337014280) (lf 12953559227) (lf 12953559227)) (node (lf 56631493189671) (lf 7305793449980110340134) (lf 56631493189671) (lf 56631493189671)) (lf 10201686040)) (node (node (lf 2080595991) (lf 981890277923356724) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 891817184522125320) (lf 125908377182403) (lf 125908377182403)) (lf 1007707) (lf 9060532276)) (node (node (lf 125355869642884) (lf 8265096210403906191418) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989319) (lf 828750302298767380) (lf 6375989319) (lf 6375989319)) (lf 3227941) (lf 9150593950447406153752))) (node (node (node (lf 13221601413) (lf 123158993305676) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 1103473178908606496) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 882790194729222170) (lf 14832853197) (lf 14832853197)) (lf 3440993)) (node (node (lf 14161240211) (lf 1117018059967332392) (lf 14161240211) (lf 14161240211)) (node (lf 106115691405471) (lf 3221405704) (lf 106115691405471) (lf 106115691405471)) (node (lf 7315497005) (lf 107757508788272) (lf 7315497005) (lf 7315497005)) (lf 12214255627)) (node (node (lf 1297071879269629976) (lf 1008922871206674484) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12027628456416746422278) (lf 6272559594774731063308) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 3252619) (lf 981896874993221643)) (node (node (lf 26940786663433) (lf 918839885556187200) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 7453250299084138692628) (lf 14295916691) (lf 14295916691)) (lf 3522861) (lf 100067101294636))) (node (node (node (lf 9740205152082650513412) (lf 15033221216) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1107989974287311014) (lf 134702523793446) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 123160269373598) (lf 999900283084193824) (lf 123160269373598) (lf 123160269373598)) (lf 3424627)) (node (node (lf 30238247673875) (lf 8043618180232095678508) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115557171361) (lf 87964151709704) (lf 106115557171361) (lf 106115557171361)) (node (lf 2023651) (lf 8191264204709729747014) (lf 2023651) (lf 2023651)) (lf 15033171979)) (node (node (lf 1335331) (lf 7379535399074901999670) (lf 1335331) (lf 1335331)) (node (lf 12175202411205714526218) (lf 6272586616372495335436) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3244301) (lf 109961363914776)) (node (node (lf 24741897609229) (lf 1117002667207360584) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 8191246162823429537812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3391803) (lf 13690830900)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109963645616186) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 134700509380616) (lf 4228259887) (lf 4228259887)) (node (lf 1117015867118911640) (lf 909820588183601174) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3342663)) (node (node (lf 918813498284261508) (lf 123151745187880) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916399648939) (lf 134703462613062) (lf 103916399648939) (lf 103916399648939)) (node (lf 59930162520133) (lf 101166210220070) (lf 59930162520133) (lf 59930162520133)) (lf 3383707)) (node (node (lf 10404368998033136959498) (lf 1008906378532012084) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1613893) (lf 93463857414152) (lf 1613893) (lf 1613893)) (lf 7986798647) (lf 819749693805658123)) (node (node (lf 55528357437477) (lf 100064014680118) (lf 55528357437477) (lf 55528357437477)) (node (lf 121509793849485) (lf 891813890684928012) (lf 121509793849485) (lf 121509793849485)) (lf 3522841) (lf 7379517368183718068248))) (node (node (node (lf 872488965) (lf 136352327729216) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 134700106694676) (lf 3959873587) (lf 3959873587)) (node (lf 999920078253801626) (lf 828750302701420570) (lf 999920078253801626) (lf 999920078253801626)) (lf 3424597)) (node (node (lf 1204243) (lf 1117002666804314152) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 747678904554258440) (lf 1564735) (lf 1564735)) (node (lf 13208400238163494748198) (lf 8191246172719034187814) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 981868290710913048)) (node (node (lf 6375596055) (lf 1116998268757737524) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 107757508788232) (lf 117111747289221) (lf 117111747289221)) (lf 893021) (lf 918834384642424843)) (node (node (lf 56628003282983) (lf 8412724206189379584058) (lf 56628003282983) (lf 56628003282983)) (node (lf 12396644407632502292552) (lf 6272631656766815633428) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3326247) (lf 12214255656))) (node (node (node (lf 1105927) (lf 13691240524) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503578646) (lf 1103473179177041956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008927827197329612) (lf 828753601639006240) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3391845)) (node (node (lf 46732801122323) (lf 837764092583641132) (lf 46732801122323) (lf 46732801122323)) (node (lf 105565935583414) (lf 5368889352) (lf 105565935583414) (lf 105565935583414)) (node (lf 974899) (lf 891817192172601406) (lf 974899) (lf 974899)) (lf 13422878792)) (node (node (lf 123705863954585) (lf 1008926169741606964) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120453701) (lf 7231790286609372577804) (lf 44535120453701) (lf 44535120453701)) (lf 3449251) (lf 1117009264881107028)) (node (node (lf 1333091880732491784) (lf 9150593972437638709312) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698569923) (lf 855785094202769428) (lf 14698569923) (lf 14698569923)) (lf 3309873) (lf 112161729380396))) (node (node (node (lf 221195) (lf 136354743648356) (lf 221195) (lf 221195)) (node (lf 136901614297241) (lf 882796794684669990) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401457348688) (lf 891800692518862880) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408249)) (node (node (lf 10256632912558071889926) (lf 900814490319781932) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115490054304) (lf 909815090625380360) (lf 106115490054304) (lf 106115490054304)) (lf 1859763) (lf 835595)) (node (node (lf 2886000675) (lf 8412553067204515938358) (lf 2886000675) (lf 2886000675)) (node (lf 14698504387) (lf 828750301761896460) (lf 14698504387) (lf 14698504387)) (lf 3162383) (lf 123155503644696)) (node (node (lf 59926403915789) (lf 9150611993433217990732) (lf 59926403915789) (lf 59926403915789)) (node (lf 2023623) (lf 891797393312530454) (lf 2023623) (lf 2023623)) (lf 3350935) (lf 15301640244)))) (node (node (node (node (lf 1335429) (lf 123157785346106) (lf 1335429) (lf 1335429)) (node (lf 26941189365801) (lf 134701180551176) (lf 26941189365801) (lf 26941189365801)) (node (lf 104576584825608357357961290) (lf 107764488110102) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195211)) (node (node (lf 253963) (lf 837769590141796392) (lf 253963) (lf 253963)) (node (lf 105015911276699) (lf 747674506507681800) (lf 105015911276699) (lf 105015911276699)) (node (lf 13134604253569890156580) (lf 855785095410728998) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539327)) (node (node (lf 981871590588432522) (lf 918836583665713204) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042054213) (lf 5369102344) (lf 55531042054213) (lf 55531042054213)) (lf 2039929) (lf 981879282806915083)) (node (node (lf 88255274378863047984037892) (lf 8412580091001303466042) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120960038027404) (lf 101165002047508) (lf 120960038027404) (lf 120960038027404)) (lf 3277083) (lf 837753102030815256))) (node (node (node (lf 1409392645) (lf 119860189937736) (lf 1409392645) (lf 1409392645)) (node (lf 12550824099) (lf 81372115501076) (lf 12550824099) (lf 12550824099)) (node (lf 6510321755) (lf 7453223280784909303834) (lf 6510321755) (lf 6510321755)) (lf 3391835)) (node (node (lf 5570207763) (lf 112158642372648) (lf 5570207763) (lf 5570207763)) (node (lf 69823350956091) (lf 882786895388639240) (lf 69823350956091) (lf 69823350956091)) (node (lf 16644866248) (lf 909820588586516522) (lf 16644866248) (lf 16644866248)) (lf 1116976279532273688)) (node (node (lf 14966595743) (lf 109959619084340) (lf 14966595743) (lf 14966595743)) (node (lf 7822338331541218279556) (lf 999907975236206600) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1810621) (lf 1026920777309929483)) (node (node (lf 88858040197222780681601030) (lf 1116994970625966138) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 738671708118220820) (lf 1728595) (lf 1728595)) (lf 3522857) (lf 13690830888))) (node (node (node (lf 581639) (lf 14227914836) (lf 581639) (lf 581639)) (node (lf 105015777091751) (lf 134702523777060) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034719) (lf 101165807566880) (lf 53332690034719) (lf 53332690034719)) (lf 3539301)) (node (node (lf 117108257235091) (lf 981879282806980652) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581121) (lf 101165404733448) (lf 1581121) (lf 1581121)) (node (lf 811091) (lf 107764488208452) (lf 811091) (lf 811091)) (lf 13691347020)) (node (node (lf 123708011454617) (lf 123152148201524) (lf 123708011454617) (lf 123708011454617)) (node (lf 1477224663142154308) (lf 8191020978444014092300) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3178761) (lf 123154363039840)) (node (node (lf 10994520702000933650442) (lf 1116998269160849472) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12544308438262509879364) (lf 999900282278887444) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3473717) (lf 125355869110316))) (node (node (node (lf 1269899) (lf 16644030584) (lf 1269899) (lf 1269899)) (node (lf 136351858475160) (lf 134702523826218) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321437) (lf 7305658340891777351716) (lf 15101321437) (lf 15101321437)) (lf 3506553)) (node (node (lf 18143619768341) (lf 918828890439909420) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033746499) (lf 90163174998024) (lf 5033746499) (lf 5033746499)) (lf 958565) (lf 1032203)) (node (node (lf 12013838499) (lf 8265006136212335362102) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 7453223273088327909388) (lf 44535388921869) (lf 44535388921869)) (lf 3293455) (lf 10201579544)) (node (node (lf 11068532859376786243596) (lf 8412697198885266473044) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 2040021) (lf 891800691847462934) (lf 2040021) (lf 2040021)) (lf 3506497) (lf 102266795671606))))) (node (node (node (node (node (lf 548869) (lf 119858981978166) (lf 548869) (lf 548869)) (node (lf 103365704237220) (lf 1117012562812010586) (lf 103365704237220) (lf 103365704237220)) (node (lf 2040009) (lf 101166075904022) (lf 2040009) (lf 2040009)) (lf 3227973)) (node (node (lf 1207006482449645572) (lf 1008900880973791272) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11585104751532957909034) (lf 134703328297008) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6913040483) (lf 891802890870849572) (lf 6913040483) (lf 6913040483)) (lf 3391869)) (node (node (lf 1261025489527668744) (lf 9150611975841031946284) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 15235326147) (lf 882796790993436680) (lf 15235326147) (lf 15235326147)) (lf 2007253) (lf 112159246352424)) (node (node (lf 12013887651) (lf 9150503894947532996662) (lf 12013887651) (lf 12013887651)) (node (lf 59928551661581) (lf 747674509326467084) (lf 59928551661581) (lf 59928551661581)) (lf 3162391) (lf 774702702281457688))) (node (node (node (lf 1204363) (lf 109964048269376) (lf 1204363) (lf 1204363)) (node (lf 1369129474381430824) (lf 134702925594632) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122610379350171) (lf 891820483057057814) (lf 122610379350171) (lf 122610379350171)) (lf 3490125)) (node (node (lf 1187975) (lf 100064014286888) (lf 1187975) (lf 1187975)) (node (lf 855787295844155546) (lf 909804095508938760) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 125909316706469) (lf 999900283486847014) (lf 125909316706469) (lf 125909316706469)) (lf 123154362793995)) (node (node (lf 2214846487) (lf 102263037575220) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342723) (lf 12348686344) (lf 112713432342723) (lf 112713432342723)) (lf 2040055) (lf 116553870114827)) (node (node (lf 1026915284114751620) (lf 7822338323837052616762) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 7453178241490100633620) (lf 6376005711) (lf 6376005711)) (lf 3359011) (lf 9150485864056349065240))) (node (node (node (lf 4630814725) (lf 13422805064) (lf 4630814725) (lf 4630814725)) (node (lf 1387172460461703188) (lf 1103473178505953306) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241820749) (lf 7453250302382673575962) (lf 6241820749) (lf 6241820749)) (lf 3318163)) (node (node (lf 12013707411) (lf 119855223881768) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672815) (lf 87963077885960) (lf 69823216672815) (lf 69823216672815)) (node (lf 15168258218) (lf 891817184522125360) (lf 15168258218) (lf 15168258218)) (lf 11543085067)) (node (node (lf 1318945) (lf 1117004865827602484) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 5903624713299868942348) (lf 1630279) (lf 1630279)) (lf 1720444884831944766) (lf 1026922976333217803)) (node (node (lf 100066766635142) (lf 7822338327135587500096) (lf 100066766635142) (lf 100066766635142)) (node (lf 1745107) (lf 765693303735009300) (lf 1745107) (lf 1745107)) (lf 3391789) (lf 16643981352))) (node (node (node (lf 40134926082057) (lf 136354072559706) (lf 40134926082057) (lf 40134926082057)) (node (lf 855785096552530086) (lf 134701180911652) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101321435) (lf 891813892027105312) (lf 15101321435) (lf 15101321435)) (lf 3482023)) (node (node (lf 954846693886673028) (lf 7379517379178834346028) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691421881) (lf 999883785980035080) (lf 106115691421881) (lf 106115691421881)) (node (lf 2007267) (lf 8191246189211708604484) (lf 2007267) (lf 2007267)) (lf 14630469643)) (node (node (lf 1008911880453079184) (lf 136347495743540) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1646789) (lf 891789696731103244) (lf 1646789) (lf 1646789)) (lf 3326217) (lf 100065759117336)) (node (node (lf 1417261) (lf 918844283602698312) (lf 1417261) (lf 1417261)) (node (lf 14295916693) (lf 882786896194338836) (lf 14295916693) (lf 14295916693)) (lf 3424567) (lf 12482723892)))) (node (node (node (node (lf 286739) (lf 136351656640566) (lf 286739) (lf 286739)) (node (lf 103365704188044) (lf 1117018060370149476) (lf 103365704188044) (lf 103365704188044)) (node (lf 15101239449) (lf 891803990382395414) (lf 15101239449) (lf 15101239449)) (lf 3227975)) (node (node (lf 112711552868493) (lf 105557411659816) (lf 112711552868493) (lf 112711552868493)) (node (lf 105016045559987) (lf 134702926594110) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859779) (lf 891813892295540772) (lf 1859779) (lf 1859779)) (lf 3506557)) (node (node (lf 101165808427156) (lf 900819985864507444) (lf 101165808427156) (lf 101165808427156)) (node (lf 14161633475) (lf 93461709930504) (lf 14161633475) (lf 14161633475)) (lf 8121147447) (lf 119852807553035)) (node (node (lf 29139809902627) (lf 9150593966940080570422) (lf 29139809902627) (lf 29139809902627)) (node (lf 100344827939109294114897932) (lf 882782497342357516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3293463) (lf 1026904284635496472))) (node (node (node (lf 1597603) (lf 123158187999296) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 16442327048) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 999907975236206614) (lf 122610245001371) (lf 122610245001371)) (lf 3342673)) (node (node (lf 86871083401350) (lf 102263037575208) (lf 86871083401350) (lf 86871083401350)) (node (lf 12685107373) (lf 693635708220506120) (lf 12685107373) (lf 12685107373)) (node (lf 65427854647335) (lf 882796791798988838) (lf 65427854647335) (lf 65427854647335)) (lf 83571943735320)) (node (node (lf 4228112411) (lf 1008911876090232884) (lf 4228112411) (lf 4228112411)) (node (lf 117111747322053) (lf 104458973855752) (lf 117111747322053) (lf 117111747322053)) (lf 1007675) (lf 136348502523956)) (node (node (lf 1368103) (lf 8412670162993851039802) (lf 1368103) (lf 1368103)) (node (lf 44535523156041) (lf 7305631310497920057364) (lf 44535523156041) (lf 44535523156041)) (lf 3162407) (lf 9150611964845915668504))) (node (node (node (lf 11074183301) (lf 125358016593996) (lf 11074183301) (lf 11074183301)) (node (lf 34638307581975) (lf 1103475377931894816) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305045) (lf 828752502127362080) (lf 15101305045) (lf 15101305045)) (lf 3490145)) (node (node (lf 945853788618653843) (lf 125352782102568) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 106115691372703) (lf 12348211208) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007735) (lf 108857020432432) (lf 1007735) (lf 1007735)) (lf 12482723851)) (node (node (lf 1297089471455674392) (lf 1026937269984591924) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12027736546106338197510) (lf 666609713886167052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3260675) (lf 1026932871938015243)) (node (node (lf 26940786647049) (lf 8265096213702441074752) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794259) (lf 101165002260500) (lf 1794259) (lf 1794259)) (lf 3178801) (lf 102266124582956))) (node (node (node (lf 9740205152083657170950) (lf 136354475212896) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1107989974220161190) (lf 101166210834470) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843297) (lf 7305766425083811184672) (lf 1843297) (lf 1843297)) (lf 3506547)) (node (node (lf 30238650343447) (lf 9150422824656682041388) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115624304824) (lf 101165807435784) (lf 106115624304824) (lf 106115624304824)) (node (lf 2023635) (lf 999907975236288582) (lf 2023635) (lf 2023635)) (lf 15033524320)) (node (node (lf 2617548835) (lf 7527109351664846848054) (lf 2617548835) (lf 2617548835)) (node (lf 120410282221763) (lf 828747003226963980) (lf 120410282221763) (lf 120410282221763)) (lf 3260685) (lf 112160387203096)) (node (node (lf 59926403964941) (lf 8412670172889455689804) (lf 59926403964941) (lf 59926403964941)) (node (lf 1827027) (lf 909808493958610964) (lf 1827027) (lf 1827027)) (lf 3440955) (lf 14227767348)))) (node (node (node (node (lf 1106053) (lf 112162668904506) (lf 1106053) (lf 1106053)) (node (lf 3154468903) (lf 87968782221320) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 108856349163542) (lf 1794139) (lf 1794139)) (lf 3457353)) (node (node (lf 7527046280383705464964) (lf 6845530152) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103916399648923) (lf 666609712007053320) (lf 103916399648923) (lf 103916399648923)) (node (lf 59930162274341) (lf 882796790993518630) (lf 59930162274341) (lf 59930162274341)) (lf 3408255)) (node (node (lf 120409073901723) (lf 1116992771199516724) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734143692867) (lf 12348424200) (lf 46734143692867) (lf 46734143692867)) (lf 2040055) (lf 837764092583575563)) (node (node (lf 55528894308389) (lf 1116992771602710582) (lf 55528894308389) (lf 55528894308389)) (node (lf 121509793800333) (lf 909828289194442764) (lf 121509793800333) (lf 121509793800333)) (lf 3162395) (lf 819738703521300504))) (node (node (node (lf 1409359877) (lf 12885934144) (lf 1409359877) (lf 1409359877)) (node (lf 12550856883) (lf 101165002874900) (lf 12550856883) (lf 12550856883)) (node (lf 990912328639266970) (lf 7305631313796454940698) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473749)) (node (node (lf 1543675923) (lf 954875276826345512) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 81367081844744) (lf 35738356244535) (lf 35738356244535)) (node (lf 2040037) (lf 882806693443436586) (lf 2040037) (lf 2040037)) (lf 1008889888475185176)) (node (node (lf 6375858207) (lf 105561572507700) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 999906875724562440) (lf 125907840311429) (lf 125907840311429)) (lf 1711434936395595868) (lf 954863182198259723)) (node (node (lf 56628540153895) (lf 1008908579568877626) (lf 56628540153895) (lf 56628540153895)) (node (lf 1513254010252525640) (lf 738671705970737172) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 3375401) (lf 12482723880))) (node (node (node (lf 73735) (lf 119860995244116) (lf 73735) (lf 73735)) (node (lf 11437512780695877238806) (lf 747687706351681572) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 7305658338692754096160) (lf 1826911) (lf 1826911)) (lf 3424613)) (node (node (lf 46732801155093) (lf 900814488306352172) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565935583390) (lf 122052099096584) (lf 105565935583390) (lf 105565935583390)) (node (lf 1007715) (lf 104465953325118) (lf 1007715) (lf 1007715)) (lf 13422362635)) (node (node (lf 123708011454623) (lf 1026940568519524404) (lf 123708011454623) (lf 123708011454623)) (node (lf 40136939708425) (lf 7305577262904345001996) (lf 40136939708425) (lf 40136939708425)) (lf 3514795) (lf 1026940568519524363)) (node (node (lf 1400875) (lf 1008911878103760960) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 882806691967041556) (lf 14698569875) (lf 14698569875)) (lf 3375413) (lf 116559775957036))) (node (node (node (lf 352267) (lf 15301853284) (lf 352267) (lf 352267)) (node (lf 105565532897432) (lf 1103490771497566246) (lf 105565532897432) (lf 105565532897432)) (node (lf 1585320401457348640) (lf 8191246169420499304480) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3424633)) (node (node (lf 10256632915856673923078) (lf 900814491930394668) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1597507) (lf 87966299193352) (lf 1597507) (lf 1597507)) (lf 1728691) (lf 16644104312)) (node (node (lf 87650737709102135901454371) (lf 9150422830154240180278) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 981896882577490058) (lf 7305631306099873546252) (lf 981896882577490058) (lf 981896882577490058)) (lf 3211535) (lf 125354526933016)) (node (node (lf 11068262641749675245580) (lf 1026932873683042380) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 135254830104774) (lf 909811792090447894) (lf 135254830104774) (lf 135254830104774)) (lf 3375425) (lf 835636)))) (node (node (node (node (lf 1597573) (lf 125356808634426) (lf 1597573) (lf 1597573)) (node (lf 35737416605737) (lf 134701314785288) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584825608357357961242) (lf 108863999754262) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244363)) (node (node (lf 385055) (lf 864791188308672552) (lf 385055) (lf 385055)) (node (lf 105015911211163) (lf 765688905285599240) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076771388835266596) (lf 882806693175001126) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 83571943604235)) (node (node (lf 981886983952621706) (lf 981886979388424244) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 55531042086981) (lf 104465953177608) (lf 55531042086981) (lf 55531042086981)) (lf 206716307161204) (lf 1026915279751708683)) (node (node (lf 125905692565667) (lf 9150449853951027707962) (lf 125905692565667) (lf 125905692565667)) (node (lf 990904631520952460) (lf 891794094777614356) (lf 990904631520952460) (lf 990904631520952460)) (lf 3326235) (lf 7822284261949826400280))) (node (node (node (lf 2483134469) (lf 123158724870216) (lf 2483134469) (lf 2483134469)) (node (lf 12550824083) (lf 134701180551190) (lf 12550824083) (lf 12550824083)) (node (lf 6241869909) (lf 6272640667264605274138) (lf 6241869909) (lf 6241869909)) (lf 3440987)) (node (node (lf 1812127763) (lf 1008922871206674472) (lf 1812127763) (lf 1812127763)) (node (lf 35738356211759) (lf 891794094777597960) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859787) (lf 104465953177648) (lf 1859787) (lf 1859787)) (lf 83571944439832)) (node (node (lf 12819095707) (lf 954875276826345524) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 111056043720712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16376365244) (lf 918836587625283642)) (node (node (lf 88859811084653856798556166) (lf 7822320312737077985344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 747678905225494548) (lf 6107603027) (lf 6107603027)) (lf 3162411) (lf 14227767336))) (node (node (node (lf 1368199) (lf 136353669906516) (lf 1368199) (lf 1368199)) (node (lf 135802505339063) (lf 1103486373316771876) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701903) (lf 891800691847594016) (lf 69825498701903) (lf 69825498701903)) (lf 3359079)) (node (node (lf 117108257235077) (lf 1008900880973856812) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356162593) (lf 882790193923571720) (lf 35738356162593) (lf 35738356162593)) (node (lf 811059) (lf 999906881764573252) (lf 811059) (lf 811059)) (lf 14228185172)) (node (node (lf 123708011454609) (lf 1117015860944044084) (lf 123708011454609) (lf 123708011454609)) (node (lf 1477224663142137864) (lf 738667307118805004) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3211529) (lf 125352782102539)) (node (node (lf 11611234467) (lf 7822338331533634011208) (lf 11611234467) (lf 11611234467)) (node (lf 12544308438262509879316) (lf 7305766418486741418004) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3506485) (lf 11543560236))) (node (node (node (lf 1400971) (lf 94561490010152) (lf 1400971) (lf 1400971)) (node (lf 1116998273120780440) (lf 101166479269930) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321377) (lf 747687703466000420) (lf 15101321377) (lf 15101321377)) (lf 3539321)) (node (node (lf 13745439023113) (lf 9150539918246993887276) (lf 13745439023113) (lf 13745439023113)) (node (lf 5570617411) (lf 101166075904008) (lf 5570617411) (lf 5570617411)) (lf 958549) (lf 9060122664)) (node (node (lf 15235063971) (lf 8412580088802280210486) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 738667310071709708) (lf 42336231399437) (lf 42336231399437)) (lf 3326223) (lf 774702701744554008)) (node (node (lf 103915460059301) (lf 981901275455766612) (lf 103915460059301) (lf 103915460059301)) (node (lf 1745049) (lf 87966299193366) (lf 1745049) (lf 1745049)) (lf 3522881) (lf 105565330604086))))))
set_option maxRecDepth 524288 in
private def p24121 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x128627e84a0893313f424c449b89fa126a331c6790cd9198633c86608bcf19e42f346578cf2195a328c6890cdd188e34486228b8f1a242e345ad8ce216b22c2c6710b09186e3408db88a931a042a446018d02186a2ffc6010bfd17c630085f08bc318042f045cd8c0217322dec6010b79165630085948c9f194432746418ca2190231cc6510c71189e32886268c33194430c465f8cce198a312c6670c49185e33386168cb3199c32c45538d2a154a0bbc69502ed192634a865e8beb17d4324462f8bea18ba304c5f50c11152e341854a8c0b1a0c30245ab8d0616aa29bc6910a6d1a1e34785368cdf1a1c29b46698d1a14da2d3c68b0a6d138e33784e28aa719a427141778b4e05da00ac5530029153e2a780148a97152c00a45498a9200526d3c0571b4d356602d8d589ad702fc02c8d6a9bab04946ea4d8f8a02363a692c07f1a49026e03d809a812f01ec04b41c380be070a0e2c05f0389079603f81e49a0701fc681409580f60252049c07b0125026603d80988957141425543ed8a0e0fb267bc07d19ed047603e811c823701f408d412180fa04820e3c05f038d369e6d380689bab01d405c81129ba7123c01845618ac219c42e982268b97177433385ca9ba30ac41034dcf89ce131a6b9c21505be08822e0cd730b81373609e847f02c5199610a82248c8f0abc153464588da170e1e784368b3b170c2ce45f38c8e17ca310c53d05dd165e2fa86208af71a042cb41c180be0702051c0a30af6199432284649b9715ec0514dc99af602226e3c7fd0582204a6ddc60b0ab915d60518dbb0ae9347602b8d1c9a9f01446a74d59842e3562306c60d0c3b1a0c30e4dc580ae028c2ba86810aba01b400281ac9b830d6c1da412f825e01d46e04dc3849e163a6e0c0bf049e15326dfc379076d36f601a80889a3b073468e8d588af315e40514dbb8d0218a41db45798af23614036457f8afe028a079c057020203ca684c4731a1136e62ba80a2835b06b40df4d1d9a3a089a6dbc52904f519ae344866b09c5227615e889c9b6b0af44084db3821603826d8c057039600e40344d779b0a174a6b0c101039a084c2c745b388e60eea2c7c0570b1e191c2d981bd001e00146b0458f80ae15942c78d769acb028c6b281509b5f162c2cd4d67802a028c6b3854a8b8b191c2e246078ce2181a6d6c17b041518562fa86149af735ec0514dab809608046d4c17b034515de2bb80a29a13028c1dd8d090ae9369e6c3814c9b4b36142b641d980ee07626c9c4fb1b25368e10f82e49b430af41704d9f8d2e17b634485ec9b3b162c2d245c38cca170a6cdc62f0bea15ca6ccc5c50c8e15c26cbc6770bf514862908d958a6e19d434486868b77199c2dd45578aae18e26c9c50b0a4118f6344863c8cef19e433b457d8afa028a319c6890c653646280822f048d363e11782449b1b04fc16d4d8b846a0b141444d6f816235ba349c6950d26351a6a9c0a90156354a6c4c1db0146359c2e045bf8d0216fa2d8c6710b61361e2d28d858ce215826bfc05b039a35fa6c0c05901e5153602c854c8bd71a542f5456b9b0215aa6c1c5c11b0335cc1114d7f806e01a2682c6830ad5173e2e782228ab7138c29b8d050cd115162ad85449afb1a0c2e04d7b8aea1a042b44d798af2028a307c6710c1d35de034800301e135d604282210ad635ce34185d09ae335c4051458b8ce2162a6b8c58b0ce215e22a6c0a30af215342c580f88bab028c2be82250aa315442ea4d6f80f6354a2c3c6810b0d35b602c80390202355603480a31aaa15726aec6650b3916be6ae85ae9ad704b40784d698d0216ba2ccc6830b31182e340860a9acf1a0c2bb4d659aaa16826b1c0a30af215342c580f29ac303c40348d5f8b0e3576340855c8b071a0c2c14d5b8aa216ca0d6c5b3014615442be41a5834a00740d6411f80fa047a6acc1750379355e11085cf8146173c6aac6810ae9354e02480929aa302a416d4d4f87d6039a6a6c05f02f207026a5c50b0a8633ee67d851e99fb007c01781a28ab71a4c2ad86858d0a14da2f4c50b19f915662ac85e89a7334e42f541858306061427c45578aae19f26a4c50d0a3d351e2858d3c9a6f34dc2f54d458cea176634485d88aab19dc2aa85fb05c1350e68880309a83144c2a24d3f82960b8a2f1c6950bc534f629585449a771a4c69cc6950bad344e12385db8a6e344c2ed466d8cda138a31ac6790c69164e2ab85929a6f1a543394d358aaa179c12a4d338cf2176a1e2c3bf078a0c8400a86030d021522698c44d06e60e62697c4751a5b19dc33c864c9a57144c16082529a53006c016833c9a4f05f40bd82a89a4b05ec0ff81e49a470ac415688ea9a430c241bb4d1f81c200ac0d44d1d8b5e1a042e74d1b855e0aa268cc2b10a7d345e308858d8cca16321a8c06106a1345629b86571a2719e43454d1182fa05fc27c4d0f8a52043420a4d0d88a20e72685c1090829190e340864282d711441d0416582d602a40b24d098d0218a21bbc08106ed341e29b82e10d0e1a242fc4d058d2a1a12681c18103c9340627d8521093619d432ac6890ca907e60fc85370b96199c3464cff88a214fa20fc43d083d33f6290854319f719cc67cc6950d2533de066811c8a4b13ec292452389f6143c29143cd87960f340184cf58a5e08d415b8286838f06040e34cf3836e074228fc4fb0a3d) (q (ReplayFast.packedGroup 6 0x7340e58c849df707343574ef998422c9c0808c6a9def018459181cd19853bd600b802303513bce21583769de3158c3088359069a001c03541ad842606b2777c237055e0a92776c3b51bbf377c3164eeb87263ba6181837695cb01dc03a8b15053e2b92773c059026a15f2772c0b101253b8e09980f88d2304b405f80fd0d213b860a58edf9c52149272dc2ad1cb53b763fa877701ae216a76dc6c901ae1b7a014c05f038200a40574ed98cea195424c4ed7855a14fa76ac3c71da7146c27c4ed18a3610247674ea989a613547544ecf879e10c434183f69d9b04ec7394d259a4a37e2765c373073d189e24384c909320e24313865a883b10f422d841c9d93132c0ca821f03f93b1e026809a9d6314047584ec58cba16f40e84ec3832a1282760cec116d60dec5b24ec186fa0dfc6154ebf8d0e11da756c4511d593af60ae82f489c7138c75dc63907b93ae633a85d91b21006603d801900fe00a40d4820c9d6f126c75ac6590bb93a7e1588e9e9d6708b412345e989f60b142f44eb18bb6363a757c6750bb2363a756c08100f60e72755c3bf07bd3a8e040807d08963a8a754c3df1d4f091c752c5e10c753a8e1e484369d4319a432c84989d3f01ec03f820a9d3b14bc32842558a1e095274dc5ed0bc934d669a869884ab095474cc51f0ab3156433f4e97810201f42e14e95848e3a362f08e8c8cc7198c34c4e9385620bd2729ce5307b93a4627d851f0cea3a3e32a865109ae126a746c67f0a3d3a2e0c081c08313061c0c484f88a93016c0b7854886c70c041b14e8980f20eac30d4e87827e0a7c08d4e858a22150a741c13b015d3a0609e80ae9cff2f6c1ad8bd69cfb05ec0f24e7b85d6331a349c6930ce539e61be837b16a9385e70b834c9cef02c45ad4e75809e039a732c03f1cc91a1e32786869ce701fc0574e71816e02fc5a24e6f8a96157a6b1c0591ac539b625481a89cd7014c0184e698562023c10545c1842208842e081d89ccf08440b881e903b539961be856b83e215ac0444ba397460fc45cf4e63824e35c66b880f685a704fc14f82d29cc30a7c0f2464d8886193423a4e5f87f2100419e4e5d9a6617ea72dc2cb046e0a8a72cc4870935395e327869a868b113c29f40eb818a046a072c0eb0036039219dc33b003e0d1272ac04d07260c0c19e4e538c721a1a728c45b087a11da727ccf90a8139363198655093213741ee438d888e0c7c1c64e4b87920fb2145c2bd05153926226850b06e639042184e4786660fb2722c6230c95390e28d83f69c83115c2a04e3f845a0b0412a4e3d866612aa708c3731c2138ee0f08d1a9c73115c2194e37889a0dcc2184e358c7219f428f4e3380ea01e471083bf0c7e18d41ef4e318cea147a326c64b0c9a18cc33b83df09a6147a717ce2f048d122e246848b006138be26a851e9c5b0f3c2194e2b855e14fa710c43f1c4138a66cb82e29c4f14dc267851e9c4b0784151428d845e0a32711c63f0cee147a710c3bf0845363614f8d8c9c3f01ec05880ae9c3b006c0d14e1b8a7a0e622d1c44d086d05360a685a30109386602680949c2f36ec0354e1580420472709c133049e03c2708c3cf0892119c2184e0f8272046a6b6c21702ea35b2706c041070a02226e9c1e91a9533c62ae806c99db00e40364ceb8922374a186c30d074e0eb4675430d99e20e94676430b861a0c2c27c41dd9afa0772705c3eb068116be0b78db10b5e06f21b1c36306a138261d3861a9c0f114c29f4e0585b208dc15442cd859a02ba701c143015d380617c834c9bff014c19e4dfd829e021c2d1cd050b4537ee68e83409bf312242634df78b0a15b26fac58301b5361e6c3814e9be708bc1434df1805e06a26f7cd810a9f16342a74ded840a14fa6f5cd9d029935d66ba855c9bd306ac6f3c02f067d379630d857f0aba18540368daf800e0d326cecd9d1b011a466c08daf0229160606d86910b01378e0f3809682270a0c0894de19a2206aa6efcd8500d9377618083509bb706f412682769bb3079c0494dd785d609da6e4c12d017e36026dec04b016208140494d41842235026dccd15093d366601581aa9b1712a41a04d8385060b741694d758b0e03ca6b6c0851b32076a6b5c56d1ac3162c6c04d4b842205c46a0cd8303b5347e29b85ff05c53476183830509f11a56098861a8d23161c6c0468d807e07c4346468f820235aa136c51b04dd099e13384f104d91a360398d748a8b01cc6e441ad80b606b21e2c52b0a890f0e1e183c48d17084c68e4689824e35b2341c30906a116ce1d385b2825f086c09745e98a5617a2340c04f1a3d03ce09380f28cf3049c6b0467180e636f2337c52f1b1519b62958d4a8ccf14ac6a0406d80ae01b2034c05700d101ae02b806a80df015c03744218a5a108220ec52d0839127627e849c893f13f424f411380ea044a0dec05b03790226039808883b701dc0ed411580ea0452042c07301090db603c836c869b01741a6434f80ba0d3a0dfc05b037d03e602c80f881eb016407a40f780b203da078c05901e10dae03c836a810f01cc04342498a020922123c501048d092e280824a87c713fc1f143e189fe0f821efc4ff07bd0916280824483bb01dc0ee45418a561502143c52f050d108e2968422883f14b420f428d8a5e0a32145c52f05150a26297828887bb13fc1ee45438a56150a2a3c52b0a8d) (ReplayFast.packedGroup 6 0x2fc097854d1576093475c461986a62b0c7908ab700be2ad438884bd039212a4559461180be2ad41098ab68aef147c2a98672835b11bc0d9864d035a2b0a256c6110c1e16346bc80091b0106b62378aab036619340858b2681db149435e40c38a4a0d7c30c867c8183084c02a85770afa06b42a58d5b095e12b406080c3037a154c07686730a3e1af25f0c42f08d92b9e05680a702c631ca326c64d15ce1c4e0858aaa8e0f1764125464d836601845f58ae703660d5c5f3864d0e0e1c4c77a8bbc8e272f4c02f8bc5039600e45d08f0917c20b7438985250cfa193c23c8f07024e369a5f0c05f178a084c0e58ba1015a2b5c5d88f07024e19e46e1824d05b22f8256bc0ad014e2b5a383c05f178a3c2419984a9177a072c38987070a4a1114697464d86a60d5c5f3805f178a3c243858bbd039619325e5c10d18452b9e0d98bdb15ce04246114ae786a63c2457380fb1dfe0d5c20a83eb183a04046324ae795ce1aa25d2cce117470d5c66e4ae787fe088a548cc9f039a3302385c025002e362a326c7130c9a1c2a111c021002e03a20d9c3531e12018402f80250042005c011828f03662a445918ca1183e338c78f822317b20fac20a8d0b068203ec1f983ef18ce128c254812709f2323c6d8855d0b0e03cc07b80bf049a093c6258241053a3352111c1b300c20a3c5918f1f07662b9c2af85651a0a15445d18b9500c2017c65080a7002e330c77b82131bb2088a5d1c061164600dc0434ae780c22c8c60f80ff00be32846d88c8f0d7312a477a41b3961a0d6c14783531e1201840d980fb0d72308c5738c27020231c259cc5050a7d1ae60d980fb161a0a3c05680a70d72058c2bd46b9820604045d1457b80c22ff407f8bae896b3b6429241b3961a0d6c14783b106a6018402f8025002e2ce425a83ff03660d042bd41b383660d6c030805f0af73c846138cad021a02dc63880f30b1a158c6bf8cc88367018402f84a9021a06cc6078c57178600dc05b80f30b1a158c78b80688367043425484a30a0a0184010802303662e8c5fe8c2f18120fcc1f781cb1b6213e42ae857b0d72309412c824105060a746ea8bf48d730154094821b0b5f1a8430d41b38a0a124c03085af0d72079c5d2806100aa15742af85870b56360407b80090006003c05b861b177606cc0ce46b980c21ae42ae8ba59b622eec6bf8c868d73018402a80230b0e360407b8009016e02fc127861b174a2f7c10b8e61179516be08680610042008c04f8133025a049c6378c51186e31dc0e583f307de16bc27c824d053a090225ac35b051e0ecc1a98f090d7a1ac429286750cf6195432f84b50d7210546b8c3c708a6391a25ac4b50d75351e2858540896b143424384b5093a072c3574b3982161aa2598c24f0436398a586c28f00c22cf459c83b1166203ec085810d157e2bcc0308ad3024e02dc02f8b09161a358a59cc06100f201d459c8ae1085e0b9a598c061051e02b40538b3102c62bca598c28f00c22b4c0938f0906a6105402f8b0907622aac55f80b701fa3cac586c21316352c0e086816295cf042c1f5841495af04340b44599857a351a147c35506b20ec41d98f09015a0a3c5908b370b3211b401080170792112c6d983ec9557008400b80e08b330d541ac8ad106a6105468780fb02162bc47908127016e36042c4861d0b32105c3488adf085e2ccc378c2fd06d51666056846c851f0d641d883b306a61bc414742e7815a3852147cf09082a03ec0128017068212a4282833d00c2017c1478b29161a2c0c56b8d0f02162be45628127008602dc6c085890b323414555853f05ce2cc456e851b04de13dc1fb4aab872e021c55542e7815a0b9c16b828305263754573428f9e12105401280170682128c282833d015a00841f783f308da13e4226853f1ae20a3c16b82e705d203a40874d71882a03ec797805f00aa2c1456786a5163e3ca4099824f1ae13cbe056846d07de009400b833d1e5e08dc1b980ad0042046c2d14f2f8042008c12082ad04f13ae605682e705b12b7602a824f04361a8c73146f187d22b741aa83b31e121b143784df78cea35ee2ec82448de33c241ff82808db33ae429246c58a0e14fc15886f70d921b1436c8525066619d437886550332132c2504add86aa0d6428383b1076602b4053805f00aa008400b8b05159e2c841f583e915721a946fb8f291dae14fc158809302362a8c56e803d010e04b46bd4df787623cb402f8b051e5237da796c0ad014e03ec0b48f0e9bef2b3c55c80b7015a029c1ff8f2b02d2049c5774b25810e37dc06d46a580e601e43528aa307262c92795cd6307fe1a7a794c213162d3c9e78f8b229e4b03440a3810e9d87132c7614f2180c23c84791c35906b62f8a790c061157b2afc1aa8abc81db03bc0768d669e3f0d641ad8cd89e3b1574305834c9e37035c1f14f199b6215740dd861a9e2f018402f8b0918fa073c64c4c7f80be2c2c63f8c9b839e326a78aceb504893c4e6bb82229e230ad413746ff8dfe035c3854f099e1203ec1fe8c230a523c34787cf0f1e222ae407e8ace9e232bbc787cf0f0202040c5ce4f0f975a03fc5fd4f0d8042005c0734f0b81fe3082611c0ad014e058a5eecb29184603fc5ee4f0988161aa2783c10102062e82782c2ad05e13b6e76d86a89e073a946c84f01846e09ba77fc061183e2c8c0808c669dfb))) (q (ReplayFast.packedGroup 6 0x334409a80f0875f018435c8529006e017c6078c99016e018402f8c0f021a1a7c02a8aad00d215742c38a9319560854099861b075e0e8c3588b85072632c2549c06100be303c08682eb0b0a2b5c126847f01e204d465a458585d609ea2bdc6a301420184086805f19663bec66742ed814202b4053810d02c61a8c03080a1021a2a4c05680a7090202ee176853e814301840508c5f00c60284351806117fa02dc068857b00be315c6bf855f0b56160c682803701b60f6463a805f00c2315c0e68353014e009400b835b17521c2c19e834118a20de4249816f010e06746ec8b768143018c351803706a6018402f81030b0a027c05081270252307c6078c2d182e0d6c51e8d7f039a309c2ae855f0ace14a46b485830c5e2c941ec80db001e02ec0de82550eb6103c35e4b25804a005c5ef833c8b0b1a8c031810300c2017c2c28cb3185a333c591c0b715cd16163518063020600dc1a9806100be0d6c51e814f0b4a36142c28069155a2c946bf8c0f164632b2592c0611992305c591c70b016e0f6406d4af380c2017c77b8ca0947b11bc51e4af1816e35d2573cd751afd2b861f4833c95bb11341ce4ac5947a1baa560c0ad014e008400b8c2f01252afe6d28d7e955b312c0308f170396321a351c06100c62c8c56980b70d462bcc07e81271b02162c2d28aad08de0184569812701fa053a558c5a5029d2ab60308ad300c62c8c3518af3024e02dc07e8d810b16169459d814f147b11cc0d94a3b814e005c10080928eb301dc0ba854a8e2700f404346a380c22b4c05b810d00be01845848ad3015a029c0108dcd02c22cf4175813516362cb459d8213049e0e9c097854d15c21a8c35a811a8d8b00f406d4293815a0084149811a8447009400b844f186d03de01e8b2481c713cc1f6406381c6018c030822300c6038c38980f68d7f0184321caf115ee0d54579461186aa2c2a2abcaa906aa2a921f3cb1906aa2c721a7c07300aa084c5fa8d5686970184111cb2316420d5459341b995a206b61aa8ad481ef3c8456140e381ee0d6c071806119c21c4c5f54169849e19e2085c1f1011103de030806301c633643898be281c70d641ab806300c22f9c071810b1749038e0d6845706b20d5c1d6806306a6018402f8cdd185632bc2948bed082a0f9c1fb851b15ce040435e8add0cda1afa031c353004a005c031833d07fe005c1a9802500c603dc294833d07ca06b422b806107ee146c13e406381ee008400b80e302d206b411183ad01ee017c561852917422f1451e8a3b026a0d2c5ad839317de0bf45e980790426073402a8a951af203ec031860f01820d3c00781b90a990d2e1bc8bd3006a017c5e28055002e008c0e68213069615145de81e70952069a0b4c1ad04460eb407b835306b205a4199855708de11cc6878ab08aaf155c3088aad026a0de402a8be88aaf01cc03c8a9707262b020b4c22306b206b41bc83ad02d21844556813500aa0ee431486431d12186c2328ac100e6105c7758a9682d3009400b835306820fa407b822306b214a41bc8315035a02b4053846f08e62ac408686c502d1088e07b81ad00c2088c5f5855708de11cc5e58bae8aaf018455f87590a522e7c09a83a700be2f0c1a98055004a005c56285571af215fc6c285b10c5e2eec19f8bdf86f20ee25ddc4a91776072c0b78db10d1206f407d8baf049a093c13d82eb17bd2fa62bf862f07712b1620b80610eb22e7c09a83a700aa2b1405142ed85da05825e8c16f03792b160538061002e01cc03c8b5717d20e4c04a475980be01845e1821317a1155e030807300f22d5c7758be884471d6407b41098aae149207bc06101ee0fac55c8bd906b22f6a07bc1ad06a6017c02a8ac5075a088c5ed8b271842329409a870b0212324477c8c6b0072072c034855d0c16161c07b80f30012004478c834e84472b141ac822315712b16030822317b104260848ac498ef13dc639c4f107ed31c62ab83dc952b0734109861b1ac61574001806895272a541ad8a9298df3ad42504b859896018402f8c7d170a00e40f886711b4a01a2625c1cd1e2d1a4e3498d92986f114419e4c2f855e046a612c0a7002e02521a5c21302de07c42a28089069615b42d881be97eb008c0f381e517ea2a6c0f48a9e97eb07ac0f88afa97e3009400b85070a0a0d0255dcb3f06fe2aa2173c43f1d5506b60d68abb05cd2fb61fc8f0c97633a346c84ba998e20d646394ac587d63c323acc3eb0eb12aee1fc82228eb3042c78640e387d6042c07141ad835a3c243ad87590a1a147c3398cf90a821d72557c1cb19211ad628d8f008c3319d42ec8eb285cf18641738061157e06b456281ad05ce01845f5861907fe018455f8f2100be2f0c1a9870b155e2eea30cc2e700c22afc5f5835b1e422fb45cf805f178606b41a9847f175e049c0808619081e1c2c5dd8d871b6118660308abf173e2fb423f8baf02022f6429486bd07f21acc23386bf0d6a364c21f86750c660f8a173c619035a0b9c55d4711839a1c4255dc35706b22aec5f34ac58d6e019c3884abb95761ae45de4abb80be2f14557c1cb0e210b9e1a9861906ae0d645f883f900be119c5d08bc517ce1c2c23f8bbd05ce2ec45d48f07017e35d46d846198c3219362018f088c3306b4562805f156a2ab45088ab90c32119c23f847d15622b0c09383a50c220b9c29f8aaf00ea) (q (ReplayFast.packedGroup 6 0xd7c01b8479044602ea1a7c0230a52025c18a80150142018c2b586bd0d76143428f867b0c2e0d3c1af4585887e0efc1ee4479816e1adc20a847907b206cc176456b81fe2bda2a0c75301ae1cb21dcc0150d510d2e33a843f077e0d2a060ccfb0a81025e00a8063004a005c04b80fd147a1adc0608e5e81b700f46fe40c1802a018c06083331db50306031809701fa00541a98a3d0d6e009400b83f90681025e050835906a60054031802301a2036c2b58c23153214a420a8aed012e0de41c98d7115ea01e417e80c11dea2ba2060c0a106b2017c57580230a52285c50d83a5002a018c05b804302de07242a480c10c5204d458683b8812f017c5758213014e009400b833f012e124c25481e715d2010c0b781c9033a16a42d68d690ba606f4110824d05ba09ea2b5c0db01420d4c00a8023044615ac5f88583815a029c05d456b804a005c72f835915320e4c57a82fd06f20e9423783b902c31a7c31540db80c6028400a8edb007a0d6402f80db02c20de41998c2315d63bd45768ae9042607242b5416186a6036c01280630142005401e80b7002e0cfc249807306b2017c6118aeb09522ba4576816f042607240f8819d0b5235a42a48349037d036e031801500ab0fe476d40158142018c011858502c2160c086805f002a2bac51e805f021a2bac09380fb0d49005620280a100c6008c2c280db02c2160c1d2810d01f602dc02a83ff081600540938a3d1b021a9c3ad858b1662358c2d2821302a21554292401586a6009400b833d06f20e9405b805515ea01e417e870b15d2010c0b780150b2e0db2308c68708f5160e0868af7163a2cfc1d4807900be2c2c07d858282c3036c1a98025002e05841ff833c82c3036c1c983530b0a008c086805f02c201cc5548a99153a2a8451e86a7081e1c2c54d81c90d41058606d839306f21614011810d0142018c056802102c22bdc5768a99074a184409a812d15f21ac456c4611807a017c575821300aa15140f886b915d1058606d839306f2161407d8063016e028402f861115522a7455083a502c11ac6217811c8c23049c07d8063016e35ac3894583816e058609381608aaf049c6b143e7834612aa06dc0a10b0a0f9c011810d0d7e049c07d8063016e1ac46f580ad05ba0b7c59780db15ca0b5a06dcb35008a0be40938611016e01543628d050b061d642a58b1502de2c0406d8319010e36ac2ab46c58b123602358c5850046043435f812701f6018c51e86a5829e049c05b8d9c8d470934169461180be1844583458581420d641ab8063006e008c08680fb00be0d3c2c28caf15e201a435c8c7e8b0b0d64591858515e236c4644458586ae0d6405b86b915ce33321a7c35706b200dc05b806100be2ea462c858516f21ae41a78c528b0b161435c8c528b0b017c62c803700aa05bc612839318f2318403c82fd1cde35fa1a7c16f039601cc6d8855d0b0e35a42a48d810692027c0df428f81420d6403180b706a60a3c1f4868d01e6009400b833d06f200dc02f85890b1a34142b1808700d22e1c0e5870b16fd0a3e21d80a106b20d5c0118063015a0084294828f089a114c08e8c4d0d221bdc36f8525077e31c21a5c63307b90a3e21d802301420d5c1ac852900be32bc09380a700aa005c04a8b9b00e61bac37b85250cfa193c23a83ad152a33320d9cdf50b1105861098d628047018c0d980a100462b3c1ac8f0a8047018c0d980ff069606cc03180d11e1e03ec05680a702c20a3c16e81b300c603fc1a980fb01a23c3c5118b2700462bfc05083a500be2c14111847f1652161409a8aa31dae2c5c0e4834e851f06cc07d806301a2308c78740238366018c06883530e16008c1fc8f2c80470d4c254870b07d206cc03180ff1446005c0118d19035506ce35181b300c62b3c05b8b2701420e94147813500be2c147948d628d4706cc0508b2706aa2c8403986a515460de4612428f8d4606cc0508b2700be2ca423f828f1e121d6c362873b04ce0ad435846c59e121d6c567805f160a093c358c6930eb91a8e0d98b2700c62b3c05b8aef024e28f46b08acf024e2ac234fc61d06d91a360128017072e2b820d9c0a106b2018402f81b3174a32946d886b9192106ce2af81b30d1a018c0508359184202dc1a985831a0a00dc01280170d3e0cf461283d90d8a2e6234fc3790726021c5cc468d80c602841ac8c21016e017c652855f0aba00dc1a98055004a005c672807905fa15243ac8c9119721c2c25483e9067e28ec1ce45af824e0ebe05b8d8085db04d46c041b381420d5c1ac8cdc8143018435182ed01423c7c67040a180c601841768c1f0d4603fc02f8ca1002e008c050855d1b6239b464740a185da1a8c0308c1f014233840d9847f19c604d41d38cc300c2017c6508055039a084c2d741b38d460bb40308063183e03fc670805f194201540d98ce3026a0e9c6618af3042635fc2d7855c83670bb40d98061198506ce351806105da338422b81b300be1c4465042ed86a60bb45f880630d460284030810d0a521ae455683af01fe305c604868d0b0a2d9a346c06100be03fc607810d006e05bc109868d0af60b742b685b1037a093413d4585815a029c00b816102c6024c2408d188af707c404243af8d46018c050806105da1ae45568529021a00dc2bd80690aba161c1d78efb182e02dc7098e7b198e2b5c2c2847f049a) (ReplayFast.packedGroup 6 0x14046894c538cfe389a628c50b1d2912be28d84ae989b064c1224c4b83262bd256ac50f15a91d663ac84cf09b63a5261bcd93185f340433a84df1af5309626a8f14984714ac28584c917f92d066748cef06ae2d02396c72d0a49307e0cc8197110d306622d8582982f06640cb888a982321bc21e8866981f250c22089548c4f13ec3134c0b8fe610f43f8475989f61d62604c50708a63b5a5ffc3b308e92ff627d852097f313d41514bf5846e16a25f8c30317db014419f49f98a1614344fc4be982961dea464c19311912f8e75b824a97c318ec4054bdf90a611144374bd387fe1eba5e5c2c10a462914339847119f2199a5e2c86b088a213a5e1c82f177b11144144bbb90e2111442a4baf8fe611143f64ba588960f245d0c053009e0fb25cfc21f1a0d2e6e280865096ff2dfc42b45558aaa147a5c2cd2f1b252dfe21e885896f3132c3284b779d76196a5b3c53d023a0aa24f9c43f088e27ca59fc43f088e2502598c31d07b917ee32b85fa965f014c1a04577845a15da596c43f0886218a592c0d70d192b3608e8acd054d2c8e75383e2962b065c44646498c9219ca586c4870a1a3402581c22d0a2a154a308c14b0c212c0627f8e52958b035c3b6463b958a148a2cac4430fe5041e31d8595020d2be62818ed695ef012c04d4af5845a0912188c02f003e0c42579c14709050f9e156823705960a92188c31106060f9a578c4ab09720cf2576c84d1092111442c484d888e110c4264aeb80960252570c22d15c12ba61608d1e95cf196c32e85e10c722b9c124468d9d521a32573c4e107c12b9627f862695c306341224ad987ae04642194ad7832e3962085c3b302152b562808520959b04747024acb846e0b441514ac99a360a8c09f811c958f345424d4ac5845a37da560c09104152afe14686ce95631cb428f4aad8a56184254ec3ff01c12a6615886bc95270314070474989f613f44b14015802a1d22522c2c10d6d039e016801f01cd28f627082449477144c1608542943734e46f94a17857a364c69b8df292a336446a28d928b5b16b434c475d9a76150a346c51f0cea1764319868c87bf13841ef475b9bee14923acc6510b4e19d46998e2e8eab102c07247538a522bba39dce7f15711cbe06b877c8e5b1c1c33a441d877e1072392c3bf083a142c7114713806208fc388c3d309f11c2e06b876a8dff13cc06746d587a6033a362c01f03511afe71a83e28d7b140c29f46bb9a5a149235cc2bd1371186630c85228d6f38a429146b3834212aa358c4fb09fe2542357c139015d1aa606b87748d4f005439246a5802a1b5234fc5ad0bdd1a361ef84e1048d1a1e295850b0a41189e6ca85248beb142c28789188b5b19dc6c9410b8636189a01fc03f021516ae2268eca8b53141c76a419d874606722c8c14117c1160e16086668b03050c16c457b887e38ca146c07500ee0a322b5c52b0cd115060cc81fa895f08dc1344479832a132c72c44658056006c0d4440f82f2070a1dcc00d06990d3e6af806a869707a46b94349828611b2147c04f01d1069e254817b034d088e1e4843281d7050407540c18a1603020cec2fb06f60daa076c2db05b20ab415440c3818603b43e581970fb903b60c981950fe9030e3d887c503321eca050c01f01c1025e0f0820681270134049406385f20e94706856d004b183c1a640238992126200bc50d090e3b6428f4015802a008c05080ad014e025c00b802516062b1a02ac3e90a7d00961ac80ad014e2c0c5ff401781da0054050806300be088c01b83590206005c1bc802518222dac0438abf183100961a980250d1a0152012c35306ae030c29f401786a6040c1ac8037014e017c012801700aa304419f84930952302c60c81cb02de36c42af8d050b5615ec0ce8de316d5088e00a8097044503b6011809717960054050806301da2b1c111cac515a906e62b4860106d903b65e580d100be00dc1ac805518221ae460581cb17fe3c1c6d8855d0abe341460c8d6900be30440b78213037e0d242bd8b6b15822fe403a80b90a91030e5f88a44812f005404b80a100aa030c35c8ac88187005404b8063080a2b3402f8acb03921abc1fc86fe812f0d4c050801500aa008c03180d100be009400b803706b2304404b8bff1e0e030c207833d0e160de46058db10aba157c3008d05010e2dac72a8c3107520bf41b640c3802a02841ac8c19002a02841ac805f1df6304204bc22317e204342c1405583720d5c1ac8c2a802b0284030809700aa0d5c1ac801501da2ea423f8ce9026a030a076c0a100aa0d5c1ac809700be32bc03180ff1646333200ac023014201541ac80970a52018c07f8037002a03441a9841501da0f1c33e83ed0c9e0a3c23c415188a60fb2061c46f00c6015407f80a106ae005405b83ad05da0fe42c884030d6617d435e84650696149205dc355168101560318015012e0ee407e8055015a029c0b186be812f00540118063062a025c29480bb01fa1af406180230a52005403180bb01fa049c05b8353006e054420a83d90b01054623780bb00c6008c294801501fa049c05b8d810b1616940a882dd050102ee00a834f0176308c1fc8097062a018c07f835f0c2e19ec02f8023161614a40508541095e147c3aa80d70e5d02ee1a9802317e20d3c2948097062a005403180ad014e1af435d850d0a3e19ec33e86170c9e)))) (q (q (ReplayFast.packedGroup 6 0x330a055c0ab010201f46ea4afd83da07ac5db4afb98c6040460d4aa180fe01f411b8d1a95372bec57e8a9b03d22a8257ec1eb03da2bf2587c3fd0681191e03f807d0c8d2bee54f8afb03e22c3a7adc02f005a0902071c4530666038c71e4f59903a110c40c4f5790be110c4374f558a6a3c627a9c44310b53d4640d843f10313d3e40d843d1039317e018811918bd3d36222881c9e9700b40f0823f1bf2346c08c83769e9301fc0408df88d670ce43594f47891a067c71e4e6f857a39bc58e4f4588ae38da6bdc6551af6137c24e4f43899230927a0c877032e1f226f8c3931c31307e44a895b032a237a482c0531be20d02464cc1f1192241279fc1970f853cf626f82449b7736ec7524e4d8996393279dc60b0c053ce61c983429e6f121c7504f3582f6370a799c07f0102131a798c85f01ae1fe2797c1971a59334628a8cd09e5b33d4795c1d7040d3ca62d18f2181d610c2726c199184938c67268e309bcf00746f34f19832e3092388c71100611566162850f1cc615646c94f17879e0c3a731c1b71cc53006096812502623002789c2111b95088677b81cf044130de28584cb186d3c36283844b0a7d351e22d8d469e1714043fc4f07858a08d414340c9818a03242194e5f8a2a06dc72f488b919a22640cc888a9e03064c0ca89629def00e477b4eff9b9a038277ecd3901c13bee05f81149df3105c08e418983120792110cd770441359610a8d649def073c0344ef5806a01aa769c01b1da53bc611a82889dab050408d44a780ee01d45b641ab894e06aa2e0c17103d21702769c02d067d15ce30485729d97211c41f845b10793abe40487c3036e21b22a7c83710e2052c3be425784ae3abc02c854e985f0dcc2d14c25985e13446124c2f985e147a75dcf1300d915de280857691d7363c4754eb987460eda0d5c05303553a4627e8e9109a2133c5634eaf84a6095c0998d808cc7198c69e4eab85620bc26e1c0531b8534d62898d350ccd15e602b85789d5306140e14ea7826a0eba752c3a905fa0d32174c2e90a7d3a3e09a80f89cdf39bc2fc42238896088a746c037069d3a26221868c9cff0adc7364e7b888a1942737c5ed1cdb08bc1444e63846a094a730c1110cdd33c6297822f0aa5152601c854919e1397e11a82b704a538961578e2496ff0e9477845af81fa16ba186c45706192cb65968b7e812f0abc04b4b3f88922cfa4d9c52b13651d2628087489caf016c78c44ad80b212b270bc35b01e700ec035400382023bc41ac858d01e600440018e1696f313f45bc4e5388ea395c69e4e4789fa3a3a722c4410b4d38d622d86669c6701ec040839e9c5f01f404084368e2302b43884e2984be13e2630c4ef09e2033a607cc61181d1e4615e879093bb07041334997932e27721d5c48d0755389e24484aa99b3146c66c4e23857a1d746c74b3f88ce38b24a5cb3f1296110449f4e1d845e37a270ac4050501381619983a0936714b429789b29bfb0cb41e583ec9bef135469e4df59bc625ba6f5c1d71be5260615e89809b8702046e14de9857a0a226f1c0ad1bb30f3c7694dd58c8a10d26e6c02b1c39370e1818030875700740178af0861b0eac1864d5788b60302187c30f06ed10662f6866b08320a22358c5010d61333e2898e3e932f26f415b8996963b0af4171498198fa39746c7496d8912131c0bd8d8686df0dbc1cc48cb963a33341ab8cce917b133445e48b5916a232c1d988ba9153355c4c0489f857a25b2308c4450c212276454889d113d35866b08aff1dfa31ea6d9c1931b63087c0fb4da7832607426cfc1931b1d231e4618585118d367605482d69b2b0fbc1f98d108e23146c3884d8783ca131a290c4fb132a1482056c2391b29017e02f80ac9ac3361c6b04d95847600c2454c2c1058a22a254ac05b1529267e2228d8a9303267c16289809b170ecc23d4d87839e072458243d38a360f4c11d84f89aeb115c0604d73845e1d6a134c51b09ee09a26b5c2bd050d1e7615b879c9ac3325477e8b169aaf0b0415e89769a770af41438d9f0a8d34e606380c909f134de1e8831284eb09d41344a1b9b1e0af450d4d2f845e08b44b94d2d9d5e364a677ccef147534ae11a8d1f836e34aa505c8cb036e282a056c0ad05ae099a642c46907ed2f8e0cc8be298df090c1f04c2b98de0912613cc2b15a20d646134c37833230da603c0a905b105a657f8c0718f632146458169189d17362e681fc95e7115c5794d1586363b0a612cc250935344e19483ec99f7014c6f44657899613f40cc85a70cae34cc125824501a2137c67d83ec8aef143c2bb4d079d4a0f8258ac199162a23921efc0d70b4e315c31a83de99f70c5424f4cef9a762bd22e6c5cd0cb91e060ca878099d30c742c2441f863a107a671cd3f1cba091a668c1b70965107e668841e871339141c44b2381ae2c8a343c4fb0d0d33661e884f899a318fc31a8584998f13846264cc381ae3a9c17346118766184265cc3150b0932d632886970a8d32c606b82e69957052c17246258c4a18da644c50f1911326618c8c899c6a1612643cd2f0a3d107e1df841e867b0074017833c9603134c5804c5398a6178412284db09aa14824c4c50f0a1a262263fc22d0a1e094a63ec21f05c131e622183e298e3316415149958a16143c286899498c3111421e894098bf0a94153807f18b308f411f803098af) (q (ReplayFast.packedGroup 6 0x4cc0bd8d790b62162c0f48b4b049e0d2c0078ee283d3077454b81e90072103c5a441e983ba2d0c5a98133152e015c0bd861b0aba07a45aa8d5504422d1c2078261169107a654b803b03d105ee0ee8b53168600a4053802100ee01e4000800b169a2d6410d8b4902f6370c5aa829303d215746b4834b081e2d2a1a5c24f03790a4e54b81cd03862d2a0f4c029152e0a140348e7703d1086e0ee8b4316a62a5c0e7821b1696093c381421b9cba07765a981dd04362d2a078c10101e10986149802881e303c46af8ef68437086c03b8e6a84372d0c0998a9700ae186c2ae8b5b04362d3c5aa8285039e35345a4421b968604cc54b80570052186c2ae80a7014a00845188b4f01662d4412d826104362d24149c9bb04cb0d8c5ab421b82f228020eecb43035e2d4c01081230a3604bc1378b4500c308dc08d4029805207741328b56805300a45a6807f03ba2d5c0308123015d00a65ad821b03ba2d5c5a780291696084c54b81cd00ae01dc6bc8d85050a2d541808351152e2d3c0148b4b039a2d6c6c2828516aa07741b08b56850b00ec1ad806c84cb0fc45a1813516b9086e10d8b5d074e2d6a10dc1dd030503be0778b4283bb2d6c5a780291696084c54b81cd02460d641d281dd169a01fc0578b4304ca1a8410d426582660a145a941dd83ba2d4c1328b43050b00840918a31025a04d45a28b5d00fa02bc149853f084e0472132c029169601dc1d28a9706b22d3c10981cd0437015c6f241dd80522d2c03b83a5152e0d645a78213039a015c0ee8de48053048c014421980760d6c6ef418586b201b2065cdbb00d902d60c281c0813f3a1c5a2402191022d5c0108027874a2d6a010cb43043602d401080270246283c057809f1cee2d1c54b81010aad027e04f8219168d027e1328a0f050a2d2c4408b571686016410d899d152e2d3c6f2809f0c2618546ad8567069e03bc037409f91022d5c4ce80cb16ba099454b8b43043601645078de506962d140168ea5069a2d6400982f9085e0ddc5aa8391013d099614282e9169508664408b570aca2d0a065c02b0e262d2c6c18713169608645a1813506962d1406680cb043602d40158a310a9a01dc03c8b4d16b2070c262826509f108665a980b516863184747858b0e262d2c09a8059043239aa630c7131696093401581c28e272a5c3898a0f80ee01e46848b4c8e272d0c10d813516a202d46b1854d01f60404126824f168e375c5a9434b968628c4091811118c2283c126834b1696093c3898b529a13130c5ac4713804e0084016801b00563d9c38982da941f2d3c1a58b4b11022d5c5a18021004e048c50783a5015e39dc54b8679168d0d2e088802b0696070a507cb4300ea04b405a821b0a99220601686d586ca0d42256c29f16990d3e0e681bb000a06f21a5c23b0da90ba61748b4e8437086c142c02b0381086e6848b4a841304ac50741bb839a01b20dac4ad0699048e54b812316b60d2c5ab835b06c62d52091cb5b02460e9c5ae834b03070fc45ab412382462a5a0c0c62f0b65048e0dd8b4703022d2c0918075000200245a2813f16862d4c080834f1c25048e0c08b4b1a12060c0c08b4b024606d20ddc18303022d2c091813902762a5c5a28b5300ea086c0dacdc5039a2d3a0c1ca9706962d5c5ad81811696016c091818311020d44341830116b201e473c8574830706045a5821b037606d45a98209050a060a440c34b06ca2d5a1a5c34b16851a3e1aa8e0086972d6c1a58b47074a15960018a9686972d6c1d28181169604e409d8b45025e2d4a142cd5f00dd082609d81e984422d1a0c1c13b027e2d1c3478b42830307040c0834b168506060bc8181169a060c7b58b47027204ec5a282ab16a60a145a68b49169e08240f4888086972a5c7b58101038205e40c08b49169a00e4034855d0aca161c2a88e7106962d4a738c1231b0204fc7384f6b952e35347b5434b86962d3a7b5cb49039e2d3a735ce8b16991a3e3478b449cbb071c03b8b4c9b0709340e142fb87460bec1b64d0984262d3a602c3f116b908860808b4283b308440f482211b060762507c3a71a11086603b82191af1280668e8e6a93b708441098b4d1d162d2a4ddce77152e26740e78cec933b0d6454b499384ba2d42174c1cd152d027e1bc809f16a607760998b42813f027c0918a3105d20b5c2618283076e2d340ee862a92ff31f472e8c4c91fb132c47e497592ca28043468a0e91fb132447e46b98d7227623d0c99313b60adc4dd479d8f3a25fc162899c8f3b0b0415e89748f2f1e443ce87a08f231e443cb49979152265a4cdc523132525f64be82c513352d8e204828096bf0abc7b541ed96be07b40f48b6296bf2d7c0f58c049ef71d8c3eb80d70f953de673c8be697df3de45f7837f16b53de61c2837b16b1377e6ef8eb89eef0bec7bb416182c20eda79cc04d0a0a141c79c4f7786f6058475c40e980a203a279cc3031e713ae61bd8eb89eeb03ec0724f739dba1d947b8c1970ec13dbe6b184ad1edb00441a64f6b9a3604fc15147938ef2217406b87f68f231e443c94f698e5e1fea7b1cf630ec13d9e27a84c101d925ce15e82c112e53d9622187be9ec71f0c0a587b89ec311b405580ae9ebf032c08d489f8582227a7aec4cd03f53ab66ca81a28dc7007401783408dbb1b8c22384430dba3ab43774e3388a60ccc7194dd5845e) (ReplayFast.packedGroup 6 0x24e418c850b0d7d1e8626489230d72101476e853508060abc43a868d135e25444ba46b99246132420b82af056224c440f86b908121e844ad883110ea132442d822f0992035443b886b1b260af469687af0cea19fc23085ed0bfe029c6d0495b89921fd23d0c4c90a6a25d43fa84c9055e207c4a888748d73132440f8edd0a6a25d435c89510f4124c626489230562102c0728edd055e14ec294893105aa1e745ea493181ca3b7428b83cf016a08ac418895b1262207a4adc1650a9e2eb2498cedd0fea21ac15e8ce30eed1e864b2893112b51e763ce87a092470abc158853d1245249e0888e389247132443b83fd07fe0fec1fc84c910ea21ac3d784571c5a04444938923126324c45aa878e924f13246c986750bda249c70e881e924f132441847af899214d43498d930cfa193c3d78bff057a27023d7c4c90a6a268c5ff89b48d7326e44ec8a090f5e1ae44b1822f19c512b674a892681bf12b421b40dd81ba037c0184b5582962b02598c44316611bc61d486f096a70dec17d468f874a1a3a5a8c4531a2506ae0bf81aa969f00d403644a780e6129a20cc52f08312ba62958ae889c713fc271406386aa018a5a6c50118a515062658540969711245b3436f889a0dba5a4c2b1041d2d1e28d8c84821711140854b45816238625a1c04f1a852c5e026830307260cfa57dcf2719c12b26222831f1c612b0658e8d971b252a5e5808bfc952b19d42f68ef08a2b14547314a3185422b0462c459f8b3e083a26bcbfd0a3e135c76c4a0f88f217ec6d14a058a523a4a500c04d1dc90d16283834493b7114424149c5974a37820fac2b105dd07be0f781f5190126ee57d8b1e81cf0fac073499d80ee36220f6c0511c15020e04181ed16c1264e6e6828e8317078c0c540b5816a09aa440cc550f3330340808b0485b304fc16c47978a1e2ff23c8c1af1e211de60cb86688e2714bc11a866a8e070f3c71b46a38c661404637866a8d13090c6f480b9014d11c634984711dbd029e6f98de9014e399a1dbc3a5076d19a628086690a6e19642f086888d43132c0cc86550bb21a2679e849a8c2713442a145e5804e13cc61745db80b2015c08245cb857a1a1c6c986930cfe11c42e545cd857a16fc34945cb8bfe2c722d8cd350d2e1a742ec85ed0bfe16c46c845bf88ae11c471681111cdd16d628982c1045a140429586510a6e0f1462b85e50bf217c422d8e3f0b632c743488de887bf110c28083de8b3f06946d681a88b3b33ac2634597888a2ffa001c3a50005163e093814e8b03035c41545659b1e092c06b88188ac308bc61544af87920dcc79483ec883f140c25d87610eda1de40cb8487095e1324265876f0ec6107c12285dd0cb2127418e83fd0ee1107e115822f0ed207847158d1b08a2113422981110eea1dcc3b8877d08b6107a257c761032e1de428185011cb2197432c85ff0b7a17846c7824515ea1da426d87670cd210ec7158763043e369c63e81af056a14a425743b18762117c5c244ad823604840a08430884f2cd41be8b3287133b0461440e780a2039c1a04083810607b460181f118250dae058809886c30adc16289c4869f169c26b849886970abc0f08f4b15910ba61588f0c85a73c842e14293818a04e408e42858162012404a420d898e3bac1064265888a0ecc1c48d8a84c300bc0f2424f832e060c12542218922009a10dcb17198a0d6c66041e98b9a126a0eec52f17f907660f082af0419054619a8150837f135c68041bd8a1a142c50241839d6a1272050c02d014105ee06b87f082f30d94341416d81023a02096cc2117b603fc593412383ee172c12240ef8bb6312a053c59d0229027e0f084c6805300c424881e3004f0dcc2634021874e04dc30d400f81f60394787400b8f221e5c16082c50f31001e1d3837d083604542cf8d5d0b2e15bc1b58007010d001600289db169d00160148005004e2d5c007800b1ced003e059802880170e9c6024005801e00145a58993038900160078b43152e008409182e9000a2d240b780a70aba16fc6b481bd049a2d440058b4f03b22d3407782eb168e1a2403a809e81df2a5c0918005169205bc00782e9014e15746b481bd049a002c2df8b4f03b22d340df8b4302f20b4c72b812d1689002e5a18005169205bc17480a70aba35a40de8b51001e2a5c02b810101de2d1c30d82eb0015029e0028b49152e00e41748b43005201a40808b471cee0a140c2826516a900161748b430052029c54b802102f604045a38e77030615741428b55000a16d46ad861502da01dc03c8b4d1e6a2d620b6ca9700522d0c0808b471cee3b9c5ae83f116ae0d646d78184800b0ba40148b43152e05ec0808b471cee060c2ae828516aa014c002800f16a20bac07d8dda800b2a5c1428b550052029c052802102da0014018818506022d5a0c1c00f152e2d0c0bd8b5102022d1c17582e900ae00846b4800b0c3603bc0968d59168a3a1c5a6400b80ee01d40058b4d168a1a8c0de417b85d22d3c0ee82dd0ac20ba454b8069030600040bd41dd85d2003c5a1812302f205ec0968135168a2d740c1855d1ad2160412682d71ab212b20c1c0291686049c5a38e77026a2d7454b806f133a060a0bdcb4f16862a5454b417996862a5c03b8075013a2d345a286a30b1d003e5a781dd152e003c0e781cd05262d240bc8b4a801f2a5c02b8b4316a6))) (q (ReplayFast.packedGroup 6 0x94605f85b108d60abc128851b079e0ac429d8c2f1ebe2d8c05a430b86160d42410c82910aa242c42940bf904202fc20584bc817f248c2d8846b08ce094428d80bf079e1054157853b0a5202d47af8c2e9247248c2d8846b08ce094428d805f079e214c15882af0a7a14ec2948f09016a08e47b08d9d13b9248e410890f8a3a12f2485c7a1102d20862d8853d055e094402f82b10a7612dc41083cf06e612241e980de9043214c414881708ae27e428f867319f2166442a469f8d3e38722f7c51b1d9d16c612883cf0a7a390c0bc843084a302fc02f82af056209442d885ef0f5f0adc6da45ef8a7a1ebc0a385ef0e7f119c24145ef817e17bc42c80bf0b621ebc2f7886105620abc02f825102961dc4402840b0d72217a2f7c7af0e7e0ac4157805f017e094429a84170bde153c205822f10fa204434682550a461a4454a45ef8f5e1cfc2d882b1055e017c05f8251079e105c29e890b029617bc73681110866115c276876708161a4c40745ef8b6217bc33b88210ece102c6c9880e9217105c40484ed08ae38b40888e7f104317c434e8a3a8f5f0ac4157805f017e094439f85b10a6a0f3c20b853d05c617e42fe85ed0c9e39b40888b3f0866115c23b887109da202239fc7e505620abc02f80bf04a21cfc35c87fa8e7f1cfc20587f88e7f1cfc20187f88e7f0ac40b280bf01ca16c415882af00be094416a82b70eca09dc24646b98a260b1429e86930a3e115c33a8e2d0bda39822d8c2b1055e017c05f8251079e14f42d882b10ffe1ae4201873e8d7302fc35c82b1055e017c12882d502ca20dc15882c501ca09dc246876a8d73102c35c873f856220d235cc2b1055e017c05f82510a7a0f3c2d8c7ff0a1e147c33a8673106e17b467c82c50cde249c333425184a2204a2c1c5291759094629a82510fce0f3c2c1840b104a205c3fe882305823d14349458381ca15246db816505aa2eb45ea854f0016052c4b9425185aa100c202827b04a2242c4b88977095b152434642518fce03941168549173a2f5412882c1095a26f22a4c81901ae1da2276c2b7046a16c42c1448d97aa318c07e8c1a85a73b4c1f640bf817e07fe1fd80c987fa12f205fc3ff0562017c05f83330a7a0abc1fe832d06720f3c717853b0192115c244885510a61a4c41482bd05821cfc6fa40c9817e0cb41fd83cf019205a61a883f681930ac41fc8165017e0fac19983fd00be146c13d8f0f0edd02fe1e7853d07da0ffc05f84ed07e6032205fc53d07f60abc1fe83cf07da0fe41ff82d302d21a0c05f8ece82d314ec3598efc817f0ac429d84f5091a129405f8281016902fe15780eb05620b54158827b02ca070c0b48d611ec631945fd8c3518ce2bbc62a82f906ae01d405f854880bf14f415786b903fe0ff41e78e2f056214ec3d783f907da37f41ff83390946059402f827b10420b540b284a91ec63c3c0058b1f1916073c65f405f9bc60a0402f482185aa09ec6318f0f00151ebe29e82af0d7207fc1fe83fb079e38bc29d82d307f20ffc1f58aab01421ebc24486b31bc51ebe158827b055e0b540b286830f5e20842a788a9163e33544dd8cd306ae1e9a410c2d515de319c6318c6511520d5c4f647af8562265428f86750cfa176432787af0562059406882af1042243c49187f31a5e091a491c5350a7a0ecc5c2848908ae032635980c901c1243e3b68833904e052c41f48218a6a2bbc6338c6507060d5c23d883e8f5f05942a78aef18ce31941ab884683ff1ae425b81fe8ebb06343ae46898a22388a0ffc7af03fe1ae415782b10a7a14ec244882110461a2441a82af10461d766c7887d057a1d72344c6b903fe14ec29e82b1055e1ebc2448821106a105c43e8879057a14443ae8d910a861a5c34e85ed0bfe38746d08b1d024a1a223aec8790a221d72410c90f1042149433a86730cfa19fc2ec85ed19f2193c2ff8833103122c61168d1e9067105c6c8883312462182419c8b1137e27444e985810ab21e7c4bd8ed108ae119c2cb89ce9043208449788270f7220cc41b85591a9225443ff867d01ae193c3b58ed108ae119c2cb882e925f14d420b868d0a4a19d4339867d0cfe17b467c85e30c9e17fc491872f108e21ec49787c91da2397c408492f88ae119c492c59710e1248e11782bd1bd236842cc81310d11208629a88130d1a149406b82430ce619f44128769102a1edc41085e30c9e347c3fe8ed108ae119c2cb881c921f18ec3ad822b045e37643fe47af89721ae20ffc6b90a6a0abc15881ff126a226425c853d12d6249415e893b12ce14443d7845708ce257c1d98e528f5f259c49282bd079e38b421881110d06390c48b8ef11d3634aa0ffc6b9097207fc3f747a1857a1a4a35fc36507ed07fe15782b10a7a07fc29286750ce619f42f6863319f2193c35f8e2d1da2044413c84050f421ebc49089610cde24523d7c319133e3c9463c47a1923624f4337890e8d7f14d422b84670d4e2ffc3f546a7924224bc2cc896083ff039415783790d72122429e85250cea18cc35f81ff095634a420a8387967e119c707848283ff1a9c35c8489079e14f471782af056214ec0f384a91bda068469281ff05020dd46f181c50f420e0c1c38b988f432e4c65b8c9f007a35b235fc53507c614f429d8315070e12ac6f680048d73132429a89230d72100420184051dba1e844a7896512c6) (q (ReplayFast.packedGroup 6 0x1ba443882bd0a162b043d08d9308c634b434f81250cea19fc2f684190bfe0a1c0b98da104222672069c525042e017c0538105046a1bf437d843d01a60d4c117852f09f619d433e867f0bb2194432785ff1b1e042423b847b05c6116422e82b90aea132425c88768213029c158854f07fe218412a8f40820b08bc37286e710c621a415e8ac10f42364c22f869f029219d433f80b905760452069c217045e017c08280d301aa042415e8ac10f42364c22f869f046a052433a867f00ea045437282bb8bda17fc6ae82871e263682084c84710d20efc084887704ab16b4292410982122cc2129c865032e1f02069c10501a60ffc10b805f10ae218411ac45b0f41041606983ff014e216405380d307fe017c5968217045e14bc43185250c4e19d431985850eb60c540c684971c4e21aa069c21702ea017c0f3823504a62d540a580d310d210f476f852505760ae40a586750cfa19fc2ec85ed0b26193c2ff8d8f051a176c23d847705ca0e9c2e7854d039e0412129c6a5042e08bc0ba80d100be14f429d87730ece09543bb82530ee21e4c6a485ad8eb619d40c685778c66155e65c8e2684a7146c35683c704a60fb212acf710eb508d605386a90dd605d4068853d0a76202442c86ef0a360f1c1f6823510d6094e19c8dfd015a122427c4235814e085c1178f3f0eb5085e157805f1036029c40e82af1aae20920bac21702ea017c15780a71e9e206c3f38c890a5a0efc31d8ad5062a125c2bb818d103e1214255421785620abc0ba8813014e207440c83ff0ed2052c522882482eb0ac4126850f014e05d428f805f0ce633e4417882d037a38d441b4175846a143c0f382b70a461adc12a86750ce616bc2f685e30b1233d41298d7d042e05d40ed414f856e08d429186b704aa19d433f80fd025602dc2d785ed0bfe162c67a8ef105c2169403b82110d22155c22c814e825f0e8c097441f896e1ddc20f87648a933da443045458976205227fc3f901c913b627a86fe895b11c434940a7880a029a238cdc7037b1ebc0de8836878b34a407441bd858a1ffa075c37d07461512053c05f055e100c20083f9014e03ac0de83c510ce094442f827b10450f161ef8f51095a20620dec7f10ff21fbc3f387eb0a162b043d0851f028e115c33a86330b0a0c644ed87ec81d71fec20183f900be0abc43080eb10ce1dcc40d81bd02f62ec2075c43f01d612b441140eb84f603ac128427b9e060b9a075c43f0e5e1a32053c3f90806017c158882d105620d43f4876b087e2c9202fc2af0562029c02f83f901d609ec41b883510261fa43b5822f0b02314213dc40500bd03ae02f8405055e0fe459f811101d60f1413d84330a92035c34f8860878b03ac15783c508671fec3f383df857a19b21e2c2af00be2cfc08880eb0a7a100423383c50db220921e2cc510d3e08b42f787fc84f71df43b2869f0ed103ae053853d055e017c1fc84050802119c158887d0bde03aa128cf310ef503ae07282d504f622a43bd8bd5183603fc58f405f85620abc053805f01d6146c1ef83c50a5610cc27682510b961ff4160847115a913b61e282b1055e017c05380eb0a360f7c40986b90ffd10ce1e282b1055e017c05380eb0a360f7c40e86b910110f1643882b1106e0ac4157841700be029c07585090a360f7c1e287af10490f163fd8837104a2044297822f15aa2ec41e286b70d2209521efc87d10de14f43fc8835082e13b441183df101d05e6297882481d7029c157805f02f203ac43e8871104a2184297844315c903ae0bc853d01d6170c05382b1055e017c43e83ff07f613ec4388825106e1df4423852f0c220dcc42a417981d6029c1588179086620d2276c8230ff213b4407443389fe14f4053805f079e10cc22b8f0b0b860ffc2d6837317bd16b6295886f17d23afa27fc53d079e10cc15882af00be029c22b86b10a563d5c4118835057a32d20bcc4ff02f203ac158805f0a7a170c3438373177913fe0bc82b1105d05e629e83cf01d610cc22b82b1055e05e427f85ad0d4d13fe0bc82af00be12d62e587e682f314f407585c3055e05e425a84450b9a0dcc40b44b58a7a0f3c075843308ae1e84157881c82f3017c34340eb82f2115c27f80c109fe14ec1e782af02f211ac7af84f9090a03ac02f853d0b6a2eec438844310c20fb46b88315096a21da2dac2af104a13fc02f85b18a5e189a27fc0a710fa0abc0bc84570222029c158805f09fe0ffc41188350ff239bc5f4886e89ff14ac3588f570ca21a1434b85eb104620d415e8df71bd10f7e2df85b4878b0f14287851f0cea17b41ef88251cfe20da1efc66f1796204a1e2c7fd10221a7c3ff42518fce172c3f44179879e14f4218817907ed029e20182af04a2017c15880a70fce0ac4157805f04a2029c1fe8825103a206429583df08161da2053c52f07fa029c3f784ff0bf2102c2d840a787fa12ec20b840b0a0214bc05388491056216441d86110ee1029e11785010a5e213475886850a6e315c2f585ff01aa1e4c06b872f0a221dac15e83c51b422c7409580a68b631d943fd87f30b621fa227fc4ff0b2a19422d8c2bd1a7d094625d840307fa145c1e7853d1c5e0abc29d8e37185e11ac7af811b1e1213e400d84891bf616ac04780ae817f20ac221882e80bf02fc25d85b108ae0abc02f82b104a2208233ccc43186630fc5f9867915b5) (ReplayFast.packedGroup 6 0x3d9445f4979862a25aa4bbc0b1041525d674c8c7e92e30ffc13e496b89b22a5a4b3c8a70c76226a26cc4d907b9258e22187c2913b22742a14961888621c24afc2db05e1256e157894f91f6081a49ac08f073924c60af8eaa8b2b16543f7492f888e1ef245ec8bd1119249e282848907a523c64e384cd11e1248e05980ae84cf09c4167826692171f4c266883890a31f7c266885091f72bac10548c9867222a605685a8914b111c428489f899239ea426ce8b1a9a081a410c0c31771204e054846c8b3f0ac42cf47af8a0e0f2427c476b85a202ba22fc20708be082a3aec50b087a116c643472f87921cba3adc43f10c91cbe28389c48e27085401044d3859e02ba15dc4d30576277a369c2cd0da51c4621f83bf1a0e364237fc847108220543f58f2f0f751a5671a86679ca20ad40a38eaa8bd70efc34a4361858a33e42f5866708ae3bc40888222821304244bc810906c22662084c109056e227c4c240cf819e054401846fb907e111441c437f86fe1bde37b837d06f62e4a37bccdb070a2e5a213c42715760dec1c28aa686ff2e64672837f19b918860ca8479043e19742de8cf28a8b18842a246f18c4239ca2a7c6210a9d11ee310847a87ab18841ea44ed8c4213b21ccc62107311bbe3108b4281bb188406e42178c42085a375c62114611676310859c82db18840b646e98c42370a36fc6211d05122e310848a8db318847b046d38c4231c2364c6211bc50b3631082cc815b188405646b98c42316235bc6211d991ac63108e1e8b5b188470140af8c4202ba018c62100610f3631083cc89a7111c41c4023888e0c7c2d684d109a62ddc01146af892e1d6a356c0150a7d1a5638984950b0913be28286ad09de1a52356c62106e6122426381e3185e1a9c6988299066e0cac62f4029866a00a2353c621185e046471b8373053e1674701808d15b91a960f08bf9013d1a7e29588468d37026c763804b1c4d1a563108f49091219346988027066e078c14a847a8053188419f8c2f023200a2348c4f90d0b1884675464d889a14fa08fc29f023d109e2138aa48c431934310466f86ae32ba17cc2f90641190606b8bb08c431a941fd86208c63072450f46218802102437586f71db61b7c221868d0d91184613e82f28c1b040407e8a108bfb2efc55b81cb176d17be1ab8c748b9f112429f45cd8896392a2e5cd690aba06ea2dfc41706ed16d603c807517ed119e2338ece8b5f14b472245ad89922b22150c4f9054206222c1c50d0a1e22922bbc37d0ce115967a9886a8aaf232460f454f80fa1aba0dac015041d00367b7800d036910b6039807916e10c3e216830e8a9b0abc151454787460df41da8d9b011115161e683ec89db3364388447b89f20f561eb83d500610e26760838916d20e146184471824e300409a8c3a88c70e5c70c445f809606a222ec4450f85107e295852f1379107615781e10415106603a8694853b04fc14e8f5e837b11c40de8824873314f431082f502b23a0a1b7c487032e1272193c5071c0d0b9658a889b032a065c47242bb888e20ea15cc85f088e214a12acafd0009085e0568e2883070c9c1b741259a2e3722082c077042235e2069c07700e62e2a053c6f10c1a3a92049c39d01260e6202fc05f13ea1334483405f8996132447d4015855e017c0538015042e034c437810510be219c41183ff0ef6052c09285fd0c9e394443e412582962c7443e410581a60abc00a88230a5e029c02f8c110306041409288750ef21f1a092c10501a60abc00a88230a5e029c02f8c11030604940c68eb0824b060c28080d3002a029c15788230a5e017c60881050b4e18d415c410581a600540c182af1046085c3ae80d3002a041443a81250c72095215cc01501a6095602f855710cd0416092864101a6005443c82af1046060c24384c910a609543e383150209049634d80d3002a029c437821700be219c1578823024a21f212ac05f01a6005443380a710de386c1b4841d10f908d6288810788b634f2069c40b04aa08d415783fd042e060c15c810710321dc406985d91b2215940cb8287896e3b72069c14b0bf2034a083c2af0306085c1fe823504aa0ae4143841f0296019c65880d7020d0ae63db87611baa1efa143c2870572330c1178544857312ec41d428789761db212ac217046a017c05383fd03060ac4205825484f712dc432425590ae059407287730296035c2c1423580be029c157818310c60ff440e885904f6102c354421780be0ac441682b1002a085c41a83fd1055085e00a82b1106a0ac415781831026102c385827a840714b4297891e8307060c053805f055e0ac425d87e907fa1f9c3f987f10fd61fbc1df84b70fea2cc43188cf9024a1fea0b4c4b70fe9033609080cd005a05a20c1c0150ff105d60a0811e82e7080c10284ab1caa131a092c45b057a151a069c819163a218200ac0d3002a1b6410b4115900613244054109913e2692069c05f0fe2029c0694015802a017c3f880a7002a034e15882170fd21fcc11a87fa802b05d4068805f055e0ac429e80d3021204541e383ed07f637f419c86d3002a1ffc1e380ad0b52122c276811f02820d4472141158562034c41582b100be034c4168109022a063429285770ce904566b982168213034c10b82b110621ee40cb8d72820b065c0c18d8e81a7085c11784fb014e017c0f3810501a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a62c1804307f217042928d4500d117062c183f90a421fb427d850500aa0fe42c185250cea19dc2e0867b0c2e2ebc02183b30ca2227453445c1975e250c74e85af124225542258ed68b07015402185250cea17642c185c10a0a228447388f51c4e0fa476b88e90ab223da450c0550086149433a85d90b0617043ea80430a4a160c02a86750bb217043e68525008619ec30b858300aa19d42ec85c111360ecc57a889d9c4e071418a835f0396326a44dc3f90fb5170628284cd1896367c4b785c11c4d160e02180550f96389c28284cd1222160c2e0c3e91dad160e4a2891d0ab22522034c193189625ec5a6404387f2160c44d845d0a3e19d42ec889d17fa136c74a82450b06147c33e864f07fe010c34f852f07f2015416e851d04fa2a0c51285c114fe071c537821300d2040c3e1899f0f7922761ff87bb0a3a09f42c1851f0cfa193c02a83f90a0a389c1f488bd1dae19b415a82f3028e2274451899f114122762f487b691371174448868711351e0e34387fa8a13057c05742418d0e189c29788ae838717d45fe415b8efa1fec78d886080ab056c02a81c3002a141432641c382b6389c00a84890386071428e8279132a22720e1c2af03c2083202ace2702b6025c24485050a3a2b6402a83cf002a1e0c19e8d29048213e428481c304f2227628f867319f2358444e88a68f07056c00a8f0d00ab14740ad8ad91c4e025c282801500aa377429f845504f20b542408405001e002c3c18b5199aa335c1ac8b1e80ab389c0ad80150a0a015256cc3671c4d148634f86fb0c4d056e7a485050a42056c226853f09de0aca45cc7ef0fae312c402415b838a147413c8d611c4e0c542908333132a147c33a8633117105560aa815b015d22e63e085850f7d22c60c9863a8a43147471383150a42265428f86750c6622e44588ad892d72bb44b5868710c122c613c88b095b324bc4b58ab69173147413c88b10f5f1ebc3de48919122133443f48b1838a3582442c885099a22da3d7c4cd0f6114867a48e27065a0ce429087af0d7222c23d7cf490912389c19683390a42112c3d788b116a200c41f98ad891630acc7864521932a147c33985e307f222e42908bbb12f62f0c22e8c0f179622c443645218a422d56343852d10d122e61fc8e27065a0ffc1bb81650a6a14c47138ec7038a147413c8d6111723d8c3368c4f18d631745ba8c69042a399226cc4d90ca1229e33a85ed114e22bc79688b296a307140c54b438912141419e8d871bb23ba259ec855099a1f8a444c50b0a56364c5fe867511122de426488829173229c45e87969113222426688b896773d3440b4b1b8136026400d8b1a957b1f143e187bf00461ef2522c195158d23b6296852f11d9232e4658abd14892cde19b84aa966313f46dc49f793ee00c2169c3c707f60b4a58dc0a90235061601c8184961309545da49f787aa2c2247ec8fd13ed2c6601883750b392c560a587da9617121c2594afd95fa361a4b0c96110c125f63eb843f0fb125ce18a84ae856f0adc4b9897c95d320d40a5886e93ef27dc2668908940f14ac2968a0693ff169c4b589fe953713f479b4643938627b457489828bdf190c5d4835b0bdd109e559842701fe0e22151c2a3027e0aa2041c08301fe2a6a57ec02b01bd275e266884e936f1a0c1a8802f161526465778afd18c90986247826115b50ade4db89d7056e2642585c48f1b0d0426508810893ff14ac29689fe96130dd41894a1f943e217a581c4f31e660f3257ec35718cd2b1e27e8ac6941328245774afb805a112c1ba80de95cb1dc421f877289db3ccc2764adb86e2131a4f0c45b13c12b560a182da95a70fcc27c40078172001a564cf2317ce0d5c5f54ac3875a0e9c59d4abd86b60d646644ab5957a2b0a559cbef1ef22f923bac7750ef61dcc3ae877c94632acc0e48ab48f4b00b41a047958f2a2c120d6cc27146206b4569479b889e34623cacca106b2329205dcb3701762cf23c1c7830f4a1e9c3cd87950ab21ea2562c21300d128265048c6a95830d6c5cc4abb89522842034c1cd044e35dc0344aab8cde2aaa55bc68711852aae5858b0706aa2c22337c66f06b60d64656466f8cde32ca54bcb8706b62e0a54ac037006a0012522cb1906aa2c6a518c35b06ae30b2508cafb14222e8c5934a1f887e219a508cf1f06aa2c82504c35b18c927f60e0826a8b7316e40ea448b891622a2324c6490a3d27e6222844110c527d640b8441103527ce3f8843f0fdd1d6e3ad885a93df1aec4cf434f8cea19dc32a834e8bd718cc2f543e189ba0f823cfc0d10f3d277e07183331e8e06842a249dd9202312c461479f862a1732385c19715e9160638585810f3d24ce0db8932936b07344da49d9958a1faa4e9c50119e106fe26781be823f04fc08f46a5855e1a92216c075085927461e58b50869f13f41a746eb89f63c2a331c52b0cc50a5e14b86ea83d3132c0f441bf8a6206fa257c44d095d271e0958e08800f04c400349c58a022c0a4e0c52f1d6126fe09c86b0937b20c43bb814b10d526ee06885cc90bb2174221886c914b229442e49b98fde111c3f649b584263aea47dc2b111f637424d7c1590165268e4f989ef088227f24cec861088e21524ccc82b088e20a222ec45d0f79261642d8447109d1b4e15686d292f7200c222880892c720142238802925f24bc3df48bf92c6) (q (ReplayFast.packedGroup 6 0x189a35bc4c9099e0c7c55b4433886613422d6c3df0ff5135e26489b90d0e16b426744d1822a13442648f190fd1134608a87b8899f13ec26b84d1099e3a8235ace4d0fa9199e26584c911b119063eb84470fa913be7a484ee831712440c54467891e2b6a067c9d1019d0e3e054895a870f11241c34173891205ca14bc07d052d0d161c7827c822b0454233834510aa1f242648f1889bb132442a4467822a119a208c4470d6909c61bb809e822b19041a28411008614746e88b4903ae045426c827d0d6e09c433382e909ba13243d087bc8ccf220c44242719b2619f432786750bda1e6c174886b103e21943338df2822b10443208345022a09c442882e909bb1a1c26e845c84e304543b78d930cea176426487bd09920d142088f2f0b061c2c138896e910b2af43d0cf2f102d04563b786411b2619d42f68043178a1a1c02184111ba2075c2c18271103e3c1c08a476f812e104235ac4c9173519061a284111692101435a87a1110a122c285876f1112035c3208ab1032e22aa444c9a71e5e22da442c7a108220d1424588838992214678c892f0d0d1e8620883451692101435a804309161e6e76e8951103d1ad628e86b504fa1ade16583e7137e3aaa35ace9302ae1ac22d6c31f12a50d161a287fa8917141c3cd43458822122c1a28baf0b590d161588345137216b661187ec8b072d246e884d983ea3a4c05886b68917010c3fa44118086122c20884d911fa393478c888c89b31fec208c48b008616b435a8411186e160c3ea84c909b110462278c370a0e10444418f2f1a4614fa208cc370f62132461b84108d6b122c35a88511b261e8433a4851891616b435a87ed1b2619d432a87b31a2a1ed620687ea8d6b2364264841110fd16b624580430d6a16b461b841109921f522d6c5971b2619d42958b790f95122e021887700861f742d68d930cea14ac27d89d707f2122a2d6c0430b591ebe72687fa8f4314ac5d78b788d6b24bc44445c1863e12822d6c98513ae1a1a2cbcf551371160e22e888889bb1a1c78c8c0e89b31a1c78c8bae89172f143284467808621da208cf190f950e3e20884bc867b2bd44084267899213343ee41dd888e0c640ee415b9e92389c493832c8087010c244815b1e92099c713424189123ba4263420d8a5a240a0eec4fb03ba19d428f84cf1601077631984d882f7146c233415b871e090400a824103ba141428e8e270912025c19e83150a7e173c21d820d03ae149433a863302f620ac0ad8819142e1fba0bdc3e30b0a05ec3b9438f8086389c12080150972377459c840508aa0f3c72184571aea149433e864f10aa2494423433d89721052120c4b904820cf4713831503ba010c6ee82b509123d24282838f09ee08dc7218d9d0b590e3e28d8dd909f20ef457684fb0a4a19d433f86770c6617fc4ff83dd0f5e23c463e87d684830cf471384b9075637740e0848b1c4e12e40ee8315008609b427b822b1c86115c12085250cea19f42ec86330c9e25ac59e890b071e31343e887a10f9d0e3e1c787ec89170eac0e086b500850cf625c869b03ba122c26e840500860b4415a8e27067a3d240ee851d050207046b080af0166051c3368edf11651376713833d09b9122e713833d03ba122c26ec2b3091214146c385cf1dd1122e02182371c4e0cf40e0826c865b0ce4196848a87df0fbc24144678892119a1e0c2711d7907760218f491c4e12240ee8267865a232212bc5051bb1077625c8e27078a077412b833d1e92010c28e81c1082a099c0878159015d095e02182710a3a10540eece2703ba010c24483391e920cb445441dd808607742448e270a0a2d245a2804d1d263aac578825904be34720eec3ab0382010c71381dd0a7a0ab412b4241925e1ebc12042579c4e0eac2448d871dd212e45a184f108cd077628284890b9e07747748d8683bb08dc0bcc2cb04d901a6266868680ab26c42c289ac8087010c0348805008601a44c4851f0cea176402a8e2702f21fbc0ee8257117224ba12bc5d90d0e27720eec04300d2262428f86750bb20154713817911722212034c1dd008601a44b180551c4e0c540bc82570cea147c286880c84af176431983dd0f6a331c3e641dd8fca01a602180550a1e01a40ee851f0cea19ec319865f1372389c18a817907ba224412b84dd19a10e3e266859711bd0d7e26687ec84af2384266894483bb010c03489b90a1e147c33a863312f2389a034c50f00aa08b40348535164a3a5428f80d901aa19d433985d90c66178c57a8e27062a0f741e0817910a21ebc0db8c4b031e1b1c12b41798562025c5a48e19168a02a44af415d880a09f2034c04300aa0b740ae8aed09721a1c43888470f922154458806882bb010c02a850502ba267421d8447125e22942ac8ed7102d057602a804309721a1c287851f0cea19cc2f18633108e1f2443d8855063206dc458815b18fe1f8c0ae82b51d5501a618c8068829b143c5fe868702f1010e25c804280d31114292867d0c9e19ec30b86750c4627bc1d9859706be0e3c095806500ce0532021c06900aa010c28e8dd1038e25c46b040698f7a015402182e900d21eec1d987c10eba1f22034c3f90f85010e1fc858300d214843ea8069113611141d985250cf6185c02a83f90086160c03481dd113a2d320eecbaf11ae237c46988d90a1e0ecc0ee88d5055a3c3446e875d11c9) (ReplayFast.packedGroup 6 0x6f60f386a7095212e434181f5037a2bac20e86d2837b07d40f386a7095212e434186c501520ddc01681bd0dff0abc0f08acc8da706f4362ccd3193a335458f8cbf0076084c1ab81cd1d751ade13e827902b23aaa35ac4c311f51abe6b087c68d4f3ba471341218d460ddc016811d024202a4575841c8d4733f41bb46938342067c01846918a56152451b4641816a3aaa313c4b90d05072610981c917a1186671d84f5013d184e3398cf91a8d17d61d1837b1b810ede1aa83b6875b161c30583ad1eda0bb200dc01b0f4917ae5ca8aa306b22e621e8c3d108da0fda2d8c6b1041d02ee05d8b40816b0ac42cb40ad8a3602b405a426b838209aa05dc0bb06b20d6c673459792ee253a299c44d153109ae28d826a8a1312245fa44ad891237621a2c4fd113d06c61a287da82ef06c40bb4255800a09540f88bc6873f0e7c3bf81970f0d09ae11d826a89332b2455a4495814227421edc4cb07b511d611b8e2487b70664563439f83321e021a2c4430fad0ade79d82f8852f114c233832906e208041cf41f9879a1a420eec02f0d89070e0d28114829f132c522414d856214ca055c4fd099606640fc405587b60d140ee85090156053402a89950a3e19cc67c814f056a070c04b818d0c76201c40882351019070e04b818d0c7620220a7c1e108ce0abc7128297054d01561a28509015601540a78871106e0d140de8ee107fe1df20a7c345029e070c0de86931dc2116c1ff87728387364c3398cf9068a06f44168e350ffd053e1a282b70cd905362fa851f0ce633e40a64055815614241ed8055132a147c3398cf9029e070c408863b031a025a0e1c345132a147c3398cf9038611d43398cf91a8e28ec4034475965a1a1c295851f0cea2cb4404886310da216431d8487077e125c35141c3905a351c417414f868a05363fd87e9029a1f9460c87f0829b28ec48a40558a1202ac59683db03860154408850f0b2e053202ac015068a2cb428e868708ea01540de8ee1092a1dd4204814e892b364c33f85ff0d2611cc1714475868a20b4417845b0959070e3fd80ab0a1217d41a2851f0cea19cc67c89b3038611d427e8955129a24542f5892088eb06f43f28e350fe1053e24986ff1b2619d431985b11b2619f432786750c662cb4343801500aa11d43ae8807092a053c30c40559b2619d431985d91a5e0914357818d093201522d8c345105a33a43ae89ce815714240ee83db089a02ac291c0150a651426200852089bb121c4e243db87b613720e1c5950385137628487fa868b0d1428384dd03ba114c68c434589ba077474f834503c210742338e6901221b4a1a2c1dd0a460ac474f853313660d1459688110a1e1e5c1a285978a3e19d427e882510c220442f588688a6711341b9864d09d210c42d18141126a02ba291ce9f0562114429f84eb099e0b347558ad513b5080e60582028a43147424984bc8a1339343f144dd89ba0d143f183450d4219d4291881089bb0d143fd420389fa19447238203033223b226bc373013e1a9427986a6892b206c6748818859b07847128e6905990d161a281dd1b2619d429584fd09ae0ac419384dd092a2cb4328449583ba135c15884dd068a364c33a85ed0bb21254284863b0e1606346e8809703ae3c1c3db4509900e364c3398cf91a8e202224ac1dd056213741938d930ce633e433d865f0a1214846a3894d1b2619d4319867319f219ec32f8d470b0a257444a849519a114864ac8893090e3342284c9151a8e244a26ec64d09d2137226bc3451b2619d429581dd09fa124c26b86510a12030c612450998161654268c3c909b90d161ed84930a3a0d1421943db89ae124c26880c3186e0f6a26ecd751c6d135e24984cb09a31f343e580c30c75133e0ab850888673a7c0fa8e9302be1b7a0eec43303ba005c0c6863b100510ce0ee87ec87b72c343fb426787da013c6cc80e083bb077400b818d1e8507763fd8017031a13246c986750caa128418d8c251c8e135c3f5840d175d005e021801703ba213a0c5c23d0315077600b804303ba2f14133868710ed07761fc843304ce0f6c00b804310b60774204852087b71014219426780860f6c13380150086005c3fa8097103e21dc24ccf2b142d10ce00b8043130a1fd43bb8b2510b50f6e08a8043002e20c2106c0150565005e106801709a1083600b843307b6083426e8f19093214bc22e862689332cec24c84cf0f3e1d6226ec91d175e16c2106c20d002e215224cc9f50c4e14b44d4443387f20f6e00b8115086626e44cc8e4d0c82025c4ce8d930ce633e4285853309f6205c424822f12a2184c1ed85528867005c219849909a3025c35a87ec893313742d888168867005c34384cb0866025c3ea44338d0e08362658017022a364c33f85ff0cea176441488170fda368450b8f2f1a96363a00bc4330992083424c84d11c9a165c00b80970fbd165e72684450636025c3ed840d0fa513462648baf09a2005c3fb44d186361ed224cc597125d0836219849909a2132404b84cf062a1d6406885cd1c9a1a1c106862689a313243c1449989ae13243438f19099e0c7c4614433886613242688c251e321adc223876f0f6e1e6c2648f190f6e010c29286750ce6195467c84991e82184e15e86128f370c541fc8bbb13f226ec4a8476f933a0f7c40c46b789923c642678759062a034435b85cd1366))) (q (ReplayFast.packedGroup 6 0x794150829b1882327403a82df1ac900d60068ca7004a31546528473074e07a401f83b50c5634140438035160900fe6528385193e00fc652837906fa3ba46514025801a329c00080a90d622e0464a8051178202142cd80a303ce07ac0128c93188204c40c381e50172044a051c0850ada02a43588b81160a00d401f8ca51c1a15dc0448c9f19460de4774408580a22f0405486b117022c140f48d851dea017607f8c0c80a302a43588b81160a00d401f800d194e000427884f703d232940528a6d018e0a4c620813100a201740be86ef05ee06a40d184930952079c64f83851c1a15cc191405d81521ac45c08073160a00d464a8ca5001a329c1d381e91ac231ec5a7857903e2157c1088d05192615dc2618ca280a3325405486b117022c140f48ca5009e01446b08c7b193e2d3c0f88da51c1900fe20b8ca5001a329c1d381e9007e2e040398b05192a015c01a805d181a029c77d8c41004a028c0428c9d0e2615a2053c03500ae01cc2cd8d5d1b0a15bc6e58b4f043a0212051c29d00010176006819d194d00fe652800d194e02c462a8473160a07a460688810b1e16942d08d85075a03cc0d88ca0804b000427a84f109ee29b40f381eb00490036652800d193e00fc5828e170aba182c34783f1194100fe0068c9f194a0fc465080a911021ac45c0838503090036652800d074a09d2012c2a1192500360008ca5001a0fc46508c0d007e2c145bf858d004900fe07d8001160a03fc5e080c71a9d00966e4829d1881003664e8c95042a00945c08b05006a015c039800103d20fc46508c0d026600342bf857901fe18546b08bc11d4a05f406386e91945009665280b1160a3154009c3f1004a3282000c05d170232940098ca1000207a405480a514da028c62a847f034e00fc0c28c9f03b6328c2368417014d061665283b70c5a183c347403f992a31ec0c28da5007d076e181836708fe014c2548b2f03da095419f85911b2a033a0d3c379000201745c08ca506fa328c1878a6d07e612fc27c40a3960a0094652405d994a004c6508b0501623154012c0031819004e1f8800194da00040098ca100430d941fa830a802702a46528ca708e631543588b810042004c6514021994a11cc62a80a90d622e041d382fd194a0df40f481608003329465383a703d2000465080a317022c1464a80350026328c1be80210a8e08747764013992a01cc65283a703d2130c6498211002617147738c0c802707ac108805d03b6004c0128105033b04d460640a38002328465380a319462c146528ca7034e067464f41a78bea18ac30e8b52833b328c17e80b118aa04ac64a805d194a0e9c0f4819d19260094082419d809a328c652819d030a08040d34185960a35840c28c7a833b0bf465283a703d23c72051cca5074e07a41dd80b118aa017465283a703d218b4314860f033a0ee44e34001994e00040518ca3033b325410881fc814732941d3829f0c56187464a8ca5042a084464e8c930362067420b841b023e3102000cca5194e0e9c0518b8101620a7c5828c55194a07a444080570c5a18a46c289c7000201aa14fc1e907763292051cca5194e0e9c0f48073181a016409a80a280432c1401a8057192a01cc65283a703d20df42a383b51dda079c0f586291ac2324c20c80211cfa310414f8c9c8147186c0518629082e0ed41bc837d1a42328a19bc35b160909d61b18ca083fb130c64941e9960a32943ca835b03630d8c64f41298bf611e207bc1931301036e7628478817f146413a402792c2009c0d8843b017e1af47ab8595167203da013c0270aca10ec05f86bd1eae036c2ca4027965a2bb421d80bf0d7a3d5c36e89611b2619cc67c8d310912009c0ef8e49066e0f5207bcc370ac9036e7aa88be817f16543bf80bf10ba2bb41bc88bf043e064c07b8565090e11e40f4865d0bc23134125823301b503de42e81290cea03da094c85d117e02fc5768193043e0de429a85c70bb207f4626824b0466036c33f80f79a921e0206dc21f0bfe16f463e8da303aa040c09480f70886036a05fc0bf05620ab42ca8f59117e08bc0d8885d189a17742f086590cfe11e46a485650f0312dc7ab477f802a06c23bec9d9107510be08c8b1887cf12242268373079e13bc57e424984922b9c2ef849f07c318e41f043e5899a14042d3433b89520cea1a0c9fb1356251c50d89ca859710bc1bb425587ca0d02041c08304aa2c220acc1590a9d05e672d81e3046e07040bc4257846e0f9c16582ad0a0a1224178813904ae0f4c08e477791161ddc7808c1711c51dde4668f01120d1b4e56e8d0d10251ade0b28bac8d4f08b41608ce28a2b1adc0fa42c5858a1452166c2ad03c2374420e845f08ca0774025823d1a4e16741668ef2857713f4280893882432a7c5c583591719020625b84b90102010c422408189721fac25c84b7108a1ddc254818d09721b4c33a85d90102048412580d10d4e173415d86b4824314140cf82af0382173c0908eef0379020625c877701021bec35a81a1033e38940e086b906ea1dba3bbc4b9102a1ddc0c684b70972363c2f0867f0da621123bbc4b90fd51dd649e8d8f13491b4e28f8d930da51dbe35381bd097214143b784c3002a253c29f847d10251dbe27b86831c851b4e28689ea8d4f0c441bb41bd8d4e06f435146b592161a1c42341bd896e06f413c86b70d69) (q (ReplayFast.packedGroup 6 0x4476e8f7b032a05720e4c34706b9071e3b3880501ae1f920dec4c9063e09220d8c027158d069e2328e74833b364440e41878bfa28c40e781cd176506165578b2683071d8c58a87d0814302841a841818a5235820bec5371662178479e417b9b1e20720bac48707b505b6243870b032e3ada06dc21f032a036a094c12918f905ae0cb824b049e0f842ef41638a02270429b818d0be237ac103415f85620c9a0aec7bf01ae1eca079cf4901e500d61aa8034829b3a7c0a6415787922bea022c0370089031e063828e81d338cc07440cd82ea03320aac237010e0d2a0a7c50f0582155209fc0390b960722098c23d08bd0476232811c8257282c4c74117896e045c43741258952118c5a4411790da14343f98117056a20247578974822f045c0fa8119821a3aaa08bc51d04fa3abc089c1c5000104265fe8baf00fe302a079c087012d03be2948bda81d3114c4ef40b5832e087c35085b8814f0a044fe4045807a011455240a39c7a010a042c5ab079217340428c2e812b1144715408382f20152040c10d142100360408451014602540538a01073a130c1b984a9097237741998f49099e055425b828101ca0034128877d0a923dec2f5808303de2b94343400d979200345e78dd31771029e04a85050102114429f8489095636f40b540a38102141422886ac812b02044ed8f49012a11a4491409581021414228853f0912025471e84b902e612ac1c989db098e029c1f783f3052a062204ac08113b61414228853f095205ac102804b1d59023626685a681030234074808101460ddc00f8311012a1072051cf49167e045c0574081810203a405184b7038a02d40de8377180e0c440ae8432816b112439f4081897203a43418f170146023425b80ef02be07146038279016a2aec04040ef89721a0c7a484c30dbe153c0b68c73055503a60468489013e1a6c05184c7038e12dc202827d016a12e42548cfd06fe0d445088838816b010c35740a789060fbc56940a38a0a02342448f49046e146c27c8cd91bb209c434d8f17098e3a2c13682910ed614fc24080b2811b12e425b80a302f6023424484ab031a3d2428280a706a226dc6908cd9002a131c0eb8dab016a38541bf834110aa1fb440b8a17105102d626782f104b210ca053c489011a12e4051817b124e146c2558d4d1e9214140538f1709860ddc5a384f9062202bc3b780151b3a02d412c82f4814f12242558f4912da34dc34940a3891202342558d4d096e12e428280a3041a09e416a85cf037a25b40f380a70a0a0d44010cf5b0041029e16a81090d89028e244808d0956029c224838701463732053c489011a12ac25b80a702ae101413e8e9301731a8c4b640a7891202342558d4d1e920b6c0de896d126202ba046c3f90952023412085050756079400a853f08fa1414046824109520eac0f280150a7e122425c84b7078a010c6ee820f08c601345788405060a094472180a905b6145413e899717a9023625b84b90a0a05ec1fc85cf167e34a41068e0f0236101409f861080ff13bc03f808c814b0b94467890903262592008c39f0021023622683731d2e179411084c7085e045c27980af0862023436940938a7613ac154407f86e6113403f853f0532170a03fcadd09d2168c08c80a7089a140c03f8093011a078c0528030814f11341578b390032135a052c1830979028e2828d18810f122404f819f03423d2c1ba8030810b0124549406b836e000202ec50d0c9212ca01fc4510d79006e28080ee8027121c0a740118f121e3c0c98784801b2ee45e781cf157100065828011193e00041ad8ca480030004653801317822c140068e8d003500061f8800080230d8c000cca10002328c0098bc1001a2c1401b879500b900066528001193e0034008855d1c2e2c12008c001193e182c2c3868f007e3282000c00100222e0202ecdbb00d500fe1f88ca70037004c5e0800d003500060008df08023004c5e0800d002200fc1f88ca7181a04d41d7858d0ac63bd45824011994a2c143ca8ca1074a004c5e0803d06060034035855d0ace182c317834d002230340068b7f0b1a0e946e482ed1882329c6df82ca807f0d4c341401b9d4e3032009c013080a13fa009c0130812006a012c1250d1d006e01280e48027004c01287548027006c64f80251a163154582803f0025014602a8844807f006c64f83371949004e01d800d00d6159c3178ca5002616cc653401b80360094074401b981a009400d8ddd194200fc6858c55160a000c652403f94da145c2518d38806b1a3c0208385056d00961fd8ca5006a0ff41ff8024806b0ffc65283eb193e0cdc1ec800d0f462c1401d8e170aba157c2c3860505f20c84650801107e21ea465384611b023032012c3eb193e0344006838107062c141ad878d0eb21e9a006cca5001a303407d8b0501fe13fc5e0400d8f32315400080fb02c6303409d8165001a2c1407f8bc103ea35ba006cc0d001a327c58280ff17820fac7ba400d866e2c1464a8b81001a0e142b6861f0ce207ac64984c305f6328a006cb0501f6183c6c28b4f1ac201745e0804f01c200b436a868f194100060128881006a2e045828c95001a329c0128c55194a07a401f8c93000208046b0806f0302159a01fc05700ee08441044001960a015c64a800d194e009462a812b194a11cc1d3800109ea13c427b8a6d030e) (ReplayFast.packedGroup 6 0xf46a486f481d71b4433a80eb0de6045c08d412380f201cc264838c823703243654117810600f2085c72b051a1d1a075c0eb0cea095c085811700fe03ca08bc6750c7a141476b843b001a042c08b812f007a0ab408d832700860634091412f80ea01e4394842108b61cc2091c63d0bb201d403c8af50e7228f4211411b8cea042c31e85d901361b3457080968217141476b82ad0c7a176401e851d0912046c03f832701361b3457a818d09560e5c1c8810a823712242828ed700ea01cc03b869b02360c44091806108562db2091c4c3023700f428e869b021737e42168d8d055a0bbc782815904f903ae07586ce82131c5c31e85d90b8e01d403c807300ee06340fd82450a6a13342708741084625b41b9874481d719d42f6810a813701d403c809a819317b455f40ab8e8203a43a1409b8e4e3884394403d81361be403980770d8e032437086cb007a1b040c981f70246172426d8d330496035c3558413004e02ac084403d807a1b4404d86c7043e1b02064c3fd0df1026e37c83fd0d961be407586e70dc2026c064410b851a1b2a084c4b70de503ae37e803d0da203ac03884d70db603cc37981090df201e437a810b09761b5a075c1090d9e03ac2f685f9057a34fc355840b0df1042637c84030dd903ae01e807500ee1b3c14586d081cf093403a8077094e3114358825d0cf101360a186d8807b00f420186f8807b00f437c840b0dce0134365807900ea388431f863519621aaa04dc0d70af500f637c803d019102662058764807b00f402683d9004e2be422686ed080e01e403986cb0dae1b6c06b83b306320f8c312838a809b0ff4370403d8976039c25b85030a52149c01e837304c22b74698804d161d00f603a8073013600f404c818916de0f5c6c68e0f05e502660398077171100f61b5803d0131026e03a807300ee026c5c48b1b1889026e681809b059e09a40c4409b80ea01cc0c481e507ae007408d809b16dd039e25b82b10a6614a474981f501ea04ec07384d91691039e03a807308ca080408d8b6e8193102c35540898296394203dc51d000d018e3f98f19110d01463d7806300a204540f384930349014602884d100c630dc6c9867500a2132c0f38c090405018e03184cb186e1fa425a87f280c7142c29584cb186e0422028c027099639343c1403d9aa20bca01ac19d0fe5001e00383f90191001e0208279000e01041fc83ff025d002e06681a8800f001c1fd804114a6002c1fc803d10821bec01a80550992190a01ec3fb17e21a0c4c8400b80162dd400383fb0082079c6348c6b06fa00d401e8c6700c631941ff80e6807b28241808bec806b210402a89e4800f01041fc83ff04fe05940978bad00162dd40038c67006a31a417e83a9007a079c635837d0372022201ac04107f60fe402883ff025e059413f800b000e319c5ba83d91dd2319401a8c6a80a30da41fc83ff025e09fc0b2844b0b9a0b4c18a8de70dd2005c787884517a61eb43d584c904c9001e1fc83ff02ca0fec02081e707e21a0c6348bfb18da04d45d680b700b22dd401e800718d603ac1be80890ada162c1d780f900a20b642464051858e0afc4e64007975a31ac6368b75186a001c634400b87f6010400580d1050a01441ff83eb07f204bc504884100aa04f2028c04100a1002e020800b00a30ffc13f400b87f20fec02083ff02ca002c0978a0900a22102005c16500f63b4c6f3804d1c322c5c0188c07060e0c04787876d16a2027c005413d8eda270c4f689e913061a9c49d412f83d601544de40f58b2e3a4a066c02f09220332070c1a902fe03360ef806081930ffc0b2404187fe07bc11d804101c201040278049036901060f7804109ea1acc0ff407d87f612f2030c377098d010602083fb02b60322020c1ef09ea3ccc1fd81ef09ea08e411d83f9046e146c01882970082055c03083ff07e234dc03e83d1069204f4066825b0edd03365088f0f0ed901f611c81a880c307bc11c823b065a06a2020c0cd00c2088c1ff81ef047208ec0188297031a0fe411b84f50a360f1c0f383d907ee0ff41808309015e131c100814505ee06341268d4d016601f40b281dd05ba124c02083891566109c05b8045036603d2020c04103fa2b445958b07166a2ccc0978ade83fb2a540fe8089000a2e3c5b28a9701fe2b120fec5690ae218042a881fd0412332c66683a306d908260e6822883fb325c3328ca88083010419282090c0e0d6c0fe856d01122e1a020c041008a0012104c3250c06181c300856d01122aa45a98aa683fb00ec1ad83250c0e18242b68567011200145b58b9101fe35fa0a2c23703ce098c12c82d700020b7403e837f0e76086c0228213044a1744682808917262b0455140cd80c2088c1ff81ef047208ec0188297031a0fe411b822b078e02a47218aeb07fa0c04184807d019a1dec2138852819b149433a85d903fa051406680c0828b176412287fa819b149433e864f0cda0ad40a2814708b6267c06641fd848a1fca066c9411a5a26a203ec76d108a109c0fe89e713c2278a030c1ef047608e411b851b078e01f401880610282390c1fd83010b9a0332030c1ef047601820fec525018219d42ec877483df0ff41fd85a9091212f20f6c2511759029e11d802b0a36029a0f5cae90ef505ee0bd87f283b7061c0ed41e987fe11520edc8c5118222b438888988023)))) (q (q (ReplayFast.packedGroup 6 0x8474f84b902be003426980f08213043413e407b92ce2342010c2b10a0a14fc01084a9096e049428a80971aa1008625c84b7021e09f4085810909863a2c00680eb0a0a01ec1a881e1004101ee16e81e71556232c040805b04263aac0d6811f069211c405d830d00f5043e08484c301d607d4749811f0276186416d410b82123a2c25b84b90f76200408581f500020ad40db88790cda27aa085c4b702160ad425c8801096e042415885050912078429f8d51024a12ac0c688450cda18ec49e410b823209f2084c00d01d60ac428284b7021203d429f81e904f9042615880ff8416141429f83951bf103c60fa8d0f1d5503ae25c8505056203ac3268e9f01e2374407a88fb0342067c25280a907aa03cc6fc82db06ea085a078c0f10a0a0ac429f82e9096e3a7c0068399082903c628280eb01e2096425640f1879e03ac6c685050562193407884c3087103c60a180f305b503ae00682e903ea3aac25c8d0e81d30ac42828017169214fc1cb8e2681cf133400d4071833201c2071c9331219037659b804280bb01fc02e40d38a4a19d427d8b550ca1026e16485f30135033e34f82371c560abc21d8779099220e40f0864d16be1bfa001c0031bdd03260018d66818b000c6b140ab800615d204ec0030a95026e001857c810f000c1e1407b8006175203ccf0f021e1dea03bc00d097901d60c18051137901ce36f8e9280e3132c334405d834a005a01ec51f0cea17646c7881a8063130c1cd402d82962162002c28100090026280852f045e274c271855b0bae125c6c7400581ca05940f581ec800704f408b86cb010e17b42e3803d00e601dc1468003000a1c5c2a0810b091204240514005800a000c04385ed005a0634004810b0666389a004c0870006001401685ed051a0022016c3790bda0a3401e83d90c7a176432a807500f2092c12280d109be138426a80ab0216127468083150a6a12bc2118744800b000c2f6828d010e17643a080050e2e00b457a80410e6500b62f6828d000600f40c68043021600260cb8704800b17b42e3803d00e601dc2a081570216063424480a28007021c31e85d90b8e01d403c807300ee01ec001800500120634125824501a213842e6802d02ae07ec064874c805b01d403c8719028a1c72004c00301350016001807b007a021c00b85d90b8e06340d58af517ea1cd40ab8714800701ec0438003000a0ccc0d24005810e17640758003031a092c068824509c201ec2e3807300ee1734002871d1b621c3a002c63d0b8e01d403c807300ee108c29a81fb0d8d000e043807b00060cd471385c700e601dc37985410d8d000e03885d9010e03a42838003005e00b41e58371091e0ca418983f503f1000e03885d9010e03a403d807900e6000c02e80090062001412184c316f900c6229807100ba078c2a2807500f2034c1c98ba7048630f2004c07101d201740f18031045a002404e807500f20344062824b019e35bc06e8c390b6a2b8c0788c4881bb141c01e84c5014634e428d80e2819f01c40f18031018a037407582dd007a147403a8073085a2dbc2628bf504fd017611684df00e2033c07f80e7094e031402e803081ff01c403a807900ee311c26380c50d09039e03883931c4e038c02e8031018a354c07382aa81c703fc01e40cf89be114c03880cf01c60e4c02e854481ff015439e40e380f201dc64182431799033e039807716f6090c002405d807a062c0d7805d0de9000e01e80870ce633e433d865f0c7a17b42ec8071048e0344071800309e60f340c581af019e1bd42868b0b025d033e075803d00aa1cf451d875e8007021c2ec824701a201c4074800303c6033c069c4530a0e0a6429f4003810e114c2ec824701a20fb4197807b0236176412380d108a60fb41b1832f00ee01cc5b080d3171a2e242ec824700062dcc0868121153e03fc3b6400380e601dc0018a9e823701e403b8393197a3b9462d8351197630540018b1281d313dc115824701a227440a886b880f7021c2ec807b012e0abc03884d701d207840c68245045638ec151811c80f7176404380eb007a03a416e807a81d3025c0c6824b048a034411580e901e60d2a043c0870dc1032629a8422810f021c064863d00ea01e471086db0dce01c426b811a8193048c064818d02aa1b1c03c80750c7a38840c685ed0b8e03ac039807703ee087c38087090e1e0a3403f810882ab171c075807300ee1c6c0fb821f0e19048e09185c701d601cc03b86c70a823b2438040c98d8e171c075807300ee03243938db30e1903262f681550e620a34064415580ea17b407580770516032603c80750c7a388401e8043019201fc37340c981921c8a091c63d0bda03ac03a807900ee1d443a78e210eae01fc3af828b0e8d021e01e84fb06f2048c0ac8447010e0554021871f099a1944295875e82ab171c0c681570d8d021e1bc809b031a021a04dc0170079021e1bc85d902aa021c57a86cc810f18f42f680eb00e201dc3958721013633d4043872282ab0de40bf85ed01d601c403a80770e560554391828b0e6105fe1bc85ed051a1bcc03881550d9d05661bc85ed0bb2171c01e80710ea2010c0c681570e361c9c57a828d0e6e05543a1415780e601dc7ae41238c46048c37041458882108a09ec675022d04be075807500f201dc3af8d6b0e8e01fc3ab8e2117ea1d42075c0eb022f) (q (ReplayFast.packedGroup 6 0x1bc43388690a1600f40c680e904a501be20583fd01ca1fc402b8273097600243b9806f1572019c3e0406f81ae215a02bc05710ce01bc043c05510c901be02b88670fe20084403863b00db1f640c987c080af100c20583fd004e1dcc3f884bb0012201c42b822d16460c7413d404d802e08dc23a8e3b00770b4408e403980aa202a01bc24d00aa20c4126805510ee143c28f867319f228ea017c3a31eed009618f8b308027004c20080cf006e050c01c802f0a7213ac02686450986024c0768d9d049a0b740128a23150200043458a7c804b0b7408180130812093401b803905d602cc79c802500762a345448a871492294402b8a42804b00e408185050a0e28ac5098a2f145228540558a19004a119473a860c807700e40178103007629dc5398a7b149a290452380578202009201dc01306a6073409f868b0ec202d45274037807600bc2758503006e09b4060403780762a140178a710426289c07e801306a6141428382dd044e174c6c281bb19da01bc01b8a5f01f6069c51c403b89ca00bc275826f09d600e429d82a50a06015c178810905dd00e60678039002610042c84039819e00bc081801306a6115c0828087013e033401d806d0ace18bc07081e701be00e406580a514c5037e0828013010e00bc04f80cd00760d4c03685670c5e038406781410d62079c01780cd0026033c22b84090ec2029405a8a4a813f373c06781410a0a11940d28dab019e14e427384e90de202cc23f809f01be204a01cc02f019a004c1a98a8b14f229945198213007207c475d41058206004c1a98a2b145a0ea417e8a2f02c20dec1b38a288157033c22b853b143a081c052408786ce004a02bc5050a06021a017c10300260d4c06784570a0a14ec2838d4d038207147458207003a00bc0528a1d14ce296c5318a5914ba015c1d2821104ba28fc52f8133020a02ac307837906861a3c53040a58a0a140c0528776818309e454740a581820292070c01306a6038454389b514e50386009835301c226d453c8eb914f5040e1f880ce81fb29c40e68a8481c32a3451082191515033e28284e50a0613a435f84bc819b03340678a1d039a2952067c1cf0c6103365108a5b039629aa01dc03b1452011c50e403b807600e453040b581f614142838103020228d40d38a3e810f265c02a879c807f102425e40138a0a140c25e40099086211c05a811f0d3e12dc4208487007e0634563811f019e12dc42084c9001220f408f80130a6620e2004c4170fd6047c25b8841099200fc06781dd00263a7c54c82cd05621eec0c6848709fa144434f800913421d2c06680e1045e363c22f80330bba175c0eb86590aa60dbc0bb80868013047c25b8013019e3a7c54c82cd1082114c41d84870a2202d41df80091029033e01f80cf104d00fe3dd8013007e209c08f8dd11d16060201fc11f096e210400980b50d3e1fac3dd80fd0ef20054264803f107103f63f582dd023e12dc420819707fa102c3b6816501ca1df44198baa819f1eec08f80fd019e0b74126840f036e0004205827681fb005400940cf9002047c25b8841090e144400980b5023e12dc420818d0d3e2b1c264846505760b743dd85030fd620e4067803f064e193440a883b107a3b2c15e822f077e198a05ec2c1045a144424384fd1d0a33bc34b86990d3a066c0c885d90cd6179c33085ff09623acc05e8ccf05c60bfc07e81270005036e32886971475004e3dd80db1082048c46b80b50d3e004a091c11f096e02d434f884102ea1f4a06dc4b7023d02d605a8846817f17641158c4c816b1fac05a8815023e12dc420822f0f7614d456b81971e2902d605a843b023e140c71587d2816b048c3f5811f096e21043dd84790cba17846cf8815023e12dc42084790cba1784626822b032a092c21d8af91002209c09480b5141e036c15a8103035e02fc3b641238f76047c09184b71081048e21d8535023e11e40b686210ca6178c162892915f2246a090c3fd0806009a08fc4bd108a047c0f3800d0fd6048437d86b48243211429286750bb21eec6cf800d024201fc40a4121908a1494423883d0c2620fa08fc0e30fa5046e15a826c823325f44f98e4d0eb5045e02a87f4821f05743b0410d8d7611da07fc55702f503ce00b818d17c103c615e801502c5031609a80c481c703fc078802101c603cc20e8f4b15d602a437f40e3896e0084078818d01c621e40868823106a1a2443e410d896e1fe4071c021096e0434078819f038203fc25484a50342063425c85250ce633e408787e7022e09e44ca800101c61fec15e8542822f149433d86171e9214142d6892b125224dc1d9875d125a01041e9882b13ee0c640e4410f8a4a19d42ec85050c76363c122822b09da1ff2086c4b7004203c40c6800d0fe620740bd85e10cfe149443c89d50d12283207fc10d01e212a407f82010061043607884a90a7a08141d040e381c6223a085c917036e2262078c1b501e212e428284891c4e38f41cb81730a7d03c600a80f1008212e40068021008612dc28284891c4e025c29f8ddd021611541158c77084a115c6fc81d710fa20d469d8822821701046ec845481e312dc0108279038a12e40068043096e000409587c7000221e40db8983130e0ecc0c240eb9b1e2092010c0f1004203ac158800d0a0a14fc020845481e303c4734808f09862d24254839a81e3) (ReplayFast.packedGroup 6 0x3a2031c5250cea17640c6803500ba06fc1a2885880bb004c49f80831b1e269a01ac18d0026149433a8035063e020c3f685250cea176400980519b1e205a01ac6551af61274250848709922512017c0410045004e290840907f600bc292867319f219d42ec802300a2004c041814d007a01743838035032e351c3e4405d8a4a19cc67c85491a8e0172009c02f00aa008c00985810a9219b415a82bd08ea02043b4405d8d522162009c02f00aa149433a80230a3a1c1c0c6805d03c208dc0ec8e3b08ce0a040488aa1055e135c1518cf70025017629286750bb2364440e8e89103101460118451019602ec056820c805f014402a8023005e148c02e803d0fe6355c3fd405d80a2008c22880cd01760832028c023015a1fcc15885250ce633e40a68327007a351c29286750c66254c67482e7001210242a4402f8046124c550820d0031008e0118493005e132c02881c307f23844069402f8926030c3e580230106149433a85d91b1e1f3a014c4310079008e014846f00a2008c3e7802908de01443f1802908de01443e585250cea1764014846f00a208bc6c78f2f013e1f42014c029005e008c15980cc805f149433a85d90caa005c0c681bf005e132424d84a109be0c7c12280f313722de446d402f802e063429286750bb21954011802f0936396426f8245128900be26588eb0ccd00a6249802300f61492011c49300ba00bc0288023005214d40314029804e111421e803d1d4600a43ea4023892600bc02e805500a2021404d8075007a1324292867500fe005c01180930a361cba03ac0750a4a19fc2ff867d0c9e164c12682831ca223cc044878a8137017406f40899dc232ac0a58089042a04342ed813708b2026a042c5250cea13ec1a786511d220c540c6852d007a34c400b405d87f20174017849301a6046426587d70ec62c943e54029892a0fec1e48029010903ce18d840d0011034e08c80d2805f101401783ff00a21f5a02ec49300b900be1ec84fb0a4a19d40178017031a06fc079866701fb26e432840f3802e06347268f430fa900be01185250cea18cc03f803d19d21004004402380a2037c01187d50a4a19d431987e300fe00f467487250b0a00bc3ae40ed89921702074c03d0a4a19dc27d85af01a6268c4a5843f1eaa22da070c13b0b6100fe28e803e81bf01443ed40db8632002205ac07f007902b622880b48027004c05640d98026173a06ac01308f5033e0098216819b004c67f40cb802614fa064c0131d5103160098dd88183004c36440bb802638aa05ac0131a3102ae0098ed6814b004c6884095802613e2040c81901ae1f9a03dc6750bb203fa022c44d007900e601c80e3007202047138cfd06a214740c68009001a265428f867b0b7619d42ec81c5012a011403d833d12d224640db866f03a5011602280811a6200f44ca86130a3d02563f98af51011020601c800d012a265428f867319f219d431985d9062a020401e858510b2029405a80ab0176254c57a898c817700e404a800d132a147c18a80810cea18cc01e85850c26216205acd47120102ae0c987ee814b00f46a388c6810300e41f3804580720254021833b002600e4021851d012a003400480e319fa0d44022845501723b5c05240458072010c04a80e319fa0d4428e8af7001a0f3c022841507ee3d24004846b0101029613c8a108103020449140458072010c04a80e319fa0d4428e8af713260714004800d082a0fcc07d8a111556232c24c81ad017609e41098045016e031416e8ac51585025601c851d0012025424480a319fa0d44254897114210256071803980aa00e2049c93f0d4223e201cc039006e202a01cc1170072024c02a80b50cea176476e8eb31015024e1fc8055012a00e404980a500fe02aa05acd93133502ae02a8877015619cc6c940ab903e202c1b08876814b0f24225801719f6099a01cc03901560154052807f103e17a443b40ab80aa101404ac877012a355c01e40a58386024e08b809300aa03ca04ac05510d5024e049805510d6015443b8d930cfa193c3398cf90562202c04a869500790256009864c8127004c15880550012122c29f85cf08a200f443b850b10b63264427408794220022037c52b0a02036a036c013059a3b5a01ec03d00de219a026c31d001100f6009809300da149433a803d010e21a4295804d10ca215c61b84110fb2212c2288e2b07be206a01ec04d012a021c4f9803d125a21a4026852501a619cc33f84cb099233e42ff88dd1282114402b891f163a2bcc2cc409f8cfe17fc33a85ed1b42374c6b54095801a255a049c00d0099021e1fc804c80df100c026c86300da01bc3b9814b009a1f0401e816509760024033875280df102c026406d807a20b2026c03d105a218c433806d0fe201bc043881b046e024c013851b012a215c3ec8b25055e078423a804d1c761dcc565834908ce33dc1fb840906a1025602888648127021c432805100821f62037c06d103612243f8806f0146063431d8bf5100d01be3f8802710ae01bc07187d880df21a4343806f100e053c0f9863a80df004c24484b9001221a46c9867f0bfe1a3406c80d50dca19d431985d9046e146c1d884f9077a1f041ee8c4d1b4631f418b823102920b0c064406d90ce0f7c43440578026025201ec0930fe2015c0bc806f10ce21a4285806d0079024e3f8805702f2))) (q (ReplayFast.packedGroup 6 0x10d401e40b5886e00f2059c373007902c61ba803c8147112c01e409b889200f204ac3cf0079024e2298e0480070164001408f81ca1a42044ceb30111021632b801280ff02141fc807e810b028c03f8e11016901fe03f809b0126009c1998d3080ff024c04d807f0026024c013809b0a6a00fc0418033032e25cc2b040738636002202dcd8f007d00c62658074804303940878bd6800f0084018800b00b601cc071800680e7030403f80b9012e06340718013090e026c563405b80420abc1938021008214c4060800b04f20714000805b01be038c00984c9010a018c05e808c8043078401082af040d00de1d980088043008401880e300a6004c025803680a714ac01c403780260304243818d0361008604b803703c200840058053046e031c02bc27900f1014e15784b900fe0a8c08e82a8806f00dc0718012806f002403f803d0182121c01b8019012e063424e865b0c7233a201bc31d003100c60f08031055e02ec0068207006e11945a54037855e04c2018c05703c20e3a010c00b02760b5c010813b0016059c058841c8043002c09d82d7090202ea005c00b004212f2011c00904fa0fa4508400b8046002c01882b1006e3aac0a9884d07f6039404f8187010500de0058e9f00e6134c204827c80633a7c057402380420ac4065843b031a00dc011820100a600c406081e1002602b42438ac700971324040403780460804010859e8047002c15880cb1d3e00841058207129e012c1ca84650b39002e04780230562082c04580f50c82081c0658e9f00420b3422f81dd001611946a88491019e10a42ce40238152078401182db0a29008e01082b101963a7c74584c103be023c0118037169226bc34080210562032c74f808f03be13047458023006e2d242cf8053135e130c04a82e9013e2acc040409587f6115201bc2b10162022c74982f104be096404a80d516061152011c1e10562032c01080131d3e036422783c1099e027c07280b30402061c0698037063e008a047c0211cd2023c01883310b3d03a60068013802621d206fc01302150016009800480f3004c03c40dd80261dea069c01303b50316009812a8187004c0f540c1802621e205fc013116902e60098a06816b004c50f40ad8026107a051c0130571017e009805e813f004c128409b80263042049c01317bd024600989f0811b004c4c340898026251a042c0131395020e00987c68103004c429407b802621ba03ac0130fc101b6009898a80d3004c47f4063802627ea030c0131405017600988ee8087004c41a403f8026208a01cc01310f900de00988ba8067004c3fc402f8026203a011c01311810066009885e802f08dc04a40138066004c0178017101600dc43b80150032008c439806d00b9005e01780390026149402086750bb2243c01f8017031a092c2048edc807f00bc02080150032004c01f8edd0a4a19d431980410026148c01e82e710b500e600987f50067038c017c01300661fd4019802f0086389c24483150146149433a863300c2254c2c2803880c300cc0178043001a149403087f2805f00cc3e58033005e35340318069046e1fec08d866c80d300cc00685250ce633e43f987fb12da0dcc6a3803c80c700cc0068baf0ff60d7c3434033804600cc0318069032601d40098edd0e5901d6019803e80d300cc00987dc80c700cc1fd890e8067018c01180330326003403485250cea17640bd83e7007a184c0754069802e018c05c8023006612240178525018a02fc33a4063804600cc0c9848909f6018c0178525046e19d433f86770bb217fc12284db001a01d400b8d4d00d2009c04680c504da00f415a8c7d10aa184c4e44075801a00cc017823700c6122403f84b9007a00245fa80230326149433a85d9048a135426f867b0cbe16ec3198075106e21ec430821f0b0a07541ab84b080eb008c292867f0bfe19ec2dd8613105e087c63e851b0f22369a034c509005d018e12b802e806700cc292800d0fc61f6c030c61300730f9c01e4033801a005c0c684891a9a33f429286750bb218cc122824b045608cc11880631ef603ec25c80091bfe0d4401c803d00c236a40198aab1422016c68781ad0bde049c00187d7062e161201cc489018a00e2031c18d0a4a19d42ec82450456122425c85a900710176009880b0ab2207a02ac451015500d6015826a80471f2401a80e300aa017405a8d5700450176011846f08ba1ec403487bc80ab004c3e284b90f66008c3db87c91a5a364c0c6804300721b0c2448e2701ba184c19580c10079014622b803b8e0600f2011c023006b004c3e2402f897200e2011c00d0f85004e02a802f00aa00d402885250cea01740c685d9002600ec49f8d8f0046269a01dc1bf0a4a19d400984fb09923d0c07e403580a2149433a865500ba063400980ed006a01d44a440358a4a19d401a805d031a195402880ed00c6004c03a802307be2472011c02309260abc11b803a80eb149433a8655031a03b401185d90026124c6c78245102e08ac157803b88ea38ec06c803a80c7004c4144051802601740c685250cea195403180ed10aa004c02e818d0a4a19d432a806301da008c0288475056a19b2028c7ed0a4a19d42ec805080c7149433a805d031a06fc0098859068a212202ec013002d00d6009811500460ac429286750bb2004c249818d006a0174264806301b2) (q (ReplayFast.packedGroup 6 0x3400e801100ce01940028009017600840018087120a1b8c64781cb03820002001c0150eca00341f88ddd01420d4460e8cdf17ae0bdc0ee8135016e32340c780028023005400e8010800f00740108015001a008c00880070f26071c0db8112800f00440728027002e006c00f8007004a1d92008c0e50032043c0098bac800f0044003401f802226f2009c0111ec5001600284bb000a102c00880050026100c0b24013800a100c0028c6b003a007c5ed80130ee200a40158cdc8053001400e84b70022004c3b08765120a26f40cb8c90803f007407240198022059200bc0050022100c35b4011800a14a400284bb0032001400e8015002e12ec03580270f26023c0088021003e05d43eb8583120a07741a88086804312dc0024017800a12ec0028121000a008400a801d011e004401480d70f2612dc00f804d02ea1d8c2c18905002d00ae02682868053001400cc015003a0394077801d002a039455c80bb00320d8c5eb4021800a12ec00284b70042005400e810f01ca06944104021800a12dc00a801d01ca043c1588e9303ea2ae40708bdb120a02ec0104025809a05aa011c4030009007e002801d08163b7200dc0671571005e6a68a911641005620580048023001420187f30976005c01b87ed0036004400a8045019500563d987fb003a1fbc00284bb08061fcc02685850c6e18cc32c864b1d8639443e5814714090046002801b096e005c04c8403003a009c20584bb002a002c047801100ce02ec43f889709962a6a008c1a5003a039455c801115fd006e0b4800480332ae40048bd8802700142058012802f001420580990016004e00e80e50259003625d8004801714a40024007905600b43b84005803a00cc0418007001600140c98074800b0034003800b002e009c00289c1007d0036041800d005600cc002800d002601ac12585dd0cb22b5c06040078086001c01980750072005c00d4007800e02b4019807f000a00fc0788038800b006400284cd00e90016002808080330014071804b0025001601c8019000a030200cc023003e002c15e8042800b1444019801f0016001401182830032004c2658025005234f434b869d0bb217b42ff805b1be6010c1708191032e3502014c11108ae00f422d807a804b14440118033045e001414485f10d3a01ec11a80511a79001600280768047006400984cb0046005c02e40238016001c01f4005800a002c00fc019003d001600c8013099601d400a80cd0812001200cc0e3002e006400b803f007200cc00680c100f6020c0118d9f00e9008e22d85110075006e01f80f70105006624480950051001e00382af03c211d4153801b003204e402b40198c8e02bc00c841c8037001c7128097003a031a00cc1e10a9a08fc15782a70d4a02a40458ef901621ae200bc033002e006c00680130032015401780310045006600d800d002e00cc02f8019005e008e03f804300de00e200cc01b001a004c00b8033003a01ac04d852d003202340488089077e175c26e80c08033003403a852d00be004c03f801d0332006426f822d004a01b200cc013033201ac03f801d037a006200dc0410046007400d805f015602e4030401b8066005c017805300fe01d400d80828083008c15680cb008a00cc00b802f00ea00e403d851308b6020c625803b9c9e175a011c017005e00cc1168075008600e4160897f0105005e0bc8016803f00c40094017806601fc03a80390a56005c0388012802f00cc006807b046e01d402180830072007c15a826d035e087c0c98489002e025422d81d1018216dc2888e4e803f14ac280807f12fe2e7c63e84d5099a027c2fb808100f633e40838e41007500761fe807d07fe00741fe8023095209f40e2801e80470fec1fe8041003a0f1c1ff83ed004600741fe804107f235c407183ff078e0fb413e83f107ea189c0648001018a028c13e80dd00f22f74096836b08b61bdc031404187fe010402780e31dfd01061f58e26803f3584041401d80d212dc00e80690a3601041e3815b014a068a00ec0690672389c0348041003a01240bc801f078e2e840518453091216fc6c3404980d202141fc83ff01ba029c0248165018601cc0598093050202fc0338aee8167030c0b2828118d5029e0538068810b01a404280a79ae20fe41ff8073008201fc06180a700ea020403d8039099a1bac55640a7810200dc03d4085953a0ffc0534073897201a61fe808508a6010402f8013006601d40408199014614b421d807300d102161fe80b300820f1c0428074816700cc02083c7002e121405980d100ea004c2658be281670f1c1fe83ed00261d2418a80b3099601fc0428017090a00cc0cc849f0cb215ac01c408580fe00cc056808481670ff4020807480e70fec039409b813602aa04fc4cb01d101ae20283f90806027a034c4fd02f900ae0098197006500a605980451b0e02d4014802b1da9018604a84b70182122400b80e3097201ac05580a3008a020c0e280bd1c4e0634019807f019e020406d806100da01a429580e6819f01fc01781b715ea29d4699807507ca020205ec4a9017a01d40c98032817b01fc01781b714ae01d40198c4b010234cc1f2406b838a12dc06080bd04f201ac01740bd896e020a00bc51b002d00f602280b3007900261ac800881770d6c004406580ca0022033c067001102e620b8454807b) (ReplayFast.packedGroup 2 0x2c0118003002a0034010800500120fc40078aff000e0934050835105ee2c845678b291572011c02c8135016e03e42c4809d02de05c40008e8b1621003e0ee8350801300140068086800b001c01a8003002a353c00a8ab9003a0084006890515fe3dcc00c800e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24121 : (runProg 6 (evenMask 217) (s24121,get4 s24121 0) p24121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h8 h14 h28 h30 h64 h68 h75 h78 h84 h90 h107 h108 h116 h117 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2855 117) 119) 120)
  have u56 := (R u120 Z2878 120)
  have u118 := (R u120 (R u119 (R u116 Z2905 116) 119) 120)
  have u128 := (R u120 (R u119 (R u116 Z2909 116) 119) 120)
  have u104 := (R u120 (R u119 (R u116 Z2910 116) 119) 120)
  have u88 := (R u120 (R u119 (R u116 Z2911 116) 119) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24121 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4954 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,(R Z5778 u127 127),Z1108,Z1108⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7199 u75 75),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3620⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5059 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z6494 u28 28) u88 88),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 Z2493 108),(R Z7502 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3866⟩,⟨⟨Z551,(R Z5276 u127 127),Z551,Z551⟩,⟨(R u65 Z1689 65),(R (R Z6801 u68 68) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u65 Z849 65),Z5441,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1935,(R Z6961 u28 28),Z1935,Z1935⟩,Z3412,(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4974 u14 14) u78 78) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1203 u8 8),(R (R Z5986 u68 68) u88 88),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2319,(R (R (R Z7252 u28 28) u75 75) u104 104),Z2319,Z2319⟩,Z3670⟩,⟨⟨(R u7 Z315 7),(R Z5091 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1490,(R (R Z6720 u68 68) u88 88),Z1490,Z1490⟩,⟨(R Z2586 u52 52),(R Z7590 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,(R Z3903 u84 84)⟩,⟨⟨(R Z650 u78 78),(R Z5333 u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1734,(R (R Z6840 u28 28) u68 68),Z1734,Z1734⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4255 u90 90)⟩,⟨⟨Z909,Z5521,Z909,Z909⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z7048 u75 75) u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3469,(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4996 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1282 u90 90),(R Z6182 u75 75),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2356 62),(R Z7322 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3739⟩,⟨⟨(R u1 Z401 1),(R Z5155 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1560,(R Z6742 u68 68),Z1560,Z1560⟩,⟨(R u119 (R u117 Z2758 117) 119),(R (R Z7689 u28 28) u88 88),(R u119 (R u117 Z2758 117) 119),(R u119 (R u117 Z2758 117) 119)⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z5365 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1762,(R (R Z6875 u68 68) u104 104),Z1762,Z1762⟩,(R (R Z3232 u55 55) u64 64),Z4379⟩,⟨⟨(R (R (R Z966 u84 84) u87 87) u115 115),Z5592,(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨(R u57 Z2091 57),(R Z7097 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3519,(R (R (R Z4913 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5020 u14 14) u78 78) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1376,Z6370,Z1376,Z1376⟩,⟨Z2411,(R (R Z7439 u88 88) u104 104),Z2411,Z2411⟩,Z3787⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5203 u90 90) u115 115),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6772 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2947 57),(R (R Z7749 u28 28) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4083 u14 14) u78 78)⟩,⟨⟨(R Z805 u78 78),(R (R Z5402 u90 90) u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u108 Z1846 108),(R Z6905 u75 75),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3353,(R (R (R Z4733 u14 14) u78 78) u84 84)⟩,⟨⟨(R u117 Z1058 117),Z5655,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2161,(R Z7140 u104 104),Z2161,Z2161⟩,Z3570,(R (R Z4935 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4959 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5841,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z7208 u75 75),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3641⟩,⟨⟨(R Z270 u8 8),(R Z5067 u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1470 u30 30),(R Z6506 u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7517 u88 88) u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3875⟩,⟨⟨(R u108 Z585 108),(R Z5302 u127 127),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u65 Z1698 65),(R Z6811 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3018,(R Z4147 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5468 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1945,(R Z6972 u28 28),Z1945,Z1945⟩,Z3424,Z4778⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4980 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1208 u8 8) u56 56),(R Z5998 u68 68),(R (R Z1208 u8 8) u56 56),(R (R Z1208 u8 8) u56 56)⟩,⟨Z2326,(R Z7266 u75 75),Z2326,Z2326⟩,Z3689⟩,⟨⟨(R u71 Z320 71),(R Z5102 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1498 u125 125),(R (R Z6726 u68 68) u104 104),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u116 Z2602 116),Z7597,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨(R u7 Z713 7),(R Z5340 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,(R (R Z6845 u28 28) u68 68),Z1743,Z1743⟩,(R u116 (R u108 Z3117 108) 116),(R Z4283 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5534,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z7063 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3488,(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5002 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1312 u28 28),(R Z6250 u88 88),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2377 126),(R Z7347 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3757⟩,⟨⟨(R u65 Z422 65),(R Z5172 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1579,(R (R Z6750 u68 68) u75 75),Z1579,Z1579⟩,⟨(R u62 Z2789 62),(R Z7705 u88 88),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨Z768,(R (R Z5372 u90 90) u127 127),Z768,Z768⟩,⟨Z1768,Z6887,Z1768,Z1768⟩,Z3317,Z4422⟩,⟨⟨Z971,Z5601,Z971,Z971⟩,⟨(R u121 Z2115 121),(R Z7108 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3530,(R (R (R (R Z4920 u14 14) u78 78) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z5035 u14 14) u78 78) u127 127),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1389,(R Z6383 u104 104),Z1389,Z1389⟩,⟨(R u107 Z2434 107),(R Z7447 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3833⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5223,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1635,(R Z6779 u68 68),Z1635,Z1635⟩,⟨(R u121 Z2952 121),(R Z7809 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4093 u14 14) u78 78)⟩,⟨⟨Z809,(R (R (R Z5411 u90 90) u115 115) u127 127),Z809,Z809⟩,⟨Z1871,(R Z6911 u75 75),Z1871,Z1871⟩,Z3372,(R (R Z4737 u14 14) u78 78)⟩,⟨⟨Z1077,Z5691,Z1077,Z1077⟩,⟨(R u108 Z2173 108),Z7152,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3579,(R (R (R Z4939 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4965 u14 14) u78 78) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1132 7),(R Z5958 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2286 108),(R (R Z7222 u75 75) u104 104),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3647⟩,⟨⟨Z292,(R (R Z5077 u84 84) u90 90),Z292,Z292⟩,⟨Z1475,(R Z6542 u28 28),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7526 u28 28) u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3879⟩,⟨⟨Z599,(R Z5316 u90 90),Z599,Z599⟩,⟨(R u65 Z1704 65),(R (R Z6819 u28 28) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3029 57),(R Z4162 u84 84)⟩,⟨⟨Z873,(R Z5493 u127 127),Z873,Z873⟩,⟨Z1955,(R (R Z6987 u88 88) u104 104),Z1955,Z1955⟩,Z3430,Z4799⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4985 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1244 57),Z6030,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2342 u125 125),(R (R Z7278 u75 75) u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3707⟩,⟨⟨(R u71 Z362 71),(R Z5117 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1541 126),(R Z6733 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2634 u52 52) u55 55),Z7612,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z4006⟩,⟨⟨(R u7 Z720 7),(R Z5346 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,(R Z6853 u68 68),Z1751,Z1751⟩,(R u62 Z3181 62),(R (R Z4311 u90 90) u127 127)⟩,⟨⟨Z921,Z5559,Z921,Z921⟩,⟨Z2035,(R Z7077 u104 104),Z2035,Z2035⟩,Z3501,(R (R (R Z4904 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5007 u14 14) u78 78) u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,(R Z6306 u88 88),Z1360,Z1360⟩,⟨(R u126 Z2388 126),Z7404,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3763⟩,⟨⟨Z440,(R (R Z5192 u84 84) u127 127),Z440,Z440⟩,⟨Z1591,(R (R Z6756 u68 68) u75 75),Z1591,Z1591⟩,⟨(R u57 Z2939 57),(R Z7715 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4071 u14 14) u78 78)⟩,⟨⟨(R Z783 u8 8),(R Z5380 u90 90),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨(R (R Z1814 u103 103) u115 115),(R Z6891 u28 28),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,Z3326,Z4567⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5612 u115 115),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7121 u88 88),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3546,(R (R Z4924 u14 14) u78 78)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5041 u14 14) u78 78) u127 127),Z194,Z194⟩,⟨Z1426,Z6414,Z1426,Z1426⟩,⟨Z2458,Z7461,Z2458,Z2458⟩,Z3854⟩,⟨⟨Z514,Z5237,Z514,Z514⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6785 u68 68),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u121 Z2957 121),(R Z7834 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4098 u14 14) u78 78)⟩,⟨⟨(R u1 Z817 1),Z5421,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1903 117),Z6926,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3378,(R (R Z4741 u14 14) u78 78)⟩,⟨⟨Z1088,Z5715,Z1088,Z1088⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7164 u104 104),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3596,(R (R (R Z4944 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4969 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1143 7),(R Z5970 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2308,(R (R (R Z7243 u75 75) u88 88) u104 104),Z2308,Z2308⟩,Z3658⟩,⟨⟨(R Z297 u78 78),(R (R Z5086 u84 84) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1481,(R Z6716 u68 68),Z1481,Z1481⟩,⟨(R Z2581 u52 52),(R Z7581 u88 88),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3883⟩,⟨⟨Z644,(R (R Z5326 u90 90) u127 127),Z644,Z644⟩,⟨Z1723,(R (R Z6831 u68 68) u88 88),Z1723,Z1723⟩,(R u121 Z3048 121),Z4211⟩,⟨⟨Z882,Z5509,Z882,Z882⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6996 u28 28) u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3443,Z4813⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4991 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1276 121),Z6134,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2347 u125 125),Z7301,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3713⟩,⟨⟨(R u1 Z392 1),(R Z5142 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1555,(R (R Z6738 u28 28) u68 68),Z1555,Z1555⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z7647 u28 28) u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z4026⟩,⟨⟨(R u71 Z733 71),(R Z5357 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,(R Z6863 u68 68),Z1758,Z1758⟩,(R u126 Z3205 126),Z4339⟩,⟨⟨Z932,Z5575,Z932,Z932⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z7085 u28 28),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,Z3509,(R (R (R Z4908 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5014 u14 14) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1368,Z6354,Z1368,Z1368⟩,⟨Z2403,(R Z7418 u104 104),Z2403,Z2403⟩,Z3780⟩,⟨⟨Z460,(R Z5197 u90 90),Z460,Z460⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z6764 u68 68),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u57 Z2943 57),(R Z7741 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4078 u14 14) u78 78)⟩,⟨⟨Z801,(R (R Z5392 u90 90) u115 115),Z801,Z801⟩,⟨Z1825,Z6895,Z1825,Z1825⟩,Z3339,(R Z4654 u115 115)⟩,⟨⟨Z1044,Z5641,Z1044,Z1044⟩,⟨Z2136,(R Z7130 u28 28),Z2136,Z2136⟩,Z3564,(R (R Z4929 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5049 u14 14) u78 78) u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6426,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7474 u104 104),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3861⟩,⟨⟨(R Z519 u43 43),Z5258,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1663 1),(R Z6790 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4115 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),Z5431,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z6941 u104 104),Z1924,Z1924⟩,Z3385,(R (R (R Z4746 u14 14) u78 78) u115 115)⟩,⟨⟨(R Z1098 u30 30),(R (R Z5746 u115 115) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z7183 u75 75) u104 104),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3615,(R (R (R Z4950 u14 14) u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4955 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1110,(R Z5788 u127 127),Z1110,Z1110⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7203 u75 75),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3632⟩,⟨⟨Z247,(R Z5062 u84 84),Z247,Z247⟩,⟨Z1447,(R (R Z6495 u28 28) u88 88),Z1447,Z1447⟩,⟨(R (R Z2504 u104 104) u128 128),Z7506,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3868⟩,⟨⟨Z557,(R Z5291 u127 127),Z557,Z557⟩,⟨(R u65 Z1692 65),(R Z6803 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4131 u84 84)⟩,⟨⟨(R u65 Z851 65),Z5452,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1936,Z6963,Z1936,Z1936⟩,Z3413,(R Z4756 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4977 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1205 u8 8) u56 56),(R (R Z5990 u28 28) u68 68),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨Z2320,(R (R Z7254 u28 28) u75 75),Z2320,Z2320⟩,Z3672⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z5095 u84 84),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R Z1495 u125 125),(R (R Z6721 u28 28) u68 68),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u116 Z2589 116),(R Z7591 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3915⟩,⟨⟨Z705,(R Z5334 u90 90),Z705,Z705⟩,⟨Z1735,(R (R Z6841 u28 28) u68 68),Z1735,Z1735⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4259 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5526,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z7050 u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3470,Z4842⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4997 u14 14) u78 78) u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1296,(R (R Z6190 u75 75) u88 88),Z1296,Z1296⟩,⟨(R u62 Z2360 62),(R Z7332 u88 88),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3750⟩,⟨⟨(R u1 Z402 1),(R (R Z5156 u84 84) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1562,(R (R Z6743 u68 68) u104 104),Z1562,Z1562⟩,⟨(R u119 (R u117 Z2761 117) 119),(R (R Z7690 u28 28) u88 88),(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z5366 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,(R Z6884 u75 75),Z1763,Z1763⟩,(R (R Z3233 u55 55) u64 64),Z4383⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z5596,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u57 Z2100 57),Z7100,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3522,(R (R (R Z4914 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z156,(R (R Z5029 u14 14) u78 78),Z156,Z156⟩,⟨Z1378,Z6374,Z1378,Z1378⟩,⟨Z2415,(R Z7444 u28 28),Z2415,Z2415⟩,Z3789⟩,⟨⟨(R Z488 u78 78),(R Z5206 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6773 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2948 57),(R Z7751 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4084 u14 14) u78 78)⟩,⟨⟨(R Z806 u78 78),(R Z5406 u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u116 Z1847 116),(R (R Z6906 u75 75) u88 88),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3355,(R (R Z4734 u14 14) u78 78)⟩,⟨⟨(R u117 Z1067 117),Z5656,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2162 u44 44),Z7145,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3572,(R (R (R Z4936 u14 14) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4960 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5845 u115 115),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R (R Z7210 u75 75) u104 104),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3642⟩,⟨⟨Z285,(R Z5071 u84 84),Z285,Z285⟩,⟨(R Z1471 u30 30),(R Z6510 u88 88),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2541 121),(R Z7522 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3876⟩,⟨⟨(R u108 Z588 108),(R Z5313 u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1700 65),(R (R Z6813 u68 68) u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3019 57),(R Z4150 u84 84)⟩,⟨⟨Z859,Z5471,Z859,Z859⟩,⟨Z1946,Z6975,Z1946,Z1946⟩,Z3425,(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4981 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,(R Z6002 u68 68),Z1235,Z1235⟩,⟨Z2330,(R (R Z7267 u75 75) u104 104),Z2330,Z2330⟩,Z3690⟩,⟨⟨(R u71 Z324 71),(R Z5104 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1499 u125 125),(R Z6728 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2611 u118 118),Z7598,(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R (R Z3975 u14 14) u78 78)⟩,⟨⟨(R u7 Z714 7),(R Z5341 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,(R Z6848 u68 68),Z1744,Z1744⟩,(R u62 (R u57 Z3125 57) 62),(R Z4291 u90 90)⟩,⟨⟨(R Z915 u90 90),Z5540,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),Z7068,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3489,Z4857⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5004 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6294,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2380 126),(R Z7355 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3759⟩,⟨⟨(R u65 Z430 65),(R Z5176 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1580,(R (R Z6751 u68 68) u75 75),Z1580,Z1580⟩,⟨(R u62 Z2790 62),(R Z7706 u88 88),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨Z777,(R Z5374 u90 90),Z777,Z777⟩,⟨Z1771,Z6888,Z1771,Z1771⟩,Z3319,Z4469⟩,⟨⟨Z973,Z5606,Z973,Z973⟩,⟨(R u121 Z2117 121),Z7111,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3531,(R (R (R Z4921 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5036 u14 14) u78 78),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1391 u75 75),(R Z6406 u88 88),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 Z2440 107),(R (R Z7448 u28 28) u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3835⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5224,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1638,(R Z6780 u68 68),Z1638,Z1638⟩,⟨(R u121 Z2953 121),(R Z7818 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4094 u14 14) u78 78)⟩,⟨⟨(R Z810 u78 78),(R (R Z5417 u90 90) u127 127),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1893,(R (R Z6912 u75 75) u104 104),Z1893,Z1893⟩,Z3373,(R (R Z4738 u14 14) u78 78)⟩,⟨⟨Z1079,(R (R Z5701 u115 115) u127 127),Z1079,Z1079⟩,⟨(R u108 Z2177 108),(R Z7153 u104 104),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3589,(R (R (R Z4940 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4966 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1135 7),(R (R Z5962 u68 68) u75 75),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2287 108),(R (R Z7227 u75 75) u88 88),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3649⟩,⟨⟨(R Z294 u78 78),(R (R Z5080 u84 84) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1476,Z6602,Z1476,Z1476⟩,⟨Z2560,(R Z7568 u28 28),Z2560,Z2560⟩,Z3880⟩,⟨⟨(R Z620 u14 14),(R Z5319 u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1706,(R Z6823 u68 68),Z1706,Z1706⟩,(R u57 Z3031 57),(R Z4182 u84 84)⟩,⟨⟨Z875,(R Z5498 u127 127),Z875,Z875⟩,⟨Z1957,(R Z6993 u28 28),Z1957,Z1957⟩,Z3437,Z4800⟩⟩,⟨⟨⟨Z35,(R (R (R Z4986 u14 14) u78 78) u115 115),Z35,Z35⟩,⟨(R u57 Z1245 57),Z6078,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2344 u125 125),Z7295,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3708⟩,⟨⟨(R (R (R Z386 u68 68) u88 88) u104 104),(R (R Z5126 u84 84) u127 127),(R (R (R Z386 u68 68) u88 88) u104 104),(R (R (R Z386 u68 68) u88 88) u104 104)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z6734 u68 68),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z7613 u104 104),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z4010⟩,⟨⟨(R u7 Z722 7),(R (R Z5347 u90 90) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,(R Z6857 u68 68),Z1755,Z1755⟩,(R u62 Z3182 62),Z4315⟩,⟨⟨Z922,(R Z5565 u127 127),Z922,Z922⟩,⟨Z2041,Z7082,Z2041,Z2041⟩,Z3505,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5010 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1363 u28 28),(R Z6309 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2391 126),(R Z7406 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3775⟩,⟨⟨Z443,(R Z5193 u90 90),Z443,Z443⟩,⟨(R Z1600 u87 87),(R (R Z6757 u68 68) u75 75),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u57 Z2940 57),(R Z7733 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4072 u14 14) u78 78)⟩,⟨⟨Z790,(R (R Z5381 u90 90) u127 127),Z790,Z790⟩,⟨Z1818,Z6892,Z1818,Z1818⟩,Z3327,(R Z4570 u115 115)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5616 u127 127),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7123 u88 88) u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3547,(R (R Z4925 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5042 u14 14) u78 78) u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1427,Z6418,Z1427,Z1427⟩,⟨Z2463,(R Z7463 u104 104),Z2463,Z2463⟩,Z3858⟩,⟨⟨(R Z515 u43 43),(R Z5246 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z6786 u68 68),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,(R u121 Z2961 121),(R (R Z4099 u14 14) u78 78)⟩,⟨⟨(R u1 Z821 1),Z5424,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u117 Z1905 117),Z6934,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3380,(R (R Z4743 u14 14) u78 78)⟩,⟨⟨Z1089,Z5726,Z1089,Z1089⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7176 u75 75),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3611,(R (R (R Z4945 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4971 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),(R Z5971 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,(R (R Z7248 u28 28) u75 75),Z2310,Z2310⟩,Z3661⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1484,(R Z6717 u68 68),Z1484,Z1484⟩,⟨(R Z2582 u52 52),(R (R Z7583 u88 88) u104 104),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3885⟩,⟨⟨(R Z646 u78 78),(R Z5328 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1724,(R (R Z6832 u68 68) u88 88),Z1724,Z1724⟩,(R u121 (R u107 Z3060 107) 121),Z4215⟩,⟨⟨Z884,Z5514,Z884,Z884⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7011 u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3445,Z4814⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4992 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1277 121),(R Z6149 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2348,Z7304,Z2348,Z2348⟩,Z3715⟩,⟨⟨(R u1 Z395 1),(R Z5146 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1556,(R Z6739 u68 68),Z1556,Z1556⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7667,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R Z4030 u115 115)⟩,⟨⟨(R u71 Z739 71),(R Z5361 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1759,(R (R Z6864 u68 68) u104 104),Z1759,Z1759⟩,(R u126 Z3206 126),Z4342⟩,⟨⟨Z935,(R Z5576 u127 127),Z935,Z935⟩,⟨(R (R Z2055 u8 8) u56 56),Z7088,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,Z3512,(R (R (R Z4909 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5015 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1369,(R Z6358 u88 88),Z1369,Z1369⟩,⟨Z2404,Z7428,Z2404,Z2404⟩,Z3782⟩,⟨⟨(R Z462 u14 14),(R Z5198 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z6767 u68 68),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u57 Z2944 57),(R Z7742 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4079 u14 14) u78 78)⟩,⟨⟨Z802,(R Z5397 u90 90),Z802,Z802⟩,⟨Z1831,(R Z6896 u104 104),Z1831,Z1831⟩,Z3341,Z4666⟩,⟨⟨(R Z1046 u53 53),(R Z5642 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2143,(R (R Z7132 u28 28) u104 104),Z2143,Z2143⟩,Z3566,(R (R Z4930 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z5050 u14 14) u78 78) u115 115) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1443 u90 90),(R Z6430 u104 104),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7491 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3862⟩,⟨⟨Z546,Z5266,Z546,Z546⟩,⟨(R u1 Z1666 1),(R Z6794 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4117 u14 14) u78 78) u127 127)⟩,⟨⟨(R u65 Z843 65),Z5433,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z6947,Z1925,Z1925⟩,Z3386,(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R Z1101 u30 30),(R Z5752 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z7192 u28 28) u75 75),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3616,(R (R (R (R Z4951 u14 14) u78 78) u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4956 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1119,(R (R Z5831 u115 115) u127 127),Z1119,Z1119⟩,⟨(R u108 (R u107 Z2275 107) 108),(R (R Z7204 u75 75) u88 88),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3633⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z5063 u84 84),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1461,(R Z6498 u88 88),Z1461,Z1461⟩,⟨Z2507,(R (R Z7512 u28 28) u88 88),Z2507,Z2507⟩,Z3873⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5292,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1694 65),(R (R Z6808 u28 28) u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4135 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5453 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,Z6964,Z1937,Z1937⟩,Z3415,(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4978 u14 14) u78 78) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1206 u8 8) u56 56),(R (R Z5991 u28 28) u68 68),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨Z2323,(R Z7258 u75 75),Z2323,Z2323⟩,Z3675⟩,⟨⟨(R u71 Z318 71),(R (R Z5097 u84 84) u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1496 u125 125),(R Z6723 u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u116 Z2590 116),(R (R Z7592 u28 28) u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3931⟩,⟨⟨(R u7 Z707 7),(R Z5338 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1737,(R (R Z6842 u28 28) u68 68),Z1737,Z1737⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z4266 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5531 u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z7061,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3471,(R Z4844 u115 115)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5000 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6202 u75 75),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),(R Z7333 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3754⟩,⟨⟨(R u65 Z418 65),(R Z5170 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1566,(R Z6745 u68 68),Z1566,Z1566⟩,⟨(R u117 Z2764 117),(R (R (R Z7692 u28 28) u88 88) u104 104),(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R (R Z4054 u14 14) u78 78)⟩,⟨⟨(R Z754 u75 75),(R (R Z5368 u90 90) u115 115),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1764,Z6885,Z1764,Z1764⟩,(R Z3234 u64 64),Z4391⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u115 115),(R Z5597 u127 127),(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨(R u57 Z2102 57),(R Z7102 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3524,(R (R (R Z4915 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z157,(R (R Z5030 u14 14) u78 78),Z157,Z157⟩,⟨Z1385,Z6378,Z1385,Z1385⟩,⟨(R Z2423 u43 43),(R Z7445 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3823⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5207 u90 90) u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6774 u68 68) u104 104),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2949 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4089 u14 14) u78 78)⟩,⟨⟨(R Z807 u78 78),(R (R Z5407 u90 90) u127 127),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6909 u75 75),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z3357,(R (R (R Z4735 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z1070 u87 87),Z5661,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u108 Z2164 108),Z7146,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3574,(R (R (R Z4937 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4961 u14 14) u78 78) u115 115),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1127 u118 118),(R Z5852 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2279 108),(R (R Z7217 u28 28) u75 75),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3644⟩,⟨⟨Z286,(R (R Z5072 u84 84) u127 127),Z286,Z286⟩,⟨(R Z1472 u30 30),(R (R Z6514 u88 88) u104 104),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2542 121),(R Z7523 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3877⟩,⟨⟨(R u108 Z591 108),(R Z5314 u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u65 Z1701 65),(R Z6815 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3020 57),(R Z4151 u84 84)⟩,⟨⟨Z864,(R Z5472 u127 127),Z864,Z864⟩,⟨Z1949,(R Z6977 u104 104),Z1949,Z1949⟩,Z3427,(R Z4787 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4983 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1239 57),(R Z6006 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,(R (R Z7273 u75 75) u104 104),Z2332,Z2332⟩,Z3691⟩,⟨⟨(R u71 Z327 71),(R Z5113 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 Z1530 126),(R (R Z6731 u68 68) u75 75),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2629,Z7605,Z2629,Z2629⟩,(R (R Z3976 u14 14) u78 78)⟩,⟨⟨(R u7 Z716 7),(R Z5344 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,(R Z6849 u68 68),Z1746,Z1746⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4294 u90 90) u115 115)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5544,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z7072 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3491,Z4887⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5005 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,Z6298,Z1341,Z1341⟩,⟨(R u126 Z2382 126),(R Z7372 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3760⟩,⟨⟨(R u65 Z431 65),(R Z5181 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1582,(R (R (R Z6753 u68 68) u75 75) u88 88),Z1582,Z1582⟩,⟨(R u62 Z2792 62),(R (R Z7707 u88 88) u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4063 u14 14) u78 78)⟩,⟨⟨(R (R Z779 u8 8) u14 14),(R Z5375 u90 90),(R (R Z779 u8 8) u14 14),(R (R Z779 u8 8) u14 14)⟩,⟨(R Z1787 u43 43),Z6889,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3322,Z4523⟩,⟨⟨Z976,(R Z5607 u127 127),Z976,Z976⟩,⟨(R u121 Z2119 121),Z7112,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3534,(R (R Z4922 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z5037 u14 14) u78 78) u115 115),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1392 u75 75),(R Z6410 u28 28),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z7450 u28 28),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3837⟩,⟨⟨Z496,Z5227,Z496,Z496⟩,⟨Z1644,(R (R Z6782 u68 68) u88 88),Z1644,Z1644⟩,⟨(R u121 Z2955 121),Z7820,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4095 u14 14) u78 78)⟩,⟨⟨Z811,Z5419,Z811,Z811⟩,⟨(R Z1894 u53 53),Z6920,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z3375,(R (R Z4739 u14 14) u78 78)⟩,⟨⟨Z1082,(R Z5707 u127 127),Z1082,Z1082⟩,⟨Z2187,Z7155,Z2187,Z2187⟩,Z3591,(R (R (R Z4941 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4967 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),(R Z5966 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2294 108),(R Z7232 u75 75),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3651⟩,⟨⟨(R Z295 u78 78),(R (R Z5081 u84 84) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1478,(R Z6634 u104 104),Z1478,Z1478⟩,⟨Z2566,(R (R Z7578 u28 28) u88 88),Z2566,Z2566⟩,Z3881⟩,⟨⟨(R Z621 u14 14),(R Z5320 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1712,(R (R Z6824 u68 68) u104 104),Z1712,Z1712⟩,(R u57 Z3033 57),Z4195⟩,⟨⟨Z877,(R (R Z5502 u115 115) u127 127),Z877,Z877⟩,⟨Z1959,(R Z6994 u28 28),Z1959,Z1959⟩,Z3439,Z4801⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4989 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1248 57),(R Z6102 u75 75),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2345 u125 125),(R Z7297 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3710⟩,⟨⟨Z387,(R Z5136 u84 84),Z387,Z387⟩,⟨Z1553,(R Z6735 u68 68),Z1553,Z1553⟩,⟨(R Z2637 u52 52),Z7615,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4018⟩,⟨⟨(R u7 Z723 7),(R Z5350 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,(R (R Z6858 u68 68) u104 104),Z1756,Z1756⟩,(R u62 Z3191 62),Z4327⟩,⟨⟨Z924,Z5566,Z924,Z924⟩,⟨(R Z2052 u8 8),Z7083,(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3506,(R (R (R Z4906 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5011 u14 14) u78 78) u127 127),Z88,Z88⟩,⟨(R Z1364 u28 28),Z6350,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2396 u78 78),(R Z7413 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3776⟩,⟨⟨Z450,(R Z5194 u90 90),Z450,Z450⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R (R Z6759 u68 68) u75 75) u104 104),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u57 Z2941 57),(R Z7734 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4074 u14 14) u78 78)⟩,⟨⟨Z791,(R Z5390 u90 90),Z791,Z791⟩,⟨Z1819,Z6893,Z1819,Z1819⟩,Z3333,Z4582⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5636,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),(R Z7128 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3550,(R (R Z4926 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5045 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1430,Z6419,Z1430,Z1430⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7469 u104 104),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3859⟩,⟨⟨(R Z517 u43 43),(R Z5253 u115 115),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z6787 u68 68),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,(R u121 Z2962 121),(R (R (R Z4103 u14 14) u78 78) u115 115)⟩,⟨⟨(R u1 Z823 1),Z5425,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1914 117),(R Z6936 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3382,(R (R Z4744 u14 14) u78 78)⟩,⟨⟨Z1095,Z5741,Z1095,Z1095⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7181 u75 75),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3613,(R (R (R Z4946 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4972 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1183,(R Z5974 u68 68),Z1183,Z1183⟩,⟨Z2316,(R (R Z7249 u28 28) u75 75),Z2316,Z2316⟩,Z3663⟩,⟨⟨(R u7 Z308 7),(R Z5088 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1485,(R Z6718 u68 68),Z1485,Z1485⟩,⟨(R Z2584 u52 52),(R Z7588 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3886⟩,⟨⟨(R Z647 u78 78),(R Z5329 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1726,(R (R (R Z6834 u68 68) u88 88) u104 104),Z1726,Z1726⟩,Z3071,Z4223⟩,⟨⟨Z887,Z5515,Z887,Z887⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z7043 u28 28) u75 75),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3446,(R Z4825 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4994 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1279 121),(R Z6151 u104 104),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2351 62),Z7314,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3735⟩,⟨⟨(R u1 Z396 1),(R (R Z5147 u84 84) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1557,(R Z6740 u68 68),Z1557,Z1557⟩,⟨(R u116 (R (R Z2716 u84 84) u115 115) 116),(R Z7673 u104 104),(R u116 (R (R Z2716 u84 84) u115 115) 116),(R u116 (R (R Z2716 u84 84) u115 115) 116)⟩,Z4042⟩,⟨⟨(R u71 Z740 71),(R (R Z5362 u90 90) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1760,(R Z6866 u68 68),Z1760,Z1760⟩,(R u126 Z3209 126),Z4347⟩,⟨⟨Z938,(R Z5586 u127 127),Z938,Z938⟩,⟨Z2083,(R Z7090 u104 104),Z2083,Z2083⟩,Z3515,(R (R (R Z4910 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5016 u14 14) u78 78) u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1372,(R Z6362 u28 28),Z1372,Z1372⟩,⟨Z2405,(R (R Z7434 u28 28) u88 88),Z2405,Z2405⟩,Z3783⟩,⟨⟨Z470,(R Z5200 u90 90),Z470,Z470⟩,⟨Z1606,(R (R Z6769 u28 28) u68 68),Z1606,Z1606⟩,⟨(R u57 Z2945 57),(R (R Z7743 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4080 u14 14) u78 78)⟩,⟨⟨Z803,(R (R Z5398 u90 90) u115 115),Z803,Z803⟩,⟨(R (R Z1839 u44 44) u52 52),Z6898,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3351,(R Z4670 u127 127)⟩,⟨⟨(R Z1049 u53 53),(R Z5652 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2157 u44 44),(R Z7134 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3568,(R (R Z4931 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5056 u14 14) u78 78) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6454 u28 28),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 Z2481 108),Z7494,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3863⟩,⟨⟨Z547,(R Z5267 u127 127),Z547,Z547⟩,⟨(R u1 Z1672 1),(R (R Z6795 u68 68) u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4119 u14 14) u78 78) u127 127)⟩,⟨⟨(R u65 Z845 65),Z5436,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z6953,Z1928,Z1928⟩,Z3388,(R (R (R Z4750 u14 14) u78 78) u127 127)⟩,⟨⟨(R Z1102 u30 30),Z5762,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7195 u75 75),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3618,(R (R Z4952 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4958 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5837 u127 127),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R Z7205 u28 28) u75 75),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3635⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z5066 u84 84),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1469 u30 30),(R Z6502 u88 88),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2509 57),(R Z7515 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3874⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5301,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1695 65),(R Z6810 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4146 u84 84)⟩,⟨⟨(R u65 Z854 65),Z5462,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1943,(R Z6966 u104 104),Z1943,Z1943⟩,Z3422,(R Z4768 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4979 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1207 u8 8) u56 56),(R Z5994 u68 68),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨Z2325,(R Z7265 u75 75),Z2325,Z2325⟩,Z3677⟩,⟨⟨(R u71 Z319 71),(R (R Z5101 u84 84) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1497 u125 125),(R Z6725 u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2596,(R Z7594 u28 28),Z2596,Z2596⟩,Z3947⟩,⟨⟨(R u7 Z710 7),(R (R Z5339 u90 90) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1739,(R (R (R Z6843 u28 28) u68 68) u104 104),Z1739,Z1739⟩,(R u116 (R u108 Z3105 108) 116),(R Z4275 u90 90)⟩,⟨⟨(R Z913 u84 84),Z5532,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),Z7062,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3477,Z4847⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5001 u14 14) u78 78) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6242,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2365 62),Z7337,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3756⟩,⟨⟨(R u65 Z421 65),(R (R Z5171 u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1571,(R (R Z6749 u68 68) u75 75),Z1571,Z1571⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7698 u88 88),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R (R Z4055 u14 14) u78 78)⟩,⟨⟨Z758,(R Z5371 u90 90),Z758,Z758⟩,⟨Z1765,Z6886,Z1765,Z1765⟩,(R (R Z3235 u55 55) u64 64),Z4399⟩,⟨⟨(R (R Z969 u87 87) u115 115),Z5598,(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7107 u88 88),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3528,(R (R (R Z4919 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z161,(R (R Z5034 u14 14) u78 78),Z161,Z161⟩,⟨(R Z1388 u75 75),(R Z6382 u104 104),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 Z2428 107),(R Z7446 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3830⟩,⟨⟨(R Z490 u90 90),Z5210,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1633,(R Z6776 u68 68),Z1633,Z1633⟩,⟨(R u121 Z2951 121),Z7800,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4091 u14 14) u78 78)⟩,⟨⟨(R Z808 u78 78),(R (R Z5410 u90 90) u115 115),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6910 u75 75),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z3359,(R (R Z4736 u14 14) u78 78)⟩,⟨⟨Z1076,(R Z5662 u127 127),Z1076,Z1076⟩,⟨(R u108 Z2166 108),(R Z7147 u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3575,(R (R (R Z4938 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4964 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5862 u127 127),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u108 Z2281 108),(R Z7220 u75 75),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3645⟩,⟨⟨Z289,(R (R Z5075 u84 84) u90 90),Z289,Z289⟩,⟨Z1474,(R Z6534 u28 28),Z1474,Z1474⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7524 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3878⟩,⟨⟨(R (R Z593 u68 68) u75 75),(R Z5315 u90 90),(R (R Z593 u68 68) u75 75),(R (R Z593 u68 68) u75 75)⟩,⟨(R u65 Z1703 65),(R (R Z6818 u68 68) u88 88),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3022 57),(R Z4159 u84 84)⟩,⟨⟨Z866,Z5492,Z866,Z866⟩,⟨Z1950,(R Z6984 u88 88),Z1950,Z1950⟩,Z3428,(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4984 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),(R (R Z6010 u68 68) u104 104),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,(R Z7275 u75 75),Z2336,Z2336⟩,Z3696⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R Z5114 u84 84) u127 127),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R u126 Z1535 126),(R Z6732 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2633,(R Z7607 u104 104),Z2633,Z2633⟩,(R Z3978 u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z5345 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1749,(R (R Z6851 u68 68) u104 104),Z1749,Z1749⟩,(R u62 (R u57 Z3131 57) 62),(R Z4306 u90 90)⟩,⟨⟨Z917,Z5545,Z917,Z917⟩,⟨Z2031,Z7075,Z2031,Z2031⟩,Z3498,Z4892⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5006 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,Z6302,Z1358,Z1358⟩,⟨(R u126 Z2386 126),(R Z7401 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3762⟩,⟨⟨(R Z436 u75 75),(R (R Z5182 u84 84) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1585,(R (R (R Z6754 u28 28) u68 68) u75 75),Z1585,Z1585⟩,⟨(R u57 Z2938 57),(R (R Z7713 u88 88) u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4067 u14 14) u78 78)⟩,⟨⟨(R (R Z780 u8 8) u14 14),(R Z5376 u90 90),(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨(R Z1791 u43 43),(R Z6890 u88 88),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3323,Z4531⟩,⟨⟨Z982,Z5610,Z982,Z982⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7118 u28 28) u88 88),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3545,(R (R Z4923 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z5040 u14 14) u78 78),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1393 u75 75),(R Z6411 u28 28),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2454,Z7454,Z2454,Z2454⟩,Z3840⟩,⟨⟨Z499,Z5233,Z499,Z499⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6783 u28 28) u68 68),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u121 Z2956 121),(R Z7824 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4096 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),Z5420,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1902,(R Z6922 u28 28),Z1902,Z1902⟩,Z3376,(R (R Z4740 u14 14) u78 78)⟩,⟨⟨Z1086,Z5711,Z1086,Z1086⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7158 u104 104),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3593,(R (R (R Z4942 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4968 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1141 7),(R Z5969 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,(R (R Z7241 u75 75) u88 88),Z2295,Z2295⟩,Z3656⟩,⟨⟨Z296,(R (R (R Z5083 u84 84) u90 90) u115 115),Z296,Z296⟩,⟨Z1479,(R Z6713 u68 68),Z1479,Z1479⟩,⟨Z2579,(R Z7580 u88 88),Z2579,Z2579⟩,Z3882⟩,⟨⟨Z641,(R Z5325 u90 90),Z641,Z641⟩,⟨Z1714,(R (R (R Z6829 u28 28) u68 68) u88 88),Z1714,Z1714⟩,(R u121 (R u107 Z3047 107) 121),Z4199⟩,⟨⟨Z879,(R Z5508 u127 127),Z879,Z879⟩,⟨Z1968,(R Z6995 u28 28),Z1968,Z1968⟩,Z3441,(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4990 u14 14) u78 78) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1274 121),(R Z6131 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2346 u125 125),Z7300,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3712⟩,⟨⟨(R u1 Z389 1),(R Z5138 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,(R (R Z6737 u68 68) u88 88),Z1554,Z1554⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7644 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z4022⟩,⟨⟨(R u7 Z725 7),(R (R Z5351 u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R Z6860 u68 68),Z1757,Z1757⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4331⟩,⟨⟨Z926,(R Z5571 u127 127),Z926,Z926⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z7084 u88 88),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,Z3508,(R (R (R Z4907 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5013 u14 14) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1365 u28 28),Z6351,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,Z7416,Z2401,Z2401⟩,Z3778⟩,⟨⟨Z456,(R Z5196 u90 90),Z456,Z456⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z6761 u68 68) u75 75),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u57 Z2942 57),(R (R Z7736 u28 28) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4075 u14 14) u78 78)⟩,⟨⟨Z794,(R Z5391 u90 90),Z794,Z794⟩,⟨Z1822,Z6894,Z1822,Z1822⟩,Z3337,Z4627⟩,⟨⟨Z1023,(R Z5637 u127 127),Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R Z7129 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3563,(R (R Z4927 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5046 u14 14) u78 78) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6422,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7471,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3860⟩,⟨⟨(R Z518 u43 43),(R Z5257 u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1659,(R (R Z6788 u68 68) u104 104),Z1659,Z1659⟩,(R u121 Z2963 121),(R (R Z4114 u14 14) u78 78)⟩,⟨⟨Z833,Z5429,Z833,Z833⟩,⟨(R Z1919 u103 103),Z6939,(R Z1919 u103 103),(R Z1919 u103 103)⟩,Z3384,(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R Z1097 u30 30),(R Z5742 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z7182 u75 75),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3614,(R (R (R (R Z4947 u14 14) u78 78) u90 90) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4973 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1193,(R Z5978 u68 68),Z1193,Z1193⟩,⟨Z2318,(R (R Z7250 u28 28) u75 75),Z2318,Z2318⟩,Z3665⟩,⟨⟨(R u7 Z314 7),(R Z5089 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1487,(R Z6719 u68 68),Z1487,Z1487⟩,⟨Z2585,(R Z7589 u28 28),Z2585,Z2585⟩,Z3895⟩,⟨⟨(R Z649 u78 78),(R Z5332 u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1729,(R (R Z6839 u28 28) u68 68),Z1729,Z1729⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),Z4231⟩,⟨⟨Z897,Z5519,Z897,Z897⟩,⟨(R Z1975 u118 118),(R Z7046 u75 75),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3449,Z4828⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4995 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1280 121),(R Z6178 u75 75),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2354 62),Z7320,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3737⟩,⟨⟨(R u1 Z398 1),(R Z5150 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1558,(R Z6741 u68 68),Z1558,Z1558⟩,⟨(R u119 (R u117 Z2757 117) 119),(R (R Z7688 u28 28) u88 88),(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩,(R Z4046 u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z5363 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1761,(R (R Z6869 u68 68) u104 104),Z1761,Z1761⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z4378⟩,⟨⟨Z940,Z5588,Z940,Z940⟩,⟨(R u57 Z2089 57),(R Z7096 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3517,(R (R (R Z4911 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5019 u14 14) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1374,Z6366,Z1374,Z1374⟩,⟨Z2409,(R Z7437 u88 88),Z2409,Z2409⟩,Z3784⟩,⟨⟨Z481,(R Z5201 u90 90),Z481,Z481⟩,⟨Z1614,(R Z6771 u68 68),Z1614,Z1614⟩,⟨(R u57 Z2946 57),(R Z7745 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨Z804,(R Z5401 u90 90),Z804,Z804⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6903 u75 75),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3352,(R Z4691 u127 127)⟩,⟨⟨(R u117 Z1056 117),Z5653,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2159 u44 44),Z7138,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3569,(R (R (R Z4932 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5057 u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1445 u84 84),(R Z6455 u28 28),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 Z2487 108),(R Z7496 u104 104),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3864⟩,⟨⟨Z548,Z5275,Z548,Z548⟩,⟨(R u1 Z1674 1),(R (R Z6796 u28 28) u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u65 Z847 65),Z5437,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R Z6954 u104 104),Z1931,Z1931⟩,Z3390,(R Z4751 u84 84)⟩,⟨⟨Z1107,(R Z5767 u127 127),Z1107,Z1107⟩,⟨(R u108 (R u107 Z2272 107) 108),(R (R Z7197 u75 75) u104 104),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3619,(R (R Z4953 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24121 ok24121)
