import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s25217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033491552) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1103486372377247766) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980291) (lf 792723699739787300) (lf 13758980291) (lf 13758980291)) (lf 1859795)) (node (node (lf 7379382255801213173892) (lf 9150593950447406153752) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452199) (lf 6493920521460625080328) (lf 11745452199) (lf 11745452199)) (lf 46734814781461) (lf 3178761)) (node (node (lf 14161191059) (lf 139650191573046) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559963) (lf 7305577262904345001996) (lf 105016045559963) (lf 105016045559963)) (lf 794717) (lf 3547567)) (node (node (lf 156136825372692) (lf 8412697192288196706376) (lf 156136825372692) (lf 156136825372692)) (node (lf 55531042086981) (lf 747678907372978196) (lf 55531042086981) (lf 55531042086981)) (lf 13208400238163494748198) (lf 3252619))) (node (node (node (lf 1597573) (lf 981884783653765174) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 1103492970386636836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 882806693175001126) (lf 121509793849541) (lf 121509793849541)) (lf 7986798647)) (node (node (lf 112709673787525) (lf 1035927976698888232) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450129) (lf 6272586614173472079880) (lf 1450129) (lf 1450129)) (lf 16577716423) (lf 3178773)) (node (node (lf 116558232961156) (lf 139651399532616) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576148511) (lf 7305604284502109274124) (lf 34638576148511) (lf 34638576148511)) (lf 12913288357932668928030) (lf 3391821)) (node (node (lf 12819095707) (lf 9371972922318135263308) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 81369766690836) (lf 125908377247941) (lf 125908377247941)) (lf 1876169) (lf 3539325))) (node (node (node (lf 2483134469) (lf 1026937272601968724) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 134702523875376) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 882802289893998640) (lf 7449731147) (lf 7449731147)) (lf 1040507)) (node (node (lf 1433745) (lf 123156845821996) (lf 1433745) (lf 1433745)) (node (lf 105015777091763) (lf 747672310303211528) (lf 105015777091763) (lf 105015777091763)) (lf 66526963769417) (lf 3522845)) (node (node (lf 1253401) (lf 126458467762266) (lf 1253401) (lf 1253401)) (node (lf 9371806279240076607646) (lf 891813890684928012) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 53332690018385) (lf 3359067)) (node (node (lf 2886000675) (lf 1103472077786349576) (lf 2886000675) (lf 2886000675)) (node (lf 113812943986883) (lf 891795195497594902) (lf 113812943986883) (lf 113812943986883)) (lf 1957999) (lf 327691))) (node (node (node (lf 188423) (lf 112160387203096) (lf 188423) (lf 188423)) (node (lf 846773498580074636) (lf 134703328460868) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6107603027) (lf 891820484265033796) (lf 6107603027) (lf 6107603027)) (lf 140203773386943)) (node (node (lf 5435957257) (lf 9150566939844758159404) (lf 5435957257) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 882780299124572168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 122610245066955) (lf 3457325)) (node (node (lf 12416393353) (lf 7822338321638029361206) (lf 12416393353) (lf 12416393353)) (node (lf 13624713411) (lf 6125057704176870785044) (lf 13624713411) (lf 13624713411)) (lf 1876069) (lf 3424613)) (node (node (lf 125905692565667) (lf 134699570364428) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 891813891624452122) (lf 48933166948361) (lf 48933166948361)) (lf 1007735) (lf 12214255627)))) (node (node (node (node (lf 548869) (lf 15301640203) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 134700241453078) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504387) (lf 101166076330020) (lf 14698504387) (lf 14698504387)) (lf 991349)) (node (node (lf 1138699) (lf 1116987273641295912) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 7453151213295266594824) (lf 16040452263) (lf 16040452263)) (lf 102762974726248130400632852) (lf 3293449)) (node (node (lf 12013756563) (lf 119859250413626) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 8191020978444014092300) (lf 105015911211163) (lf 105015911211163)) (lf 15101305051) (lf 3342661)) (node (node (lf 1302559) (lf 8486511190180933402696) (lf 1302559) (lf 1302559)) (node (lf 97926681115943860034904068) (lf 7010528441314304147476) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16040911047) (lf 3449251))) (node (node (node (lf 1204363) (lf 954865384644313146) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 1103512761596231716) (lf 102816082665643) (lf 102816082665643)) (node (lf 120960038027460) (lf 101166210547750) (lf 120960038027460) (lf 120960038027460)) (lf 17114783975)) (node (node (lf 918813498284261508) (lf 954875276826345512) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959840787) (lf 693629114774667272) (lf 3959840787) (lf 3959840787)) (lf 135254830104774) (lf 3227927)) (node (node (lf 84022336846697872777953286) (lf 125358016593996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96114251522628260181950494) (lf 828752500785184780) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 140202833862875) (lf 3178833)) (node (node (lf 14966841503) (lf 9371954912317672259668) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 6272631657866327261206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040878283) (lf 3441023))) (node (node (node (lf 9463472261) (lf 1026940571136852058) (lf 9463472261) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 1103492971191943216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198023) (lf 891820490707484740) (lf 13893198023) (lf 13893198023)) (lf 893021)) (node (node (lf 1695883) (lf 139649520484396) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 828759097586614280) (lf 105015777091735) (lf 105015777091735)) (lf 12691792317210304249880) (lf 3227943)) (node (node (lf 48929945329673) (lf 126458870415456) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564857) (lf 855760900920426508) (lf 1564857) (lf 1564857)) (lf 15101321437) (lf 3244383)) (node (node (lf 12013838499) (lf 1103486371437723656) (lf 12013838499) (lf 12013838499)) (node (lf 15503777987) (lf 6493992588950267789338) (lf 15503777987) (lf 15503777987)) (lf 1958119) (lf 102263909990440))) (node (node (node (lf 1237127) (lf 125354526933016) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 16442392656) (lf 4228259887) (lf 4228259887)) (lf 6107586579) (lf 140203706269886)) (node (node (lf 11879456909) (lf 9371972904725949218860) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 891787498916200456) (lf 16711622839) (lf 16711622839)) (lf 999920078253867210) (lf 3244337)) (node (node (lf 6107389979) (lf 7822338331533634011208) (lf 6107389979) (lf 6107389979)) (node (lf 14161600707) (lf 7010501419716539875348) (lf 14161600707) (lf 14161600707)) (lf 13134604257418382426148) (lf 3457383)) (node (node (lf 1026915284114751620) (lf 1103478675661520916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 855768597501820954) (lf 110514274869385) (lf 110514274869385)) (lf 1007699) (lf 12483387450)))) (node (node (node (node (lf 286739) (lf 16644104312) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 1103486372645683226) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 891802892078989348) (lf 44535388921869) (lf 44535388921869)) (lf 2007269)) (node (node (lf 614411) (lf 13690830888) (lf 614411) (lf 614411)) (node (lf 11215841098488869093392) (lf 6124994647185017716744) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1098999269653364932) (lf 3244301)) (node (node (lf 5704458261) (lf 139650460008506) (lf 5704458261) (lf 5704458261)) (node (lf 855787295844155546) (lf 6272568601973985820684) (lf 855787295844155546) (lf 855787295844155546)) (lf 15101305037) (lf 3260743)) (node (node (lf 4228112407) (lf 9371981927318366765128) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 101165002588180) (lf 117111747289283) (lf 117111747289283)) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 1597587) (lf 981896878281670732) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 1103486373450989606) (lf 12550791339) (lf 12550791339)) (node (lf 120960037978252) (lf 882796791798988838) (lf 120960037978252) (lf 120960037978252)) (lf 16577781943)) (node (node (lf 139271) (lf 1117009263874179112) (lf 139271) (lf 139271)) (node (lf 12550824099) (lf 7231862342004387381256) (lf 12550824099) (lf 12550824099)) (lf 135254830006422) (lf 3408153)) (node (node (lf 10256632915856606773254) (lf 119860995244116) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17114325179) (lf 7231871351402665394188) (lf 17114325179) (lf 17114325179)) (lf 140202833862863) (lf 3391829)) (node (node (lf 1253521) (lf 9150621011627589025888) (lf 1253521) (lf 1253521)) (node (lf 8412670172895966150788) (lf 828753600967917590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15973761226) (lf 100064618266635))) (node (node (node (lf 10000375941) (lf 1035953267949748324) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059277) (lf 134703329247300) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714439) (lf 108863999836230) (lf 16040714439) (lf 16040714439)) (lf 1810621)) (node (node (lf 1695903) (lf 8043681230626878980140) (lf 1695903) (lf 1695903)) (node (lf 105015642841255) (lf 792708307113869320) (lf 105015642841255) (lf 105015642841255)) (lf 52232909840411) (lf 3457321)) (node (node (lf 84122774184073) (lf 136354743648356) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548465) (lf 6124994653782087483412) (lf 1548465) (lf 1548465)) (lf 15504023779) (lf 3342687)) (node (node (lf 15235080355) (lf 134699301863432) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 6272640667264605274138) (lf 44535120453701) (lf 44535120453701)) (lf 17114718439) (lf 123154631229480))) (node (node (node (lf 40134926016521) (lf 7379517368183718068248) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449468971) (lf 6124949611188743929864) (lf 7449468971) (lf 7449468971)) (lf 14295916691) (lf 3227907)) (node (node (lf 1204243) (lf 109963377180726) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 5682263784414951669772) (lf 1531963) (lf 1531963)) (lf 999919527894007962) (lf 3424567)) (node (node (lf 120409073901723) (lf 8486421118188385828936) (lf 120409073901723) (lf 120409073901723)) (node (lf 8338874188302428700867) (lf 738671708118220820) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15369789637) (lf 3285391)) (node (node (lf 1368103) (lf 134700107235348) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 747687704002871332) (lf 1663051) (lf 1663051)) (lf 111830139851395718072385586) (lf 13690830859)))) (node (node (node (node (lf 1106053) (lf 837769595577647158) (lf 1106053) (lf 1106053)) (node (lf 1333091880732508196) (lf 134702523777060) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 59928820162573) (lf 828759099599880230) (lf 59928820162573) (lf 59928820162573)) (lf 8121147495)) (node (node (lf 1663115) (lf 15301640232) (lf 1663115) (lf 1663115)) (node (lf 1450159) (lf 675614716265152520) (lf 1450159) (lf 1450159)) (lf 1098999269653250196) (lf 3244303)) (node (node (lf 83572884127876) (lf 123158724870216) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685107373) (lf 6272586616372495335436) (lf 12685107373) (lf 12685107373)) (lf 69825498701915) (lf 3162443)) (node (node (lf 1302679) (lf 9150566957436944203852) (lf 1302679) (lf 1302679)) (node (lf 125907840344261) (lf 882786896731209748) (lf 125907840344261) (lf 125907840344261)) (lf 2040039) (lf 3416479))) (node (node (node (lf 872488965) (lf 981901276059746388) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 134701315129382) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 91265371340838) (lf 6376005711) (lf 6376005711)) (lf 206716307161204)) (node (node (lf 81605370723245044590002182) (lf 109962706092076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 828753600028393480) (lf 34638307581975) (lf 34638307581975)) (lf 53332287332377) (lf 3375389)) (node (node (lf 12282175639) (lf 136353669906516) (lf 12282175639) (lf 12282175639)) (node (lf 17114325167) (lf 7010555458514021908492) (lf 17114325167) (lf 17114325167)) (lf 17114587343) (lf 3178841)) (node (node (lf 123155906756752) (lf 1103458883646619656) (lf 123155906756752) (lf 123155906756752)) (node (lf 98531217785703672605851654) (lf 101165136805910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 130857051963562) (lf 10201653272))) (node (node (node (lf 13221666949) (lf 94568200896536) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580123812) (lf 16443179096) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396576851988690042896) (lf 130854232637528) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 14093884496544902529118)) (node (node (lf 1140957193) (lf 9371846803936382615596) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 101164197281800) (lf 135802505322647) (lf 135802505322647)) (lf 104576584816600607743361050) (lf 3244331)) (node (node (lf 101715094462601) (lf 139654620758136) (lf 101715094462601) (lf 101715094462601)) (node (lf 4765294659) (lf 6051225691885624573972) (lf 4765294659) (lf 4765294659)) (lf 1892579) (lf 3490145)) (node (node (lf 1351717) (lf 1103472078054785036) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 7010528444612839030810) (lf 44535120453641) (lf 44535120453641)) (lf 16040911055) (lf 11543085067))) (node (node (node (lf 79791760605864921497911300) (lf 9371846792941266337816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702699) (lf 7305541231908302716936) (lf 11879702699) (lf 11879702699)) (lf 14698569923) (lf 3449251)) (node (node (lf 5570224147) (lf 123157516910646) (lf 5570224147) (lf 5570224147)) (node (lf 11585104751532957909018) (lf 6493920523659648335884) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 6241869901) (lf 3440955)) (node (node (lf 981886983952621706) (lf 8412670170690432434248) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 46734412161093) (lf 828753600833699860) (lf 46734412161093) (lf 46734412161093)) (lf 1892455) (lf 3359091)) (node (node (lf 56628003282983) (lf 1103473178237517846) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175256455500754599946) (lf 765702102512386084) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007219) (lf 14630838362))))) (node (node (node (node (node (lf 90117) (lf 15033171979) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 1103489670912180246) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698520779) (lf 792723700276658212) (lf 14698520779) (lf 14698520779)) (lf 1859763)) (node (node (lf 900799099506311300) (lf 11543085096) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226795) (lf 7010429355525432049672) (lf 12819226795) (lf 12819226795)) (lf 51133264076821) (lf 3211529)) (node (node (lf 10403111059) (lf 109963645616186) (lf 10403111059) (lf 10403111059)) (node (lf 103916399648939) (lf 7453151215494289850380) (lf 103916399648939) (lf 103916399648939)) (lf 6241820749) (lf 3178821)) (node (node (lf 156136825372684) (lf 8486484168583169130568) (lf 156136825372684) (lf 156136825372684)) (node (lf 55531042021381) (lf 747678907909849108) (lf 55531042021381) (lf 55531042021381)) (lf 13208400242012120989734) (lf 3375481))) (node (node (node (lf 1204359) (lf 1008906381418037302) (lf 1204359) (lf 1204359)) (node (lf 10994466657705893576714) (lf 134701180911652) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713566560397) (lf 891813892429758502) (lf 112713566560397) (lf 112713566560397)) (lf 17114800375)) (node (node (lf 112711552868493) (lf 1144016568389681192) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 6493947543058389352456) (lf 1466419) (lf 1466419)) (lf 14966907031) (lf 3195157)) (node (node (lf 116558434312324) (lf 116561923440716) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823216705591) (lf 7453178237092054122508) (lf 69823216705591) (lf 69823216705591)) (lf 12913288357382577569822) (lf 3457357)) (node (node (lf 14966579355) (lf 9371981929517390020684) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 6051225692985136201750) (lf 117111747289221) (lf 117111747289221)) (lf 16711983305) (lf 3359103))) (node (node (node (lf 4630618117) (lf 1117009264881107028) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 1103486374122078256) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989319) (lf 891809488611885104) (lf 6375989319) (lf 6375989319)) (lf 1007707)) (node (node (lf 1695889) (lf 125355869110316) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 747672310840082440) (lf 101717107957927) (lf 101717107957927)) (lf 53332287234073) (lf 3359011)) (node (node (lf 13745439023113) (lf 136354072559706) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819341489) (lf 909828289194442764) (lf 12819341489) (lf 12819341489)) (lf 12986944728738600517712) (lf 3391835)) (node (node (lf 87650737709102135901454371) (lf 1103473177297993736) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13490512067) (lf 82469278318614) (lf 13490512067) (lf 13490512067)) (lf 1648378493358686254) (lf 1138728))) (node (node (node (lf 319495) (lf 116558433779736) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 134703462613062) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 107758045757508) (lf 5704933443) (lf 5704933443)) (lf 140204243271902)) (node (node (lf 5436219409) (lf 9150593961442522431532) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 882780299661443080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 122610245066907) (lf 3522861)) (node (node (lf 828746454143238280) (lf 9150593966940080570422) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14161584323) (lf 6272631656766815633428) (lf 14161584323) (lf 14161584323)) (lf 59930162520133) (lf 3457381)) (node (node (lf 125905692565637) (lf 1103464382010146836) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 909828290133966874) (lf 48933703852041) (lf 48933703852041)) (lf 974947) (lf 12214951990)))) (node (node (node (node (lf 155659) (lf 15301959780) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 1103503964563554326) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 1071957877390688292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 958565)) (node (node (lf 106507) (lf 12214255656) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 666607517010395144) (lf 16040583343) (lf 16040583343)) (lf 102762974726248130400518164) (lf 3326217)) (node (node (lf 14161240211) (lf 123157785346106) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 8781316788803793485836) (lf 102816351084699) (lf 102816351084699)) (lf 14832853205) (lf 3162439)) (node (node (lf 2080595991) (lf 9150593976835685220424) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342723) (lf 765693306419363860) (lf 112713432342723) (lf 112713432342723)) (lf 16040911015) (lf 3473785))) (node (node (node (lf 1335435) (lf 1026922978950807610) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 1103478676869480486) (lf 11745468587) (lf 11745468587)) (node (lf 112713499443340) (lf 999900283486847014) (lf 112713499443340) (lf 112713499443340)) (lf 2089207)) (node (node (lf 918828891648401546) (lf 1008918473160097832) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12550856883) (lf 6272631650169745866760) (lf 12550856883) (lf 12550856883)) (lf 122059885166742) (lf 3277079)) (node (node (lf 10256524826167014998022) (lf 126457528238156) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819325111) (lf 7010501415318493364236) (lf 12819325111) (lf 12819325111)) (lf 15101321423) (lf 3211601)) (node (node (lf 1302681) (lf 9371981933915436531796) (lf 1302681) (lf 1302681)) (node (lf 7822338331541218279556) (lf 6493992586751244533782) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040878251) (lf 3506559))) (node (node (node (lf 10000343173) (lf 1144034161448697946) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 134701986218032) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 909834889216999492) (lf 14966972619) (lf 14966972619)) (lf 1711434936395595868)) (node (node (lf 1302663) (lf 9150404810258172526636) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 7231916385199915925512) (lf 101717107859607) (lf 101717107859607)) (lf 12691900407449987383320) (lf 3260711)) (node (node (lf 1261056275853262868) (lf 136354475212896) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1564849) (lf 891789697402585100) (lf 1564849) (lf 1564849)) (lf 15101313244) (lf 3277151)) (node (node (lf 15235063971) (lf 1103489669972656136) (lf 15235063971) (lf 15235063971)) (node (lf 15503843527) (lf 828752501724708890) (lf 15503843527) (lf 15503843527)) (lf 2089199) (lf 116557561364520))) (node (node (node (lf 1368199) (lf 126454038577176) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 134705073340504) (lf 7449485359) (lf 7449485359)) (lf 1745107) (lf 3162371)) (node (node (lf 1187977) (lf 9371981911925203976236) (lf 1187977) (lf 1187977)) (node (lf 136901614297241) (lf 74772696924168) (lf 136901614297241) (lf 136901614297241)) (lf 999920078253867162) (lf 3309873)) (node (node (lf 50031738740763) (lf 8043699260418551283784) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 7231862348601457147924) (lf 15235342531) (lf 15235342531)) (lf 13134604253569890156580) (lf 3162479)) (node (node (lf 125355399856260) (lf 134702523645972) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512009) (lf 6272640672762163413028) (lf 13490512009) (lf 13490512009)) (lf 811091) (lf 13422878792)))) (node (node (node (node (lf 548883) (lf 16643981323) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 1103473179177041956) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 90165859713060) (lf 42336231399437) (lf 42336231399437)) (lf 2007253)) (node (node (lf 1155211) (lf 14227767336) (lf 1155211) (lf 1155211)) (node (lf 1369121227842879504) (lf 6493929528659879837704) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1098999269653364884) (lf 3326221)) (node (node (lf 10182981044251920580612) (lf 112163608428616) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 846779546229620890) (lf 6493929530858903093260) (lf 846779546229620890) (lf 846779546229620890)) (lf 14832804045) (lf 3293511)) (node (node (lf 6375596055) (lf 9372062992111659581512) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 855765298966937620) (lf 125907840311491) (lf 125907840311491)) (lf 9076870067985174806694) (lf 3219847))) (node (node (node (lf 1597603) (lf 1008918476045942860) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 1103489671985922086) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 882796792335859750) (lf 1695823) (lf 1695823)) (lf 2023607)) (node (node (lf 253969) (lf 1117015860944044072) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 7305649318299359805448) (lf 12550824083) (lf 12550824083)) (lf 1108007568218308758) (lf 3490073)) (node (node (lf 10268893331) (lf 123159530176596) (lf 10268893331) (lf 10268893331)) (node (lf 12819292335) (lf 747674509863337996) (lf 12819292335) (lf 12819292335)) (lf 14967070927) (lf 3424597)) (node (node (lf 15100747921) (lf 9371981940512506298464) (lf 15100747921) (lf 15100747921)) (node (lf 8412670172896167501956) (lf 747680007421476886) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15973761194) (lf 102263909990407))) (node (node (node (lf 11074117765) (lf 1144039659006836836) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 134703463465030) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 108863999901766) (lf 16040845519) (lf 16040845519)) (lf 16376365244)) (node (node (lf 1695919) (lf 8265042159511796252716) (lf 1695919) (lf 1695919)) (node (lf 105015642841239) (lf 882806691161735176) (lf 105015642841239) (lf 105015642841239)) (lf 104576584825608357357961290) (lf 3522857)) (node (node (lf 101715094462613) (lf 139653278580836) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515697) (lf 6272568606372032331796) (lf 1515697) (lf 1515697)) (lf 1876195) (lf 3375457)) (node (node (lf 12013887651) (lf 134699301928968) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 828753601236353050) (lf 48933166964805) (lf 48933166964805)) (lf 17114718415) (lf 125353654517800))) (node (node (node (lf 40134926082057) (lf 7822320290746845429784) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243495) (lf 6272523563778688778248) (lf 4228243495) (lf 4228243495)) (lf 1794259) (lf 3252619)) (node (node (lf 1543675923) (lf 112162400469046) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115739) (lf 6051198665889813790732) (lf 34638576115739) (lf 34638576115739)) (lf 1810525) (lf 3522871)) (node (node (lf 120409073868947) (lf 9150503904843137646664) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 8191093040436098662420) (lf 1613893) (lf 1613893)) (lf 15369789605) (lf 3309935)) (node (node (lf 30239321546787) (lf 1103503964429336596) (lf 30239321546787) (lf 30239321546787)) (node (lf 99739700883462732043010058) (lf 6494019616045590200356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023669) (lf 14228185172)))) (node (node (node (node (lf 1138821) (lf 900819990360948790) (lf 1138821) (lf 1138821)) (node (lf 1333088032240467976) (lf 1103486373316771876) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 100344827939109294114947140) (lf 7305703377987562766374) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8121147447)) (node (node (lf 1155085) (lf 15435874344) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 675614716802023432) (lf 11879686289) (lf 11879686289)) (lf 14967005383) (lf 3260687)) (node (node (lf 954846693886673028) (lf 125357748158536) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1548461) (lf 6493947545257412608012) (lf 1548461) (lf 1548461)) (lf 69825498701855) (lf 3195211)) (node (node (lf 1564831) (lf 8412724216084984234060) (lf 1564831) (lf 1564831)) (node (lf 112713432342661) (lf 891794095449096212) (lf 112713432342661) (lf 112713432342661)) (lf 1892553) (lf 3441021))) (node (node (node (lf 1409359877) (lf 981901276328181844) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 134701315194918) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 792726998811541546) (lf 7449747535) (lf 7449747535)) (lf 1693419988264583256)) (node (node (lf 1187979) (lf 112161729380396) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 7010510420318724866056) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 66526426865737) (lf 3391773)) (node (node (lf 12282159251) (lf 139652204838996) (lf 12282159251) (lf 12282159251)) (node (lf 17114325151) (lf 792710506137124876) (lf 17114325151) (lf 17114325151)) (lf 17114587295) (lf 3227993)) (node (node (lf 1335331) (lf 1103463281693196296) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 855766398478565398) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7315693645) (lf 10201686040))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 134705074077790) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502292496) (lf 882809986475393086) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 14093884496544902529086)) (node (node (lf 3288473613) (lf 9150503889449974857772) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 7305766411889671651336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 122610379350219) (lf 3309867)) (node (node (lf 10268876937) (lf 7527172402059630149686) (lf 10268876937) (lf 10268876937)) (node (lf 5033730115) (lf 6125012668180596998164) (lf 5033730115) (lf 5033730115)) (lf 15504007331) (lf 3514795)) (node (node (lf 24741763391523) (lf 747674511809495052) (lf 24741763391523) (lf 24741763391523)) (node (lf 48933166964745) (lf 765696604954247194) (lf 48933166964745) (lf 48933166964745)) (lf 17114718415) (lf 11543863340))) (node (node (node (lf 79791760605869320014209030) (lf 8265096191712208519192) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11879702695) (lf 5534689829625983565832) (lf 11879702695) (lf 11879702695)) (lf 14698569875) (lf 3514795)) (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 828743704692031500) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 761947) (lf 3522875)) (node (node (lf 981886983751221386) (lf 9150539933640156676168) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55530505183301) (lf 7231871355800711905300) (lf 55530505183301) (lf 55530505183301)) (lf 61029808136231) (lf 3391859)) (node (node (lf 56628540153895) (lf 1103475377260806166) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 828759099465662500) (lf 120410416455883) (lf 120410416455883)) (lf 2023651) (lf 14630469643))))) (node (node (node (node (node (lf 155653) (lf 15033524320) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 1103492969447112726) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198019) (lf 855785095276511268) (lf 13893198019) (lf 13893198019)) (lf 1728691)) (node (node (lf 900803497552822404) (lf 918828887084204072) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040452267) (lf 7231790284410349322248) (lf 16040452267) (lf 16040452267)) (lf 48933972254741) (lf 3227913)) (node (node (lf 12013723795) (lf 112162668904506) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 666609716033650700) (lf 103916399583387) (lf 103916399583387)) (lf 761941) (lf 3195205)) (node (node (lf 1279072873453092876) (lf 9150566955237920948296) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 97926090784102505085681668) (lf 8191102047635353419796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15504007367) (lf 3408249))) (node (node (node (lf 1335431) (lf 1026920779927552054) (lf 1335431) (lf 1335431)) (node (lf 10994520702001000833034) (lf 134701180977188) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 121509793849485) (lf 909828290939273254) (lf 121509793849485) (lf 121509793849485)) (lf 2040055)) (node (node (lf 112711552835717) (lf 918844280247222312) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959873587) (lf 828747002958528520) (lf 3959873587) (lf 3959873587)) (lf 16577716375) (lf 3162391)) (node (node (lf 1237015) (lf 119860458373196) (lf 1237015) (lf 1237015)) (node (lf 69823216705583) (lf 693631314334793740) (lf 69823216705583) (lf 69823216705583)) (lf 15101321435) (lf 3490125)) (node (node (lf 12819095703) (lf 8265123246295321624660) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 6272586621870053474326) (lf 125907840311429) (lf 125907840311429)) (lf 2040009) (lf 3383707))) (node (node (node (lf 4630683653) (lf 1144030862913814612) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 1103489672657010736) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 891809489148756016) (lf 7449731143) (lf 7449731143)) (lf 1007675)) (node (node (lf 1302667) (lf 126455380754476) (lf 1302667) (lf 1302667)) (node (lf 101717107957911) (lf 6494019600652427411464) (lf 101717107957911) (lf 101717107957911)) (lf 66526963769369) (lf 3195173)) (node (node (lf 48929945346069) (lf 139652607492186) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 101164465651724) (lf 1564861) (lf 1564861)) (lf 1585320401457348696) (lf 3440987)) (node (node (lf 11208532131) (lf 1103478674856214536) (lf 11208532131) (lf 11208532131)) (node (lf 13893181639) (lf 6125057707475405668378) (lf 13893181639) (lf 13893181639)) (lf 1648386740299874350) (lf 100059182333963))) (node (node (node (lf 581639) (lf 119856968712216) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 134703462678598) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 108857557385286) (lf 5704933395) (lf 5704933395)) (lf 140204243271870)) (node (node (lf 9731940489) (lf 9371954890327439704108) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 7453376393276635529224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122610245001371) (lf 3178801)) (node (node (lf 1269787) (lf 9371981917422762115126) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 6493992585651732906004) (lf 15235326147) (lf 15235326147)) (lf 59930162274341) (lf 3506533)) (node (node (lf 94569074278532) (lf 1103472078591655956) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101460473106039078920) (lf 101165405241370) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 974931) (lf 12483354682)))) (node (node (node (node (lf 286731) (lf 15436144742) (lf 286731) (lf 286731)) (node (lf 1035927981531652230) (lf 1103472078994309146) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 7305766427282834440228) (lf 1679437) (lf 1679437)) (lf 958549)) (node (node (lf 221195) (lf 12482723880) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 666607517547266056) (lf 1450033) (lf 1450033)) (lf 117112149942421) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 125356808634426) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844221098) (lf 5682272791614206427148) (lf 855787295844221098) (lf 855787295844221098)) (lf 14832853197) (lf 3211591)) (node (node (lf 4228112411) (lf 9371954905720602493000) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 792714904183635988) (lf 117111478853827) (lf 117111478853827)) (lf 16577781959) (lf 3506553))) (node (node (node (lf 1597579) (lf 1035930178205564986) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 101166210785318) (lf 11611234467) (lf 11611234467)) (node (lf 120960038027404) (lf 1071957877524906022) (lf 120960038027404) (lf 120960038027404)) (lf 17114783927)) (node (node (lf 918828891447050372) (lf 1026932871938015272) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388643) (lf 6493992579054663139336) (lf 12282388643) (lf 12282388643)) (lf 135254830104726) (lf 3293463)) (node (node (lf 10256632912558071889926) (lf 136353133035596) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819325103) (lf 738667310608580620) (lf 12819325103) (lf 12819325103)) (lf 17114603743) (lf 3244369)) (node (node (lf 15100797081) (lf 9372062998708729348180) (lf 15100797081) (lf 15100797081)) (node (lf 8412634141899923931268) (lf 828752501456273430) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040681643) (lf 83571943604235))) (node (node (node (lf 11074084997) (lf 1026943869671735392) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 134701986283568) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 107764488208452) (lf 16040714443) (lf 16040714443)) (lf 2007261)) (node (node (lf 1695879) (lf 9150422824656682041388) (lf 1695879) (lf 1695879)) (node (lf 135802102669479) (lf 7305703361494888349704) (lf 135802102669479) (lf 135802102669479)) (lf 103972048137830297449857048) (lf 3309863)) (node (node (lf 1261056275853246472) (lf 139653010145376) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12685090993) (lf 891789697939456012) (lf 12685090993) (lf 12685090993)) (lf 1859683) (lf 3293535)) (node (node (lf 11476983971) (lf 1103490769484300296) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 7010501423015074758682) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1958095) (lf 119856096297000))) (node (node (node (lf 1630343) (lf 136349643374616) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 5460866824533992112136) (lf 3154468903) (lf 3154468903)) (lf 14698586323) (lf 3187075)) (node (node (lf 11879456905) (lf 9372062976718496792620) (lf 11879456905) (lf 11879456905)) (node (lf 16711622809) (lf 1071931485487562760) (lf 16711622809) (lf 16711622809)) (lf 999920078253801626) (lf 3359031)) (node (node (lf 85232590957989897410068490) (lf 8265060189303468556360) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 7305649324896429572116) (lf 14161633475) (lf 14161633475)) (lf 107598678076771388835266596) (lf 3244399)) (node (node (lf 1026915284114751620) (lf 1103489670777962516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 828753601907441700) (lf 13490495625) (lf 13490495625)) (lf 811059) (lf 13422911560)))) (node (node (node (node (lf 548899) (lf 16644137080) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 1103475378200330276) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 6494019617145101828134) (lf 44535388872717) (lf 44535388872717)) (lf 2023543)) (node (node (lf 1269899) (lf 14630469672) (lf 1269899) (lf 1269899)) (node (lf 1369121227842846736) (lf 7010438362724686807048) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 1098995421161226388) (lf 3162383)) (node (node (lf 117108257235091) (lf 116561655005256) (lf 117108257235091) (lf 117108257235091)) (node (lf 855786745484361882) (lf 6051225687487578062860) (lf 855786745484361882) (lf 855786745484361882)) (lf 1008927827197329612) (lf 3342663)) (node (node (lf 6375858207) (lf 9150539935839179931724) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 7453367392674450538516) (lf 125908377182403) (lf 125908377182403)) (lf 1892581) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 1026932874555457612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 1103490771497566246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 891803991053746214) (lf 5436465227) (lf 5436465227)) (lf 2039929)) (node (node (lf 647185) (lf 100067101294636) (lf 647185) (lf 647185)) (node (lf 837769598262853778) (lf 738665111585325064) (lf 837769598262853778) (lf 837769598262853778)) (lf 53332287332425) (lf 3195163)) (node (node (lf 100615985504407) (lf 125358553464916) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292319) (lf 7010528436916257636364) (lf 12819292319) (lf 12819292319)) (lf 17114587355) (lf 3473749)) (node (node (lf 1843353) (lf 9372063005305799114848) (lf 1843353) (lf 1843353)) (node (lf 1630279) (lf 6494019608349008805910) (lf 1630279) (lf 1630279)) (lf 15973564586) (lf 116557561364487))) (node (node (node (lf 13221601413) (lf 10200875032) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 134703731900490) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395977) (lf 111063023091786) (lf 53331750395977) (lf 53331750395977)) (lf 2089087)) (node (node (lf 7600842271574581133446) (lf 8412616112101741101100) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642742935) (lf 891813890416492552) (lf 105015642742935) (lf 105015642742935)) (lf 104576584825608357357961242) (lf 3162411)) (node (node (lf 10268893321) (lf 136354877866086) (lf 10268893321) (lf 10268893321)) (node (lf 104466222612656) (lf 6493929535256949604372) (lf 104466222612656) (lf 104466222612656)) (lf 15369789635) (lf 3408225)) (node (node (lf 15235113123) (lf 1103463281961631756) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 6494019610548032061466) (lf 40136939708425) (lf 40136939708425)) (lf 17114718383) (lf 136348502523944))) (node (node (node (lf 79790579942186610048679940) (lf 8265042148516679974936) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449468967) (lf 6493884492663606050824) (lf 7449468967) (lf 7449468967)) (lf 1728707) (lf 3260675)) (node (node (lf 1812111379) (lf 116560447045686) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 6124985642184786214924) (lf 34638576050203) (lf 34638576050203)) (lf 6510321755) (lf 3359035)) (node (node (lf 837756402512576650) (lf 9371864833728054919240) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 46734143692867) (lf 8781388850795878055956) (lf 46734143692867) (lf 46734143692867)) (lf 15369543845) (lf 3342703)) (node (node (lf 56627600613411) (lf 1103466581167652886) (lf 56627600613411) (lf 56627600613411)) (node (lf 12175202411205714526218) (lf 7010528450110397169700) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2007267) (lf 14227767307)))) (node (node (node (node (lf 1204357) (lf 918834388870463542) (lf 1204357) (lf 1204357)) (node (lf 1333091880732491784) (lf 1103489671851704356) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 100344827939107644646129676) (lf 792724799788285990) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523800679)) (node (node (lf 5167751181) (lf 16643981352) (lf 5167751181) (lf 5167751181)) (node (lf 1450157) (lf 6051225685288554807304) (lf 1450157) (lf 1450157)) (lf 14967005335) (lf 3293455)) (node (node (lf 116558434312338) (lf 126457259802696) (lf 116558434312338) (lf 116558434312338)) (node (lf 1564735) (lf 828747003226963980) (lf 1564735) (lf 1564735)) (lf 69825364451407) (lf 3244363)) (node (node (lf 1826975) (lf 8486529206778466173004) (lf 1826975) (lf 1826975)) (node (lf 125908377215173) (lf 891794095985967124) (lf 125908377215173) (lf 125908377215173)) (lf 16711999689) (lf 3473789))) (node (node (node (lf 2483101701) (lf 1008922873824018516) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 1103503965637296166) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 101166881636400) (lf 5302214727) (lf 5302214727)) (lf 206716307144792)) (node (node (lf 1187975) (lf 116559775957036) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578646) (lf 7231871349203642138632) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 48933972287513) (lf 3440925)) (node (node (lf 12282224791) (lf 123159932829786) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309487) (lf 855785093665898508) (lf 105015911309487) (lf 105015911309487)) (lf 9371954918371161129118) (lf 3277145)) (node (node (lf 2617548835) (lf 1103464381204840456) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347334) (lf 882787996242837526) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7315693613) (lf 954846692946640920))) (node (node (node (lf 1105927) (lf 102264782405656) (lf 1105927) (lf 1105927)) (node (lf 846773498580123788) (lf 134702925807678) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396644407632502259728) (lf 104459510874174) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 14093884496544902398014)) (node (node (lf 5435957261) (lf 9371864818334892130348) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 855758701897170952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 122610379350171) (lf 3326251)) (node (node (lf 12416393365) (lf 8265042165009354391606) (lf 12416393365) (lf 12416393365)) (node (lf 5033746499) (lf 828747003763834900) (lf 5033746499) (lf 5033746499)) (lf 1859779) (lf 3375461)) (node (node (lf 55528357437477) (lf 101164465954828) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 792718202718519322) (lf 48933703852101) (lf 48933703852101)) (lf 1958065) (lf 837764098019508268))) (node (node (node (lf 110511187370117) (lf 9150539907251877609496) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819243183) (lf 6051198663690790535176) (lf 12819243183) (lf 12819243183)) (lf 1744981) (lf 3547567)) (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 7010429357724455305228) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 6510321749) (lf 3309887)) (node (node (lf 8043618172539877081226) (lf 9371900862525073948744) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042054213) (lf 7305658332095684329492) (lf 55531042054213) (lf 55531042054213)) (lf 13208400242012121219142) (lf 3424627)) (node (node (lf 88858040197222780681601030) (lf 1103478675795738646) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893214411) (lf 7010555471708161441828) (lf 13893214411) (lf 13893214411)) (lf 2023635) (lf 14630871130))))) (node (node (node (node (node (lf 286725) (lf 15301927012) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 134700241387542) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698537163) (lf 909828290805055524) (lf 14698537163) (lf 14698537163)) (lf 1108019663920054450)) (node (node (lf 900803498022609030) (lf 1026915279751708712) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819226791) (lf 7305577260705321746440) (lf 12819226791) (lf 12819226791)) (lf 102762974726248130400632900) (lf 3260681)) (node (node (lf 14161207443) (lf 116560715481146) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 666609716570521612) (lf 105015911276699) (lf 105015911276699)) (lf 761933) (lf 3227973)) (node (node (lf 156136825323532) (lf 8412724213885960978504) (lf 156136825323532) (lf 156136825323532)) (node (lf 97926681079912863791333380) (lf 6494019607249497178132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15504007335) (lf 3424633))) (node (node (node (lf 1597575) (lf 918836587893719098) (lf 1597575) (lf 1597575)) (node (lf 10994520702000933650442) (lf 1103503965503078436) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793800333) (lf 101166210482214) (lf 121509793800333) (lf 121509793800333)) (lf 16712130743)) (node (node (lf 774698310208405636) (lf 1117002666804314152) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959840803) (lf 7305604282303086018568) (lf 3959840803) (lf 3959840803)) (lf 16577519767) (lf 3211543)) (node (node (lf 30238650343447) (lf 123158993305676) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823216705567) (lf 8781343810401557757964) (lf 69823216705567) (lf 69823216705567)) (lf 123710025195727) (lf 3539277)) (node (node (lf 14966579351) (lf 9150593983432754987092) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 828747003898052630) (lf 125908377182341) (lf 125908377182341)) (lf 136354878750920) (lf 3408255))) (node (node (node (lf 4630814725) (lf 1008926172627337306) (lf 4630814725) (lf 4630814725)) (node (lf 11068532859376786292748) (lf 1103490772168654896) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449862223) (lf 96762929479728) (lf 7449862223) (lf 7449862223)) (lf 1007725)) (node (node (lf 1433739) (lf 136350985551916) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 7305676339897124077576) (lf 105015777091751) (lf 105015777091751)) (lf 66526426767385) (lf 3162407)) (node (node (lf 48929945346057) (lf 125359358771296) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819308721) (lf 101164465717260) (lf 12819308721) (lf 12819308721)) (lf 1585320401323098192) (lf 3490139)) (node (node (lf 11476967587) (lf 134702523547656) (lf 11476967587) (lf 11476967587)) (node (lf 15503794375) (lf 6272631660065350516762) (lf 15503794375) (lf 15503794375)) (lf 13503584176538181550126) (lf 100064886702120))) (node (node (node (lf 1122439) (lf 123155503644696) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 134703731114058) (lf 3288719399) (lf 3288719399)) (lf 6107586627) (lf 140204243140798)) (node (node (lf 1187981) (lf 9150611975841031946284) (lf 1187981) (lf 1187981)) (node (lf 12416639129) (lf 891787498379329544) (lf 12416639129) (lf 12416639129)) (lf 120410684874907) (lf 3211569)) (node (node (lf 3959644179) (lf 9372062984415078187066) (lf 3959644179) (lf 3959644179)) (node (lf 13624729795) (lf 828752501322055700) (lf 13624729795) (lf 13624729795)) (lf 13134604257418382426180) (lf 3539301)) (node (node (lf 125355869642914) (lf 1103473178103300116) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512069) (lf 999900282681540634) (lf 13490512069) (lf 13490512069)) (lf 1007715) (lf 12482723851)))) (node (node (node (node (lf 548875) (lf 15435874315) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 765696606900404250) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 891802891542118436) (lf 44535388921925) (lf 44535388921925)) (lf 2040053)) (node (node (lf 352267) (lf 13422362664) (lf 352267) (lf 352267)) (node (lf 26941189365801) (lf 6051207670890045292552) (lf 26941189365801) (lf 26941189365801)) (lf 121510330671253) (lf 3195149)) (node (node (lf 1220629) (lf 136351925076026) (lf 1220629) (lf 1220629)) (node (lf 855787295844221082) (lf 6051207673089068548108) (lf 855787295844221082) (lf 855787295844221082)) (lf 15101305045) (lf 3227975)) (node (node (lf 6375596059) (lf 9150611991234194735176) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 855785094202769428) (lf 125907571876035) (lf 125907571876035)) (lf 15503777959) (lf 3539321))) (node (node (node (lf 1335443) (lf 954875280517398604) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 134702523793446) (lf 12550774955) (lf 12550774955)) (node (lf 990904631520952460) (lf 7305793449980110340134) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023655)) (node (node (lf 139275) (lf 1117004865827602472) (lf 139275) (lf 139275)) (node (lf 12282388627) (lf 828752500516749320) (lf 12282388627) (lf 12282388627)) (lf 135254024700054) (lf 3326231)) (node (node (lf 10256632915856673923078) (lf 139651667968076) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819325087) (lf 828753600296828940) (lf 12819325087) (lf 12819325087)) (lf 15101321375) (lf 3342673)) (node (node (lf 1843359) (lf 9371972933313251541088) (lf 1843359) (lf 1843359)) (node (lf 8412670170696942895236) (lf 7305649325995941199894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15235375275) (lf 9060024331))) (node (node (node (lf 13221568645) (lf 1117015861950873696) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 1103503966308384816) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 107764488273988) (lf 14966972615) (lf 14966972615)) (lf 2007229)) (node (node (lf 1433759) (lf 7527172396562072010796) (lf 1433759) (lf 1433759)) (node (lf 135802102669463) (lf 792708306576998408) (lf 135802102669463) (lf 135802102669463)) (lf 1794139) (lf 3326247)) (node (node (lf 10268893333) (lf 126459138850916) (lf 10268893333) (lf 10268893333)) (node (lf 1548473) (lf 5682272796012252938260) (lf 1548473) (lf 1548473)) (lf 6913040483) (lf 3318163)) (node (node (lf 12013854883) (lf 1103492968507588616) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 7305649328194964455450) (lf 1646665) (lf 1646665)) (lf 1958063) (lf 123154362794024))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 6051162634893771505672) (lf 4228243499) (lf 4228243499)) (lf 14295916739) (lf 3195139)) (node (node (lf 1450129) (lf 102266795671606) (lf 1450129) (lf 1450129)) (node (lf 136351858475160) (lf 5534689831825006821388) (lf 136351858475160) (lf 136351858475160)) (lf 990912328639266970) (lf 3408183)) (node (node (lf 120407194820755) (lf 8412634141893413404744) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235375299) (lf 7453223277486374420500) (lf 15235375299) (lf 15235375299)) (lf 13134604257418382180388) (lf 3260783)) (node (node (lf 125355869642884) (lf 134700107169812) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514207752328) (lf 7305658340891777351716) (lf 110514207752328) (lf 110514207752328)) (lf 679987) (lf 13691314252)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17046683659) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 1103478676735262756) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140365) (lf 828755801064947750) (lf 51132727140365) (lf 51132727140365)) (lf 8523817079)) (node (node (lf 1400971) (lf 15033172008) (lf 1400971) (lf 1400971)) (node (lf 11879702701) (lf 7305586267904576503816) (lf 11879702701) (lf 11879702701)) (lf 9003002017000365523092) (lf 3211535)) (node (node (lf 117108257235077) (lf 119860189937736) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548475) (lf 6125012663782550487052) (lf 1548475) (lf 1548475)) (lf 1826911) (lf 3457353)) (node (node (lf 1302683) (lf 9371900864724097204300) (lf 1302683) (lf 1302683)) (node (lf 117111747322053) (lf 882786896194338836) (lf 117111747322053) (lf 117111747322053)) (lf 15504023753) (lf 3391869))) (node (node (node (lf 1089541) (lf 1117004865827602439) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1103492970520854566) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 891803991590617126) (lf 5436465223) (lf 5436465223)) (lf 1693419988264583256)) (node (node (lf 647199) (lf 102266124582956) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 6272640657369000624136) (lf 1499191) (lf 1499191)) (lf 66526963769429) (lf 3277083)) (node (node (lf 10671562903) (lf 126458065109076) (lf 10671562903) (lf 10671562903)) (node (lf 17114325175) (lf 765688908372852748) (lf 17114325175) (lf 17114325175)) (lf 14967070879) (lf 3490133)) (node (node (lf 1843345) (lf 9371981942711529554020) (lf 1843345) (lf 1843345)) (node (lf 12027628456416746422278) (lf 792716003695263766) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 15168258218) (lf 83571943735320))) (node (node (node (lf 11074183301) (lf 837753097467265048) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 16443179088) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 12348751952) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 69826438225983)) (node (node (lf 1187857) (lf 9150485875051465343020) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 101164197216264) (lf 135802505322663) (lf 135802505322663)) (lf 104576584825608357357895706) (lf 3195179)) (node (node (lf 12416393367) (lf 139653412798566) (lf 12416393367) (lf 12416393367)) (node (lf 1597507) (lf 7010438369321756573716) (lf 1597507) (lf 1597507)) (lf 15369789603) (lf 3440993)) (node (node (lf 8338730055520019054755) (lf 1103464381473275916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852103) (lf 828755800259641370) (lf 48933703852103) (lf 48933703852103)) (lf 17114718439) (lf 11543830572))) (node (node (node (lf 79791760533807327459983364) (lf 9150485864056349065240) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 828739306377019400) (lf 7449600047) (lf 7449600047)) (lf 1728659) (lf 3318163)) (node (node (lf 1812127763) (lf 119858981978166) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909034) (lf 6272559594774731063308) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 6241869909) (lf 3391803)) (node (node (lf 981871590588432522) (lf 8265096218100487585864) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042021443) (lf 6494001592850987663380) (lf 55531042021443) (lf 55531042021443)) (lf 1099004218327990436) (lf 3482023)) (node (node (lf 30239724216359) (lf 1103472078725873686) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500821782538) (lf 7305676355290286866468) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 2007251) (lf 14228217940)))) (node (node (node (node (lf 1335429) (lf 954863185889493046) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1103490771363348516) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 855785095410728998) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8523800631)) (node (node (lf 81000834017446539126980612) (lf 17046683688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 6125012661583527231496) (lf 11879686289) (lf 11879686289)) (lf 14161600663) (lf 3326223)) (node (node (lf 954846693886673028) (lf 136352864600136) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576148527) (lf 7010456379322219577356) (lf 34638576148527) (lf 34638576148527)) (lf 12913153249393756454942) (lf 3342667)) (node (node (lf 10671579287) (lf 9150611993433217990732) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 909808493958610964) (lf 117111478853765) (lf 117111478853765)) (lf 2040037) (lf 3506557))) (node (node (node (lf 4630585349) (lf 1008922874092453972) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 134702523826218) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 882802289357127728) (lf 6375989323) (lf 6375989323)) (lf 136905708437688)) (node (node (lf 1302673) (lf 119858310889516) (lf 1302673) (lf 1302673)) (node (lf 11437512780695877238806) (lf 7305658325498614562824) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 66526426865689) (lf 3490077)) (node (node (lf 6715326495144419672198) (lf 125358956118106) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551866543) (lf 882806691430170636) (lf 140200551866543) (lf 140200551866543)) (lf 1843297) (lf 3342681)) (node (node (lf 2885984291) (lf 1103466580228128776) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 891795194960723990) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7315497005) (lf 1105960))) (node (node (node (lf 73735) (lf 109961363914776) (lf 73735) (lf 73735)) (node (lf 846771849111306380) (lf 134703328395332) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 891820483728162884) (lf 1728595) (lf 1728595)) (lf 140204310388927)) (node (node (lf 3288473609) (lf 9150539918246993887276) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 7305793433487435923464) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 121510733373595) (lf 3391789)) (node (node (lf 101715094446217) (lf 8486403093894271664182) (lf 101715094446217) (lf 101715094446217)) (node (lf 13356277955) (lf 693635712381304852) (lf 13356277955) (lf 13356277955)) (lf 1859747) (lf 3391845)) (node (node (lf 88255274378863047984037892) (lf 1103492968776024076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 855785094605422618) (lf 44535120437257) (lf 44535120437257)) (lf 1949872) (lf 12214919222))) (node (node (node (lf 684626317392527492) (lf 9371900836136794882072) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040468655) (lf 6124985639985762959368) (lf 16040468655) (lf 16040468655)) (lf 48933972369429) (lf 3383707)) (node (node (lf 12013707411) (lf 136351656640566) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559979) (lf 7231790286609372577804) (lf 105016045559979) (lf 105016045559979)) (lf 6510321741) (lf 3350935)) (node (node (lf 1812111373) (lf 8265123239698251857992) (lf 1812111373) (lf 1812111373)) (node (lf 46734143692805) (lf 7453232284685629177876) (lf 46734143692805) (lf 46734143692805)) (lf 13208400242012121219110) (lf 3473779)) (node (node (lf 88859811084653856798556166) (lf 134702523662358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 7305703376888051138596) (lf 120410282221763) (lf 120410282221763)) (lf 2023603) (lf 15033171975))))))
set_option maxRecDepth 524288 in
private def p25217 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184c24b408380ce020a31fc60f0c7d31b604a8c6c82ef02540bb4175812a05d20bdc09502f5321e0268c8698cf01ac6334d1b80d2012468d4d8380d206640ab813e99df0664034814f19dd36062ae80348d0b1a143c086e905291de606f87789aff0c6c12c4d7d8bea16da6bdc0690332055409f4d5580d206640aa8d549a2701240348d129af314f46bbc47309dd1bf63a786fc9aeb19441aa471f8dfe1c7a03fc04b00fd35ce0ce854a9ae301ac0cc82cb027d35be0e28d6d851235ae035858b041135a60cc80d49acf07140f5469b878e12ba05cc0b90d361dc43a5851e8daf1b5c1134d6580ce01340414d638b36020a6b0c0491919357e25182e49abb1a6c05c4d1382b2344a6adc04d191935660cc84ac9aaf0fac041468d8d1a027a6aac13f003a346a03fc15100fd350667e86808d2b02e46a08694995b017c6564d5386ba0fe238dc7930e35354604b827901a9353e02f80b90d2a1e443408079000e07ba6a6c29f01a91c3e07781b88d3302e434a86990f221e04340870f00ee00241db470b8e161e446a5c72908b935261ef84569a8f06340468d46800b0ae40024d4781ee0ae43394d458072027a34ec0b90d3a1d3c3b985c6995b08546564ce9886a017c1ae8ce89a87017c674c3d9077132b66568ce89a7f34fc05c4d418f221ca422c4d3f8d32328403c469f8d3e02e269ec6570a450ca632b83289a7732843964d398d2a02e269bc237052107be0f781fe995b32b414a477b8f321dec2f84d3584ce0a52676cca10dd11b3632b85c6800b017c002874f0d9a07f4008800719d9001602f86890d5a001236dc74f0db51c1e3c087069a67071c12e47158dfe1c52346c68d017134c6029824f1a5f071c0f246978d2e02e2696c29d04b9341e0e28d069a4b3284348422185ea088210cc2190da3182469242198f161ddc36882188def1e6437b4cf18e5e1bfc3494253812603a41298cf09a5718e4694c64b0f0a1e643cb4d278eee1b4268fc0951a3d334e3048461097e13dc669467b8cf61cda692c6170c711d0e3cc87428f0f1e243c34d238d3a02e231dc6090c2e18ec23084f70f0a1224398c7990e6134860d083409a3f03f40bd4d1d854a0c8c17c4ce381ce338a3d1c7a50f461d0268dc0eb02aa01fa68cc4530a7919de072867699ef01a40d282c9027d1b5e05c8cf70dad1b563c886d49a27039403f46c98f021b22650c7810d091de603182150ef104ae030812a8ce7018433946f58f4a1bd263ec04b19411de601d80748d1f1e4c347467f8be2192c63e87788cbb19fc32e4d0d8c1219fc3a04d0b8f261b5a363c0631a251a3634a87910d1919de0498d0a8cdb1b1c366866d0cee1a043898d0c9a2f1a6405c4d0d9a1a01e268ac7810e1d344e0e081fe800b01d400281289a23344405c46a98f021aa2688c69b0d5604a2339c0b90d3219cc35481309a1f02e434e82930dd719dc3754d0d80120ee2671c09319c51a963c886a49a1701240534cf580c233d2684c07519cb02e467286809a0f0a1c03582c7040d1ade3b886b69a0b05642574d03831604a2680c7910d8d33fe033807e8d6b1e4c35a4cfd8f221c2a67dc0b90d3219cc38783b699f302e435a8cf78f261a5a67ac0f719e702e434c86730d5204aa678c053014d33be07d813e99db04a403a86a50f221a02351c7930d4533ae33b86cc83df1b3405c86770d39079e0f3801f03dd05e604a817882fb02540be4ce9838207f20bec10302f9339e05c86e519cb1e4434a4ce380a2029a042c0670109338630b8cd10cb5337e010803303c919fe3d1867f0f2b1e543254cdd812a05f2638c61718e1336e2e8866499b318cc1738139055a0b7a379c613072e144c248467d8cfa1bca66bc6130c7d33560e781d10c0d334e24487370c7619ee33d878c99a31e8c33f87830c6d333e2808544999b04e41704ccb8c3218da660c16903011d0630b87408c4f330437a42e98c4e183c174863e9993325c01a461f8c3e1972376c7a50dd91d06320865c8d7b1af4399c7890e651ae63a087a50d71331e31186648d6719ec3594cc580ae07a2661c7a50e8133063d287828cf319e437882bc8efb13542f887450f121df265fc2a105320352335c283046911a62308469070a005c38187910cd532f62868403085132ee2a18cb98f0e1e243ab4cb7803a00c41d54cb58392071c1894cb38946126c0864c8186ce3202658c14f01f60462657c119005e07aa656c6c70f221b92655c319062532a618d8652994f030c06881b8994b32742574ca380da18bc1e64ca180ce03ac0ad8080800300240028001086e0f5c1db812b193f1c44355c7710d5516361e685850b1a181a64ec19d0c5614f264dc60b0ade326632587610f121e6a64bc1c90396181a255c62f095601b422483cc992b114c06a4c938a2210b2648c5fb0c0212b2647c0eb033205540dc4c8d81d6019c0b0807e9917053c07d811a991314442184c8780ce03b40414c8580ce0fb40414c8388ae1c2c3c8872899030264224840a896312c42fe84aa98ff06740dc85490ca531f63d2879498f7073411a4c798c1218e42b487850ebf1e643af46e18c961b843bb879c98ef17dc63ac5110ca531ce27a84d498e318e432d878318df1e943d14c6d821605da635c609098218f2634c6090c3618ea238c46f08e200d2633c1cd0502083a31bc6090c6d) (q (ReplayFast.packedGroup 6 0x68418481749ccf03bc732c19b01a9398e0778e61833a0352627cc4f07be315a72fc279049639760e382349cb703ac6c947a38f461e0a72ac0691ca9369e02d8da69cb310442078afe9bc7378c1db4e57960e051c5774e5580da12c2729c0e71609394626883f2977b0f8c1ef8bbc9c9f015c08f4e4d8eb21e5a725c0970506035207bc0f301ee2bc2679c06119e5392602d857503d5391e02d803485370a6c18d80a304b9391613281bf0472088a1d9c4490765390e184866a9c830cac155830c9c7f153c2b44e3d8a1e194a71dc50f0921048e07e8174823b048c00e811c87670d9c1e643a9875200841d94e3980aa108c1b083aa9c6f1cdc3cb4e358a3213d42a24e338a1611b42494e318e621d7c2b385eb090d38be23684969c4f143430b8553080613a471385b09c5b0e8424b4e2b8c6612ca16fc63305bd38a623584949c4f170428b86589c4b11ac2494e23874215da710c4031ba1387e319813905bd38761178caa9c37154c2d84e19863a0c3a70bc50d080613a270ac6bf0f2d384e31981390959384665c86369c1f146426b4e0d8e6e1e3431b4e0b8c2e18da704c7850c6d381e1b985669c0b155c2aa80349c0711cc2754d4d852e35326fbc4f71bed38062ea80d49bff08bc2d94dfd845e0c326fdc5cb0cc934a669486369bf31404046808b030537de23084d89a430a0c1848d209beb018c3898d1519d6345c00681fe9be7024c07380d49be300740f24def8a1a13ba2f8c57f0ed217c26f6c055015137ae02b81ea9bd30ee46a080789bcf18440f54de58ab216c26f1cd4100ed378602480a89bbf040c6bd4ddd804605da6edc53308e613a26ecc19f020605d2271c4e318d9375e0768c85809e32126eac153027d04a60c882b90251374e2ba83b10a16124a6e8c4730a1214942744dcf81fa36060cb817486d703740218415013d0da62af8d80859f0b14167836b06d2181a6e6c715076d1b5e047826f05ea1b5a6e5cd0b044d372628884289b8f0d443294dc588d612426e1c3e70799069603481a501a937061a686529b7f18ac29686669b7b0f8c03b8dbb8d161cbc22e4db9834e04fa6dbc5db0cc536d62e585b49ad301a46b44db38a26194a197c32f01a932560d48c949b6315642db4daf88d61bca6d6c359076d36ae2e680d49b53016c1d54da786c60eba64ac28b192936962a985b69b47144c2494da18d021a946c440178d56005a12bc2570ca5367e37a87949b371d6c34f86810e2a366a6cec3e300f5366e03c8009076d07b664b81ec9b33328403c4d9788a236561af83cc9a7b037c1f18d3c9b27013467f4d9186b20ee26c7c237014d363631586629b1703ec09f4d89831603dc0954d8783ca072c2db4d7186be0f9c1d74d63993215b26abc0f5031604aa6a9c575075d35261f3858c9a8f0d7c1d74d458dca0a421b1c36506c6181a6a1c18f0eb534f621d84589a7318ac29686629a3b03ac686c15b009633fa670c7970eb2150a365c6cb0d5604c2657c153023132b631982e485c71aa409842db85b617fc17146cd81ee04c2346c4470d991976045868c83df018c0f744698c821972233c46708d11636036858c98e7099c656466d80ca19b2255c4ab09590886047822098e303846a447a58122354a3d0c4471a791e7e1398d468f3b1904686479b8c8231c23ccc057195d1e4e0338d628f2301b46ab4789886e350a3c0c08b1a891dfe3228d1c8eef015c0f247758c82338230fc6410c3d01e602f807880eb017c03a407780be01da03dc05f00f5135e32184d689a7190c269456b8c1615aa2b6c60b0ad907f603181fc813f022c04f4223811e088a0b6c08d02d90eee03283ba877301941dc43f581220fd21dbc065076d0efe03283be877b01941de420180c608020ffc06303fd04c60308130825b0184096412f80c204ba094c06102510fce04883f287ef02441fb448b8c1a122a244c60d0911089e047822687f302441fc46398c1218e232cc6410cb10bde32282f689b3190c26c44d58c8613523b9c64318e50bf632282fc85f7191417d42f98c8a0be231ec6090c79121e30684868cb7190432d4225811e08922b7c60b0add159e30585668ad3182c2b4407f80d201fa3b8c1571ae11bc63c486f08ec31e243b0476b8f321dfa390c7990e411b7e3cc86de8d771e6435d46718f0219c239dc7810e751d6e3c88d388e331e443b547018f221c6237dc7010df51b8e38086e28da71c0436946c18e021b023acc75b0eb11d1e3ad87468e6f1d6c39b47258eb61c9235fc75b0d7d1da63bb87688e471ddc39147178eee1c5a3b1c7770ec5070e3d281c28dff1bfc3ba47518dfe1d4239fc6ff0e7d1cbe37f872e8e131bfc384474f8e9e1dca3a5c7710e951cf63b8873c8cdf1e4c33747058f261c12362c7930d89192e3d0864a8f2f1e7c325477f8f2e192a361c79d0c9519d63cd864a8be31dfc2f841c38d86070a00bc675002d19c633880168cdf19bc00b4d0381ee01846814d8581ca012467f4cd78c4a335a335c0970cd5102e04c840a815b024c056420780d6081a107c06b041d082e035820a841301ac104420d80d6083211ac097046931ee04b8c7a8927184c24943cd80da0f3209fc069027d02060338080810f019c04340a9812602a2053c093014d02ae04980aa8aef18442bb44998c26126224ac613092912463098490892f) (ReplayFast.packedGroup 6 0x20bc33f84611061206e27982a50c3618243228099012e20fc40d850d108e11846d285b7109a15342de867e90371bc4419809d107e0264049802d0036025c6d2884d07620e0459f47378e6e121a2dcc7db0c1219142808aa10b7239fc40f864b17c21b04410816908d6206c3098093012e02545928bdb013a08ec40e8bdd0a26371a40dc5010982206c37987b5903a02740c145b99542140429f87db0c12191437882a5109216f4325876b0df61e142dc8c690f6a39f40b48e870efe0c7442988448f6b026404a87b508e621143ce84f08b730af437887db154218242808645109216f43ca8c6f0c961bec152861b018e031404c8097141e0be40b485b9068211ac31584ad0cc216d22dccbe10a7e03240628099012e2e2c29e884b1922196c2e085b8941f2f8418e8a0f02d22e2c5a34a0f8de22a842808849063a2f8429f82bd0192031404c809710a614f464885b690a71f6c15285bd141e158415e80c70126006c01580950c5619942eb820f03d22c32424c099012e369429f80c9018a02544208be10642212429e885302d214645f34aa18a021f6c30486450132025c25b87d31542186c31b87850f061dac63785bd064216d44298b1f0b82196a550c4b70a02182473f88518ed620963c2863c8fa7026404b8da48de31bc43e947e98c361f8e3048d2a8fa71f2c3ed47d18126006c04b802b03d6097a3e6c093012e09723e5c31b15491bc637887e88d3718bc34d47c78a1e389234ec4410d391e3e3a78d228de32d3c40a82bd0fc62c6c37887c700360d4c1a48c8d154205a43e6850b0a123a243e587d1166a12dc3c747c7805608dc00d81e50fa6031c01582070176006c04b8beb06a62fcc10a87c715551f4e063802b040e025c3e98825156e085c1a98c14904b025c1a98e908fa7006c64647c78b42020a378c6f1012e02642da46f9851a177a378c2370056006c0f48b1b0fc60af45a788150c12031c06280970b821f1c3e986f10f360d0442981dd17e91bc611b802b003607a404b86f103ba0d245fa46f1904a186c15282f70df21bc415d81fb0ba221423e9c2370056006c0f4831d0f86006c2ee8c8d1d1d1f1e11b802b003607a406382070c8a025c3e387d3054a16f459c82f7063a1f0c6964b3989e618246cf4b2b8c120c8c3cd4b1f904a0c8c4294b1b8132025c5ae8b1a961b2c3411e8ba317992c365868b1705722c7a58dc2370126006c015834916360bd459c81e516552c6e11b801b00562ff23f1c2bd003600ac1a98349191a1f8c5508b1b178e379c7464aa1818e00ac1038097012a2e945e88bd517b22a8415c8b889d23084c1088ac49d1f031c0158207012e2fac5f98d2d15562e2610a87c6966b024c04b8b8902fe2cd259cc23d04722ce2746c34f0ca51f8e1a7834906a6031c0158207046e0264049801b012e07943f18e8d05ea36943e18b2a9d1b08dc00d802b03ca025c69687c31d1718443294bfd963607945e34b1b8126025411e823916352cae595823b17f939ee5f087fc8f871f0c0ee880a9af70264049842c9a93026404a852909d920d604c80970b7a20d2696cbf517520ae45f54ce588c212225a7c02b00520ad417682bd169e00a400d8119019200b45f4c60f08d618947148d49095d2f8604c80950a162f825a7c2ed0fee2d3c3f14b539ba220823fbc7bb02221fda5a7c7e900520bb400d8119017603145f481b9018e00ac10382ed0f7602ec00d8cff169e0d246df4b4f857a031c0628097012a0d045a98b4f16ad2d4e04a8ce505722d4c5a34ce59506051c5c94b5382d22d6a5a7cb5305ea2d3a5f4c2ed1d06031405d8be38a1206e25e3c093012e025458a8bc704762f225f0c46d09dd2e8e5e282b917452f7e01c8074857b0af401480c5027e055c31f8814971718ac6fd4a0f8c8a025c04a82fd141e367a5a4cde704bd0c7e36187630acd0af60628029057a0c7c18e813f0132025c5a48b5d8bba16d25a4c1571ae92d1e425832310412cf600d802b03d52a9604980971a5920d66d288348f6b026404a84730a6a13c233cc6450ed50c7e06380c5063e0d04190c099012e36d218fccef0052360c049809516790af606280291d061fa409f812519de38941908821054a0c7c18e81b51cfa186c15e431f818a00a474188211c4a04fc33c8323109636fc4238e7d063e1e3e049809705ea2cdc0bf8b8a8cf3024c33c81b51cfa2e4c0bf8b488cf302545f481b51cf90c860628029027e06d40148cef1c4a1fa404980951b060c8473d8b468643201430d82a502d2049433c831f812a00a46bd8d83018a389409f81410132024c044831d06460c7c1908bdf096e13043da88450c56199c2518aa517c62c745ae8be10076036403b843d19c90af615e86370cfb19f43c7467985f219e437c4e898052006c0904e878c12191427a81691b3e0be273fc099012e16f473f479d8a2e0c8c3ce4e858a321352741c099012a35da740c03900ee34943c04e7f9b4a209273ec83b096e211a73dc81f096e208a73cce37090d39de2e585de97bf024c04a8b46971f182431b87850ebe1dac2f385688c7f189431f4b3d97be2cf40bf8b8e968f2e445f2817f168d39d614081cd041139ce13d8e6e83a7074c0ea86069ce3023c1328d229cdf07141044dc386be370a736c57b077939ae048843f0eb5300606f80e1180114862a085209cd3))) (q (ReplayFast.packedGroup 6 0x1b160a080cb017a1b140dc48398bfa181417246c5879e366403389d31b3e3a32136c0f30255077e0c9812a825309b40368cdb04da01b41a98129188a0f8c621412990861edc13680df14f2050c0948bc7042a099c3bc86890dd620e2094ca790286037c01d83cf00da2f1c10a87790d021a0c352868f0d8a2ce4608812916960f8c5a64129837a009c00c8129048210340ef8561075904a60368025013e05fc73e8237047604a45e78e4317ed29e6036806917820f8c5df412980da01a45d78c0d01e604a2421c26d00da210c1f183e118bd210e63083df18c920e605e8019180d20a6286842c8d4f084c5ff426d80ce01b43db8ad500da019c574806700da01a454b83cf019602f40138019028a20a423e84b5090a12ec56f83ab04da14440dc82ed109d09b6033806d139a194c033806d00d22a5c079806b157e032c0118e9102561a9c685826d154e05d474782f1060a2b6c56382730382089a136c06700da01a454b801900d62afc05e808d02fe29e471c80a715ca2b9c1288255086a2b3413680e319e920a6033806d021e032c0118843105205dc553482980ce01b4087884317d629e44e680bd003202a40538e93183620e40b488290632194a749c06d00ce109c57383dd15bd2fae033806d17d605fc553484380da01a471984b10a4a2d4c41ec83d0982210a747c0cb00463a3a748c06700da01a454b80cb004606440c58adb154e3a3e18081749b3f009c00c850f1b3d3a26289849884db099c1368ac49d0f0adc0974e7f8c5e12ca73ec241013d39ee28f87510d5d39060de81fc9c5b19ec31e4de98bfe12ca6ccc06d1b32336e66d83db1b630f6462b4cdb98a62e6e1f18c508f6f37a43db83db07b22e6c6d88c56981f07040f747b7973637a40368069004a2f1c71683e107c6317c6288bbf19b6051c607815d0f6d38b60368db118a51b1e13686c69bd32e6c6d88d989bbb1e8c3684db182ba2fca6cfc51107553666036806715aa2b641eb8ad69aa711ac71d4ce585560c3a609c4f719c91f3e3e78c12986f144c6e24bc780da01ac61b8bc71869304660883e3181d2e6e6a9806d00ce2a1c5cd83e317391f3e10987ce9aa7354c1ed8d8f87b22e826a9c0671aa6019c5464d5387ae2a2a388c7111a2a1aac68b800b0255352630085fb095d34b62a7856699b715d46f54c499826084c61c4c1b8a263892417c63d105e1e3260ac3d51899302e01380191aa5301e6c78290967315d459c4c0588d6144c7164bfd8c2e19623dbc2130f6d2fee20185b097eb18f43c68759199d2fce011801902312fbe0c58cf497d7032c6ee4be78c562e225eecbd915a92f6e00a80071bd11b062de86c097b30f641ef8c4897af1a0467e83b697ab167c1d74bd18b4a1faa5e6cbef042e306a5e3c06d00d6019c1eb83e3157d2eb60368069095d2e9e108821315a12e96676829096bb0334065806d00d22d7429e4ba3842a05245b24a93952605145404b8980da01a423584ae96a718fc1768b5296bb11cc25746cb8d9608025a9c0cb017a06e2417c7590a02150a416c82f0f711f5e41687d6969f08541098bfa969300541df4b47842a1eda59cc019004a07aa59ac4df08152ca63278b488cdb1a1c38883d9076e002403b41ff8cda07fa592c35907a60eda58fc1bd163b09d40ff4b1b88ae2c366cc872c956f01240728080954b11441e64aa18b1e39ba507c42310a70d84205484d8c5a1992425ccd5040d05b6268816c8653065413b83288d9b062c366484980c2064c691484781ce029a422c4e5190121060c88130907f14341fd8dda8dff039404146dd84461b7437f85c28f1f1e3c2e1483b874e015c2bb48358a5a152a419c3171c8120c64348111126920be08887f2905b201c0ee87be905701ac104802b01a9208e3c2875f0acd1df627d8643054a05a43be46b98d72060a410c3170ca5207e2e886290cc52076235881b8c66181a3e4c5bb0f91206602580848fbb18cc25647c986f6159a3e1c19b1c951ed61be8e30890317ac240856c885f100c21747b38aa608ac2d947938b7e0274378c6c30e46107a34ec6330951134e27a851909a5196e02a80ac847f026404b8db083ef1f2c044c6f1047e1f7440c82bd018e02ec049801b0056081c3e4865b03ee07ec41687930b2a20ac0f481dd155e2ca406c8bad012a2f2c04c8c07105a1ecc40c80c7018a022415c8c050682062c32a85d10d3a302a32dc7dd0132024c00d80970056305c5978c25047a2fb40f485750856309c610840f104d08fe11f865b10291e763148cda8d8307742b7465b8de218fa2dcce4d0a8908fe37880990fb616e411f88230cb62d4c40f85051cfe182432281690c961b043da867f8a2235ea32dcbe1104205a404c80930036025c04a8bd7163a08f46c38bca847f0af437887db0cb639ec30480c70126025c015809509f605a4152864517ae2c745d3823f0c961bec17c82b9040e2f4a32dc5b9100a1f6c37887c30132024c04b80950cb636946bd8841105e16f404e8507163a05a441d8d4909da1e74422465b8fb61bc43e185051af60a9430d86090c8a02640498097012a16d42db85c10c021534277867f0b7e027458e85cb0f2a05a45a3884b18de196a3e1c7db0b72206c288850909e60a9430d86450c121bc404c80930036025c0158da50b6e15340f4867f013a1f0c594467f906a) (q (ReplayFast.packedGroup 6 0x13523d1c6170f453cfe02d81ec9e7b038c22c4bb782862eda234c61d08d13cee0ee88549e7307ec2bf43c187820dc279bc7331e3d3cd607580869e6712b4257844f0a793cc6028811e92f7130c4bd4f2f897a2462796c5c10a2e3b52795c47507860dc2721c6091c853ca623a86068e8b330c26a47338e8a1ccc3ea4f278ed61e9c32c4f2585ce387a791c62b1e213c8628b881e997732ec31b4f1f88c21dca78ec139195933061958cc09e37007c01983aa9d0b11847424f19843e026c124498b931621da707c4b7097612fc43a498b897212f44c549a9935213044be48818c32255a43ec87d123e252c25a893890fb21f470784c1122921f648c84bb126521de4408877096a21f2789cf130619259630b861b0c32259278bc30f0622025c7894f15812a025c1884f1385620acc01a4f118662199a660c63319813c3e64b81e4975f00d41588bae9e1b190430b85bb0fc5060628081809e1716f4411455b8c62156c3034f0980e60532428c60910a13c1e28084fb12793c1630985131041150e22a85429a5318246944f038c060c32780c2ab10393bfe236850b0921268e30b861913453bf6280894a93371404283899a9df718c45d74ef98a02141c4934ef78a0e24a270cc50b08da016c02b84968e831d040b28e189deb03440bb49a589f614044d24d2b8c3234aa3b2c5bd0ed51cde39b87649de713dc28189249de312d41be84869ddf016c1d74eed870238c2775c4b712fd3ba65b08b750af62db2773c11110dd3b962cd89209dc714442a54ee18a9e186463c4edf8c3223f276ec4b712913b6e0ee88929db318c4170469d88e61a72752c60d1d4939e63068e789d4b13f47524ed78c5e0f1c2544ed58c46198a769c6210c1634aa766c5051d993b462e085de86df00cc010836e9d9f027420e4ecd8a0e248a392c31705560cac18746e18dc20922362c09d0f2e1c9420e436f86de0d843624ecb8aee16841d54ec980a602a2763c4731c553b1630c86389d8711342ef4ec18b76208a71bce3709153afe2fb85f309513a6e3028e9a9d7b0c340d081769d7732642b44b17811a022c4078e750af62c5a75cc62f0c0d311662284b09d6f36bc2d34eaf8a263aba75ace110a893ace07e81189d63182430589509d5f0e842484ead8062008408f4eab8c1e194a749c47500691ea674987a89d53067c753c10302ed3a9625b8d289cdb19047364ea38c4a12a2750c46109a53a7e23b86069d3b016c0f54e9b8bfe12a274ccc4f15b13a5e661875299a704446694e95804207aa65cccb90c791e8e3d186369d271e1c3684e918c12183449c4e8d832e035273ec29d0bbd39b63b587850da1263e25a84b7131d1fae02e87ea9ccf07ec10c4e4d81fa0482721c6410c2e34a271cc6170c362402707c4b5096e247a6f1c4b7097221b258dc0e116351e4e28387929ba7016c6e946d7831a1b5a089c045022519b6070866c9bc311cc7094dd581c60a52290c4390a4131ce06f8c729673065c59c4041808239f20b6c18f02d910be286842e903b184c40e4d9f888a39b26ccc27d1ccd13d627a8e0e844309bc11047a1832a1e823cdc6090f352ffe0e78bfe96a710d45a947b183461ec23c0c0d90f012a9e2c38aa68dff012437f4cf585da18fa271c1a309c531ee1408c7a83ff15ec0ff472788a60a1406a46e38dc61c9a66dc6410d8533460e2820699830aac16e4c458d3a33ba3e0c1dd0f81213619b884c988707742de8e3e982309ec1064113890a044a606c02f003a07aa34cc6990006003c6f14c0b81f600740188c07875e306c1d64bff8586082a5fbc1c504152f6e30282e087770d641dd41ff97b607fa5f5c4530352198429e4be78a6a380a5f1c05702412f562878492979f03946f0411b809603ec0a8811a979b1944116825e978f15d40e381e8978311b427541238346048a5dfc4fb19812ebe30383630ab600d23e7c6170f9d2d4e1ad840f07e52d361a08317062516262c48aa48d4f2f3410a86a69697040c67b4b478aba10042d84b3997c605da58ec02102312b9607d82c51ba92b6e0e2820e958f08bc12c4aa78bf617d43008cd504f6082254cc055014d2a5e1ee84150086037421b8359164a1c3468a87050e5a0e1425c845694f334541db484f809e0fb404048438b76159a411c6190a9e208c31c483d8a9e18e43c2875f0ef6191c2b341298af62c7202ec0690252017441e83db07b22f0a41ec06900ce2a6c1eb8a98905f144c24b47d589ee118424347cf99a219623dec10f0f8d1ede72685468f6313940bb46c583ca15da02ec6c5036a04a402e83d907b61edc6cc87b106a6311a3d8c06b1872050c5a346c582521b1402e83db07b236645a9806b18720d4c62382150fa91eb628085468d8b1edc02e812907b20f541ed810f079e01b40348c630962145c3d6882f0d891eb6034806d0962033406587b08d8b01ac61c8c0b0f9d017609487b7021e019c02e83d707a62b843d683cf019a032c0368069004e006425886c507561ec67198be70a791eb6094805d07a60f5c0338ae10f6e043c1e787ad1022009c00c87c717a91eb602e87b7028a043c25d87c7036a1ef2362cc1b16a620f425a84bb109d01766cc81290f6e03cc362806715d610dc0358067158601741a9834915a22b7413380e30572064468887ad05ce1ec2362c06702521b1457183d115d5) (ReplayFast.packedGroup 6 0xbce179847f097e2eb426287f70c22193c30987411b0a396c075848309aa20c46ac900b01a620f46a68260907b184c76d44d58c2624ca241c0eb010e120c26a474185e605240a289bd138e11fc25f84c50c9a184c3a0854b12651d060cc860f0c2624cc29289311d4e3da44df8169120d135667f8e5b009e2872241cd851cb627641f58a23152e287a23fc11120110bce179860f10d90bce30885f90c9e183c30988631bc621a4433848508fe120c25d901d10be21bc80f86170a2e1494432859b10d61b446ee883d0f0a1d043a1885d05e6135280fc64d0a9535066a08f96a03b193441a501b845e20ca805c64d2016035280cc1a91c95297e1f083e314bd405e67e87029907320c7cb501588460ec2809c19104d940461f38a50a00f03847c54db7805a401a29cc5391b6d403e307900d8c2621f26a3c6110c26351a6acc5f30bee06746ac500b8a56152a804c60f0c2624e23fbc6130fed0af62fc864f05792eb62f985f71759401e32686110c26006c04c842d07610af65fc82bca00b0ea44e54ce781c6339a801c5590b653ce63108f38a00303f43d84fff9bde38c609184e89c1338c47044feb80a202b27c2cfeb1c49175e2eb884c98830f7c6204e9f9d3e00d2333c4531f0914ee315853b0ccd19f6191861b0c2a19f43684ffd88a6112c6f24b3783462cda7fdc47306d918560fd86149bd707146f54ff99f9a085c5d24ff788d63fd63198139095d3fce309850b0ca52ff628c8bfc9fe314240bb4caf88d6389465784909fdf11ac7094fed8f8e143c7f5c05909213fa619182a505ed3f9e09c81629877156461d4fe58b9237920ffc44503fd3f8e06c80789fc31834282876a9e1f01347874fcd807a3f327efc03d00ed3f7601781189fb73d2c08c4caf81f601646574fd980b204620e9c1d304693f5e22588529fab07346b54fd3899e05da7e8c365075919ae0e9866a9f9f161c3034fcd842e01d27e5c03900ed1c2600e87089f930a9417c4fc7834605d26eac08f011a2c62673c26b19ce3752384c03107591a4e38486929f8b073414082069f87012c08f41ef801e00540f74fc188d612b2553caa71ce615da00bc2bf1f6a018400b4fbf880637ba7dec28904193eee06f8ba500f13ee621a84589f6f1414088848a971f182c5c785e30bc23aea7dac2bb057e06440954fb38896102a7d8c6050bfe12b27d7cec30b9a16c27d6c5c11cf93eae23b84ae9f5313ec3b54fa78c12141c7364fa580b62cea7d1c0691e2e040c01a4aa981be038c5544d3f80be34fa7d0c58f1b853e7e0c9826c9f3b110c5924f9b886e2c927ccc097050203527cbc43d06ba0eda0eac23503aa16c27cac1030f613e4e0cc815703710d161a286528263064c0984f918aa616ca7c7c5cb0b652f062858bc09d83037c03c480d8d0e01da403c5591bfd1fbe27f876a8e9b0fc42d840f981f203cc24446fd8dfa1d3230ac2a50575033631288110c2a18ac31780cd0196203472a853d1dfe0dcc3f58daf073a1fbc76088068c2b189430a88011caa145c40887f31d6b13f425b8eb4896718ac036806908e614d42594dfd863237f27c6cdff045e3c0a336c4370cd937561358dd4934b14144d24ac786322b1a020c0db0081380e2848e028d1b09dc346483d8c1620f2688c0611a211c4603087109747084c5d14f8b87be00fc03b4bef811a2fba3b2c60b0ec938de3068e369f1313e433a4f878a1e20d2700c16909a9174e2e98e008d7b13ec230811109121af45df4f8584fe398a19cc33b067203527c1c5190c3d3e0602780848b2716cc63d85929eff04ec7bec4af1ef73d542564f7982760b8274fc8df1d3d04362fe85ff02193d7e2ab8f5e9eef154c2bb4f758496177a794c6331e513d9649987d512791cce3998ea09de7173c7b785de9c0714947014c499de624c427c8922987717242d94bf9812a025c1894b3b81323d9259bc1a9061d2cb65968c3b167608f46014b2d965a08e41208b36965b2cb411d8bf887cb31241f2454789fa151a7b9c8df103711cc40d4f719af213b27b7c27904fe16ca7b6c27904693dae2ee8e1a9ed31c941774f67833e040c09f4df1805e37c27b2c36100693d8e1b08ec308153d86205844b09613d7e00f80331d953d7614e826086db0db42054f5b88a212c27acc139136a0b7c7abc28704113d5622783cc9ea7154c70d85b7038e269a5ddc3ff08512e4e5dd8b929ea318c446f8606969f00ec03b4ac9934e386a557cac9155e2d3c5f64f4f858a12ba74fc6331d3d269e2db85cf0469237e15689a691af235c47184b511bd333606883cc9593333456449a7855e00d24c5c289041125de4c58873098a25da4c5c4bf096e21d24bdc4ff08aa151a43bc98b10ee25ec4d34ccd842e084455c49a98c6611dc15786069327145c3d4498d932626344d449b58c6633324d6c13905b5264e4c989ad096a26d24c6c4bb096e26325ddcbbb02862b72564cc19169e2b2234cc0650d313d3602c811e9e9703fc080860686e311d41b846d783821b5a4d8c8b303f626c2440c6390da222023d4c7a917f90cbe196832e804f0064013806700da0ec41f74f4990c6131c48a4f47895e36e4254452d8a5a207a7a2c3311b7d3b6e76d88bc8e8b1d143ca4f438e361caa2eac37b0d810cfe19f85d50cc914c629886689e830e4424b47418f0a1e0c3a18c6f0e82)))) (q (q (ReplayFast.packedGroup 6 0xadc103503181c234fa7cdc0ef15f1396e8188af6964b03bc6b44b1f886a0d6c1fa46cb886e1cb468a8b2482ab1b2c5808b1f161639c45838155191b10dc582415581d6321457f8c8d15ea2c7c5858fd5164a3e6c3898aef19d635540aa82b71cb640fc57946cb87d61b2a81fc1bd03fa0844738c5dd15f11b2e075903e85ab2c2c21d80e30af2098c06983c705aa2bbc03081910d962bd41408af7205239c2365c19100c20ae42e38d170ce61b2400882008b8f002c00686ca85ab0f242e3429195de0b5457e423984ca08e41485055960a10dc21c90251601414e4ea843708722c045d58b089ff3099411c8ff89bbf064c0c78aef15e2377c674cce914d94146047826f1a2d413e1098afb05962bd2723c3631c8d41360c88afb05962bba825c5dd16153f56131826504ce09ac57b8af51faa2c2a824c211037a099c0718453089a2c245818091086e019481c8f970e2634546758d1703fa064c0c782b715de377c5784ce9a0722be40718217007a01e43408cfd19d22bd413a904899d340e457c80e3042e00f403c86890dd61a0467e8ce90af2411c824cb0b089a3e5c581504795f2085c071826b1cea0a4411c8af699d333a4581844d206a2c2a81ec0eb1ca629b481c8217007a41027cdcc8d15ea099c0758c85160e2bfc57d8d5b15e606f41088b051f361c4c67581fd1f330ae43b74c8d963e2c2c144858b0412007c6464b1fa0862be481e80eb19fe03ac4278aff088a019c0268af3163e2bd40438b07079e2c94582870d1a2a038c685872d08b211745cf8541161206742258f991c8a2bda58fc21119aa15ec3898ceb163d411657c904386a62bea820c0e100f140fe043903d82c22bea646cc8d15f540ee071845ca0730f5c583476da0562bd40e280e30eda34543a7844500ca40d42bc8e751cde2bdc1438e7115fa0644577820b206f0b2c57d503587b211141de503399a22bca36ec2710db940c67e2902f858e2bea508c3e91421303e0478c0ea05b08445798b05205709d45368d5b15f50ee62bd84451a2a1b241dc8015025109d60718275042a0f640ff478f84ce018c3c750298e9e170a813caef204b128c5844b4b96962bea002caef1cae0012811d02315fa06340c88af11f2a2bba811c9d5068940867078afaa03b085c5795015960e0f5c582500f95f640360ac900b94da40261ed8b069c1f360c0818af1031a1dbe1a48afc8b8f09dc21d83cd094615e45848b070cae06542e385210e961dba66ac57b06b211141df4c6387ce16224bbc5d30bbd21ee43d8ae307b2318a43dc3d107aa2baa43bc87712ee383c26384c110f523762de85bb11b92eae24d84a119a92c4e2c88fbc961f10e4655423d961e08f411c8b12961f2c3c11d8baa9ee3129c3034f69826e058a09ec13d0fb9396642c811111792e5e72c8b96973f3da45cf841316093da620a840f16052c360708b0d1a8d321e6438a589e2f00841e64edb80b60ec2740c0d91d013ae61ad8eb89d4f3a9c22c4d8d80aa18443098d8c9d73103c6a38ea78e5636fe38d83f49b7b01640904d8d86c240526abc0510241351e2078fb89a6b0f7c5344cab81c236f2643c22113d52eb60ae8bac97f3274c5d6c22113752ca602a8d46958b33cc3888aad80260eda555c6030b562d32539c53d018a0352521c10902e9233e2dd88ce9423013c04144db8842136c7eb4a0188d63ae2062c0c9018a026404a8f7093f708f411d8b6493f30c5c5fc49f5866e36fa20fc09d083d275e68a8f96937f26fc4eb8a6f047229d24ebc23b047a2ab24e4c099012e16da188c097012a0c5c18849bf94e62aac1208ac4932f11cc27842b5806600c415a4995806211e46f78fc709d1241e01a81731e2d0ace2a98031045e0acc6ff8da5195611340b9840a907b08bc18c8ac704be03a405447f78a6a36323bcc5010ed51a8669287808d0b24e41c0892c877717d41e287f685e717e4327802b012e006c0498bf916520222110cbad05e6043c2f985f7077620f4110816307d612ba110c35305e6058441e83bb028217cc2fb8d59095e12b41e283e70442177c4de89cb01e6121408986850d42272435290128d0b274428b864d0c1e184c18e828b0cc237cc4dc8431082a26546ee8996844320f41dd85f70be612bc1e385df07ce35644df82f3028200ec51880770d021b543528a430d0a0adc11082c7051637cc483864d0862184c50389f91406275c10a8485082a22a2110c2f3028217cc2fc864f05ca0a2473a82091cde37cc186802f037605d43bc901313f627dc4eb89f5047a08823bcca011aae2842342c2f302823ef41a487790d09290e179814113fa404c1a48a429463038406f8a4a8ef31a0434486a50dd6404c50389f913fa038410a8d348d0b290c51880df042a1de41338684937f0f3c41ec60f107a4032483c0f302590eee179815702aa241c179815702aa271c01d814114ae038403b86810d0e33f439e89bf06e61214264854114b60eec52ac4a307dd0eee308860f0b4e128c2bc83bb14a526fe179815702aa271c0a0803b14ae038403b868119fa06c40cc8069107a04e415e89bf2022403a4dfc5f50be617dc52984a91f2e295422587f6920f271c1f18a56907b06d417947f79de603523a0c4231bd913564a8889d03ba231a241c897128e0774460447f8c2201340f581c703ce193c37f8c8704b9) (q (ReplayFast.packedGroup 6 0x5b40968e5707c62be435686ab020e33ac3438af500ee001c100416d960e018c346812d0d5a1aac72b8ceb07c61a1c094827915e902d6031816d0d561a1c0aa8a6d016a2bd40838af9160a395c094ce5b1f163e8457f4107805e04a413d8106816b0554536816d0d561a1c3568ceb079e1a3413c818915f202d4094418980c60f9c72b8189160907fe0ff807884f3085482d81ff800e07f20b6c15514da04b60318aef01e2395c096412980c62bbc030868d01e204a413e827915fa2bdc0c8808f05c6335468b4129804600a403880ef01a9041e82e8b0b0b220822059c68d01e200bc33982b70415018e34680f113aa040c082810715e202341fb80b302522c2c13f828b050a0a2457c8afd15ee2bd472d82f500c607fc58084a316123dc4581816d087e33e20ffc3f702522c2c1448af504fe2be434680631cb602cc0818af1011a07fc646869683ff0fdc0948b0b0516040c1428af115fa2bdc17a828903fd04a61fb812915f209ec57a80630166040c578808d0d1a14848338cd50d2d14860818af107ee04a457c827d15fa09e457b82f504f607fe57a81c10d1a372a094c12915ea2bec0828107005e0b2c7e7820a82530fdc060801d025208548168a6d0f222c02094ce5b03fe2c2422381291a050ee61f583cc825302cc031810315e202343468d171a2a348c67583b9160215ec5a48128877302cc0818af1011a1a341fb80d3020e041401889d507720f3c2c643b99a9e34fc2bc803f205d07fe8338e5b1a0602cc031810315e202343468d1709462c0480483b881670fdc06980c102062bc43468023005202cc0c7818d16122bf464a81551b320a1c5858a6d15f22bd410a84a3160240240ff43f782062bc42918b0107ee063c81243f78052008c03883f701aa394c2908b0b164a2be421d80d71ad62bd40818af1011a1e3c2918b0107ee040c578808d020a1a340188579079a32cc1e78dc307d62c1c5848aff160a344453645238a422c2c35b8029004601c41fb80d51ad62bd434680d702aa394c81c81ff14d91486038852115fa040c083810513aa148c32a860702762aaa32ac52307ee27540388103020a041c2908afd0caa2c0c35b80290046035406b8af10d1a03c416c834105e232fc57c82950dce1ad40b684a5161119562d485ad0d3e181a291c029004601c41fb80d501ae148457e8d6b15ea018c0818af1011a041c082868d13aa195432f86610c0e2c240c785a9160610fc2688d5d0e96148a35bc02900460fdc2908afd1ad62bd408381050062275435b8b010b1a0fac53682150dad1ade014802307ee148457e8d6b15ea1adc585902d0daf366457c46b79ad62bd42ee8af9042a340a34fc65f05b22d321fbccd50a422bf41fb8afb0592383a1fbc4331ad62bd4031810315e202343468d230d3e1d3c38f86b716160fdc22486d687ef040c578808d0d1a10cc6b58af500c61a7c38f86b716062c2c219808d0d1a018c34f871f1a461d3c70d83f709a22c2422786d7960215ec2e143f7886600c400e83f907ee0d741ad840d16022bfc1f383ac8d6f10cc2288453089a2c045848b0309a21e92290c5210d6e33540818af11ad62bd408281072016018c4ea84a50c0e16ac36b46b78a4233540818af1011a1a340c68d6b15ea018c082810720161a7c38f90550d6e03c44ea8b0920d22c0c268816d05ea2bdc2d5860707f20d742538b00a0d32bc403185ad0daf1b5c57b500b93aa402c5848443087e2c045818f718b523dc282accd502062bc40c68d6b15ea018c046868d20aa3572805cb05086e128c58045218a4233568278b048a432c2c0818af1031a35ac57a8063011a1a348338d5d1a2e1d2c68a81330a422c0466a8d9f15fe0f3c7c0900a8a43040c578818d09462c2458386570a422c12833c1050206111c2228b0919662c026b5d0371ad53f3e4ea862f1f9d35ae01782068d1b419c131802f040e419c6b58b0b04ee1a326b5d06704c600bc6b5506795ea099c57c827320cb0d2c57e5063832a383c1648afca0c30f3c2a084390e5e40ea82fcd3b20752d2e0c9818f032a2bbc5788afd20be05045a5505f807e2c3e2a08b0e9a23017c2a08439209e1d6c3948c711a22103464084cf017107460e881cd0b65417621d8b04a0b708547604d11a09e2c0c5cf843508ad06f657a81bd160204a43678715088a15ec80a83bc8e231c441db41899f162bfa038cb0500e210e40ce8b0880e32c14827807115ea06240aa8199032e066c5368aef15e203dc57e808d04e60ae482d8d10a09f0384681502f9b862bfa738c3d11b59396e06f8d0382aa29b2038c19900e1215e21c8b0480e30554038468da05e2bf20e7c58f041101c65778a6d20b6066c57e819d1612065c57880cf00e20824103905d0af20adc5858d030d5a1d3c346407183362bf40cb8af100e2073c0e68af7062a0bd40d5885680e30554536905b00e109c62228b0a80e306240678a6d00e239bc1048e75041a2bcc7388af7056e413c585808f04e22bbc582905301c2065c07b8d1080e301c40cc8aee80e3162c585858f160211145368071019e081c0e28af314da2bec10b835315f101c65808b0b0af2062415b812f0d5e1c541de83bf00e2003c0098d1104ee09c472d8afca0bb033c6b54e7195e6085c738505b8332395a82cc00f15ee0efc2bc8e74a0af3f140478af6a07f) (ReplayFast.packedGroup 6 0x31c58084a30169031e58283b5208a02cc57a826702aa29b410a8e5b00e209d407b83d9086e2c2c0638af7012e0a1406a806915de05ac3d7812c82d706440de8afc818f02cc57a815514da411410a8267086e0f6413a8b0b076a03dc0e080c715fa0a2c0c481bd15de069404a809915e22c0c1ae81070db21c74113816b07f106f6145800300e227540c5819315e22c2404a80d51d1e194c26e8176831302cc57a808f086e055453683d9208a099c10a8e5b025b017c6cd40c781662bd40e0808f086e055453683d9208a099c10a8e5b00be366c21b815514da0f6482280b315ea099c10a80c703fa1b3c680868120b600246e640c7832207fa059d0451cb60554536812d04c60a241408b0b15ee2c1421d80c716020f6411c8af30eda02cc2bc85c28167055453690451cb604b4131828916160a0457b8b05018e2c041ec823915e610ec04780b315f5031e0638b05025a0a2458580d3208a396c0aa8a6d1f42163c57f83b3037a2c0a063c12d05122c2c8228b0505022bdc047828715fa098c0638e5b02aa29b41e7823915e60a440f48189160107a61e7843b1cb6055453681e90af22fdc10781c500d605545368003006e00fc01a8aff071e07aa0f4c27f03d10a46822812d04c60a0457b8b05011e0624580829105ad06260aa8a6d0b1e06240948b0885af05541da83ee847300f410b80790d121bac11c429182aa29b410b8af3038a3922107d04d1a7d04b60968b04825f083c57d412da08a0554536812d160210dc09785790b162c2c135827f03d2085c579876d0b8507a672d815514da07bc01b8009007e00f43c48aff15e61c4c2ba81c50dd634dc0f4427f82aa29b43408cfd206904be0968b01208a0a340aa8a6d00e239bc579803d042e07bc34486eb208e0824097882a825b04b42c7807108a220aa107d06303262bba100c03f07be2c320ffc2b720422bba0f7c3d9208107461f185411b7641020dec44107be3ae20c4c3e715fe2c1c1e7815514da2d2c688416d9a8201e2098c43707a2364207bcb0115ea03dc5798131037a2c2a07bc26700ca413c219902b161611342298b03161202441ae903919f6000c038819315de05545368f970e261c54675868b00f607fc0a080f682630a348248ce8825f0a34585844d1606114c584903906ba0244032904f086607140e68af315ee099467d8ddf03260654148412d83a2073a094c071089e04a413d80ef105504a622789d515f2128c5d58aef1cae04a434086a50416082415b8287025e064457e40078006001c3b88aee800f1a040968afd0d4a064474380d70182001c10790531ca504b60608e6f15e6035c1638c671ff22bda093c03d01ae01e410b8f9a8217000c0a08e5719ee2bea083c21504ce396c001807119421b2403d82790282395c07bc2b7027d03c672d845c816f2bfc01f83e3042a2c34581868b0e5e1a0435283e3042a000c22483b31b862bfc8308b0909462bbc72b80b702561ec407b40b7816e062c0b68af0800b2bbc0c8800481672c1c1ed8d0717ee2bf41658aef1cae0644562406386be318a003c05f18ce2b6c57b8af3011e09bc01e8d088007000c5808c8d160a042c0838b0b031203c45848cd501662bd40018b0100c62bbc030868d004600a40aa8667207229b457c8d9b000e1c4c38a8ceb0d1609e4093807a800f000c5809039020e2c2c0788b0902160554536806315de1a340308cd50312366c229800715e200c47cb83b716060d64272840b15fe1084811410b820e2c2c0598af501e22c24011802902aa199c536821515f1041e58280b315ea1a340018b010af640e46cf90290e2502ce059800715e2042c0848fce8167041c13d8af91cb6018c577828715fa06441408af7011e02ca083c00715e2042c018801d004600a401789d5040e08242c38f5081e300bc0838af5025a0a1c81f810715ea04b4143806315de064c0018b01000e2bc408581090d1a03c401789d502621abc38a8cd50ce6023c048800f15ee2c0c1df8579041e16bc16b8606825b2bf40018b0101e2018c577812d02621abc38a86a9020e2bd40c980610d1a3354339905120b104b60838af5056e018c0018517000e2bc4085802f1cfe082a083c06315de04b415c810715f904b60018b01025a2c2c2bd806315de064c34680f119aa171c3394107820e2be41a38afa825b041c57c806315de064c34680f119aa062433982b920c9041e6818e5b00c62bbc0c9800316021a3410a81070af62c2c0968189811e024457b85ad160504b60318aef0d1a064c0788e5719e5041e6fa81ef077d001e0318165021a3eac001c00315ea018c57780071f322bea001c58f000502d658284391611000e5828031016a0f341e7806315de413c0838b09025a29b472b8003016e062c57883e715fe3e2c345872f08b210344228b9e82db00fc8278b0d08b22c0c2068844800700c4031812d14da395c8278aef01e204ac00186ab08761a1c5858f8b18c62bfa096c031016a0ee2083d04f00c62bbc0c984391a06000e01880b5079a0f3c0318aef0d1a03c4083812b19e61aac001880c820f018c72b40b580c62bbc34680f10866113c2248b0916062c140c98091209e33cc0aa8e5714d9001e0318aef0d1a03c40038433089e11245848b03160a064c048904f0ce5001e5828031016a0f342bc80630d1a413c583815514da))) (q (ReplayFast.packedGroup 6 0x41e18d81068d3f0ea41d78055192518be31784ae8d1b182c30689788d1316fc3bc43bf8a26124211ec3bf047a2c42332c46d17c2184c3e385251c0637447f680fd1caa0d842558cef1bb231141558efb0765197e25780fb1e8d19567e2820d050e0c321b2c46b1c4a124402c83ad00620d941af84a9095e069c0a9813f15ca20722e3c32b0556387a1fcc33107f23c422d7c645054a1dea2c8c4731c2d163621b84588a8701ec3008fbe85d70bac31f453b83ce34cc0f5452386d216da290c4ff0a85139e23684031ffe125a228c3390a76174a219c58b1f790fe61aa86670cc90fde0ba817b034613a21dfc09b047a2ea41208bb4877b24dc088886a8773039c055438f8b962132171c0eb0f850b5e21f8e5085ab19d42f38566859b040474942c386363fca148ce311aed0a2670a8bbe850303f40cb817684ff039c13ac051015109c62f28d28847318ac33242278b6e097c2268a0e841f00cc11a8285168d081e2018db483ff157c03d41fd809a02120f4c6451a510736117831904bd070649f8895117e310c4a041bd8b92201a0c4c5cf1b5505ae1d1882e82ab179c63c41318c7a052c359878c825f015c0268162825b00c458e4129822224c2093c09908963982085c98b0b65041e14e835481ef21ec1ef8ae881e3386c7e885b0818f11ac75740b78b7e1b1205ac5bf013a141c37040b3845e16da03dc4030b6d01c630185fb05b9004621c81950eb500361458e64801703f40bb400790ee2e42002c3fd1bc9000e00180b301de3f5457c4003800e02cc06b815514da000c0058e53001a2bd4002876f15f5002e0088af902aa29b410a8af500222be4001815514da002c80e401180064174825400d991a2c040aa8a6d087210ec5848b0b0b2204a2005c1c5016603041048aa10b1609c4580400380060d2457d400381663e6c005815514da000c10b8215016e2bcc0e28af4800702cc06b815514da017c0038aef15fa06440018d170d921aa40068af50572031c0088840801b002c0038aef15fa06440aa8a6d00be02cc06b80030eb61a0403d8aff0182334405a8af28007002c57e800715de02cc06080bd0006023c048800d15ee2c0c0388af3038e3e9457f80b700f61a0468080c719a22bd2063c2b903f902de05980c102aa29b410a820715e901ee059815514da05ac72940718016001c5778afd02aa29b410b807115ea0ae43e24071a0ae002e57e807115ea01ec05b8aff0006023c57b81cd01222c0c05980bd1f4a2bcc00582b7000e2bbc8218af9016a1a043528840816b02cc06180b4816f02cc7cd807b011a2bc40488b03011e2bdc0598e53018e33f40e680b3018239d40e780b6818f055453683df0166030c4ea87291cea2bec2c386310586181c79e84e7081a0db203dc00715de064405980d701820554536805f0eb6345c3408d15160a410c03d8af915fe05ac10b8af3154239bc05bcb010af204c203dc00715de06440aa8a6d00be02cc06b875b0d02030c05e80bb000627548218af915f60b0c166807b15e602d681e8fa1160101ee0e28e4680e302cc0038aef03e22bf406b800300e218cc3cf82e515e20aac0ba4007816603bc583815514da001c1f18b04800f01ec58084a316122c1c0aa8a6d15f2001c57a80b301ae041c3968b050872150422e407b80f61a0467e901515f2001c57a826702aa29b410a8d0100062c1421b83b7002a07f415b8d8315f501ee0aa8a6d15f2001c57a82150166035c0018071016a04fc0a0900f00f502d60aa8a6d15f2001c57a82150166035c05e80bb0006275415b8633016a2c2424e8b0707b6049c03c807b15e600fc07b8c971c8e2bfa05ac26702aa29b410a80b30886394c81c81ef04f200246e686ce800f000c0388007206e04fa003c0b30182275409c80071602127c253884a800f04e40a08af90166035c060815514da001c3408fcd2065001e09c814115f202cc06b80c102aa29b467e8afb201a334457982171f9a001c2bc83bd088a162c58540b3818e2c040c480b3089e04bc58440b3960a031c580806d02aa29b482280b315ea085472d8071025a2bf47258af7016a15e43638d010d022c1c0858d9c816b2c140638b0102aa29b482280b315ea085472d80b5160e395c1f1807b1b8602da05acb05016a031c58080b315ea41140aa8a6d09462c1c58483e30a82041c39680f0825b0624063812d1601062658280b5018e2c04036904501662bd4133815514da085472d800300e206f457b818915fe00fc1ef816b1a7e1a04048800d1a022c0c0fe8449056e392c57e82b915f6360c5774189837a2bdc04b8b05016a031c580806d208a02cc57a826702aa29b472d805f00e20d7c0c48d1701222c0c2248e4b01aa2bf414282d5018e2c040488b030892370a0c4c1bd15ee025c58280c7160201b48228071031207041e68e4b01aa2bf414282d483830554536805f208a396c0598af504ce031c5808449160608542278b091cd61b9414a41bd960a02d40638b01208a02cc57a826702aa29b410a8e5b00be023c6078d170af232840b58aff06be06245528ce7161506260aa8a6d208a02cc57a83cf020d05ae01f83df208104b60c88195204d03de0018071028204fc1628afa816b2c1442b8b09208a02cc57a82671cb605545368215016a001457e80c7160201b421d843516162c0c04c8c94816b) (q (ReplayFast.packedGroup 6 0x172c33147eb931e261a3ebc5cb0fae177a3f2c5171996207c4c147df9fca169a3ebc019053e169c40f879d1fca30ec22590188f7f172c69c47b987e237223aec5930de7144441a469f843e16ca2d7c5af0ac61f52314c6630a2e1b922c9c913122a174448d85030b96164c481869f0c52245a34fc3810b7634b448e462988c23b5428b875d19863802065cdb501963e3a2e8c5a70b27006440f879d0352174431485591fca30ec7fe8c811c96164c14f85de8bfb1b8441243038c221a7c2fe83028d3f006420185530b6e08cc7df8529197a0c141d28393120d14a600c8fbf02e6385c20183090a4616d464a80a1105112ce1178f03016511e61d3883b092d02b6056865b00a63dda036c64100da24821dfc69f19790c0e00c87d30aa6033465e807b074a08cc18184788203142429486010bf613a42d4810085ff142429485cb0cd23e3c08082ff0be6194a1b4c60706b300641b441018a52198a066c50d0ca5032e2ae8fb280db18ac03680bd866237ea036c645120501ae1c883be80d309fc08c811d02021bca02ec30902f1006600c805d17a1019e1ea8c30804f0d641c2401980321efa011c605154100663f5801919ce12cc00c8023004e0b9c0668801171220443f987df0ff212dc63487850e621f541b9806d00ce0fba011c7b9004e0064066880102820bbc5c4806900461f943f986bd0ff1008e00c84b316ba008a034c06b00d20aac19582e4804f006406580bd004e05040dc4027803203345c48ae70f71009610889c2804701b40348ec6803306d4011831b053a1ad400c8cfb17e620b401240198b420c6c05e80190a2202a438a4023804614442878026804b01ac0338cf9004a29fc1088a80804b084c10b8b768047340400c81b50046046401281e50b421f5c681882d13ca37045b34d038c26371a680c019036a008c08c802503ca16843eb8cf91c4a20b267dc31b003200946f3865299f301ac0338b6114fa08545b24cf796ee2a041098b64976f14243294b8d8a1638ba548cbb717192a3e5488211151d2d560a4814716a933c6680868120b533ae21b83b699d3190c7c44ce7819a01b40348b5d09611d3e2dd874e804f16840134ae780d22b9a66ac4fb0cf133465fd86011c2d228610b8ac288a308cc18941d38c0e0c2c0e943f9862e0cc478a83f88673186430d88a08473114419c8238999310443c04cb3863609825edc04b01052b1604a8e8c91af2f6c46b471188923fea007cac5001e1c42591c08b01222c8a270c4e108960db2657c3190619327e31984af1a9218146464c91886a104422b8cf1013d32367948e9e88f7275424a44798c0e11ec23c803498f312c4239853c98cb10ec22e43658b320d92631c4271bd93186059844d1bfd317e02981ea92cf1904322896698a3157c11685b2981f0c64117825c8e4f025c3934a43811a350a183c1a1060e290a5facd75036200325f3c55d0abe27525efc6131b652f7618b830c95e32bc46484bdb897612dc4694bbf913e2eee0ee88c8976b190436249fb93f6000a3d2c38b0f492eae64f8d889753023c1328d16953308bc7c8499f885a2a6421448e79752267c2df88e6975316f42dd88da974b17747c84b91889a214a3e4c54f0f912d5e75786011c451af625c86bc8d5b2d5c3568f2f12652d5e42f8867096a218a3b9c6430c8a24221b2c5a50b3e0d92356c4c3097224521b2c62508d637143568cd7195e0d941c88f7a818f031c43e42f98dee1d0c17c85ef0ee52d2e0d18178851319141444b4989863c225a3c46b09223fdc7f78b1d86be3d52588c46b1c4a3fdc4ea835f09212c3628b8cce961712dc6094b099e3e3a5c6674b0781d63592582c21f0b6d2c0e46f80350abe207227ece2d09f92b7e06e8ade8eaf1d5c3c38c6a96030e647bb4aff889a102a57ec5710c0d2a0e541814716ad2bee13380e3200e08545d24af99dce24ea57bc22b0b692bd6018802102412b9e00c802300ce2b9a579c21f18752bc67aa8d4895b714ac56d4205840a26b2577c2970bbd2ba602d85751ae12b9e090816295cb32dc6de4ae181b22f7a094c12910c92b7e20884350cb92b6e2c28dc2940321b408889388e3f28043e3453588e614d438f8be68d5b18943568cd684df09cc1378c1695571ea444f4aa18bfe12ba536cd811c051c7e315871e9403373c70147f78b961fda1fbc3f709dd187e191861e93ab045408b80348dc316ec37044fd89fa3bc24cac61314010ffe1ff899492f310ec79e487b881e2c7a171c06705c5215e21b8e709097144c7a0482f81b23f2a415c29d1afd203601c8fe2900f05147cf45398c5614e23e2c08b1ba91ebe2358fec833f024c6db417d833e05f23d2c50d17751e7e18d8f5c8f2313dc742455b855a156a136ce7b04d91e3e0738dec8f1318244a1477180ae33221a1c3430ca51dbe2fe8bda81ef03dc43d83db07ae0f4c57040f781ee1dbc1f083dd15cd1dbe62f83e315bd03de07b8c608edb2f746284287850e08323a7c4ff070212dc704474b898a2fd23a2c36519ad185631086148e3f37642564715853a14ec7ae4713822e0e7c24a46eb9f5a3ce2373c4e3095d17b62f682ba8dcb13ec0b487448dc3140c77646d78c1239b2367c50f0a951b1e2a78f388d8b182c2a785bb19321f2235bc1651c051ad63098e3c8d5b32bc25740f781ee31920f6ce1903d9) (ReplayFast.packedGroup 6 0x14ac35e4b9f98ba0f7c62d4b9787662a9470d4b95973e2e5c5ca49958ab2265260eca7d042229fa60ac0d11b15300e01883ae977b067468c4a9b97862ef454d4bd98aae15da56ac5070ec92ad656a8ab497673f142198f90974f143c6544b9b9852051c5d84ac1a06234fc06c8b44957b2af456083e118612af61f183dd15792ad66298db115b122864508ba7156a085460148a1983a22845f84ad780b20eba548cad7042a2a4256bcb8302862eca14ac26705292b4e6208c4695872b0c61983df18710a5606f821500eb0a54676807495630774558460d8182033c0dc42898c1a0a22033c06707be0f64617406780ce30d23b6c76d15a6305456b4ad597362b5c1eb8ad497370f6c5cd4ad397b20f4456945678c1a1b0c3b1837d0ace17ac73c481f903e234227cc86109f221925a1c5071685319627d894498bf141427d893098ab141449d475789821d5c4bd41d18872074216ac6390f0a1e1c3af82d48b271cc42c947e98c8a1fa2626c6ff04c1151e25b85469897025c049825e97eb27543f446659b5e19946a94bf386e60f925f3c0e100ed2f4637f8dd704c12ebe2d088689713218c25b8866962330447de85de905b085458845e58a0221422a8c55110590bfe25b85e48203040417f4b7781c631920aac5e102a901760d0805c89670c6425943ff8a1a0ffa591c08d1645212e237884a844f089c2d942d58c160b525aec0dd1a891d163128744816f141c05b41d181c207420aac64702a9139e28684e684f3099c13c4b179e2a3e8a3e2cb170f892d0e27d8924967f0d8c02c83b090ff12ec263887e9677225c25b8892966f23e425b88f49623099c7dd4b0d82e22c342768605166d2c360b884ee96130c6c4af49b38c363b7a4d5c9ab096e26ca581cedd126d22ae2838501115516be18b85ae92c314142838960915314144544ae78a4a1b3a562c0e704b90a461488e328c4f189c7f44aa18a5e1b3a540c8431c4909c613885e9090d257e4af8258938739d44e14a73814610b24eac5050a0224ca454c5071151270e104827b04b1263e3018e1e92df25bc08c49879b8a142c4c384ac931318442a989a8821739d4085498783523cca19ac20913161eca09ac2e7066a04d416d496f8c663dfa4b5c5bf1171257e764825c91ab0e9c468c7eb103920b62aa8af0900316f40f447ef8b761fba3cece751cde09620eac1d50b690a46236850b05211c566ec8996893302fc061853c892f0c6c38a44938c26181a19ec61308da181a025c04b092d069616e82e1067a0692248c5130932124c248839110851266289846f08e2210c1d184988deb096462f825c8d3b12fc25d885e83db11b40f6468d8c8a1d92335c13b120d198e292869c83db184c0f64623866a03522fec3c71fed174618c8f8c8b5f0cbc40042f986463e0c28c816905f21e9a2c9c4610b5d0d0e05e8920850705a427d80cb8f2a1bd43bf40bd85060ba414180cb0c4602f20fbc05b1c51032e31682830c4607dc2c9833b0fee032a19dcdfb0676172c30985130a6a0d0c41645398c160c7a141c283123d14d615085de8507164c14183310c26208427983170a721e74346806d0fd218240368d2b12bd0a0e2c9891b0a6a16f42dd85d10cc617f414188d08cc70b0c18d8bdf12d5174648d85350b7a22e4267859306362f7c2e845358cc6164c29a89168cc7198c29cc3370a71198e481891b0c1201b40b484fb11e21e5437a8fc9063a1e74769891c8197172c309862b08d62e2c331866b01951a362c98bdf1fe6235434685fc91ab164c7f98bdf12de16fc46a868d8c561a3229ac50b0a691ae635c84d8930b13ec283896a9307140448c496d8a0e14044b649819302260c208840f167d260e6258415168526065a28c55082631324bfcee11239164e2c9833112fe188c6fd45d3836e174a4bfc593066214e63ce85a68a630a8429842398a7208e2298c6bd0ba614c24bbc1b701a91c9e7ca84ae80330064393495d80322b12483c019193d0fe600c83f891bf0064646447b803211ea46bc01917e9234e00c8be6919f0064588487180322c0a3b8c0190ee1210e00c89d48a47006429141278032049a166c0190599062600c81888473006411c483580323e92006c019001920b600c8976877700641dd482580323d4240fc0191c09204600c8a729003006478945d38032174a333c0190ccd1fe600c8b3a8fe700647b9432f80320cba3f5c01911bd1f9600c8bae8f8700643e147d7803235423bcc0191cc51d7600c8d988e9f00646a646f3803237ca372c01919291af600c8cbe81ab006406a4035803200d2238c01908e11a362e5822f0196198a314c11110bd0a0e2e58403040e2fec0ea85fb050637ea2fec5bd119d164e3fb859284e309c473c45e58a060e043a785e30bca1cdc42145f1897e17f22c9c9151206164c314838f0d1a246c2cc89170de61af4447846100da17c448e46bd92ba1af467a88708be3153c152862103f61df479685f08c5b0a7473b4629922a1a34481875d0fae18b446b87eb0b7a18a477589848c531184315806d0b9618a2316c9a50d1a01b43168981130a23444bf85bd0ef21e143f285b88c5b1a343fc862d0b7a1fcc469462d923e118403686750f0e332c63486e500da1e5c3ac85cb161a207c331862d12bd1b9603689891e421b923fcc9870fe705a458485170c56))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c04d8bcf0b0e0b9c41881868b0f1e7c415829d020e2abc07387c31cea161c7d748a98b8217ac79c48878222061a0f9c0171252175400b889911f63e9c00b81f3053a2b1c486481f82aa31743f145d5802e221c40f889f1776055449788c911ba18242838c991c7e17547728956903f221c454881f0da21e143af864111aa2244360876506e63bfc5a148d58da21e143208ad4903f22ec2dd881e915322a4443c01712a6005c46186170c82221c77b87e286a30d445d247b589761ed2454c7f11d9a1b5a443c5bf1251207e36b850711751fc62de85bb11751d4618e8ed10ee9111e22388868e9b025404c84ec8e43037464846a78b821d322edc7d31eee262420f447b88d611ea122c50f168e09122e3c5530b6e2e447c8448b89161f54094446584561bca231c6a7157e2aca20fc3a7072a207a15dc2e70b8d09c61a589ac81e311ac7128f8501e109163e387af08d603c6096896e802f005c3e98f770aa603c41ca88d483d3184440d40f181e207a47bb80170c6a09146eb85a110ee2b941738fe6848b03c40f486350fa6168443b81db835609c2078c5a1048a16547bb8cb71e36154c00b861102160e3c0ed882101e109c60d882ba83b73ddc78d81e90aa6005c28a81db0bba22b42d884df0e49076e00b838f0aa63ddc78d810b04e232dc6ba832b01e303c402781da84e3091413842bf98623372138c5951eee005c1738f811e36154c308810b071e076c138882083b722b445081da84e307a428a80170aa61844155881a83d33ddc00b8271002e09140f442bb8312177a138c553074e1f4c1ca88d083d318442a98f770b423d7c65b81e9134e22b45368f6283d3208439281af1fe1076e454897d1599070e19587251d5232b2080c2a505f9005e0f4801711ea070c00b859503d23d7c10586351126040414e879f179e1684557887d036a0bba080c1e9002e248c7668635117a16fc36b893b1ebe3ddc2d0810110f9070e2ca81e9002e3d7c1058f7707ca196c44989371246176c45e40178b2a005c47e861911e607a44b08f5f1eee16841b983e511e222d425d85bf0c6e390c3c289010e42040420f845511f1005e0f486350c3609c431c87850f161e0c3c687310ed21d644b5899d0dda3b342ca8f5f04163ddc2a985a106e632dc1f2848b090e1f544be88ab166617ac2f7846308ca07ec79c82bf0b8216c47c887f9043e00dc02780170282050c1778ab8802f1bb415d8fb50d5e1d443d08bf111761fc400b81db03852fc62df8521118125ae30d82710c721e1439881e91d9a3ddc2d0837307ca22ac25d848b022225aa599c8c50b7e24aa4b5c96b0b7e06d4430496b836a3962455c96b122509c60f48ecd0c3622ac4ce86370f0a1cc47bb837304e1267631a85a110f922ae0f48ecd0b2a3d7c1058f770b4204041f2865b133a1b5c455889e933b12ec4b6c6d7124122ae49788c912ae176e04e81fb16650f963c7879e8203154c2e583e51cee16c414e8f6d06de040419885da907b34e47a280890ba51c5e25d848683d316840f4443381da09820f4c1e9048b1e7c3c78f7683d310cc12281e887cb172c7c84245848a1654308883d0c323be43048ec50fc61e143c3806d098222aa0f4c245086625b4219824503d21844304863d0f0a1e2c3c387171156267422a83e4933b3be430486791c86241467d892e91573be4493867919d2242c49e83398a162082122c433048a0ce42df899c87cb3ddc5d98bf2848b18f43c5871703d210cc7bb8bb3015a0dcc12288b9118222ec22a83e4848b16542df892b11e607ec5f8824516650ce645c84c1118107a62198595067222ac44b897d111e130436b81e9113e223467dc33117152aae34488908867168421986110a1e371a219c1b50c6a0bbc79a8f870bbe1b3c2e084330a2e2abc55545d3835e174a5d2c5df1ae62b860db8188959b1b5c42888a38c8a228a4cec9270982244a41ec91d09822522113c319045e089a350c6a115c1073641e8055039925b6036896d10a125f644885bf110522c60d681b3031121fe2838ece81e33c6c078487990fe25f425f88788dbb12ec3ea44478b7616f444241f386461b443c186ed0f0a1bdc3cd8ddd088e185c33e82a51fd20aec10f81f318761b742df899c915b3db45d24887910e16fc456426d832609b2457cf911c3608d40698852897312e445845858b0a3522444c8af013a222255fc6a7157e08445664cf987fa0352676c50709f62662673c1dd18690e961d2857699a303440bc4cbf8c16358a166c035059a03ec25641ef807a07ba5b1c9fb16c5176e2058fd70bb5327e2a68e0691d306242d948dd91ba23a264ac0350812148a19ecbe1067931762f18c348aff153c2bf49a198ba269a474c9a10b7e23a219ec3590679323628b85c119a10c4e3008bfa83430c340d0831298d30ecc6cb85b0937f08f40a189be98bb00bc1fb4c5b876630cc620c033188112063618e371cf21d8c240420f8aba083c5694c418aba269a61fc6411e4d2e7e2a78c3495bb2e7c56e4c358c163aea619c3cd154a0ecc06981d4934f269c2d840f18ff2269c0784c158062142c20483f68cd3162c2d945db8bb619a21ffc3ff0a1a031401a4ad3880216da567c4071bb52b0e60a84ac957b2af45614acb95a62b2c1f083e3187d2b2e56783dd15952b4e5698ad09863068c2584c2f8a5e) (q (ReplayFast.packedGroup 6 0x23a40c4823119f216c23dac50510c5009e80b80268f4711d401a47919b5e144c5a3477f931639cc2ef4775981a2f8a3b9c1891cf91bae80185b70bb20db2315c0ef12b90efe20183be8803100401a455d88020e2c2ae8f2a8b27158c3b844c5971212fc26289328ac700cc74a453183ce07ca148c403052114a62de8ce689eb05a43c84255863614a2128c775191a1e8a0e0c16909e90316201850d018a11cc41f8d771c2e068c21680a31022062457b416f8cfe14442018529197a10b402a80a304aa09442ef85430a4605bc0c441bd8c862512044c1c10c2602240de8513195114a62868403019a17dc2fa84e91bde2fec0d18a7303110706044831b037a07043e5829d0c5a315471c890112760fec4a684b70c721e142948911045e303c3f4829b014a16bc296c5cd0bbd14a637b860b0cf20a942c98945019a17dc2fa8fbf00f6059410f82fc87f71f2c2238e7c86773c1c29443398c6a15842d34089837a158c04483390c560cea19cc1c1129a38e446483390a0216f43f14089837a3c1404481c10a5a14c446485bd06723c143f18c6507f6139c2e483731e16255a2b1c1c10ac61bac4ea8cfb129a24ec25b863d0f0a1dcc46486470ec91dce4a684b7126d1bae2b18317037a179663a85f50cfe1444779854b1ae623722b1c1c10ac602244ea85e50c361bac3a8c5cb0a6a08e2375c94d1222232449d84b71001179645a8b3711de23e42de86450bc9158e0da81bd1c42158a298ce77035e0d2c298456398be14b43b987e30b7a216445e8cd3117d14a630587730ed5134e18d8c771c750fee0d7867f0a2214d42ef899f07f61af2259cbfd0d4e134a197c403016612cc3008528862708bc6fe8c6105360cba0e0c3130b9239f41898559037a17245fd859b03821b443c287310c823c1c3b288b9116a22fc31387b5117a3c1445b4313838206f436887850c82182c189831b17be1d442b189a50ed5158e18981c1037a0c6c3a88bdf053a1b443c18c6f0f161da43bf88bb0dd61adc2b189328dd72cec4b08b028ac71b443c28731053a1e0c637878b0ed21adc3ea8949112e158c37548bb8ac2250444a854f0cfa3ce448485c1045e314437a477f91f21adc47b4751819a17dc2fa87f08627070436887850c8206f430583130ed61b443c2875f1e0e275423687f11e0a327c27343138b7a0704368878d0eb21e2c3b481bd116a230446288830ea2153c79c8f050b8222f425b83131c6a22fa189c3130a1a1b443c286f71f7e1fc40b285f50efe208445b41c1837a0704363c67f0a220a745d241c1837a14440e085c918763f9429a85df07fa35cc3eb41c1837a190436887850c161b1c3b5875f0ac213ec0e08511080620a4073899e904b11b43f8cbfb1c2e17044c947b58da21e1437b8b2b1fd2170434f46c7837a19fc36385c91fca177c1fe81af0d791b1e0de85bd0c6a22d43a88f050d8d1d4646288830cfa22da363c511104206d472c82ef023a27aa0dec5610379189e1be86dc888f06bc57041bd904a06f477c88f30c3607cc0ec81550c721e143b288bb088e17462e48e7c888f20940de8ef903e607640aa88f30c3618e43c2876511761e0c637878b0ed20a742238e77125d111e14e89270ba212dc22345d1853a24ac47988910d8e19f42e089050ea21742223c6b712460b0c49241bd8c4e06f441281f3088e1e142cd88d512263b343da89228c4f06f446144478da224bc22381e6837b2094479861b0fe225ac4958c3b037a111c10f8905125e189c31c496b9d8a1fc43c587691122258673e85c10d8d230e0f981d91dc2230c40f48d591aa079a412c5070b7607cc0ec881e8a5b26cc2968e388bc70fc458245e1824a12b218fc55910490b5630482d50bc6178418f49379c862efc5c743398c26190c32289450672244234ec69d1e9123f662188588cc737441d9866291bb14ac4bb48c38a0e24aa181c7d30605221e2368c148fd31574569406b88de01aa3e1c46b130d0a0e32282828d7313ec35c45d5853a2c2219dc321067501a6028806889fb12dc27e45d39c4a11ac62243f99cb216f441841f383e6172c73e83f8888f1f2c2e98e7c87f307cc1c781f3002e17541988ef907f2111c44687e911150fe62ea81f31df20fe419887f10f86077440f47c3916a186c3f1881f0c8a077445b43f983e60e3c3e181f30662005c4cd88c3125223ec48685bf0fd10cc631a8331062218ac11c83f9107b06c417747c383e627d42eac83d03e5161e4e98a4d042e289217fc0b318c2102a0f9c1f3002e254c49785bb0baa18242838887129a0bfc43784c50c7a1e1433c87c312210bfe17f893b0a0e16ec46e85871221237630486450cf217943f18785098238e444085fd1241221e0f985d5125e005c4a981b510de17c446a893a8f8717542c3c29d158d07ce2ea858703e51ade7688bfc8b0f221c35b8ef90f3e0b0c5e787c31e1a224449389250b0e1464173874b10c1221e3e186b71df21b443c286bb1e1a2244491879f01362f3c2c382e7110e21823e1c6b71df21b443c286f7053a20ac563821f1e1a1f0a35bc8d50f3e026c0da8ecd0da21e1435d86171e1a248c430811119a6061435b89248f8723cc7f4890483e717540f980170f8623544a388990f3e0b0c5e7893f0b0e1464173874b10d123563098ba68f87005c49489350a06226436887850d76) (ReplayFast.packedGroup 6 0x229c06b808b093e2ec403081930171127e0458c27185610e445380d70186030405d80eb164a2ae460c805f00720c2461283671162290c0088bd3183e127c82f8078893f040c55c80391832229c61380d701762abc24f882f0d061a2c347872f115e1bf224fc103145e05047b38633093e30a43b8814916f122c64538c2701ae1ca422b88af96ee1054616883780c63082184cab90072017c60c808b184e10e445380d7018210443908457163608dc11d8729155e305c52180111cba2f4c1848c1e81731d6c05c8729099e115c2068411106d229e6138c2907c622260758ab8906f3204612483380c6308a400c4a318451fb674087a184761c2e2d68c168dfb027c11d8e69182d18a631489148d43050c35046a782e63252203c5530a1a100c239830313410eae28c8ea10d4e30fa0d9c4a9096211dc6c141ad879e15dc07b85550b1100b661c8c47042a2baa00dcee3080e12ac0f989a5005a1bf41d581ad0006006c5cc8ba1082a244a00dc5dd0a963b8c25581f3080e1b3c00d88b10d39006e3288097003602643e68d86835b3b8c25581f30d9e04745f181ad036600a40c443ab9dc612ac0f984070d9e17ea016cee30956101c0f98b070d9e111c00d802d0756162407b46fd880e1fb43678407122a22c431445fb8aea0ea2255c4ab102a111a255c407203e12ac751863f096211dc2d5c2e91b0512ae2c4863f0c4a00c423a84ad02ae0664167813e88871774130440788863b8c20381f30b4a205445844439dc6152c20385cd0ca2110c2ee826111aa0a140d786f28887152c2848ee30d9e101c22184ab190217741dc85a1023a07cc29f85a507d6280426a8003172a2d9c5b28b7116e629f45b78b6b0116222441b88db0692037c4be828f16d2004439444ab8b9a168408e81f30ca216941f78a0101d62f3c67f85dd003a00841308b39081613545ac8b9516e62dbc268899888873b8c2a5850917221e3c367811d080e07cc1e786510a7e17742d082610b4a22bc0318a0109aa2db45b28b7116e629f45b7844301be1c2c7cb44078b422cf4223432b89ca3eca194c9bf061b20045b142f1803e3f720e1c1b112b901c63928833046201c42d681c30c56177a0e1c0710e4a0344224844b080e12aa038c317106608cc1558fe5061a406c0f481e70e4a0cac17482f1056e070c2fa85fb0b5601c432982e505ce3aa42678ff3019a137408e81f309aa28045b48b7516e60ca437e87a083870c5c41982ab203607a40f3823113f21c9417485b10b9a070c0b88ff301aa06c4379811d105207cc26a8a0113ca206a0e1c317106608cc1558fe5061a070a0f4c2ab0e4a18442a9819703d226a40bb48a5977e254a41ec82919261262113c553045e3ddc113807b03991db641e81068df30c8c30a4313862e08bc14e882b181e1bd4606856300a6072c1588cb50a4631841898b348dc7363c5ce444d94de29d41088a70848f1074125824713e910760bd809906de102c2a980d301860344474844d1506107472e444d82f60dbc7d9840b01a216842ca83b3089a1074255cea918da38aa226c36f0816030c0bd85530132034447480d3046a0ab440e8f5e883b0c5c672417b971616842ca83b302f607642ba84ab083a337c20580c3089a35942e986e30eda22e2371c44d07661db44c286f90dc622944ad89711cce25d2371c5bf12d910762cf8107107a1072125c5dd04963e42255c17b0b2a16841d9859f0dc620f42cf85750b422c1c25546e382f615d42cf85a10b2a0ecc6b2841d19be102c22684ab0ba70d4c2ef44ab8eda247a20ec5d5048f0a742d685de82f73ddc42980c31bda1e7c7bb8b8b0b3e168442980c3190a171c10f80170b2a05ec45182471ebd020617788a711120202123cfd70766091c24785d2848f214c1b08fd706e611ac06183b307e22f542558ec3051a3e4c67688cb119a02742df841d0dc6091a466cab512e5232e47088ed1196238c17c88cc82f73ddc2d08fd702f616541d983171d360c3a0bdc5a10b2a0ecc754817b1eee3f5c258417b8ae62a0c54a803102ee05ec05f8ec906322a6411785dd04b92a5620582ff19a12a0e66f8df11dea102a53bc1e303c200d2539c7f3027d27ee3038c97021220d24fac31b11a926960738ec8933b16542d083b29337099c1088e409327181c2b98c0c915f0fb47c0483f907e223a451c8a3115d22ce70e8603016512e625c88b28943128424d8c96930f25f47a18b5289671e143c1874318de12ca06dc0db175125f621a840f18e116361e8858c83bf1a9467e8443155a077a4b7c1491746051c5a8425f8456097a4b5cb93150605240a28a9484b73f14608825a92c3007460144339b0a10cc043447188e2125249bc2871f7a331a040cb4114ee0f645a2404b8102213c0254905863a041a479c6f304c10c3673a8f57061923be18d834b11a9155e2ab81e10aed2356562895e919f1bfc21545e98c6617a2461c6111b8d22ee72e88e8914716ac2d68ac89097154c40d41c58aa62fea085c1c5021519a62ac8c7b0cd11dfe0e2877e8fdf182c3f7483f83ba22e22adc46b0ab6233a408c64111451206305837d0901200600189fb04822e1a39bcf3b10b117a61578f78880b04b442541d581aa062476181d4878310141c683c08bcf0df449143ad9b460eb424a456d8c8230d2240c4810bce17a439b856c8fd3))) (q (ReplayFast.packedGroup 6 0x309426485411856067419581b917a6053c6c48bb0804f215c0218415004d036e6d783cf184e11f4008801507d60f9c55c8c211dfe00fc8038c8104ea1a0c61289810e0a0d6c1c240b99b122f4a020c3db06ba10f45eb882e8023309c00881411b0a00440208b7919c6014413f8ab90172050400a80db0332322c26981b88083010455c40b9802228bc05c804116f102e613f8ce3084e32a2008c0110172036e5cd8ab8802300446108141002a213a05dc411190502e65978199028202e46c58b791ece01ba05ccb2f01722de42f48cc11b0201ba05cc0111842027e02c8cb080cb2cf42c940118282005400883cf07be021c55c4011965e10541b98065013e00441a580b880230d2c60f80611572017c20a80dd08b21ca405d81af00c2037404586bd01b630b413b875b002206440c68c2b17622f4c2938ea881b7199c00d40bb82822ae43878199173502e660f8095012e02641888bd3182e10ac17a8826813f019455c8c19165e027c20a86910e3a1cb43c08979047630b460b85ad163e309204fcab9028232844068aaf00822de402b811916f203ec5cd4065965e050400a808707d630a454b8c2280c310ec21c8c2d0cce30aa00ac0c3017e030437980ef165e306400a8b7900ca0184037c17f17a501960378691017e030406186f3165e03ac55c803900ca309c06b836b1992027c6108c25081a214a037c01516f202fc06080c30de62cbc0758ab9114e32844178041829230a200ac0bf0182030c3798b2f01d62ae401c8065008230ac00a85ff0c0a229c61380bb145e03fc1408bd3031e01bc05c81c90ee20d5c0f581e50ac215d411b8c21082a0dac3498386817302fc06080c30de62cbc04580eb157200e40778c19184e01046158439114e2abc5f6880d15820904341826b04ca1a3c6168c17199216b4612406f81de306405f80c101861bcc59780eb1572229c613805700b22abc5f68c21101a0904692836a80cb010400a8605184e01945e984eb0ca214340738b2f02fe2de407580ef183201bc02b8059155e2fb41308c2104821054442406f802a01945e980e7165e05fc5bc80ff00822f040904065817220dc00a8109017e05d41858c17011e0c1c60f826f008230ac0ca828d047622246138041185610e400a86030bfe181445380d7145e01bc02f803920622b7c32e8aaf184a10544fd8c2080c3005430185ff0c0a030451782370476036a020cc270082308403280eb1572401c3408cfd0d4a1c0442b8c2309462ec40308d89183e2f4c8098b7901d30a0426784e516a63092032c0eb008230846138ab901d2308c06180bf01821bcc597841500c903a62518b9a8083309c020843b086e20cc61640db83a6305a020cc29008200540758ab901b62e6c0a482d319de2de206dc0411572018600a88a7018602fc06086f3165e20bc34086a500c22ec46c4830717a5018600a82d3020a06c46dc4041802a180c2ff8605114e309c06180c1017628bc60f80e7165e03ac3bc8ab9183209a46148061031a06445e98bb10946308c06d882f0d0233f46758f9706ae309419589fb081a010206dc14102923d9c5bc82ab1b9d018655c80390116005445380d71a7e2abc0e48e48802b02e40758ab91852005461380611842036c5cd8a971001036e0308c2101b602ec061801501821de460c80eb157230a44538c27105e3a04340868b04761c043978c171a7a30b42d6887b1849018606d80bb018600540608779183203ac55c88a701d2018474041bb886a3092074c0db0176030c00a80c10ef203ac55c8c29184e28bc5cd814916f203ec25284a3093a0d8c3b880411845036e05d80c3002a03043bc8c1901d62ae4045805f0a2e229c61380d7145a10342088417083210546128c2106c23f5c1958bd301b630b421d826b01d220bc34087190eb617142e1818d08d103a60758ab9185202ec5178141173605245bc805901d203ec1ac40db881a00546138411184a1054610836106562f4c7eb84e109b602ec06180c10ef230640758ab9114e28bc2d685a9182e099411d80db044a1b6436a8ca116ba20bc55781411736374c074c0bf0176016407d8a7281b728bc17a8345183d019661380d70b1a1cb468a8856808330645f680e91a4a010200acc27185600542a08c2880c308dc120823b17da305c02d8bc6802b309c6158439114e018461180e7165e03ac0778ab9183200e400a8c2508220c24390828f163500560758ab901de30640f78c270872229c06b801508ae1cac34787a10f0100560778c1901d62ae40458065184e10e445380d7018602fc05d8a2f081a10542d685a91842305c1b0885304ca005436c8d0b0db6328434b8849105e03a40c78bb10282016c5e9810314e5005611d826500ca088c72281bb002a2fb441a8a7901b6063c0c98bd302062ec20f7cc2d106e022c0328c270872229c06b80c3017e28bc146826b16ee1cb4395872919421a3c3ad8011148603ac0748193183e2f4c55c8309176200e44178c2502061bf40a0840d082a04fc61082d91ff6325c41a40e995722abc0f78bec80c330ac03080e9184a20dc13582650e1630b2074cc27087203a4395871b093e20de0778c18893f309c134826b04ca307c6168c17106e2d4c26784d100ba2f4a074c8a7184e035c22b8411165e03a481d8c1880c3018405cc0e7165d01866138c2b0872) (q (ReplayFast.packedGroup 6 0x346c5d8400f8026002c597800f084a28bc654400f80022de40058b2f0026108c6108c27001e2f4c07a8015014e00045bc8c290022012455c90070d061a8c089401380162cbc00a80ab002630840058b2f0022005411b80410092014c55c8bed024e098c1158c17037e088c36c8ca1200e309a020c00b165e005405440138016004c597400f80162cbc04c8015001e30ac22584e5034603543d88179005e007408480a71bfa08a418c86e504fa1ecc37a400f80162cbc6138027009230a42a08439013200045bc8011002a2f3c20684231842011424283dd001e115c3968d150d521c1c39d8f9d100e0e141c484cd18462ec41ab80890892376425387eb0349003e6138c2900162cbc1f88027179e108c61083dd00022de4022840d0cee150421c8165002202c405780e31832010412682531762305c5f681bf04da119c35c400b80022de4037800b004e30ac2728ab91852010c61183db033a112c06c8c2718da3e54652800f1761010e00580271856067400a8127089602641b3804317a613940bb8179003a08c42d74043800205fc5bc400b8086012c224809b00022de400a8c2702fe2f4c0cb804112ba2ec40058c2b108a13946448c9d0a7a0cfc5a5400b81ba10e4005404b802a2842021cc291846309c1eb8c23185200045bc8011184e03740bf8bd300822ec4007804b18561504021404b89ca112c2718ca4801f10dc0088015145e14fc0218c2b09ca049c2a48b4b04c6003c0c886530602307a021c43703be352a020c1971f2a323c0818ff10a95009e614800116f22ae401d8011161e309a009c0150e81002e045800116f2004400a80f3032633cc131895c8013401c69d897c8003002400080131aa6002c5d880fb00123084614811b15720f84013401380162ec40048c211852000429f80110d0e1cf46a9811b15720f84265800900162ec400080131846354c25180fb17c63b8c0f9400b984e027c55c800b01fa2f4c0048c2100223684803400b80123084614801500160f3c1f0804a8017002c5e98c29000214fc00880151b121abc355873f0d0e132423e8083004f0044020400b801230840058c2b05023bfc08e815b1572309c21c80428017002400081a30f62138c0058c251c76133c08e80091842000429f815b184e261c55c40138002004c0048d528027009c597806100262ec2030c125076a00246108001002212c4292852f00162f4c0778c26804f309c614800918420f4c000853f086e036c06e86cb08ad00266138009184630a4008801507ae009c3968ca100d630940308b2f105e020e6868ab880c3108c13a40278012308c030808318520f5c21b8059000214fc008809f157203840138457165e103441783b10d0e1cf42ba81f30995027e00a8d0c810730a41eb843706c23ab4612806b0e5a020c0ad8ab88107000429f80e1004e03fc22b406b98520f5c4eb4061984630a41eb8437000214fc00a806106c201ac6128ded165e037405d4061891a11f46118c2907ae10dc000853f0022132439c873b19fa1cb47cb8c25188a14942258fb3141e103459780dd08ad00260048ab907d231f2004cc2700122cbc01c8c29000214fc0088061081a10446128c81195610e42928c2a80c3004461483e3105e1a2c39780d9000214fc22b843b086a30b461280990fda018460c40099852004400a8275084610346138c25086a020c55c80e107c6009c396872b19421c6c00480768107016400a83e90105009e613801504ea30a4000853f01c20f8c0134043800214fc00880e8804f103421181bb08ad004e07d8d56800302e46108c27013e009c0098bb1000210dc1f38c228027016464540018172308402c80270026308c000818b008503fe2088b2e802702e461083e7013d00066148c27013e0f3c008800100261a0468e8be71571004e67e86a5076e004c095400980120fd2074d0070d161cbc06d8c708173309c05c8c2b087230a42a08011002a03a45d880ff03262f4c1408197099e06e428f815b0e922ae4650900681ff309c0748bb1013e00446c480ef0d56308c343900707d62ae2074c015029e06640dc40b99a3a005404f837301fe2ec461380111572401c34086a50e0203a405c40ff80fe2952077cbab10ad036e00a840d082a09d4597409f804e18fc43e8c2880972f6c55c40439c9a2f4a020c82f1aae2cba013cc271852009c02589190082308c04f835f091e123461380db15720384614802700862ec40258011002a28bc2a08c2b089e06747aa8ca301de2f4c6c486ab0d0e20bc7ef8b2f17da024c2508a81037103be02c809501fa1f94091409f81b62ae46138043176200446108eff200e1a04352809e81b7009c00a8bda809700541ee83e318422ae402c80828087009c6148c27002a010c1ee83e318422ae4246848f02a2012a021cc29184e010461180270022128c6158541029e21d2020cc29184e005402180410a8230ac0ce814f0371010e0218c27004e2ec406d8c7d1571036e008866d0d56027e6c4828117a5010e6148c2707ae10dc1da8027002200545f08043176212c429b853301aa098c63e8ab901c21a645f7819117a6307c19681228087027c77f40419852309c1eb802708fa004443a84c902a21cf43368ab8804f036c6118daf079e30a4613847d0022005413a8b2f004e30841c683ed157219b402086ab0e7a) (ReplayFast.packedGroup 6 0x20142bc86190a9e02ec32385bd0b7618e446089270f0a0c6c12a875f0e622f7c49e856b12663d9426281d908c20b9c415877b0c6604e473a82a305c102ee411894a80d7154c7a9836f0816034c06180d1117501260358226808b388c00b4043808a0052013c861008621a400a802710da16642d2886b01de217a021c861001a219c2cf886d0b421d5c42f401590de012443180d9008621a4006886701fe03f442f801510da185c31b855300c2219405d81c4802b0054021c86301fe217c07e804306fa009c436860f0a22388443288550faa1cd4329876306361b0442c40d9809221bc43080e90b3e03d406c886a81d30124431886110da009c434800d10ce03fc42f845518d61e343ac85468093012443080ff01d10126437811310da03fc02440e9881a03a4433800d0a1e21a4013874510d903a643780fd10be103407488690206167c436410390be185c708897a8093009c434885f020600344338617074218dc024878d10ca036e3ac8e34817717044368103004e21a4006886708e617244358ccb0f9e1e3428b87591c2e25ec4304043804e21b406d886701fa03fc42f8641008613cc286851310ca218c28c837d09163cdc42a87330e6a05940b483f10ec6217445988fc8087153c013886d0c1e194c18d88590b7a02ec29c856706e6010a07ec0ff10be040c436859f10d2042435680fd0227144c1b2410981fe217c081886d0c1e1eec084851106a2194a084c0ff10be040c436859910d6167c43080d90a1e1d12081c027098221a4006886681ff16944368027175d03f643380e990c213fc2b0864101d203d643480270b3221b206cc869004e21b42d2885f10c6140c5da40278c6a03d401380d910dd03d604480e1071e21bc42e86451cfa1b443c18c6f0f0a1eec2e0844710ce1fbc5fe886104aa2192024c42f08da2e340248fbe81df16ec3e487610c1633a43fb886481d31b14435402790da1b443c2875f10b203a4013886a81d321642b080890da21e14038885d0d1a156431880e910c213e4281886303da07ca074c7b5104a13ec43240e180e2022206dc59910d503661c78088817714043da84fb10ce199443240b98aaa15da006c7d3001a111c2ef400d801a1444461406f8a0e16fc33a400d801a3dac2a9800d1ede01bc2848e03159e18aa037c00d00de154c05c8c610696107205cc5530816214c1b7824b0aed003605c85531f5e3fec03781b70b2a16841d985531f5e1f4c2ef85cf0b5a00344ae81271ad237a418a40b980de0c5c30880bb1c3501be2a980b90aee01bc7c88e5f0bbd01be2d085950c2201bc62d831b0177194c2a4801a80df154c05c85cd0b4216540378663131215dc05d85ad08160dbc47782468177154c2bb87d31ea60dc453b406f8aa602e42bb80bb0a1229b40378df08177154c77981af0f7e1f4c1a0817b15c2386a05cc5530fa63bcc05c86cf1542237205cc5530aea02e477985c7002e16542d08c690f7e167c3e986111ebe228c18d8bd1017614bc295874f01aa098402a8ecb01b20d043b640d99e52241c1628ab5123d02ee05c85c70aea3d7c451829d0aea005c25585de8173168438f8e03196e3602055c3a1072e169a050c30301560282059c73710d1028628684031d06150c0ff82070b6e16d435381710c02062427480a1107902ae201850d0156194c1828d76815702ac41440af84422892055c5f71bde05cc055850d0c1e025c4cf80a11fca08cc05780348157143418c80ab08062c3414e80b304c2096405180190bbd02ce201850d0632194c74580ab0166093c41440b3853a17e418c87d104ba32bc05186e50bbd02c62488404815f1e942d340ab8a1a1d34197409f8ab21a7a04dc11111e9020e580801680df1844654406b8aa602cc0f081e30566102401a406188c212ca025c6131aa61ebc2358daf07220c7c122404980a23aca022ce770bba011442d80490b32331c4358855126e07ec1a380008093011442d886d011221a42ca885518220bbc43581fb000101162ee884c8087371443140418a3a36b2013cc4310a900562cf886880271444755401183fa10ca007c51103e5002e54e8bc5042a2f22004c029005e19aa000c0130022009c55c8009079e00045bc803b184e038403b868b0e5e002c7dc8c248013009c55c80091842003c1f08c28801f0024610800b184a003c2078c26801f004400080091c522de46108c29090a21cc013816302663da40058c25001e30ac21f835b157200ec1c287030e020fcc16b84cf02ee2f4a007c0091842009c55c800f00022de400884a30936058c6148495090a0f844394009984e002c612800f00c630b42208027157230a41f18015185615040044015804e01040078001002a067425181630371010629f80271572309c0058c25001e018c616844100022de401d8011195630a2013c00f0096003c1f5800116f230840058c25184e103c614848507ba009c4678968804f00047144009801630940008b79002200ec070800900ee3084345872f08ae1034208878f165d003e611800b184a004c0138f97001e309a013c00b184a0d7421e8dbf0e19004e613840d00163094208840f165e1e3c610400f87ae30a2005c00b165e009c024800f185630a40008b79002200540548423184e30841ee8541090a13240008b790e721a944038012804f003c0138c2a8027)))) (q (q (ReplayFast.packedGroup 6 0xc5c017801d00620d2458b4085821e03046c1802f003a00c423b80cf046a021472c862901a622841e6860708c6154c1ed83d31062302c55840bf814e18fc17682e9018602fa067c477006200740c98e2881873d9c0218d83003a0214450814902a205fc22640c18c0a041415a81a51e8d02fe08786250c7e0bb405f8e59165a08f40a28042817f11ac71484af163a12b2053c10f0c7e0bb41748c6717fe082c5fb820d1822007c01780330182033c0698085010e04fc0898be91cb20ca402140218c7e0bb41748021126e319c5ff820b050e2fdc1068c11003e00bc1788bdd0182033c042813f010e044c186804312d622d445b83231191021e6bf80a68043189431f82ed05d2183c0618021010e06b40b98f47095e041405f417388ee0ba431f8d830c7e0bb430784b101ce05ca0d6c2e90c7e0bb431280b11e6a06b2043c63f06a6021a0c5c29d03cd021e174863f05da189479a860f010e189431f82ed05d2183c0d98173869e31fa05fc9931e8d021e0588171017e021c09f8477020a264a043c171000612bc302846b010e010c0b98215150a2a1c5468a971515021e2ba8da68043189431f82ed05d205ec043802082f704b408e83cd1eaa11ac561402182f60ba431f8021035e00c40c541af8b5618fa010c2ed0042360c01780311be205c41a68347162e30ca010c01d00420696666813e82f705ec71480c30c7e0bb4174860f034a0d241a9896b02e205cc10a8a8d14f60ae40d78053108e269412b85110d5906be1d98a89150a000c209842b15160f744ad41a58c7e0bb4021417b8c4a18fc17682e90c1e370c1af80c901a2113c0bd81a5027e12b42358ae9035b0d4c0b841a588ee12b40828afd181505ee17880590599030e312863f05da183c06181ad06be06940bd8fd8834b18fc1768f8105d206920d6c63f05da3e0431282e90162069653f8b830086051c5a883531b0605c42ba8c0a8187189431f82ed05d2030c02181a5016302c408e41a58c4a18fc17682e90c1e2dec5c18b8116fa2a5c001834f0366039c63f40c3834a021e043808501863c5a0d2c3b3008606941e68f5501a206b408e8d8b1f8106b65bd8a7f17062e045bf8b85028e15045a889871ece13445ad41a5806204b453f8b83028e360c5a84193892615c41d6418f88e61c447b04143828622820c6cd851b2609820c5c5891cf905ee07d8af11e9505de6068e4e82eb182c44c417382e62a4c568417396aa2a420a1c17112de050c0a28a8e82e333dc60e8217042a2d820a8c00b1546084454f414392de2a4a058c46b0cbd024e0498d57016209d2095c2a310390496088889282470dec2f3412195d62f0c0a18ba0822f045c08a88870fd60cf2024c7d30091002600e800882370c843a8411397ee096a085c46f078104263e58254820716fc43f40058bb2001207fc28b15dd03f66a987c281f313dc14440f59b8a21da077c03d19e2266a06cc9b112c501062ba8c630f3d00b605b80e9129603d40a08897002223e404482ef128e16544a481fb01dd0046074894b01b200444a38071008100462d080b71f5a02dc18d80f502820044074894b1232131c44b807315da02dc074894b12320c6c745802d002e1e7c21381ac805b02dc18d8e8b09e603a407a88971296036448c84c700e6252430c86370f16349c3c287310c220a7411b87ff100607642ba85731ade087410d81f903ea03f4499802d01ee3a6457180e3154a0b3c1bf837505262a6c37480f90ce103f6074894b016e0a7411b87ff10060b0c49e838f0b9e406c7d7894d12161e6c3d4832702d2147468780d712ba2aa206cc59501d2036207ac867016e0a7440281da81d303d42cc85a5016e0c6c0a082e901fa004407440fd97ee319c41540e9816e16642d28919112e01cc174894911f207ec07783490b3e03a44a6860f0636201455d865306460c4c48540ef820e0a1c00040b7816e252c2cf894701de2524460889718861d9c36984830b4a246467a804300e6086c0fd82e911f103d667a886681df02dc2cc894a816f02dc074c8050ea102de4a6864101de252430c88c1016e251c2de88230fc60dcc4ea8ef91e0e028427340b7816e18444a6864101de252430c8609118220142a98f77112e37c466f80f512163d4c33e83f111f218e43c287870e8603a40378649124e32f449e816909b237dc22f89330c661dc460240f5816e154c2d080ef1eee337c5cb810b112e24640ec89490c3207a447c81fb0c721e2c693806780ce086a077c595128e02242ca863501b102de1b988c1129a19043048553016e249c00b81d9016902de1b9894d0c2e18d41cc83a110fa101c7068f64816b02d42f180b681d318247d38cd50cf2249c49e882513a902ee31a80170b422d5c43e4041871e18d44a480bb0a9e03a448586450c32182440287ff1006253444087850f161cc43b480ef0b7a230418d825517be24f449984610c4e0ddc1c1877b054e0aa43378e7d0e1a17043d480410af903be31a80bb06e603a4485860919aa19e449e84e713a903a649385bb12960e3c7d3894c81b3252c2eb894d0da21e144a380e101b23f9407481e703e6100c19d40e99296038448588050b3603a449e82550586249c499887d0dc103a63048cd481b320142de85bb1182249c1c7859b063609544a6891917be24f436889330cf6189a05dc94b0c12) (q (ReplayFast.packedGroup 6 0x26da089c91b01a62362086c9af01a62392085c63d0c7218643688635131a166c4d541058cfe14447718c2f174904063098c971e7e331424a408b811634fa07ec08b0d2903c60458672800f21dc0038ad9140218a40f985fb189d02f605e85610c6a20fc074c5d10b4d02f608080e90ac202f403689210da21e1407e876501e23f940f9840309f6245a080c1410ac202f449089150d3a17c448986290c76245c0b78403014231041df40fd805222e2078c5bd12fd03a619c8561187617247ba81e68197190406540e58b5a10aa056c2cb162502764f889bb028e278a048c00d03cd023e496809d118d023630b851b1d6900260be8009057d022e04780e501fa022c07286d1102e175c046408f811603942ca808d9d8a203a045c785012202b404682c310121b7c045808f0fb216f43e08248811b202407887f501ca022437b86bb011a023c3f380e90a0a1a3417d82e7120a1f62078c0e101c902b63c280f102020e3c40480ad0d6a0412080c0e501fb022440440f18e8603f2056c0e506361f642de881701e21b5a048c1010f0a07a4056809101420122048c7850e86184441084f3001a00b404680910ff6135c28c85171e46205a056c3170e8602b40508bdf01f902b62a9861110420234045808f015a04341b7810b019e137c58c410b821a02b40858611104216b42ca899d0226348426f841c822702340458b210f8a2c9a086c0e50c6a02b42a9810b0b62369459185cf0b9a348418b85dd06aa070c177410b86620392080c78502020034082c78500221aec6fc40fd811a024407e41018dee023404787e102021f9a07ec7f51bee1fea078c4fb0ff503a6282808d01160614088804281cb004c40940d38b7a03940ee80d305aa0dcc0ec80d303e630dc59d88510c86191444a80a1111903962de881f01a714040164019853a177c00c85d48153184c43b8a58812f0ccc3114093853a2352015c31b0c26194c0158097073e0e346d7850b01a602a4049803481a7025c6d783e4815300bc04b839d073e07aa015c097073e0e7418d802a813334cc13040978b4238a404b80650f31025e14e831b1b5e38a413f826080cb019477f8e291b5e0c6c04b85a10fa2234c23d83c302163cac04c8297053e1d3c09b8127096102660328e291b5e3bfc04b85a106361f44469847b1e560f0c2ef85ad04ba02a44af40978066024e2af809280630c6c3098652805700ac0184065871a11ac3898daf0636184c3c780651c4a371c08a87cd04ba09840e3803480cb06c40d58daf0f1e0e341ce846b0e260c6c285848f012e312c032409783d6072c049c22d019d019618d825f039a2f3406a8179006a0f14099810d095d016614e89f480a3016400e8118806307ac625402980520ab415780510062019404c803506ce3fdc08c40658052180c15682af00a200c423585b7012e00d4032835f1fea0462032c03100520ab415786030b6e025c01a85b100a20aac319846b0c26354c1b883c901a604e47f7811717d6024c032833505ce0b6a032c63300c9024e06980290c0616dc04b8031055a0abc01a863300a20aac08b8fef1aa616c418d85cb0932024c22140d380520abc02880310231030604c84008063014402b803080a30c6c7f980c100520144301846b02d63204714839f1fca31a2060c05103ee0302067c5b315fe16da060c46b00a205ac01481f3018238a4319846b073e013c48f84af058a2ad2060c63308d63d3c66b405180520ab4157831b00a2312c01a80cf0ff203042ed82e90fbd033e01482ad06360144625847080a300a430189c900a103061c68e2880a300a415682af00a2107c0f5405180520ab42384029805220742a9855f1c523a740148e2908d618cc18d861318960144061839f06d101461748995103a154c2d34029805218cc40e8553063611ac309806518960da4018c0510f3d00a640e85530abe2654319831b027600740148633066e03f2014c2e51bd6270a00ec0c3018211dc018801d0052033c56b87090c26144c18f80f0819f1844060801d027618cc2a88fda818704ec31983e71f55030601780290062210c09d86331f560f9c4c48960816305c444e40a981ca0fba053c54f0a51026e1e28fab0f4612ba042c9eb0ca50086021862915222a32009c0130b4a18fc31282ed05d20084058859902f5008631f888f00420bb402182e9013602144498125097a2a3437180630ba50216447862518361f1c44880e908aa130c09080851b05026e31f888f05da010c7148893024a12f45cc837d0b3e2262010c63f05da3cd431f82ed0c4a0ba4445859d0b460fac44d817511320084310854f06920d3c6aa81b3095e145c22f860508e60c3c44a877d1119004e2cc801280433d9c37384b08027169431f82ed05d2008408780a7002607f4054809b017f15d402d849703cd02a6009810f00a602a42ba8563180d02a631f801305da07f4053810f05d2026e71483bd0c52026c0fd8abc802702fc14e8012810b041406740138182021400980be8137026c42d40138c7e0ba418d80e71b063e4c00e80130151030631f82ed010a3614053810f018502fe31f82ed010a3614053810f05d202fc06080c38286010a060c847003a360a05fc3530c7d021631f83530f3e029c087863f05da02140218f350285021631f82e91b06183c174863f05da189405380bf010a) (ReplayFast.packedGroup 6 0xea4594835f1b2a128c20689e115ae3bbc50489f10116021451240df9a6a00c2056ca6500620f64534408b8b1e009203ac0df00e9021612086a08077021401d89d2810b00ec03685df0be617dc518808501de29a4076806d0c1e00c475f83e7149a29ac52c8a6108720bbc056803f059228ec52e819504d2085404540ef807629a40428139057a04dc2f985f701de00c425481b1077503be03685df007617cc2fb80ed87be298403184a881b301b44f289e901de279a05ec06d149627141008a48810b17cc2fb84ac80d301b42c3403b8be617dc2f0806d00d200ec51880e3138901a65038069044227ba034c0fb0c2602147a68068810b054c52b406980da1934308864f0c1e184c7278f31144610c413081f309a900ee309803b137a08844dd814f023900ee1f1803b01b21cb465086c900d205045a7808502ba055c4f140858c9a193c4ff814f010901a61f1803100da17cc30985f7095a12a411080691482321c80880fb1c9e00fc06a8a1880d301b41f185df0c1e0bbc05682b700d202f44f4827913cd01a61f18031004a01a40e8403b80da0f8c2ef85f30c1e184c2fb8a4f141600ec52d84a905de088405682b7027627cc51e8e4f01de289a01dc3e30062166c52d814100da293c0a982e713e62c4401d8295147903662a084390c22184c22e845b079e0f8c1ee840d200901a601d8039007a279403489d8804b036401289c1042a284a012c2170049036603689c5142e084c51540d5842e3b02054c06d142e037c307905b00ee284c0a0814714320bbc16589f680d3057403440478152272c02389c0817b1844309815302ed02a601f803d143901fe0ad8c8680db01fc2fc806d0be602f2036c06d0bee163c317807f0c220b2c054818b143102a603f82cb01aa0504308860f01b20a7405484d5020a14c206cc59b00d9035603f80d50272010a06ac06d0b1e17dc317409386a60d2c16f407f86a601b42cd80310c220a740f3860f0c26286426a8089126a12ec52c406d812603b4036829d0c9a18442f9860f0c2617dc6eb85dd0b4e079c1f584af00fe321c0ac8d13086214c44aa84d514023ba205dc4d513c9024e14e806d012602ec03685f30bf202f61a9834b05b902ee307861103ce0bbc4e38a190002135410980891131024e308860f0b4e184414e81e701260bcc1508239053201b430781b50bba02ec4aa84d51426288c5148a2501b215ec2a08a1f144e0f143bc40bb8c220a7417982a1011214c405d85f503561fa205dc9650c721e0c3768611129e23ec44c89530df22432049c06d0bf20d2c78e406d84f60834104801f005e0d4c2fc8613190e047c1a58e1e8063004c05d891b123e022448f80bb123602f4049803100da0d0a018c4f300622752036c91f0176246c05e802d0176246c48f8609000a1e1c03686750b76024c14e891f017600143c18c6f0d6e169c2e4855912262fec48b4093923e02ec04988b8817b02f40da8042812700143c38785123618242de806d00de3f840498913122a245c05082908177247c06a80f3001a046c11b80050f0631bc3c287430e62154c304806d124200b44c18689122607a407f8f77008a02ec1b98915090e1f5422f8e27122d03fe006802d023624847a9890307e2100c0e0891681ab0354079c0071171035648f811b01aa23c430d800d0aa601b42ca888f0c722fd42df802d122a2484489891d00c219f448b80a11205035611b811b11e200342ca888f1242260c48e86d70cfa22ac7828902818b388406240cd8562114205fc4bb0215024e3218fa880bb32e42a24049804e0444491404192f624ba010c0e50bbd006644e81fb11fd001e0108019000e0c6c00686110ca600a428a4021853a177c010829b014616b43cf857508550086308831b0ca600643e58021053a177c3168007001a025c02081070aae0b9c5de860d1ad235b40dc88390279008614e852c803339f42cf80490c5a0064142800d000e0d2401040498c5a00642d68285000e041c02e819b11660d02010c2ef0f961db45de81ab01a9006614e89f506360a7412e86110ca610946d240078b42184418d80cd012639f401086110636194c161859f0032033414e87cb001a173417188d7023a001a010c61100320084160884a804339f4239862d00323484308831b01fe033401085ad09e100860d480490681006618d8611019a016400c82851cf9006618d8611019a016414e85df003214dc0cb85ad132d006614e800d05860c6c30880cd020e168402c85951cea167c3298237022a14cc26e80190de6035c3b681b101d6154c3cf80bf056e21dc08e881b058a008455e8add15962a6c13982930dd21aa442086cd01e62d7a010c11d0041045614e800d0636184406681070bbe167c23980590f9603543b680490b5a1c543ee40d59f263d6c06a40218042223a05cc3950171044e1d28016821b00143c286090ed61b5c0de410b898224ca002c10d11020434085863d0da2166c7f285590b9208fc089887902720454090818f1dc6001408b4121847e17242ac8ff51c260f2c08bc5df1de61de208ac47506ce3fd2089c61308d6143c3e387af063e156c096410d8f7e042e31e838f021600a408684c1016d04361c7810d0c7218643688113071e043436885971241044e2d08990821b042c014863d0c721864368810d0982044c2cd88eb01a6))) (q (q (ReplayFast.packedGroup 6 0xbf417b8167063a0c946ba82e7008604a42a38545029600f4001405f806e004c4a187fd00be0ab415787eb018215743ef405f804a24fc06988bf053a32a418d87fd0c6600143c587690236251430b805f0ab20d644a0813b092e0a7405185df0b8217342bf809703e20b9202fc0251352237c1168099084a148a02ac0250026250c29f8f070ffa00dc0388633000a1e14398811b128a19043c387891312001c2ca88bf00de24942d0820f00621304027893100aa1fac1b4845f0912121c094837305ce00ec55389b480ab01c40038031000a22543fe878d0d66007c456803b008604a45a4404f9312154c235851308f221c201ec43901ba03c201dc1ab0aa606c477981d48073170404f4037804a004c4a18089127e001c45f88f7007624c4006802d02362514320861b007a16847528553096e18dc3c587691a4e1e1439880311e0e22542ca8941176619f40fd8909062e208401b804f1eee07640f282190436014c12180391661013e1b98421090e22a42d8403d801a00b449884b71e0e001c45f811b128a00f4492403b801a3c1c0168007117e046c4a2803b124a011e01e84c1007f1684018403d8b7e390a01dc11b128a3c142ca8909128219f444a403989821b443c186ed0f161da430b83df07aa32ec2c185810cae17b201bc55f005e08cc15880cd00f63af2012c05f004a00dc6ad8039044200ec01b802500da1844327860f144a13546b08260807300e401d8037004a17cc2fb83eb1a0a009403686110c9e183c3098d85023a098405d4039804a01b4327803d189a00e201ec47f004900e601286ff004a00dc01c815f007600f401f80af0076184430784d4807f01b44f289e90482000a01ec60f118d00e601d8037004a01b4308864f0c1e184c0fe8ab704c2280401c80ba807700dc012816101d601b432686110c9e06346c2884f086214c201cc0250c26057c08e4037806e00942f986130bee0fac01c84af190e03ec7e1403980fe009201bca570072294c01b8a588073295c018803907a2294201cc0250c9a1844309804f07520ebc1b086ff085900de012806307d629441ee8030804b01b401d8085006e00940d480390a56177c1f7828b033e25da01cc06d0bbe00ec01281a90072011c036864d0bf2114c330828b1af216b45a682b7007a271c520800118e628fa01ec349004b00f4042864f006e01b430886131ab2177c1f7819f004a079c2b18edb00b614ec0518188804b00fc0da8047004a010c04283cf00da193c307861306aa0bbc08e8125056e03644dd403f810a00e401b85f50be6011c01d806d0c9a18442fc864f0bee00fc1728ff5034e04ec02a83ef1af60e6c1c585df006a114c6bc8d8d0b5a14ec0eb405580da00ec0d38085007200dc32686110bea184c7d78d790a7a102402a80691db60fba034c06d0c9e0984232825880ab011c308860f0c26079c29884d5004a010c25c8a24807f193c01b806d0be6183c2fb835505de055c257403d80da39da01cc03b007200dc2f985f70e4d00e604280691afa1934308861300ea01b404285df0b8201540238025006e0f3c01d85170072291c51a8a1f04ce00f47dd8237007d00e6036803b034635f42ef828508a6015451886f3008e009404283cf00ee05b401c803d13b101de0238025010a0f3c0368a49146e28844ef8267007a09047dd40558076068c04a8037010a0f3c30885f50c2627344e7843d06ba16c40c480d713a23a9c2068411081e26e44e5805507622bd45fc40758ac634c42168eda80d300dc1f7405f80da177a023c037010a0f3c01d851700da184432786130bbe166c6b785c113162c4473a8259003e00cc01f89c11446285c50f8c01142a286402f843704ca0b2c16389f7143606445d480fd1a2a10341d88857143900fe308860f008d00de042803b0a2e01b4308864f0c1e00dc2cd85df0b8200fc6b78e7513820964023c4d5023601e201fc03f006e0d244e3403f807617cc2fc8d5f006e274c036864f0c1e0d545d682ee806f02141f3803714c229a401f8047144a01a410080a914cd011e0368a4d010a166c1e7861103ce1dfc11b882d147500de04283e70c22184c1108037007e011c3ba89ec806f0884042806d07ce166c518808b0c22184c03a86810d4a00dc0f38c0d0efe08dc05e8be300da02744f489ef15f6279a01bc03700ee02a603685df0b8200ec28b86110c9e183c2e585ad04b2135403cc7a9114901de01b8221011600ec4f289f7028e36248008a0c80eb02141e7806d0c22184c03b8141028e02744fe817701aa02a201bc08507ce022c056822100da021451883cf0c22184c03a872d194200dc03b8079028202740bb8024806f00dc02340ad810a166c2fa8e750b6d01d6036808514620f3c308807503ce08dc01b80bd015a02141e7806d1496351c52440bd810a0f3c03680bc806f1934214822100da18443278037007e14ec13f89ec817b29144168a32815b20b451b8d47147101d6023802500ea02f40568a05146e051c14a407580da011c0128a45146601d450140ad810a0f3c0368a31004a01e4345872f017a351c51c8a0700eb099c0a380748117128c01d4085815a0214018808b07b60f8c53140ad810a00c4045806d0bbe018c52f408b810a00c403685df13a20f5c1ee89cd00c6272a042c9d3007601b43088613015a113c06f8a4d14c2) (ReplayFast.packedGroup 6 0x214470587850e8613d401b8007110616fc20388908093164401b403580122262007c02d0012003444c400b8b420132004c089001e022400481f300160c6c0048049009616ec02b80970069015e002878503b2012402581550fde24ca025c009124501260ec85610046002c00480050f0a012c018805707020c6c03a84f30b36046c4d18731004e012425f8cd3091200dc22f85090c6600443a581310a2e178202bc75f0ad615bc2a785bb0b3624aa025c00b063600143c287310ebe00240f981d900ea13cc091856b009617ac38b404b8ebe15bc2dd8922801f00a400540098112002c3638011063600143c18c6f053a04245ef80370d6e004408d80050f0a1cc42b0893b1616002457c400b8112046c2b0800b0b7a034c298867f00963884032400b81c215840448531116e00143c286f700ae22f403f803702d2002c61d8559043e04ac17e400b8112003c2b0853101c2015c45e807f006e36bc00580050f1a1d6462d80311fee091439b80a9005901fe31a840309ce3f94055405781c215840448531001622dc0078641000a1e143988fe100ae15940188627097600dc7db825108e602cc18e87f105ce263a02bc561011214c4070800f000a1e143a18057006e1434201807d997a11cc06183f680af185c27a8cd3005a06d4059400b81c215840448531001e00143c287430ebe18d445b800b0a9a15642b4856b0c920dcc75b88bd197a00dc230816909ea13643dc802c8017038445b88830ac214c40f3800f0c6a015c6d78513104a026c01b8d1f02d22f2c03f809f0b4e19a400540578ac20224298800f000a1e143af88bd00ae0dcc1be80310b3632f446280371c7e018401681b507f201f202bc089000a1e14398875f0ade15ac32485eb0a9e121c46284bb00ad026e07087db041e022474483a311a1003e08d88c901a6022400287850b7a1b7c3af811b0ac2079c4528531001e38fc2b7895706e610c478c8c3a81330fc4049c4e9006d01f63988c13097e010a032cc5f021901763ba81f2806b046c624810c804706d4004c0650576024c01a80af00ca04e401180091db21dbc7d8869b0a2e01740184009869606ac01a80af00ca04e40a082d100fa2ee461e85850b1e162c0458c53001231645f2826b088a315c0718bee80fb080c16881390c6602fc05e803101920f2c04d807d07de058c1cd80988047029409c8f2519b2008c4d640a586660812011c1cf0045024e1738064810f066c3ae88f2806b0334032813905ce06c401a801f055a26d40498e751ace021c659403580ca0b9c0668139006a04bc173831b03e602944e1827104c100d603282e7006a0abc7ac40358356019415d80cf023604e4319803508ea07ac0f983ff1e65033e066831b0fa1033608d8065019a145c6f08037019e254c28c8010819f034c0088519119103360578065000a1e343ac80cf0022034c4ea80cd1179033e4ea80050f1a1d640088935019b12dc2a2405d93aa02fc02e8010815f046c03281390c6600a47f7846b033a3ccc5f080af03da1e440f94065836a033401c80651b5e14c2066c0390112046c016893511f6254c30d8eb50a2e146401b84731dae253c23985170236254c40588990cfa243470b805f0a6103062cd8038817b046c05f80310d360f1c63c40bb86f200c2057c50b013902b632085b88153130c71a401b8a92006c73e409f82be2062012c0f707de00c2004c02500110276012855a8133009459f4097804a2eda04ac0251e1d02360128f288117009440d4085804a1fca03fc0251b8101ee012882080f300946e34077804a325a03ac0250ca501be012860680db1f4c59e40678a1a00da026c039000e00e42ca806f1eee337c5cb804d02360764018800d017e26cc31b878b1a4e2ecc05b806d113e255c48081fb00cd01b601c804d00da01bc65e80370062003405f8595136618dc2a9806100721654037804d00da32f401b8031001a02fc4d986370f1a1d6403a406f806200e4006804d017e165408d89b30c6e1e14398837300de00dc3ea893b00720134018800d017e16544d986370f1a1d641b9806f0f0a1cc401b87d500eb38d4499406f8072101c036c039009a005c2fd80390062165400b800719be2e5c58380f6809b00e4018806d0b2a154c0228cdf0aea2e5c037804d107634bc77f80ce809b15d466f8553171a033c697804d01ed01be01c8553008a15d461b406d800e00e60188025011223ec036811b12a622641fd85310a22208401c890c80db009408d89530da21e0c637802d00da0c6c14e86b7006e194c2868757125101b608d895311321b4401684c10f1a1d642988039121a01a60508e35006d00e633e8039129d018e261803080bf0094189882080731b443c286f7165600e47f440578b3600c202ac481006100f61be8030806f015401e80370026250c002811b128a19043c38789005a22fc0378925004a144432987fd06a1015601280550636001c49f8c750026250c08d8037168624942dd810c80ab00f4016404f8fa6013a01ec025006e01c429f8013128600143c28731023625143208f071212015449f87ef01a6249445f831b005232a414e8931096e017c00f80a50f3e097402b821f007a17bc15184fd091200c4094859b05ce3d6201ec013128600dc08d89451262023425b829d0a7e3c1c002878d0eb21acc3c286f7056e)) (q (ReplayFast.packedGroup 6 0x24319802908d6176c03b81e4803f002400e8009074e00a400f87771c5100761d38f768013004c014863308d6040400485130052010475880590c8613cc00e81650f2e1afc0308182803b00242898029003a196c7f58e28803b00a402680090a2600a402c801d0e4a008a00ec16900c22c52004ce250012371417580508013007400480390095002671280511aa6007407a80430012046c022804700520014087846b001e1d9401a86b10eaa00b43d6803102990076004811b008a00147128dc500a217f402b854f06e600a46d78041008e0122004ce2508d6002400e8d5300a23fbc56d8ff6803b3894235807f1b8a3e141c6801d007221c203fceb108d600ec01c802d0096010c0318047023600b400880ad0c821edc28b85190042024c02d8026806b011c00285bd02363ac40168011015a00d408d8045000a16f47588011004e13fc0108cdb19c21c8c28b85190132106a03ec01b0016029c0074079805a378c00a4075836a1ef4009803e8007018400140738036013202fc05b00ce269c02f8093005e3f1a038c59f001a046c00385a100f6016403385531d2201c47bb81d90022003c01380150c8202ec05a40719d220dcc013800f00df011c2df8011005a018432080210de10026319800880db19043ca8cc307563a8430e83f11fca015a01bc165006d0196033805b00c900c61ef803080d701cc0184069896a00c201bc4eb006d0196276803680bf13bc01b405b880600da02cc50b006d013e23980368077006c00785bf004e046c00885bd000a003401680350c92168406385450236004400d800f0b7a00142ca80570c3a16fc013800d005a00d43aa87530e8631bc32c85c1038a386c01b803b07e23c147508014807700dc01180390036003c2de85bf000a009c006820f005a00d417c8017007613d402780148077165402b861d0b4200c400d87470e861eac3aa8659015217040218f911c3614d401d8c7b07fa04d43eb40358a2e00d2025c09d168d011e02c804b00b62b9c023405b80b2012c33284fb006d0166282801480a70dec0184049809a32fa010c4550061006602b80018032000200dc01b000e03a200dc02100b2014c115804901a2166c18d8075053a016c083895d003606ac0ce81990bbe1e74177818d0b5a20e427880691b5e047401f805e80b7008402c80530456012406887cb0636021a010c62d004101263e58772804300ac029822f008a0a74127806500b600840ec8007000a166c02b854f063601d42798027009216ec65f406580a6093c003849680a7016418d80750f960a74003825d04b2257c0298425181a148a02cc06500b2001c073879f03621e64003829d063601d403285df07f6039c3cf849700b606c42d68069058600fc5ca802680d300ac28a4065853a177c003829b014603941cd8496800b00144a84019800a0062030c005011d017e00280b080bb00140404057800a2552026c00509a9012e0028efc809300143424047800a33b2022c00512cd010600288e6807f00145004039800a2052013c0051259008e002890e802f001447f4015800a24e2008c00512b1003e00288c68017001444e4009855601ba002c0150012002c00287850f1a1cc43ac811b001e005c0f98029063618cc49a805d002211cc04b8077005a07ac25b8053004624d4494802710621eb47db84150005004600a800b0236003c0048017005224d4008894f0c3200dc6698023004d005e004895300520c6c06289350bca005c01b40358a320122005c0090016003c08d89528017002c007c0070029002e00581f300da0054008800f0012253c47d867d00be2432005c0150022003c004811b006a002c4a7880b11f6254c197867d121900d600a8037000e002401c8daf023624d43638953002f00fc01640158022003c004801703ce253c0f98015009a23ec6d7811b126a254c33e890d006a028402380b6802b005c00886350b4e00440048017129e18640f381f31b5e046c49a8041006e334c01180148083100c28680a100f9005e02080830062005c7bb855300220dcc022811b11021e14398805712761b7402540578082020c02687d3002e3ddc1c9855302261fac00680110236220405b8553080e18cc01b806f08be12ca020c00b008201c40058cdf0236004400688810f0631bc3c28743016e3d4c1f88403006e015c4888169009e37dc49d40579ea6100c01b855317fa17047c88ef31cb901060058cdf002216845cb803102360034440878d0eb202dc2a9804100ae36a403080370c6611cc04a802480c313043c6875900c21464290892280af002c2a987d300ae3c0403540578016337c2a987d31c320212020c4c10081012e2038036808f00fc01b40358a2201ea008c0110b2a0302008c011055a0aac2e88c3b0b923db42ef4011806a1564045863100de117c02380110a22172403c85de808f156401b811b000a165400484b312a500d62ac808b011a18c4037803505fe1bac0f98e5f1fca3b0c1b640358b2a14c2007c11b113e00d4003800e807f12dc70580db0f19003e320800f0c1200fc023804d000a1e145558882808f168401a403f806a00fc368878d0eb2003c02384c100d1011e02580471b5e013401a8007041e013a023c00f0a0200d4448811b113e001c02388828097223400488990236227c007853f13aa046c4088893096e) (ReplayFast.packedGroup 5 0x130002006c00189d5000a3a4408d803b0012003401f801105ce190400b80151fc21e9c005800700450036004801b000627540028e91023600ec003801f0046004400a802d0f2e1dac07c86bf0eb21e9c033804f0016005c173807903020094667400b8c3e145c00c40098036000c4ea80051d22046c01d8007003e002401f801105ce008c00b800b0cf2192c19182a50dde1bec30a801d05ed002608d801b003e000c4ea8e9100761e5c35f8061030d000e0148075000a006c00483b9000500261a785e4800b011c00d80070012006c0488009001a00ac0ec80210b2a0012006c02b0012003402b811b0022190400481d900762e7c002400d802a006c007811b00223a4401d800d1ea6154c01683f100da336c02d8723004e02ec081402b803600242d081e68013046c01589d50022190400d802f0016003c00280a700ae00242cd8020805f0024015802d002a16840348c088013006c026811b00221904015802d002a2754748803b0f2e1d1c017802309ea1684004804d001e046c013806f0b4202ea017c01b000d00ae006807300ea2d9c014c1b50239009628b80368043005401d887d00a9007e0038044803b2bcc02b401981960a0c0b280648013154c027805e800f046c00886410002005401d8e91008e1b0c3b180090b361654002804d000d002602b811b00221904000801500763a4403e800500e200342a9806d0059001e01e856e800300040098c3706e6046c00d8f0500760062000c0130002006c003800500520024023811b000a007c321804500b201ea00cc013008a011c000801f000900260298026800f0004009801b00810006004802900021f1c6028595003a389401280590ca2001c00980190cb60e541b9811b08d6055c7be85ff002e015c321800b03f6011c01d802d004e0184008802105f21bc4011865513b500960008e2500b2190c00380290026301400c865b06e61f1c007802d004e018401089dd0f25007600c8029002600043e3800900863e04177800b00d62b64031802c803338a4000c001004a15d46e24001802600a40008025001600240ae8c7d0b2a230c5888aae80032d5c05c8595001a000401280290026002423580191efa206417780070cb6230c6538b11155e328c02e4019802600241778bd90b2a082c00c4001803a165407d81190026002402b815317660002012c025001233ba012c0290aa2123c2bb80590ca2001c0128777005e0ac465a81c703423f4a012c48f0aee001c3bb803305e2056c2ca8c33004900a62d0859b0026015c0158047009a00142a78daf0082046c2b68010803f013464d4009803e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25217 : (runProg 6 (evenMask 217) (s25217,get4 s25217 0) p25217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h78 h80 h84 h90 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4286 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z943,Z6198,Z943,Z943⟩,⟨(R u117 Z1903 117),(R Z7517 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2961 121)⟩,⟨⟨Z189,Z4887,Z189,Z189⟩,⟨(R u71 Z1167 71),Z6737,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2145,Z3351⟩,⟨⟨(R u65 Z422 65),(R (R Z5326 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1476,Z6894,Z1476,Z1476⟩,(R u62 (R u14 Z2364 14) 62),Z3620⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z5681,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1729,(R Z7102 u104 104),Z1729,Z1729⟩,(R Z2637 u52 52),Z3854⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4340,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,Z6378,Z1044,Z1044⟩,⟨Z1955,(R Z7589 u28 28),Z1955,Z1955⟩,(R u57 Z3033 57)⟩,⟨⟨Z286,(R Z5097 u84 84),Z286,Z286⟩,⟨(R u120 (R u96 Z1228 96) 120),Z6767,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,(R u107 Z2232 107),Z3412⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5362 u26 26) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1565,Z6925,Z1565,Z1565⟩,(R Z2426 u43 43),Z3672⟩,⟨⟨(R u71 Z745 71),Z5742,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,(R (R Z7163 u104 104) u108 108),Z1755,Z1755⟩,(R u120 (R u116 Z2704 116) 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4568,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R Z6494 u28 28),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R Z7708 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z321 71),(R (R Z5201 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1368,(R Z6813 u104 104),Z1368,Z1368⟩,Z2259,Z3458⟩,⟨⟨Z546,(R (R Z5392 u26 26) u90 90),Z546,Z546⟩,⟨Z1605,(R Z6994 u28 28),Z1605,Z1605⟩,Z2459,Z3733⟩,⟨⟨(R u1 Z823 1),Z5974,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1792,(R Z7274 u108 108),Z1792,Z1792⟩,Z2825,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4788 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u118 118),(R Z6614 u108 108),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2089 57),(R Z7799 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3257⟩,⟨⟨(R u7 Z341 7),Z5290,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1391,(R Z6858 u104 104),Z1391,Z1391⟩,Z2332,Z3531⟩,⟨⟨(R u80 Z589 80),Z5454,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u65 Z1692 65),Z7082,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2560,Z3778⟩,⟨⟨Z897,(R Z6086 u108 108),Z897,Z897⟩,⟨Z1833,(R Z7355 u28 28),Z1833,Z1833⟩,(R u57 Z2938 57),(R (R Z4255 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4291 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z6218 u108 108),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1914 117),(R (R Z7527 u28 28) u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z194,(R Z5071 u84 84),Z194,Z194⟩,⟨(R u71 Z1174 71),Z6742,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2159,Z3357⟩,⟨⟨(R u65 Z430 65),(R (R Z5332 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,Z6898,Z1487,Z1487⟩,(R u126 Z2377 126),Z3641⟩,⟨⟨Z705,Z5688,Z705,Z705⟩,⟨Z1738,Z7109,Z1738,Z1738⟩,(R u116 Z2645 116),Z3861⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4382,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,Z6398,Z1051,Z1051⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z7593 u28 28) u108 108),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z295 u78 78),(R Z5138 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1254 57),(R Z6774 u104 104),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R u107 Z2236 107) u108 108),Z3425⟩,⟨⟨Z514,(R (R Z5367 u26 26) u90 90),Z514,Z514⟩,⟨Z1579,(R Z6949 u28 28),Z1579,Z1579⟩,Z2430,Z3689⟩,⟨⟨(R u71 Z751 71),Z5773,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,Z7203,Z1759,Z1759⟩,(R u117 Z2757 117),Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4628,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1101 u30 30),Z6510,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2016 71),(R Z7741 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z326 71),(R (R Z5207 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,(R Z6829 u28 28),Z1373,Z1373⟩,(R Z2264 u43 43),Z3501⟩,⟨⟨Z561,(R (R Z5398 u26 26) u90 90),Z561,Z561⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z7005 u108 108),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,(R u80 Z2484 80),Z3753⟩,⟨⟨(R u65 Z845 65),Z5994,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1805 107),Z7309,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u120 (R u117 Z2852 117) 120),(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4793 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z6674 u104 104) u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2102 57),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z363 71),Z5302,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1427 96),(R Z6865 u108 108),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R Z2342 u125 125),Z3547⟩,⟨⟨(R u14 Z609 14),Z5653,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1700 65),Z7086,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2582 u52 52),Z3789⟩,⟨⟨(R Z913 u84 84),Z6126,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1848,(R Z7366 u108 108),Z1848,Z1848⟩,(R u57 Z2943 57),(R (R Z4260 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4306 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z971,Z6258,Z971,Z971⟩,⟨Z1928,(R Z7548 u108 108),Z1928,Z1928⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u56 56),Z6751,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R Z2183 u108 108),Z3375⟩,⟨⟨(R u14 Z453 14),(R (R Z5339 u26 26) u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1497 u125 125),Z6905,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 Z2388 126),Z3647⟩,⟨⟨(R u7 Z722 7),Z5701,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R (R Z7133 u28 28) u108 108),Z1743,Z1743⟩,Z2658,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),Z6414,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z7607 u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z303 7),(R Z5155 u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 Z1279 121),Z6798,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R u107 Z2240 107) u108 108),Z3433⟩,⟨⟨(R Z519 u43 43),(R (R Z5374 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u96 Z1583 96),Z6963,(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2435,Z3708⟩,⟨⟨(R u96 (R u80 Z801 80) 96),Z5845,(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1763,(R Z7217 u28 28),Z1763,Z1763⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3915⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4676,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,(R Z6538 u28 28),Z1110,Z1110⟩,⟨(R u71 Z2022 71),(R (R Z7749 u28 28) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z331 71),Z5250,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1378,(R Z6835 u108 108),Z1378,Z1378⟩,Z2310,Z3512⟩,⟨⟨Z574,(R (R Z5406 u26 26) u90 90),Z574,Z574⟩,⟨(R u96 (R u80 Z1646 80) 96),Z7040,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,(R u121 Z2535 121),Z3757⟩,⟨⟨(R u65 Z853 65),(R Z6010 u104 104),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,Z7320,Z1819,Z1819⟩,(R u120 Z2856 120),(R Z4164 u84 84)⟩⟩,⟨⟨⟨Z160,Z4801,Z160,Z160⟩,⟨(R u7 Z1145 7),Z6718,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2119 121),Z3321⟩,⟨⟨Z387,(R (R Z5315 u26 26) u90 90),Z387,Z387⟩,⟨Z1447,Z6885,Z1447,Z1447⟩,(R Z2347 u125 125),Z3575⟩,⟨⟨Z641,Z5658,Z641,Z641⟩,⟨Z1706,(R Z7090 u104 104),Z1706,Z1706⟩,(R u116 Z2589 116),Z3823⟩,⟨⟨Z917,(R Z6154 u108 108),Z917,Z917⟩,⟨Z1871,(R Z7497 u108 108),Z1871,Z1871⟩,(R u57 Z2948 57),(R (R Z4271 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4316,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z6362 u28 28),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1940,(R Z7578 u28 28),Z1940,Z1940⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z6759 u104 104),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,(R Z2188 u108 108),Z3385⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5356 u26 26) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),Z6920,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2404,Z3661⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5730,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1750,(R Z7148 u108 108),Z1750,Z1750⟩,(R u120 (R u116 Z2697 116) 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4558,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z6430 u104 104),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R (R Z7623 u104 104) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z317 7),(R (R Z5196 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,(R Z6808 u28 28),Z1358,Z1358⟩,Z2255,Z3451⟩,⟨⟨(R u107 Z529 107),(R (R Z5380 u26 26) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u96 Z1588 96),Z6983,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u107 Z2444 107),Z3725⟩,⟨⟨(R u80 (R Z806 u78 78) 80),Z5954,(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1788,(R (R Z7253 u28 28) u108 108),Z1788,Z1788⟩,(R (R u117 Z2771 117) u125 125),(R (R Z3986 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4768 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1124 u118 118),(R (R Z6554 u28 28) u108 108),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2053 u56 56),(R (R Z7765 u28 28) u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z335 7),Z5257,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,(R (R Z6844 u28 28) u108 108),Z1386,Z1386⟩,Z2320,Z3521⟩,⟨⟨Z580,(R (R Z5417 u26 26) u90 90),Z580,Z580⟩,⟨(R u1 Z1663 1),Z7054,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u117 Z2544 117) 121),Z3762⟩,⟨⟨Z864,Z6046,Z864,Z864⟩,⟨Z1825,Z7334,Z1825,Z1825⟩,(R u117 Z2863 117),(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,Z4848,Z164,Z164⟩,⟨(R u71 Z1158 71),Z6724,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2126 121),Z3333⟩,⟨⟨(R u1 Z402 1),(R (R Z5320 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1470 u30 30),Z6890,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u62 Z2356 62),Z3593⟩,⟨⟨(R Z649 u78 78),Z5666,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1723,(R Z7097 u28 28),Z1723,Z1723⟩,Z2613,Z3833⟩,⟨⟨Z924,Z6182,Z924,Z924⟩,⟨(R Z1897 u53 53),(R Z7508 u108 108),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2953 121),(R (R Z4282 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4287 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,Z6202,Z958,Z958⟩,⟨(R u117 Z1905 117),(R Z7518 u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z190 u84 84),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1169 71),Z6739,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2149,Z3352⟩,⟨⟨(R u65 Z424 65),(R (R Z5328 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1478,Z6895,Z1478,Z1478⟩,(R u62 Z2365 62),Z3632⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z5682,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1732,(R Z7103 u108 108),Z1732,Z1732⟩,(R Z2638 u52 52),Z3858⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4344,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1046 u53 53),(R Z6382 u104 104),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1957,(R Z7590 u28 28),Z1957,Z1957⟩,(R u121 Z3045 121)⟩,⟨⟨Z289,(R Z5114 u84 84),Z289,Z289⟩,⟨Z1235,Z6768,Z1235,Z1235⟩,(R u107 Z2233 107),Z3413⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5363 u26 26) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1566,Z6926,Z1566,Z1566⟩,(R Z2427 u43 43),Z3675⟩,⟨⟨(R u71 Z746 71),Z5746,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z7174,Z1756,Z1756⟩,(R u116 Z2706 116),Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4582,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1092,Z6498,Z1092,Z1092⟩,⟨(R u7 Z1995 7),(R Z7713 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z322 71),(R (R Z5202 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,(R Z6814 u108 108),Z1369,Z1369⟩,Z2260,Z3477⟩,⟨⟨Z548,(R (R Z5395 u26 26) u90 90),Z548,Z548⟩,⟨(R u96 Z1634 96),(R Z6995 u28 28),(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R Z2475 u64 64),Z3735⟩,⟨⟨Z833,Z5978,Z833,Z833⟩,⟨(R u107 Z1793 107),(R (R Z7283 u104 104) u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R (R Z2848 u53 53) u56 56),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4789 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z6634 u104 104),Z1129,Z1129⟩,⟨(R u57 Z2091 57),(R (R Z7808 u104 104) u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z344 7),Z5296,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1392,(R Z6859 u108 108),Z1392,Z1392⟩,Z2334,Z3534⟩,⟨⟨(R Z596 u108 108),Z5492,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1694 65),Z7083,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2566,Z3780⟩,⟨⟨Z909,Z6102,Z909,Z909⟩,⟨Z1836,(R Z7356 u28 28),Z1836,Z1836⟩,(R u57 Z2939 57),(R (R Z4256 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4292 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),Z6222,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,(R Z7530 u28 28),Z1919,Z1919⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R Z6743 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2162,Z3359⟩,⟨⟨(R u65 Z431 65),(R (R Z5333 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,Z6900,Z1490,Z1490⟩,(R u126 Z2380 126),Z3642⟩,⟨⟨(R u7 Z716 7),Z5691,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1739,(R Z7114 u108 108),Z1739,Z1739⟩,(R u116 Z2646 116),Z3862⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4400,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),Z6406,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7594 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R Z297 u78 78),(R Z5141 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u121 Z1274 121),Z6794,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R u107 Z2237 107) u108 108),Z3427⟩,⟨⟨(R Z515 u43 43),(R (R Z5368 u26 26) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u96 Z1580 96),Z6950,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u107 Z2432 107),Z3690⟩,⟨⟨(R u96 (R u80 Z790 80) 96),Z5782,(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1760,Z7204,Z1760,Z1760⟩,(R u117 Z2758 117),Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4648,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R Z6514 u104 104),Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z7742 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z327 71),Z5220,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,Z6831,Z1375,Z1375⟩,(R Z2267 u43 43),Z3503⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5401 u26 26) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z7017 u104 104),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z3754⟩,⟨⟨(R u65 Z847 65),Z5998,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1808 107),(R Z7310 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u120 (R u117 Z2853 117) 120),(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4794 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R Z6690 u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 (R u107 Z2112 107) 121),Z3317⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5306,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1430,(R (R Z6874 u104 104) u108 108),Z1430,Z1430⟩,(R Z2344 u125 125),Z3550⟩,⟨⟨Z615,Z5655,Z615,Z615⟩,⟨(R u65 Z1701 65),Z7087,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2584 u52 52),Z3818⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6130 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1854 116),Z7489,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z2945 57),(R (R Z4266 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4307 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,Z6350,Z973,Z973⟩,⟨Z1931,(R (R Z7557 u104 104) u108 108),Z1931,Z1931⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6753,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,(R Z2185 u108 108),Z3380⟩,⟨⟨(R Z464 u26 26),(R (R Z5352 u26 26) u90 90),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1498 u125 125),Z6906,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 Z2391 126),Z3649⟩,⟨⟨(R u7 Z723 7),Z5707,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R Z7141 u108 108),Z1744,Z1744⟩,Z2665,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4528,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),Z6418,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,(R Z7608 u108 108),Z1977,Z1977⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z304 7),(R Z5176 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),Z6799,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u107 Z2241 107),Z3437⟩,⟨⟨(R u107 Z523 107),(R (R Z5375 u26 26) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u96 Z1584 96),(R Z6967 u108 108),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u107 Z2438 107),Z3710⟩,⟨⟨(R u80 Z802 80),Z5846,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1764,(R Z7223 u108 108),Z1764,Z1764⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3918⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4692,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z6542 u28 28),Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R (R Z7750 u28 28) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z332 71),Z5251,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1379,(R Z6840 u28 28),Z1379,Z1379⟩,Z2316,Z3515⟩,⟨⟨Z575,(R (R Z5407 u26 26) u90 90),Z575,Z575⟩,⟨(R u96 (R u80 Z1649 80) 96),Z7041,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3758⟩,⟨⟨(R u65 Z854 65),(R Z6014 u108 108),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,(R Z7322 u28 28),Z1820,Z1820⟩,(R u120 Z2859 120),(R Z4168 u84 84)⟩⟩,⟨⟨⟨Z161,Z4839,Z161,Z161⟩,⟨(R u7 Z1146 7),Z6719,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 (R u107 Z2121 107) 121),Z3322⟩,⟨⟨(R u1 Z389 1),(R (R Z5316 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1459,Z6887,Z1459,Z1459⟩,Z2348,Z3579⟩,⟨⟨Z644,Z5661,Z644,Z644⟩,⟨Z1712,Z7092,Z1712,Z1712⟩,(R u116 Z2590 116),Z3824⟩,⟨⟨Z919,Z6158,Z919,Z919⟩,⟨Z1893,Z7501,Z1893,Z1893⟩,(R u121 Z2949 121),(R (R Z4274 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4324,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z6366,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1945,Z7581,Z1945,Z1945⟩,(R u57 Z3022 57)⟩,⟨⟨Z247,(R (R (R Z5083 u26 26) u84 84) u90 90),Z247,Z247⟩,⟨(R u96 Z1222 96),(R Z6760 u108 108),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u107 Z2226 107),Z3386⟩,⟨⟨(R Z488 u78 78),(R (R Z5357 u26 26) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6921,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,Z2411,Z3663⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5732,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1751,(R Z7153 u104 104),Z1751,Z1751⟩,(R u120 (R u116 Z2698 116) 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4560,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R Z6434 u108 108),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z7639 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z318 71),(R (R Z5197 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),Z6809,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2256,Z3452⟩,⟨⟨(R u107 Z535 107),(R (R Z5381 u26 26) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u96 Z1589 96),(R Z6988 u108 108),(R u96 Z1589 96),(R u96 Z1589 96)⟩,(R u107 Z2446 107),Z3727⟩,⟨⟨Z811,Z5958,Z811,Z811⟩,⟨(R Z1789 u43 43),(R Z7261 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u62 Z2789 62),(R (R Z3988 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4784 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1125 u118 118),(R Z6558 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2054 u56 56),(R Z7772 u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z337 7),Z5266,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,Z6849,Z1388,Z1388⟩,Z2323,Z3524⟩,⟨⟨(R u80 Z583 80),Z5443,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u1 Z1666 1),Z7055,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2548 121),Z3763⟩,⟨⟨Z865,Z6049,Z865,Z865⟩,⟨Z1827,(R Z7339 u108 108),Z1827,Z1827⟩,(R u117 Z2865 117),(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨Z166,Z4861,Z166,Z166⟩,⟨(R u71 Z1161 71),Z6731,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2128 121),Z3337⟩,⟨⟨(R u65 Z415 65),(R (R Z5321 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1471 u30 30),(R Z6891 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u62 (R u14 Z2358 14) 62),Z3596⟩,⟨⟨(R Z650 u78 78),Z5670,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1724,Z7099,Z1724,Z1724⟩,Z2632,Z3835⟩,⟨⟨Z926,Z6186,Z926,Z926⟩,⟨Z1899,(R Z7512 u28 28),Z1899,Z1899⟩,(R u121 Z2955 121),(R (R Z4283 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4288 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,Z6210,Z961,Z961⟩,⟨(R u117 Z1909 117),(R Z7522 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z191 u84 84),(R Z5062 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1171 71),Z6740,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2151,Z3353⟩,⟨⟨(R u65 Z427 65),(R (R Z5329 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1481,(R Z6896 u104 104),Z1481,Z1481⟩,(R u62 (R u14 Z2367 14) 62),Z3633⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5685,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1734,Z7104,Z1734,Z1734⟩,(R u116 Z2642 116),Z3859⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4348,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1047 u53 53),(R Z6386 u108 108),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1959,(R Z7591 u28 28),Z1959,Z1959⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z292,(R Z5127 u84 84),Z292,Z292⟩,⟨(R u57 Z1248 57),(R Z6769 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u107 Z2234 107),Z3422⟩,⟨⟨Z493,(R (R Z5365 u26 26) u90 90),Z493,Z493⟩,⟨Z1568,(R Z6928 u108 108),Z1568,Z1568⟩,(R u107 Z2428 107),Z3677⟩,⟨⟨(R u71 Z748 71),Z5761,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z7176,Z1757,Z1757⟩,(R u120 (R u116 Z2709 116) 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4588,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z6502,Z1095,Z1095⟩,⟨(R u7 Z1996 7),(R Z7714 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z324 71),(R (R Z5203 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1370,Z6818,Z1370,Z1370⟩,Z2261,Z3489⟩,⟨⟨Z550,(R (R Z5396 u26 26) u90 90),Z550,Z550⟩,⟨(R u96 (R u80 Z1635 80) 96),(R (R Z6996 u28 28) u104 104),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,(R (R Z2477 u16 16) u64 64),Z3737⟩,⟨⟨(R u65 Z840 65),Z5986,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1796 107),Z7307,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R (R Z2849 u53 53) u56 56),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4791 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z6638 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),(R (R Z7823 u104 104) u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z361 71),Z5297,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,Z6863,Z1393,Z1393⟩,Z2336,Z3545⟩,⟨⟨Z599,Z5502,Z599,Z599⟩,⟨(R u65 Z1695 65),Z7084,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2579,Z3782⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6114,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1844 u52 52),(R (R Z7358 u28 28) u108 108),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u57 Z2940 57),(R (R Z4258 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4294 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),Z6238,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,Z7532,Z1924,Z1924⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R Z6744 u108 108),Z1182,Z1182⟩,Z2171,Z3372⟩,⟨⟨Z436,(R (R Z5334 u26 26) u90 90),Z436,Z436⟩,⟨(R Z1495 u125 125),Z6901,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u126 Z2382 126),Z3644⟩,⟨⟨(R u7 Z719 7),Z5692,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,(R Z7124 u108 108),Z1740,Z1740⟩,(R u116 Z2647 116),Z3863⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4404,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R Z6409 u28 28),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z7596 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z298 u78 78),(R Z5142 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 Z1276 121),Z6795,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R u107 Z2238 107) u108 108),Z3428⟩,⟨⟨(R Z517 u43 43),(R (R Z5371 u26 26) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u96 Z1581 96),(R Z6955 u108 108),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u107 Z2433 107),Z3691⟩,⟨⟨(R u80 Z791 80),Z5788,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1761,(R Z7205 u28 28),Z1761,Z1761⟩,(R u117 Z2761 117),Z3895⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4652,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z6518 u108 108),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R (R Z7743 u28 28) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z329 71),Z5233,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1376,Z6832,Z1376,Z1376⟩,Z2268,Z3505⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5402 u26 26) u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u96 Z1643 96),(R Z7018 u108 108),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2507,Z3755⟩,⟨⟨(R u65 Z849 65),Z6002,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,Z7311,Z1814,Z1814⟩,(R u120 (R u117 Z2854 117) 120),(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4797 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),Z6713,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2115 121),Z3318⟩,⟨⟨(R u71 Z366 71),Z5312,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1439 96),(R Z6880 u108 108),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R Z2345 u125 125),Z3572⟩,⟨⟨Z625,Z5656,Z625,Z625⟩,⟨(R u65 Z1703 65),Z7088,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2585,Z3821⟩,⟨⟨(R Z915 u90 90),Z6138,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 Z1860 116),(R Z7491 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2946 57),(R (R Z4268 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4308 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,Z6354,Z976,Z976⟩,⟨Z1937,Z7567,Z1937,Z1937⟩,Z3018⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6755,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,(R Z2186 u108 108),Z3382⟩,⟨⟨Z470,(R (R Z5353 u26 26) u90 90),Z470,Z470⟩,⟨(R Z1499 u125 125),Z6918,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2396 u78 78),Z3651⟩,⟨⟨(R u7 Z725 7),Z5715,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,Z7146,Z1746,Z1746⟩,(R u120 (R u116 Z2693 116) 120),Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4532,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,Z6422,Z1070,Z1070⟩,⟨(R u7 Z1981 7),(R Z7613 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3071⟩,⟨⟨(R u7 Z306 7),(R (R Z5193 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1282 u90 90),(R Z6802 u108 108),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2253,Z3443⟩,⟨⟨Z525,(R (R Z5376 u26 26) u90 90),Z525,Z525⟩,⟨(R u96 Z1585 96),Z6973,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u107 Z2439 107),Z3712⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z5852,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1765,Z7227,Z1765,Z1765⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3934⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,(R Z6546 u28 28),Z1116,Z1116⟩,⟨Z2041,(R (R Z7754 u28 28) u104 104),Z2041,Z2041⟩,Z3211⟩,⟨⟨(R u71 Z333 71),Z5252,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1384,(R Z6841 u28 28),Z1384,Z1384⟩,Z2318,Z3517⟩,⟨⟨(R u80 Z577 80),(R (R Z5410 u26 26) u90 90),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R u96 Z1654 96) u128 128),Z7042,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R u121 Z2541 121),Z3759⟩,⟨⟨(R u65 Z856 65),Z6030,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,Z7332,Z1822,Z1822⟩,(R u120 Z2860 120),(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z162,Z4842,Z162,Z162⟩,⟨(R u7 Z1148 7),Z6720,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 (R u107 Z2123 107) 121),Z3323⟩,⟨⟨(R u1 Z392 1),(R (R Z5317 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,Z6888,Z1461,Z1461⟩,(R u62 Z2351 62),Z3589⟩,⟨⟨(R Z646 u78 78),Z5662,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1714,Z7094,Z1714,Z1714⟩,(R u116 Z2602 116),Z3825⟩,⟨⟨Z921,Z6170,Z921,Z921⟩,⟨(R Z1894 u53 53),Z7503,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z2951 121),(R (R Z4275 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z6370,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1949,(R Z7584 u108 108),Z1949,Z1949⟩,(R u57 Z3029 57)⟩,⟨⟨(R u14 Z267 14),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z6765,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,(R u107 Z2228 107),Z3388⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5358 u26 26) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1553,(R Z6922 u28 28),Z1553,Z1553⟩,Z2415,Z3665⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5738,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1752,(R Z7154 u108 108),Z1752,Z1752⟩,(R u116 Z2700 116),Z3877⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4562,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,Z6438,Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R (R Z7693 u28 28) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z319 71),(R (R Z5198 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),Z6810,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2257,Z3454⟩,⟨⟨(R u107 Z538 107),(R (R Z5390 u26 26) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1590,(R Z6992 u28 28),Z1590,Z1590⟩,Z2451,Z3729⟩,⟨⟨(R u1 Z814 1),Z5962,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u43 43),(R Z7268 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u62 Z2790 62),Z4010⟩⟩,⟨⟨⟨Z88,(R (R Z4785 u26 26) u90 90),Z88,Z88⟩,⟨(R Z1126 u118 118),(R Z6586 u108 108),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2055 u56 56),(R (R Z7787 u104 104) u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z338 7),Z5267,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1389,(R Z6852 u108 108),Z1389,Z1389⟩,Z2325,Z3525⟩,⟨⟨(R u80 Z584 80),Z5447,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u1 Z1672 1),(R Z7058 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 (R u117 Z2550 117) 121),Z3775⟩,⟨⟨Z877,(R Z6061 u28 28),Z877,Z877⟩,⟨Z1829,(R Z7349 u108 108),Z1829,Z1829⟩,(R u120 (R u116 Z2911 116) 120),Z4200⟩⟩,⟨⟨⟨Z182,Z4866,Z182,Z182⟩,⟨(R u71 Z1163 71),Z6734,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2136,Z3339⟩,⟨⟨(R u65 Z418 65),(R (R Z5322 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1472 u30 30),Z6892,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u62 Z2360 62),Z3611⟩,⟨⟨Z651,Z5671,Z651,Z651⟩,⟨Z1726,Z7100,Z1726,Z1726⟩,(R Z2634 u52 52),Z3837⟩,⟨⟨Z938,Z6190,Z938,Z938⟩,⟨(R u117 Z1900 117),Z7513,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2956 121),(R (R Z4284 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4290 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z6214 u104 104),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1911 117),(R Z7525 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R Z192 u84 84),(R Z5067 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1172 71),Z6741,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2157,Z3355⟩,⟨⟨(R u65 Z428 65),(R (R Z5330 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,(R Z6897 u108 108),Z1485,Z1485⟩,(R u62 (R u14 Z2368 14) 62),Z3635⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z5687,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1735,Z7107,Z1735,Z1735⟩,(R u116 Z2643 116),Z3860⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1049 u53 53),Z6390,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1968,(R (R Z7592 u28 28) u104 104),Z1968,Z1968⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z294 u78 78),(R Z5136 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1253 57),Z6772,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u107 Z2235 107),Z3424⟩,⟨⟨Z499,(R (R Z5366 u26 26) u90 90),Z499,Z499⟩,⟨Z1569,Z6931,Z1569,Z1569⟩,Z2429,Z3679⟩,⟨⟨(R u71 Z749 71),Z5772,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R Z7178 u28 28),Z1758,Z1758⟩,(R u116 (R Z2716 u84 84) 116),Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4624,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1100 u30 30),Z6506,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1997 7),(R (R Z7723 u104 104) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z325 71),(R (R Z5206 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,Z6822,Z1372,Z1372⟩,Z2262,Z3498⟩,⟨⟨Z555,(R (R Z5397 u26 26) u90 90),Z555,Z555⟩,⟨(R u96 Z1637 96),(R (R Z6997 u28 28) u108 108),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R (R Z2480 u16 16) u64 64),Z3739⟩,⟨⟨(R u65 Z843 65),(R Z5990 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1799 107),Z7308,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R Z2850 u56 56),(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4792 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R Z6658 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2100 57),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5301,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u96 Z1426 96),(R Z6864 u104 104),(R u96 Z1426 96),(R u96 Z1426 96)⟩,Z2339,Z3546⟩,⟨⟨(R u14 Z605 14),Z5586,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u65 Z1698 65),(R Z7085 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2581 u52 52),Z3783⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6118,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),(R Z7359 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2942 57),(R (R Z4259 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4295 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,Z6245,Z969,Z969⟩,⟨Z1925,(R Z7547 u104 104),Z1925,Z1925⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1183,Z6750,Z1183,Z1183⟩,Z2180,Z3373⟩,⟨⟨Z440,(R (R Z5338 u26 26) u90 90),Z440,Z440⟩,⟨(R Z1496 u125 125),Z6903,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u126 Z2386 126),Z3645⟩,⟨⟨(R u7 Z720 7),Z5696,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,(R Z7128 u28 28),Z1741,Z1741⟩,(R u116 Z2649 116),Z3864⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4516,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),(R Z6410 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1975 u118 118),Z7605,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u7 Z302 7),(R Z5146 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1277 121),(R Z6796 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R u107 Z2239 107) u108 108),Z3430⟩,⟨⟨(R Z518 u43 43),(R (R Z5372 u26 26) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u96 Z1582 96),(R Z6961 u28 28),(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u107 Z2434 107),Z3696⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z5842,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1762,Z7208,Z1762,Z1762⟩,(R u117 Z2764 117),(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4666,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z6522,Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R (R Z7744 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z330 71),Z5247,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1377,(R Z6834 u104 104),Z1377,Z1377⟩,Z2295,Z3506⟩,⟨⟨(R u80 Z573 80),(R (R Z5403 u26 26) u90 90),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z7037,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,(R u57 Z2509 57),Z3756⟩,⟨⟨(R u65 Z851 65),Z6006,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z7313,Z1818,Z1818⟩,(R u120 (R u117 Z2855 117) 120),(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4798 u26 26) u90 90),Z141,Z141⟩,⟨(R u7 Z1143 7),Z6717,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2117 121),Z3319⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5313 u26 26) u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6884,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R Z2346 u125 125),Z3574⟩,⟨⟨Z638,Z5657,Z638,Z638⟩,⟨(R u65 Z1704 65),Z7089,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2586 u52 52),Z3822⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6150 u104 104),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1866 u104 104) u108 108),Z7494,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u57 Z2947 57),(R (R Z4270 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4311 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,Z6358,Z982,Z982⟩,⟨Z1939,(R Z7568 u28 28),Z1939,Z1939⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1212 120),Z6757,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2187,Z3384⟩,⟨⟨Z481,(R (R Z5355 u26 26) u90 90),Z481,Z481⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6919,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,Z2401,Z3656⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5716,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1749,(R Z7147 u104 104),Z1749,Z1749⟩,(R u116 Z2695 116),Z3874⟩⟩,⟨⟨⟨Z35,Z4545,Z35,Z35⟩,⟨Z1076,Z6426,Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z7614 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u7 Z315 7),(R (R Z5194 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,Z6806,Z1341,Z1341⟩,Z2254,Z3446⟩,⟨⟨(R u107 Z526 107),(R (R Z5377 u26 26) u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u96 Z1586 96),(R Z6978 u108 108),(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R u107 Z2440 107),Z3713⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z5856,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R Z1787 u43 43),(R Z7244 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4754 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R (R Z6550 u28 28) u104 104),Z1119,Z1119⟩,⟨Z2052,(R (R (R Z7759 u28 28) u104 104) u108 108),Z2052,Z2052⟩,Z3231⟩,⟨⟨Z334,Z5256,Z334,Z334⟩,⟨Z1385,(R (R Z6843 u28 28) u104 104),Z1385,Z1385⟩,Z2319,Z3519⟩,⟨⟨(R u80 Z578 80),(R (R Z5411 u26 26) u90 90),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1659,Z7044,Z1659,Z1659⟩,(R u121 Z2542 121),Z3760⟩,⟨⟨Z859,Z6034,Z859,Z859⟩,⟨Z1823,(R Z7333 u28 28),Z1823,Z1823⟩,(R u117 Z2862 117),(R (R Z4190 u26 26) u90 90)⟩⟩,⟨⟨⟨Z163,Z4847,Z163,Z163⟩,⟨(R u7 Z1149 7),(R Z6721 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 (R u107 Z2125 107) 121),Z3326⟩,⟨⟨(R u1 Z398 1),(R (R Z5319 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u30 30),Z6889,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u62 Z2354 62),Z3591⟩,⟨⟨(R Z647 u78 78),Z5665,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1720,Z7096,Z1720,Z1720⟩,(R Z2611 u118 118),Z3830⟩,⟨⟨Z922,Z6178,Z922,Z922⟩,⟨(R Z1895 u53 53),Z7505,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u121 Z2952 121),(R (R Z4276 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4332,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z6374,Z1023,Z1023⟩,⟨Z1950,(R Z7588 u28 28),Z1950,Z1950⟩,(R u57 Z3031 57)⟩,⟨⟨Z270,(R (R (R Z5087 u26 26) u84 84) u90 90),Z270,Z270⟩,⟨(R u120 Z1224 120),Z6766,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u107 Z2230 107),Z3390⟩,⟨⟨(R Z490 u90 90),(R (R Z5361 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1564,Z6923,Z1564,Z1564⟩,(R Z2423 u43 43),Z3670⟩,⟨⟨(R u71 Z742 71),Z5741,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,(R Z7158 u104 104),Z1753,Z1753⟩,(R u120 (R u116 Z2703 116) 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1086,(R Z6454 u28 28),Z1086,Z1086⟩,⟨(R u7 Z1992 7),(R Z7707 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u71 Z320 71),(R (R Z5200 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),Z6811,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2258,Z3456⟩,⟨⟨Z540,(R (R Z5391 u26 26) u90 90),Z540,Z540⟩,⟨Z1594,(R Z6993 u28 28),Z1594,Z1594⟩,Z2454,Z3732⟩,⟨⟨(R u1 Z817 1),Z5966,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),(R Z7273 u104 104),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u62 Z2792 62),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4787 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u118 118),(R Z6610 u104 104),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2083,(R Z7798 u104 104),Z2083,Z2083⟩,Z3255⟩,⟨⟨(R u7 Z340 7),Z5275,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,Z6856,Z1390,Z1390⟩,Z2330,Z3528⟩,⟨⟨Z586,Z5449,Z586,Z586⟩,⟨(R u65 Z1689 65),(R Z7064 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 (R u117 Z2551 117) 121),Z3776⟩,⟨⟨Z887,Z6078,Z887,Z887⟩,⟨Z1831,(R Z7353 u28 28),Z1831,Z1831⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4867,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1165 71),Z6735,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2140,Z3341⟩,⟨⟨(R u65 Z421 65),(R (R Z5325 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1475,Z6893,Z1475,Z1475⟩,(R u62 Z2362 62),Z3613⟩,⟨⟨(R u14 Z657 14),Z5680,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1727,Z7101,Z1727,Z1727⟩,(R Z2635 u52 52),Z3839⟩,⟨⟨Z940,(R Z6194 u28 28),Z940,Z940⟩,⟨Z1902,Z7515,Z1902,Z1902⟩,(R u121 Z2957 121),(R (R Z4285 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25217 ok25217)
