import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s34679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1143997877296545816) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 8043735273822407524396) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 1130488177992351752) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 7305658325498614562824) (lf 811059) (lf 811059))) (node (node (lf 84122371432581) (lf 1026920779927552054) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 1103473178237517846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 210015244501054) (lf 999876089399148556) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 5436088337) (lf 119856968712216) (lf 5436088337) (lf 5436088337)) (node (lf 12953559213) (lf 9150620988537844842550) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701903) (lf 1130507971080994852) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162411) (lf 7305676349792728727578) (lf 3162411) (lf 3162411))) (node (node (lf 101165338624136) (lf 1117004865827602472) (lf 101165338624136) (lf 101165338624136)) (node (lf 125907840344261) (lf 9371999941716876279880) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909316706469) (lf 138003608961118) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490145) (lf 882806693175001126) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597573) (lf 900814492534374444) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 9150611975841031946284) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 1130511267736879112) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 999900281473581064) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 1008916276754251848) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 126459138850916) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 134700509429786) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 828753600833699860) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 8265042148516679974936) (lf 14161207443) (lf 14161207443)) (node (lf 864796144030826654) (lf 9150503900445091135552) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202699612367) (lf 1103486373450989606) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440955) (lf 891806189405683744) (lf 3440955) (lf 3440955))) (node (node (lf 103364428988556) (lf 1117018059967332392) (lf 103364428988556) (lf 103364428988556)) (node (lf 12027628456416746422278) (lf 8634103159368411021388) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15504023753) (lf 1103503967650562116) (lf 15504023753) (lf 15504023753)) (node (lf 3441003) (lf 101166478983210) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630585349) (lf 14228185172) (lf 4630585349) (lf 4630585349)) (node (lf 7181017131) (lf 128655075131446) (lf 7181017131) (lf 7181017131)) (node (lf 12396644407632502292496) (lf 1130494775330652172) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114800375) (lf 6124985642184786214924) (lf 17114800375) (lf 17114800375))) (node (node (lf 253963) (lf 1144030862041055243) (lf 253963) (lf 253963)) (node (lf 135802505339063) (lf 9150449851752004452406) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287955625001034) (lf 137999044706330) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326223) (lf 999880487445659668) (lf 3326223) (lf 3326223))) (node (node (lf 10256524826167014998022) (lf 918828887084204072) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953551032) (lf 9371954901322555981888) (lf 12953551032) (lf 12953551032)) (node (lf 12986944728738600517664) (lf 1130511270018580522) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293511) (lf 828753601907441700) (lf 3293511) (lf 3293511))) (node (node (lf 6375858207) (lf 7379517379178834346028) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852101) (lf 9371972926716181774420) (lf 48933703852101) (lf 48933703852101)) (node (lf 13355929156955920744490) (lf 7305541231908302716936) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3219847) (lf 108857020432432) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 15704612970) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 123158724870216) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933972369429) (lf 137998641790996) (lf 48933972369429) (lf 48933972369429)) (node (lf 2089211) (lf 828752500785184780) (lf 2089211) (lf 2089211))) (node (node (lf 1302663) (lf 864774695634141208) (lf 1302663) (lf 1302663)) (node (lf 136901614297241) (lf 9150503894947532996662) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241869901) (lf 138002265882656) (lf 6241869901) (lf 6241869901)) (node (lf 3178785) (lf 882787994900496406) (lf 3178785) (lf 3178785))) (node (node (lf 48930482233367) (lf 15435874344) (lf 48930482233367) (lf 48930482233367)) (node (lf 1613893) (lf 8265096218100487585864) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 16442327088) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 855774094523088932) (lf 3391829) (lf 3391829))) (node (node (lf 2617548835) (lf 9371810775139363586092) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 9371981940512506298464) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2089191) (lf 8191029983444245594120) (lf 2089191) (lf 2089191)) (node (lf 83571943735320) (lf 891817185193279550) (lf 83571943735320) (lf 83571943735320))))) (node (node (node (node (lf 548869) (lf 327691) (lf 548869) (lf 548869)) (node (lf 125355399856260) (lf 9150539918246993887276) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114947140) (lf 1130493675550572552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007267) (lf 7305676339897124077576) (lf 2007267) (lf 2007267))) (node (node (lf 900799099506311300) (lf 1144014369970962486) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226795) (lf 139652204838996) (lf 12819226795) (lf 12819226795)) (node (lf 14161600663) (lf 137998776008726) (lf 14161600663) (lf 14161600663)) (node (lf 1148555360443547838) (lf 828744804740546580) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1204243) (lf 128653061865496) (lf 1204243) (lf 1204243)) (node (lf 4362592311) (lf 7527172407557188288576) (lf 4362592311) (lf 4362592311)) (node (lf 12913288357932668928030) (lf 1130512369127571492) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522861) (lf 855768596964950042) (lf 3522861) (lf 3522861))) (node (node (lf 10404368998033136959498) (lf 1035944469373550632) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377247941) (lf 8412670172889455689804) (lf 125908377247941) (lf 125908377247941)) (node (lf 1612353544697692230) (lf 1130514569895690302) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3391845) (lf 101166210547750) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597575) (lf 1008900883859898412) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 9371981911925203976236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 1130514566271811592) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 7305793433487435923464) (lf 958565) (lf 958565))) (node (node (lf 9887797121270329483274) (lf 1117002667811340360) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12282388643) (lf 128658296356966) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 1103473178505953306) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 882786895388868628) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 8265096191712208519192) (lf 1220629) (lf 1220629)) (node (lf 9371810785588483047582) (lf 8412670166292385923136) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9371954918371161129118) (lf 1103490771497566246) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3408193) (lf 12348751904) (lf 3408193) (lf 3408193))) (node (node (lf 990895282450497676) (lf 105564659515436) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 13490512067) (lf 9150639015030982262860) (lf 13490512067) (lf 13490512067)) (node (lf 2040037) (lf 134703462678598) (lf 2040037) (lf 2040037)) (node (lf 3482023) (lf 882798991359115306) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 14630469643) (lf 4630683653) (lf 4630683653)) (node (lf 129204361715875) (lf 112163071557696) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107603027) (lf 1103492968776024076) (lf 6107603027) (lf 6107603027)) (node (lf 2089207) (lf 7010429357724455305228) (lf 2089207) (lf 2089207))) (node (node (lf 385055) (lf 1144034160575987723) (lf 385055) (lf 385055)) (node (lf 105015642841239) (lf 8043681236124437119030) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 134701180551200) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 82466593570838) (lf 3162391) (lf 3162391))) (node (node (lf 100615985504407) (lf 1026915279751708712) (lf 100615985504407) (lf 100615985504407)) (node (lf 5033746499) (lf 9150620994035402981440) (lf 5033746499) (lf 5033746499)) (node (lf 15101313244) (lf 138000118448170) (lf 15101313244) (lf 15101313244)) (node (lf 3195211) (lf 828755800930730020) (lf 3195211) (lf 3195211))) (node (node (lf 12819095703) (lf 8633895976193365557292) (lf 12819095703) (lf 12819095703)) (node (lf 12101460473106039095364) (lf 9372062998708729348180) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15772246187) (lf 7305577260705321746440) (lf 15772246187) (lf 15772246187)) (node (lf 3441021) (lf 104465953325118) (lf 3441021) (lf 3441021)))) (node (node (node (lf 581639) (lf 17046757502) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 136352864600136) (lf 103915460059301) (lf 103915460059301)) (node (lf 51133264076821) (lf 1130507970007253012) (lf 51133264076821) (lf 51133264076821)) (node (lf 208914994790492) (lf 7453232280287582666764) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1695903) (lf 7527046284777389129752) (lf 1695903) (lf 1695903)) (node (lf 1116998273120780440) (lf 8412670160794827784246) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101305051) (lf 16845045792) (lf 15101305051) (lf 15101305051)) (node (lf 3326241) (lf 855766397941694486) (lf 3326241) (lf 3326241))) (node (node (lf 48929945329673) (lf 864791188308672552) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530505183301) (lf 8412697192288196706376) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 138003608223792) (lf 15772442819) (lf 15772442819)) (node (lf 3178841) (lf 882795692824231972) (lf 3178841) (lf 3178841))) (node (node (lf 12013838499) (lf 8265042159511796252716) (lf 12013838499) (lf 12013838499)) (node (lf 129206375243971) (lf 9371981942711529554020) (lf 129206375243971) (lf 129206375243971)) (node (lf 2089135) (lf 101164196823048) (lf 2089135) (lf 2089135)) (node (lf 864774695634010119) (lf 999903577189777470) (lf 864774695634010119) (lf 864774695634010119))))) (node (node (node (node (lf 286739) (lf 116557292929064) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 9150566939844758159404) (lf 56627600613411) (lf 56627600613411)) (node (lf 121509793800333) (lf 1130496974085505032) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023651) (lf 891787497708060680) (lf 2023651) (lf 2023651))) (node (node (lf 106507) (lf 954868683447631936) (lf 106507) (lf 106507)) (node (lf 1564847) (lf 128657491050586) (lf 1564847) (lf 1564847)) (node (lf 16577519767) (lf 1103492969447112726) (lf 16577519767) (lf 16577519767)) (node (lf 3227907) (lf 81367081943060) (lf 3227907) (lf 3227907))) (node (node (lf 5570224147) (lf 9371765728147973521432) (lf 5570224147) (lf 5570224147)) (node (lf 4228309039) (lf 9150485886046581620800) (lf 4228309039) (lf 4228309039)) (node (lf 140202833862875) (lf 134701180977188) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260721) (lf 891802890870751264) (lf 3260721) (lf 3260721))) (node (node (lf 120407194820755) (lf 1008926169741606952) (lf 120407194820755) (lf 120407194820755)) (node (lf 8412670172896167502018) (lf 8265123241897275113548) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007335) (lf 1103503967247908926) (lf 15504007335) (lf 15504007335)) (node (lf 3539301) (lf 882796792335859750) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335443) (lf 1053936880133685292) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 105565330604086) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972615) (lf 137997836812296) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 891787498379329544) (lf 2007253) (lf 2007253))) (node (node (lf 13758505101) (lf 1026932874555457612) (lf 13758505101) (lf 13758505101)) (node (lf 34638307581975) (lf 139653681234026) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 137999044444186) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 999900282278887444) (lf 3244301) (lf 3244301))) (node (node (lf 10268876947) (lf 8486511163792654336024) (lf 10268876947) (lf 10268876947)) (node (lf 175926223028272) (lf 9371900858127027437632) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690051105) (lf 134701315129382) (lf 53332690051105) (lf 53332690051105)) (node (lf 3547567) (lf 999903577189629984) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 119858310889516) (lf 2214846487) (lf 2214846487)) (node (lf 8486430125394151096454) (lf 8412697198885266473044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136354878750920) (lf 134703731114058) (lf 136354878750920) (lf 136354878750920)) (node (lf 3375481) (lf 12348751920) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074084997) (lf 15033171979) (lf 11074084997) (lf 11074084997)) (node (lf 1053936882281627786) (lf 125357211287616) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14295916739) (lf 1130485979774369812) (lf 14295916739) (lf 14295916739)) (node (lf 2023607) (lf 666609716033650700) (lf 2023607) (lf 2023607))) (node (node (lf 1187979) (lf 1117015861950873696) (lf 1187979) (lf 1187979)) (node (lf 7010591510958326464662) (lf 8633977046484216512566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 138000118136864) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 999881586956828694) (lf 3293463) (lf 3293463))) (node (node (lf 12282159251) (lf 12214255656) (lf 12282159251) (lf 12282159251)) (node (lf 14161584323) (lf 9372062987713613070400) (lf 14161584323) (lf 14161584323)) (node (lf 1843420) (lf 16443179056) (lf 1843420) (lf 1843420)) (node (lf 3457357) (lf 855774093315014692) (lf 3457357) (lf 3457357))) (node (node (lf 35736342749209) (lf 7527136367765052981292) (lf 35736342749209) (lf 35736342749209)) (node (lf 13490512009) (lf 9371954915616207143002) (lf 13490512009) (lf 13490512009)) (node (lf 7315742765) (lf 5682272789415183171592) (lf 7315742765) (lf 7315742765)) (node (lf 3359103) (lf 107764488208452) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1630343) (lf 864791188308672523) (lf 1630343) (lf 1630343)) (node (lf 95119165653132) (lf 123158993305676) (lf 95119165653132) (lf 95119165653132)) (node (lf 102762974726248130400632852) (lf 134700107235348) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007229) (lf 765688908372852748) (lf 2007229) (lf 2007229))) (node (node (lf 1140957193) (lf 8412490000317058220056) (lf 1140957193) (lf 1140957193)) (node (lf 4228276267) (lf 9150566945342316298294) (lf 4228276267) (lf 4228276267)) (node (lf 15101305045) (lf 1130494776941264932) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 82469278318614) (lf 3227943) (lf 3227943))) (node (node (lf 84122774184073) (lf 981890277923356712) (lf 84122774184073) (lf 84122774184073)) (node (lf 55531042021381) (lf 8486511190180933402696) (lf 55531042021381) (lf 55531042021381)) (node (lf 59930162520133) (lf 134703463465030) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391835) (lf 90165859713060) (lf 3391835) (lf 3391835))) (node (node (lf 15235080355) (lf 9371846803936382615596) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 137997837049864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114652879) (lf 999873890375434248) (lf 17114652879) (lf 17114652879)) (node (lf 918817895927611416) (lf 909834882774548548) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 1106053) (lf 136348770959400) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 8634085127377715462188) (lf 56628540203047) (lf 56628540203047)) (node (lf 990904631520952460) (lf 138001058430984) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056403) (lf 882806691161735176) (lf 2056403) (lf 2056403))) (node (node (lf 1155211) (lf 1144019866924613643) (lf 1155211) (lf 1155211)) (node (lf 11215841098488869093392) (lf 126458870415456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135254024700054) (lf 134700241453078) (lf 135254024700054) (lf 135254024700054)) (node (lf 3449251) (lf 999880487445200916) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 8412580072309605793816) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117047) (lf 8265060184905422045248) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321375) (lf 134701314867238) (lf 15101321375) (lf 15101321375)) (node (lf 3424567) (lf 91264834125856) (lf 3424567) (lf 3424567))) (node (node (lf 12684845197) (lf 1035951066443415592) (lf 12684845197) (lf 12684845197)) (node (lf 8412670172895966150788) (lf 9371927886321861476428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 134703328395332) (lf 15503777959) (lf 15503777959)) (node (lf 3457383) (lf 101166478655530) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1089541) (lf 12886040640) (lf 1089541) (lf 1089541)) (node (lf 1333091880732508196) (lf 119858981978166) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 53331750395977) (lf 1130484879725854732) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 5534689831825006821388) (lf 8121147447) (lf 8121147447))) (node (node (lf 13758734477) (lf 1035944471588290644) (lf 13758734477) (lf 13758734477)) (node (lf 101717107957927) (lf 7822284278442500816950) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398212635) (lf 1130511268944838682) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211535) (lf 891794095985967124) (lf 3211535) (lf 3211535))) (node (node (lf 14295408773) (lf 9371999915328597213208) (lf 14295408773) (lf 14295408773)) (node (lf 106115624304824) (lf 8412724209487914467392) (lf 106115624304824) (lf 106115624304824)) (node (lf 53332555800609) (lf 1130525563401519142) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162439) (lf 108857557303328) (lf 3162439) (lf 3162439))) (node (node (lf 4228112411) (lf 128654404042796) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 9150593983432754987092) (lf 40136939708425) (lf 40136939708425)) (node (lf 58830516477995) (lf 134705073340496) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473785) (lf 891820483057057840) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221601413) (lf 15436144742) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 139650862661696) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728659) (lf 1103472078591655956) (lf 1728659) (lf 1728659)) (node (lf 1693419988264583256) (lf 7453160222693544607756) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695889) (lf 1144042956669141003) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 8043699250522946633782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 134702925594656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522841) (lf 828753600967917590) (lf 3522841) (lf 3522841))) (node (node (lf 18143619768341) (lf 14227767336) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235342531) (lf 8412634141893413404744) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 134703462531120) (lf 7181492323) (lf 7181492323)) (node (lf 3244369) (lf 855785095276511268) (lf 3244369) (lf 3244369))) (node (node (lf 10625756950164884619280) (lf 8412580083304722071596) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 58829979623499) (lf 8634103170363527299168) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925351) (lf 828744803935240200) (lf 1925351) (lf 1925351)) (node (lf 3473791) (lf 111063023091786) (lf 3473791) (lf 3473791)))) (node (node (node (lf 79790579942186610048679940) (lf 954863185889493046) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1433647) (lf 136353133035596) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 1130488178931875862) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975096895) (lf 101164465717260) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 2214731785) (lf 105563317338136) (lf 2214731785) (lf 2214731785)) (node (lf 172627486720042) (lf 9150593966940080570422) (lf 172627486720042) (lf 172627486720042)) (node (lf 1810645) (lf 137999715532836) (lf 1810645) (lf 1810645)) (node (lf 3408169) (lf 828753601236353050) (lf 3408169) (lf 3408169))) (node (node (lf 828746454143238280) (lf 1144024264971190312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 117111747289283) (lf 8634103157169387765832) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076771388835266596) (lf 16443179088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3318163) (lf 101166210220070) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 8412634126500250615852) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 1130484879457419272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974947) (lf 738665111048454152) (lf 974947) (lf 974947)) (node (lf 1008889888743620632) (lf 122052099637328) (lf 1008889888743620632) (lf 1008889888743620632)))))) (node (node (node (node (node (lf 90117) (lf 1143997876691730443) (lf 90117) (lf 90117)) (node (lf 94569074278532) (lf 8265096202707324796972) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928551710789) (lf 134699301470216) (lf 59928551710789) (lf 59928551710789)) (node (lf 13651122103079349665842) (lf 747672310303211528) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 110511187435657) (lf 1053942377691824182) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 1098999269653250196) (lf 1130494776001740822) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783967) (lf 5682272796012252938260) (lf 17114783967) (lf 17114783967))) (node (node (lf 5436219409) (lf 123155503644696) (lf 5436219409) (lf 5436219409)) (node (lf 1581245) (lf 9371981917422762115126) (lf 1581245) (lf 1581245)) (node (lf 69825498701855) (lf 1103489671851704356) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 7453250302382673575962) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 981901273039798312) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 9372062992111659581512) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 1130511271360757822) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 891813892429758502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138823) (lf 918828891312324652) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 9371972904725949218860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 1103490769484300296) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 7305766411889671651336) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9887652990688889487364) (lf 1008916277022687304) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 450611) (lf 128658162139236) (lf 450611) (lf 450611)) (node (lf 53332287332377) (lf 137999044313114) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 747678907372978196) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 9150485864056349065240) (lf 12013756563) (lf 12013756563)) (node (lf 1144019871287656622) (lf 9371864829330008408128) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202699612319) (lf 1130507971215212582) (lf 140202699612319) (lf 140202699612319)) (node (lf 3473723) (lf 107756703318048) (lf 3473723) (lf 3473723))) (node (node (lf 120956615032972) (lf 1117021358502264872) (lf 120956615032972) (lf 120956615032972)) (node (lf 98531217785703672605851654) (lf 9150611993433217990732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040039) (lf 1130514570432561222) (lf 2040039) (lf 2040039)) (node (lf 3457387) (lf 855777393594843178) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409392645) (lf 14227767307) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 136351656640566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502259728) (lf 1130496974353940492) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040055) (lf 6272559594774731063308) (lf 2040055) (lf 2040055))) (node (node (lf 385035) (lf 1008926172627337306) (lf 385035) (lf 385035)) (node (lf 101717107859607) (lf 9371810780636921724982) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625000986) (lf 134700509888538) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178773) (lf 6125012669280108625942) (lf 3178773) (lf 3178773))) (node (node (lf 10256632915856673923078) (lf 954857684640038952) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1597507) (lf 8634103152771341254720) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600452128) (lf 1130512369530224682) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3342663) (lf 7305658340891777351716) (lf 3342663) (lf 3342663))) (node (node (lf 10671579287) (lf 7527091331768779194412) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 9371981933915436531796) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630361895557480490) (lf 6124985639985762959368) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3375485) (lf 108857557303344) (lf 3375485) (lf 3375485)))) (node (node (node (lf 73735) (lf 16644104312) (lf 73735) (lf 73735)) (node (lf 11068532859376786292772) (lf 125357748158536) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132995625029) (lf 134702523645972) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056427) (lf 7010501415318493364236) (lf 2056427) (lf 2056427))) (node (node (lf 1433735) (lf 94568200896536) (lf 1433735) (lf 1433735)) (node (lf 136902151184537) (lf 9371864823832450269238) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510321749) (lf 16442327072) (lf 6510321749) (lf 6510321749)) (node (lf 3211553) (lf 891795194289455126) (lf 3211553) (lf 3211553))) (node (node (lf 48929945346057) (lf 15704342568) (lf 48929945346057) (lf 48929945346057)) (node (lf 46734143692867) (lf 8412670170690432434248) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789603) (lf 16844980272) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 855774095059959844) (lf 3424597) (lf 3424597))) (node (node (lf 2886000675) (lf 7527172396562072010796) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 9150639026026098540640) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892559) (lf 693629111553441800) (lf 1892559) (lf 1892559)) (node (lf 10201653272) (lf 891817185730150462) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 155659) (lf 100064618266664) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 9371900847131911159852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939107644646129676) (lf 1103473177297993736) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007251) (lf 765686709349597192) (lf 2007251) (lf 2007251))) (node (node (lf 900803497552822404) (lf 900825483422728199) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433771) (lf 123159932829786) (lf 1433771) (lf 1433771)) (node (lf 16577716423) (lf 1130507970141470742) (lf 16577716423) (lf 16577716423)) (node (lf 3162371) (lf 675621313334919188) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 136349643374616) (lf 1543675923) (lf 1543675923)) (node (lf 4362592303) (lf 7822320312737077985344) (lf 4362592303) (lf 4362592303)) (node (lf 12913288357382577569822) (lf 1103492970386636836) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178801) (lf 891797393983979546) (lf 3178801) (lf 3178801))) (node (node (lf 10671579283) (lf 1053958868151468072) (lf 10671579283) (lf 10671579283)) (node (lf 117111747289221) (lf 8634031101774372962380) (lf 117111747289221) (lf 117111747289221)) (node (lf 1612353544697692198) (lf 138001460625470) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3424613) (lf 999900283486847014) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204363) (lf 1026915279751708683) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 9150638997438796218412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 134699301863432) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 882780299124572168) (lf 958549) (lf 958549))) (node (node (lf 9887797121270329483268) (lf 1144024265575612488) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12282388627) (lf 136354877866086) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 1130494776270176282) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 81369229557780) (lf 3326217) (lf 3326217))) (node (node (lf 1243006692703223812) (lf 8486457120597125791768) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1144019320927797406) (lf 8486457142587358347328) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1843297) (lf 1130512369261789222) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 122058139484192) (lf 3440961) (lf 3440961))) (node (node (lf 120958896734348) (lf 109962706092076) (lf 120958896734348) (lf 120958896734348)) (node (lf 15503794375) (lf 9371999943915899535436) (lf 15503794375) (lf 15503794375)) (node (lf 1876169) (lf 1130525565549002822) (lf 1876169) (lf 1876169)) (node (lf 3359091) (lf 8191237167718802685994) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630814725) (lf 14630871130) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 116561118134336) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107586627) (lf 1130514566540247052) (lf 6107586627) (lf 6107586627)) (node (lf 17114783927) (lf 7231790286609372577804) (lf 17114783927) (lf 17114783927))) (node (node (lf 647199) (lf 1026943869671735392) (lf 647199) (lf 647199)) (node (lf 100617327796375) (lf 8265042165009354391606) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066907) (lf 134701314785312) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 101165136347158) (lf 3211543) (lf 3211543))) (node (node (lf 10671562903) (lf 1053936877918584872) (lf 10671562903) (lf 10671562903)) (node (lf 5570617411) (lf 9371981922920320254016) (lf 5570617411) (lf 5570617411)) (node (lf 15101313244) (lf 134701583630378) (lf 15101313244) (lf 15101313244)) (node (lf 3244363) (lf 7010528450110397169700) (lf 3244363) (lf 3244363))) (node (node (lf 14966579351) (lf 9150404810258172526636) (lf 14966579351) (lf 14966579351)) (node (lf 12101460473106039078920) (lf 8412724223781565628506) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1126029114627145898) (lf 666607517010395144) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3473789) (lf 104465953390654) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1122439) (lf 17046683659) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 139651399532616) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 1130514567077117972) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056413) (lf 828755799320117260) (lf 2056413) (lf 2056413))) (node (node (lf 1695919) (lf 7822194189957278826520) (lf 1695919) (lf 1695919)) (node (lf 136351858475160) (lf 8486457137089800208438) (lf 136351858475160) (lf 136351858475160)) (node (lf 14832853205) (lf 134705073340448) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 882787996242837526) (lf 3195173) (lf 3195173))) (node (node (lf 48930482233353) (lf 900819985864507432) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042054213) (lf 8634058121173113978952) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 134702926594110) (lf 15772442787) (lf 15772442787)) (node (lf 3277145) (lf 8191237164420267802660) (lf 3277145) (lf 3277145))) (node (node (lf 15235063971) (lf 8412616112101741101100) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 9150639028225121796196) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114685671) (lf 891787497707929608) (lf 17114685671) (lf 17114685671)) (node (lf 864774700399067160) (lf 999903577189843006) (lf 864774700399067160) (lf 864774700399067160))))) (node (node (node (node (lf 548883) (lf 123154362794024) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 9371927868729675431980) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960038027460) (lf 134699301601288) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023635) (lf 74772159791112) (lf 2023635) (lf 2023635))) (node (node (lf 221195) (lf 1008911878976176192) (lf 221195) (lf 221195)) (node (lf 35737416622125) (lf 136354072559706) (lf 35737416622125) (lf 35737416622125)) (node (lf 135254830104774) (lf 1130514567211335702) (lf 135254830104774) (lf 135254830104774)) (node (lf 3252619) (lf 101165002129428) (lf 3252619) (lf 3252619))) (node (node (lf 5570256915) (lf 7379562404179991855128) (lf 5570256915) (lf 5570256915)) (node (lf 8523341879) (lf 9371846814931498893376) (lf 8523341879) (lf 8523341879)) (node (lf 123710025195679) (lf 1103503965503078436) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309873) (lf 90165859352608) (lf 3309873) (lf 3309873))) (node (node (lf 981871590588432522) (lf 1053962166686400552) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 7822338331541218279556) (lf 8412697194487219961932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892551) (lf 1130525565012131902) (lf 1892551) (lf 1892551)) (node (lf 3359079) (lf 891803991053746214) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597587) (lf 12214919222) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 109963377180726) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695943) (lf 1103503963624030216) (lf 1695943) (lf 1695943)) (node (lf 2023543) (lf 891787498916200456) (lf 2023543) (lf 2023543))) (node (node (lf 112711552868493) (lf 1053954470104891403) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578662) (lf 139654620758136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691792317210304249880) (lf 134702523695130) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260685) (lf 855765298430066708) (lf 3260685) (lf 3260685))) (node (node (lf 14295408787) (lf 9150593950447406153752) (lf 14295408787) (lf 14295408787)) (node (lf 175926223028256) (lf 8265123235300205346880) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018385) (lf 137999850012710) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195205) (lf 891820483057057824) (lf 3195205) (lf 3195205))) (node (node (lf 4228128799) (lf 123156845821996) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 9150566961834990714964) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 138002265997386) (lf 1925227) (lf 1925227)) (node (lf 3408249) (lf 122058139484208) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221568645) (lf 15033524320) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981793255562) (lf 126456722931776) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916691) (lf 1130488178797658132) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 666609716570521612) (lf 2039929) (lf 2039929))) (node (node (lf 1187975) (lf 1144037459715145824) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925158) (lf 9150485880549023481910) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 16442064928) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 828752501456273430) (lf 3326231) (lf 3326231))) (node (node (lf 12282224791) (lf 12885426216) (lf 12282224791) (lf 12282224791)) (node (lf 15235326147) (lf 7822338331533634011208) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 134702925594672) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 891802890870849572) (lf 3490125) (lf 3490125))) (node (node (lf 35736342700049) (lf 7822284272944942678060) (lf 35736342700049) (lf 35736342700049)) (node (lf 13490495625) (lf 9150621008329054142554) (lf 13490495625) (lf 13490495625)) (node (lf 7315693645) (lf 675614713043927048) (lf 7315693645) (lf 7315693645)) (node (lf 3383707) (lf 107764488273988) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 900819990092513334) (lf 1122313) (lf 1122313)) (node (lf 103365704237196) (lf 125358016593996) (lf 103365704237196) (lf 103365704237196)) (node (lf 102762974726246480931749908) (lf 137998642118676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1810621) (lf 855760899175481356) (lf 1810621) (lf 1810621))) (node (node (lf 2214731789) (lf 9150359763266782461976) (lf 2214731789) (lf 2214731789)) (node (lf 4228276251) (lf 9371927874227233570870) (lf 4228276251) (lf 4228276251)) (node (lf 15101305037) (lf 1103475378200330276) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 747682203089240090) (lf 3260711) (lf 3260711))) (node (node (lf 101715094462613) (lf 1008911876090232872) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926090784102505085681668) (lf 8634085142770878251080) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134604257418382426180) (lf 138001998348358) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440987) (lf 828755801064947750) (lf 3440987) (lf 3440987))) (node (node (lf 12013887651) (lf 7822338316140471222316) (lf 12013887651) (lf 12013887651)) (node (lf 8634004080183119200394) (lf 1103458883646619656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114652847) (lf 828752500516749320) (lf 17114652847) (lf 17114652847)) (node (lf 954846692946640920) (lf 107758045757508) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 1138821) (lf 11543085067) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 9150593961442522431532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120960037978252) (lf 1103486371437723656) (lf 120960037978252) (lf 120960037978252)) (node (lf 2056371) (lf 891813890416492552) (lf 2056371) (lf 2056371))) (node (node (lf 1269899) (lf 918844280247222279) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681342992) (lf 128657893703776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830006422) (lf 137998776336406) (lf 135254830006422) (lf 135254830006422)) (node (lf 3514795) (lf 828752501322055700) (lf 3514795) (lf 3514795))) (node (node (lf 14161191059) (lf 8633941001194523066392) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117039) (lf 8412634137495366893632) (lf 140200686117039) (lf 140200686117039)) (node (lf 14967070927) (lf 137999849750566) (lf 14967070927) (lf 14967070927)) (node (lf 3522871) (lf 91265370996768) (lf 3522871) (lf 3522871))) (node (node (lf 14832328845) (lf 1053965465221333032) (lf 14832328845) (lf 14832328845)) (node (lf 8412670172896167501956) (lf 8412724216084984234060) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15503777959) (lf 138001863278660) (lf 15503777959) (lf 15503777959)) (node (lf 3539303) (lf 855777391849898026) (lf 3539303) (lf 3539303)))) (node (node (node (lf 872488965) (lf 13422878792) (lf 872488965) (lf 872488965)) (node (lf 1333088032240467976) (lf 123157516910646) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 53331750363153) (lf 134699569905676) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800679) (lf 5682263784414951669772) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046280383705464964) (lf 1053958868151468043) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107957911) (lf 8043645207327418089526) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909905995) (lf 1130512368456482842) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 909808493958610964) (lf 3244303) (lf 3244303))) (node (node (lf 954846693886673028) (lf 11543085096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115624304824) (lf 8486511185782886891584) (lf 106115624304824) (lf 106115624304824)) (node (lf 53332555735073) (lf 138000118186026) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211591) (lf 5906235424) (lf 3211591) (lf 3211591))) (node (node (lf 6375596059) (lf 136350985551916) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852103) (lf 9371954912317672259668) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630362445917470794) (lf 138003608223824) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3506553) (lf 107757508788272) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074183301) (lf 15435874315) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416811) (lf 112163608428616) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698569923) (lf 1103473178103300116) (lf 14698569923) (lf 14698569923)) (node (lf 206716307144792) (lf 6272586616372495335436) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1302667) (lf 1144050653854679160) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 8265060179407863906358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 138001460477984) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 7305658333195195957270) (lf 3162395) (lf 3162395))) (node (node (lf 13745439023113) (lf 14630469672) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 8633995070778330677320) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 138001997414448) (lf 6913024067) (lf 6913024067)) (node (lf 3260753) (lf 101166076264484) (lf 3260753) (lf 3260753))) (node (node (lf 10625756967207516225552) (lf 8486367059599694495788) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 58829979639883) (lf 9150612004428334268512) (lf 58829979639883) (lf 58829979639883)) (node (lf 2089195) (lf 7305586267904576503816) (lf 2089195) (lf 2089195)) (node (lf 3506559) (lf 12348751952) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79791760533807327459983364) (lf 981884783653765174) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 139651667968076) (lf 3288719403) (lf 3288719403)) (node (lf 1098999269653364932) (lf 134700240994326) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 210015244697694) (lf 7453340366678639755276) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 3288473609) (lf 109961363914776) (lf 3288473609) (lf 3288473609)) (node (lf 172627486720026) (lf 9371954895824997842998) (lf 172627486720026) (lf 172627486720026)) (node (lf 1810637) (lf 134702523777060) (lf 1810637) (lf 1810637)) (node (lf 3424553) (lf 765696602269892634) (lf 3424553) (lf 3424553))) (node (node (lf 84122707067016) (lf 954875276826345512) (lf 84122707067016) (lf 84122707067016)) (node (lf 125907840311491) (lf 9371972920119112007752) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604257418382180388) (lf 16443179096) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3342687) (lf 891803990382477350) (lf 3342687) (lf 3342687))) (node (node (lf 55528357437477) (lf 8633995055385167888428) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 1103464381204840456) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 738665111585325064) (lf 974931) (lf 974931)) (lf 1035911486239457304))))) (node (node (node (node (node (lf 155653) (lf 94560953106443) (lf 155653) (lf 155653)) (node (lf 125355869642914) (lf 8412670155297269645356) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 137997836353544) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 747672310840082440) (lf 2023669) (lf 2023669))) (node (node (lf 684626317392527492) (lf 1116992772206690358) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243495) (lf 128657088397396) (lf 4228243495) (lf 4228243495)) (node (lf 14967005383) (lf 1130496975025029142) (lf 14967005383) (lf 14967005383)) (node (lf 17114783935) (lf 6124994653782087483412) (lf 17114783935) (lf 17114783935))) (node (node (lf 9731940489) (lf 125354526933016) (lf 9731940489) (lf 9731940489)) (node (lf 1548461) (lf 9371999931821271629878) (lf 1548461) (lf 1548461)) (node (lf 69825364451407) (lf 1130511269615927332) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 101165404913690) (lf 3244331) (lf 3244331))) (node (node (lf 6107160603) (lf 1008922871206674472) (lf 6107160603) (lf 6107160603)) (node (lf 125908377215173) (lf 8043735291414593568844) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099004218327990436) (lf 1130512370872401982) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539297) (lf 909828290939273254) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1204359) (lf 954857688331354156) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 8634112148975479734316) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 1130512367248523272) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 855758701360300040) (lf 2007157) (lf 2007157))) (node (node (lf 9887797105876965343236) (lf 1035937874518523976) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 417827) (lf 136354743648356) (lf 417827) (lf 417827)) (node (lf 66526426865737) (lf 1103472078994309146) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 747678907909849108) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 9371846792941266337816) (lf 14161240211) (lf 14161240211)) (node (lf 1144019871287656606) (lf 8043735284817523802176) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 17114587343) (lf 1103489671985922086) (lf 17114587343) (lf 17114587343)) (node (lf 3350935) (lf 108856349163552) (lf 3350935) (lf 3350935))) (node (node (lf 120958896783508) (lf 1144050653250650152) (lf 120958896783508) (lf 120958896783508)) (node (lf 12027736546106405347334) (lf 9371972922318135263308) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1892553) (lf 134703462613062) (lf 1892553) (lf 1892553)) (node (lf 3506539) (lf 7305793452179133595690) (lf 3506539) (lf 3506539)))) (node (node (node (lf 2483134469) (lf 14228217940) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 139650191573046) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396644407632368042000) (lf 134702523580428) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16712130743) (lf 666609713886167052) (lf 16712130743) (lf 16712130743))) (node (node (lf 647179) (lf 1026940571136852058) (lf 647179) (lf 647179)) (node (lf 135802102669479) (lf 7527172402059630149686) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955624935450) (lf 137999044771866) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195157) (lf 6272586621870053474326) (lf 3195157) (lf 3195157))) (node (node (lf 10256632915856606773254) (lf 981879282806915112) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4765294659) (lf 9371972915721065496640) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738332016672) (lf 1103492970789290026) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3457353) (lf 747687703466000420) (lf 3457353) (lf 3457353))) (node (node (lf 12819095707) (lf 8264961094718503436332) (lf 12819095707) (lf 12819095707)) (node (lf 48933166948361) (lf 9150639019429028773972) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772442827) (lf 666607514862911496) (lf 15772442827) (lf 15772442827)) (node (lf 3391869) (lf 5906235440) (lf 3391869) (lf 3391869)))) (node (node (node (lf 188423) (lf 16643981323) (lf 188423) (lf 188423)) (node (lf 11068532857727317475340) (lf 126457259802696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 46734814781461) (lf 138001058529300) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056411) (lf 738667310608580620) (lf 2056411) (lf 2056411))) (node (node (lf 1695879) (lf 7084324427007554584600) (lf 1695879) (lf 1695879)) (node (lf 105565532897432) (lf 8043735279319965663286) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321741) (lf 16844980256) (lf 6510321741) (lf 6510321741)) (node (lf 3244321) (lf 101165136805910) (lf 3244321) (lf 3244321))) (node (node (lf 18143619751945) (lf 16643981352) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042021443) (lf 9150539933640156676168) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 16442392624) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 7305793448880598712356) (lf 3473749) (lf 3473749))) (node (node (lf 11208532131) (lf 7822320301741961707564) (lf 11208532131) (lf 11208532131)) (node (lf 129206509478091) (lf 9371999954911015813216) (lf 129206509478091) (lf 129206509478091)) (node (lf 1892527) (lf 6272586614173472079880) (lf 1892527) (lf 1892527)) (node (lf 10201686040) (lf 909831583702794302) (lf 10201686040) (lf 10201686040))))) (node (node (node (node (lf 286731) (lf 109960223064104) (lf 286731) (lf 286731)) (node (lf 125355869642884) (lf 8265123224305089069100) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939109294114897932) (lf 1130494775062216712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007219) (lf 101164196954120) (lf 2007219) (lf 2007219))) (node (node (lf 900803498022609030) (lf 900825487650652224) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819226791) (lf 125358956118106) (lf 12819226791) (lf 12819226791)) (node (lf 14966907031) (lf 1103489670912180246) (lf 14966907031) (lf 14966907031)) (node (lf 3187075) (lf 8191029990041315360788) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 139648178307096) (lf 1812111379) (lf 1812111379)) (node (lf 8523358271) (lf 8043681241621995257920) (lf 8523358271) (lf 8523358271)) (node (lf 15101321435) (lf 1130514568150859812) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 101166075904032) (lf 3211569) (lf 3211569))) (node (node (lf 14698143899) (lf 1117009263874179112) (lf 14698143899) (lf 14698143899)) (node (lf 125907840311429) (lf 9150539935839179931724) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400238163494748198) (lf 134702925807678) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457381) (lf 7231979452087373643814) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335435) (lf 1026915282369413164) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652230) (lf 9371999926323713490988) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 137997836746760) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 882780299661443080) (lf 2040053) (lf 2040053))) (node (node (lf 9731940485) (lf 981896878281670732) (lf 9731940485) (lf 9731940485)) (node (lf 100067571941522) (lf 139653412798566) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287234073) (lf 1130496975293464602) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 101165002522644) (lf 3178765) (lf 3178765))) (node (node (lf 10182981044251920580612) (lf 9150539907251877609496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581121) (lf 8634031095177303195712) (lf 1581121) (lf 1581121)) (node (lf 53332690051161) (lf 1103492970520854566) (lf 53332690051161) (lf 53332690051161)) (node (lf 3506497) (lf 104458973855776) (lf 3506497) (lf 3506497))) (node (node (lf 1302559) (lf 112161729380396) (lf 1302559) (lf 1302559)) (node (lf 15503777987) (lf 9372062994310682837068) (lf 15503777987) (lf 15503777987)) (node (lf 16711983305) (lf 134703731048522) (lf 16711983305) (lf 16711983305)) (node (lf 3391859) (lf 891806190613872682) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9463472261) (lf 15033171975) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 119859653066816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1745107) (lf 134699570364428) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 7305577262904345001996) (lf 2023655) (lf 2023655))) (node (node (lf 647215) (lf 1035951068658057312) (lf 647215) (lf 647215)) (node (lf 105015642742935) (lf 8412616117599299239990) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 137999849668640) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 891795194289324054) (lf 3227927) (lf 3227927))) (node (node (lf 12282175639) (lf 1116987273641295912) (lf 12282175639) (lf 12282175639)) (node (lf 13356277955) (lf 9150639008433912496192) (lf 13356277955) (lf 13356277955)) (node (lf 15101313244) (lf 138000118513706) (lf 15101313244) (lf 15101313244)) (node (lf 3342667) (lf 765702102512386084) (lf 3342667) (lf 3342667))) (node (node (lf 14966841503) (lf 9371765739143089799212) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 8486511200076538052698) (lf 13490512069) (lf 13490512069)) (node (lf 7315742821) (lf 666607517547266056) (lf 7315742821) (lf 7315742821)) (node (lf 3506557) (lf 999903583229689918) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1237127) (lf 17046790270) (lf 1237127) (lf 1237127)) (node (lf 103915460059277) (lf 116561923440716) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132995510293) (lf 134700107169812) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056381) (lf 7010528436916257636364) (lf 2056381) (lf 2056381))) (node (node (lf 7600842271574581133446) (lf 8043555118842196099096) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1116998273120780440) (lf 9150539923744552026166) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14832853197) (lf 138003608223776) (lf 14832853197) (lf 14832853197)) (node (lf 3162407) (lf 891795194960723990) (lf 3162407) (lf 3162407))) (node (node (lf 10330573015638421454868) (lf 1144014369366392872) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 46734143692805) (lf 9150566955237920948296) (lf 46734143692805) (lf 46734143692805)) (node (lf 8634112179769926238370) (lf 138001461477438) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342681) (lf 891802891542118436) (lf 3342681) (lf 3342681))) (node (node (lf 11476983971) (lf 8633977040986658373676) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 9150639029324633423974) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114685647) (lf 74772159660040) (lf 17114685647) (lf 17114685647)) (node (lf 900803497418096664) (lf 891820483728162884) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 548899) (lf 125353386082344) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 8412724198492798189612) (lf 56628003282983) (lf 56628003282983)) (node (lf 112713499443340) (lf 137997836484616) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023603) (lf 74772696662024) (lf 2023603) (lf 2023603))) (node (node (lf 352267) (lf 1116998269764829248) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 139652607492186) (lf 35737416605737) (lf 35737416605737)) (node (lf 122059885166742) (lf 134700241387542) (lf 122059885166742) (lf 122059885166742)) (node (lf 3318163) (lf 891794094777696276) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 7822284261949826400280) (lf 10134659219) (lf 10134659219)) (node (lf 106115691372719) (lf 7822338327135587500096) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321423) (lf 1130525563267301412) (lf 15101321423) (lf 15101321423)) (node (lf 3359031) (lf 101166210138144) (lf 3359031) (lf 3359031))) (node (node (lf 10403094669) (lf 1117012562409111592) (lf 10403094669) (lf 10403094669)) (node (lf 8412634141899923931268) (lf 8634058123372137234508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892519) (lf 1130512371275055172) (lf 1892519) (lf 1892519)) (node (lf 3408231) (lf 891803991590617126) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597603) (lf 12214255627) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 112162400469046) (lf 26940786663433) (lf 26940786663433)) (node (lf 1827023) (lf 1130525561388253192) (lf 1827023) (lf 1827023)) (node (lf 8523817079) (lf 74772696924168) (lf 8523817079) (lf 8523817079))) (node (node (lf 11610988677) (lf 1053954472319729740) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544503578646) (lf 7379562420672666271798) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 138001058578458) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 882786896194338836) (lf 3326221) (lf 3326221))) (node (node (lf 10268876933) (lf 9371972893730832941080) (lf 10268876933) (lf 10268876933)) (node (lf 175926222913568) (lf 9150566950839874437184) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018337) (lf 134701315194918) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227973) (lf 107757508788256) (lf 3227973) (lf 3227973))) (node (node (lf 6375612447) (lf 125355869110316) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 9371927890719907987540) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930565173291) (lf 1130525565817438282) (lf 59930565173291) (lf 59930565173291)) (node (lf 3424633) (lf 104458973855792) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000375941) (lf 15301640203) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 128655746220096) (lf 1417261) (lf 1417261)) (node (lf 1794259) (lf 134700106776596) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583256) (lf 8191020978444014092300) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302673) (lf 1053967664244621323) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925142) (lf 9371846809433940754486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 16844718112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424537) (lf 7231862349700968775702) (lf 3424537) (lf 3424537))) (node (node (lf 6715326495144419672198) (lf 13422362664) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13624729795) (lf 8043699260418551283784) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 138001460478000) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 90165322580004) (lf 3178833) (lf 3178833))) (node (node (lf 53330676293657) (lf 8043645201829859950636) (lf 53330676293657) (lf 53330676293657)) (node (lf 110514207752328) (lf 9372063002007264231514) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315693613) (lf 6124994647185017716744) (lf 7315693613) (lf 7315693613)) (node (lf 3408255) (lf 108863999836230) (lf 3408255) (lf 3408255)))) (node (node (node (lf 40134926016521) (lf 918834388870463542) (lf 40134926016521) (lf 40134926016521)) (node (lf 846771849111306380) (lf 126457528238156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400518164) (lf 1103503964429336596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 137455329837244) (lf 76971719917580) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 3288473613) (lf 9371720692151699734552) (lf 3288473613) (lf 3288473613)) (node (lf 4228210715) (lf 8412724203990356328502) (lf 4228210715) (lf 4228210715)) (node (lf 1843421) (lf 1130496975964553252) (lf 1843421) (lf 1843421)) (node (lf 3309863) (lf 765696601867157530) (lf 3309863) (lf 3309863))) (node (node (lf 101715094462601) (lf 1144019866924613672) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681079912863791333380) (lf 9150593976835685220424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382426148) (lf 134703731900490) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490139) (lf 7231889380094826070054) (lf 3490139) (lf 3490139))) (node (node (lf 15235113123) (lf 8043699245025388494892) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478226456714) (lf 1130480481410842632) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1144042963649282222) (lf 7231862342004387381256) (lf 1144042963649282222) (lf 1144042963649282222)) (node (lf 981868290710913048) (lf 108857557385286) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 1204357) (lf 11543863340) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 9371954890327439704108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1130507969201946632) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 101164197216264) (lf 1859795) (lf 1859795))) (node (node (lf 1400971) (lf 954873081225707592) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681310224) (lf 136354475212896) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1108007568218308758) (lf 1103503964563554326) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3547567) (lf 7231862348601457147924) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 9371810764144247308312) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117023) (lf 8486421113790339317824) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587355) (lf 134702523793446) (lf 17114587355) (lf 17114587355)) (node (lf 3359035) (lf 101166478606368) (lf 3359035) (lf 3359035))) (node (node (lf 12684796045) (lf 1117015860944044072) (lf 12684796045) (lf 12684796045)) (node (lf 1630279) (lf 8634085144969901506636) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 134703328460868) (lf 1892581) (lf 1892581)) (node (lf 3359083) (lf 93464394334250) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409359877) (lf 13690830859) (lf 1409359877) (lf 1409359877)) (node (lf 1333091880732491784) (lf 125356540198966) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 101553310987325458780586000) (lf 137998104789004) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 666609712812425228) (lf 8523800631) (lf 8523800631))) (node (node (lf 139275) (lf 1117009264881107028) (lf 139275) (lf 139275)) (node (lf 105015777091751) (lf 8412580088802280210486) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1103492969715548186) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 81369766690836) (lf 3260687) (lf 3260687))) (node (node (lf 1237015) (lf 864785690750451752) (lf 1237015) (lf 1237015)) (node (lf 12953567420) (lf 8634085138372831739968) (lf 12953567420) (lf 12953567420)) (node (lf 53332287299617) (lf 134702523826218) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227975) (lf 122052099637280) (lf 3227975) (lf 3227975))) (node (node (lf 4228112407) (lf 139649520484396) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 8634103163766457532500) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630362445917470762) (lf 134705073340504) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3539321) (lf 107758045659184) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221666949) (lf 15436177510) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 116561655005256) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 1130494775867523092) (lf 14698569875) (lf 14698569875)) (node (lf 16712130745) (lf 7453178237092054122508) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433739) (lf 774702701744554008) (lf 1433739) (lf 1433739)) (node (lf 106115288719513) (lf 8412634131997808754742) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321755) (lf 134703328296992) (lf 6510321755) (lf 6510321755)) (node (lf 3244315) (lf 747680007421476886) (lf 3244315) (lf 3244315))) (node (node (lf 48929945346069) (lf 15033172008) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235375299) (lf 9371864833728054919240) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 134703730999344) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 101166076330020) (lf 3342673) (lf 3342673))) (node (node (lf 87046201075363972919787536) (lf 8633941012189639344172) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99740291179273090748661770) (lf 9371972933313251541088) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925327) (lf 675614716265152520) (lf 1925327) (lf 1925327)) (node (lf 3539327) (lf 122058139484248) (lf 3539327) (lf 3539327)))) (node (node (node (lf 79791760605864921497911300) (lf 1008906381149601846) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 119860995244116) (lf 3288719399) (lf 3288719399)) (node (lf 1098999269653364884) (lf 137998775877654) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 210015244697662) (lf 882782498684698636) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 5435957257) (lf 112160387203096) (lf 5435957257) (lf 5435957257)) (node (lf 172627486654490) (lf 8486529194683838267446) (lf 172627486654490) (lf 172627486654490)) (node (lf 1826911) (lf 138001058660388) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 828755800259641370) (lf 3457321) (lf 3457321))) (node (node (lf 101165338640532) (lf 1008918473160097832) (lf 101165338640532) (lf 101165338640532)) (node (lf 125908377182403) (lf 8634112164368642523208) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789637) (lf 16845832280) (lf 15369789637) (lf 15369789637)) (node (lf 3408225) (lf 91265371078694) (lf 3408225) (lf 3408225))) (node (node (lf 88255274378863047984037892) (lf 9150503889449974857772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921925) (lf 1130485978969063432) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 828753600028393480) (lf 974899) (lf 974899)) (lf 1053925884748972056))))) (node (node (node (node (node (lf 286725) (lf 1105960) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 8634031084182186917932) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1103472077786349576) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 7231889363602151653384) (lf 2056437) (lf 2056437))) (node (node (lf 7379382255801213173892) (lf 1116992772475125814) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (node (lf 14967005335) (lf 134700241125398) (lf 14967005335) (lf 14967005335)) (node (lf 17114587327) (lf 675621311187435540) (lf 17114587327) (lf 17114587327))) (node (node (lf 9731932296) (lf 126454038577176) (lf 9731932296) (lf 9731932296)) (node (lf 1564735) (lf 9372062982216054931510) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 1103490771363348516) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391789) (lf 101165405241370) (lf 3391789) (lf 3391789))) (node (node (lf 6107127827) (lf 1026937269984591912) (lf 6107127827) (lf 6107127827)) (node (lf 117111478853765) (lf 8265096220299510841420) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 1103492972131467326) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 101166210482214) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335431) (lf 981879286095626284) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 9150620983040286703660) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 1103492968507588616) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 855758701897170952) (lf 991349) (lf 991349))) (node (node (lf 81000834017446539126980612) (lf 1053952273028038728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 417811) (lf 139653278580836) (lf 417811) (lf 417811)) (node (lf 48933972287513) (lf 1130493676758532122) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 7231889370199221420052) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 8412634115505134338072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019871287591070) (lf 8265096213702441074752) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 17114587295) (lf 1130511269750145062) (lf 17114587295) (lf 17114587295)) (node (lf 3375425) (lf 104465953177632) (lf 3375425) (lf 3375425))) (node (node (lf 120958896783500) (lf 100067101294636) (lf 120958896783500) (lf 120958896783500)) (node (lf 12027736546106338197510) (lf 9371981929517390020684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16711999689) (lf 138001997496390) (lf 16711999689) (lf 16711999689)) (node (lf 3285391) (lf 882798990822244394) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 14630838362) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 109964048269376) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728595) (lf 1130507969470382092) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 828743704692031500) (lf 17114783975) (lf 17114783975))) (node (node (lf 253959) (lf 1053962166686400523) (lf 253959) (lf 253959)) (node (lf 135802102669463) (lf 7822320307239519846454) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765561280206010400794) (lf 1130525562596212762) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227925) (lf 747680004065984534) (lf 3227925) (lf 3227925))) (node (node (lf 10268893331) (lf 1008900880973791272) (lf 10268893331) (lf 10268893331)) (node (lf 5033730115) (lf 8634112159970596012096) (lf 5033730115) (lf 5033730115)) (node (lf 12986944727638820388896) (lf 1130514568553513002) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162443) (lf 747687704002871332) (lf 3162443) (lf 3162443))) (node (node (lf 14966579355) (lf 8412535047308448284716) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 9371999948313946046548) (lf 48933703852041) (lf 48933703852041)) (node (lf 15772442795) (lf 828743704423596040) (lf 15772442795) (lf 15772442795)) (node (lf 3416479) (lf 891817192172601406) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 16644137080) (lf 319495) (lf 319495)) (node (lf 11068532859376786243596) (lf 128656283091016) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51133264076869) (lf 1103486372243030036) (lf 51133264076869) (lf 51133264076869)) (node (lf 893021) (lf 828753600296828940) (lf 893021) (lf 893021))) (node (node (lf 1433759) (lf 7379472332187444281368) (lf 1433759) (lf 1433759)) (node (lf 136352328261814) (lf 8265096208204882935862) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241820749) (lf 16442392608) (lf 6241820749) (lf 6241820749)) (node (lf 3277089) (lf 999900282413105174) (lf 3277089) (lf 3277089))) (node (node (lf 48930482233365) (lf 17046683688) (lf 48930482233365) (lf 48930482233365)) (node (lf 46734412161093) (lf 9371900862525073948744) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 134705073340464) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 882795692287361060) (lf 3490133) (lf 3490133))) (node (node (lf 11476967587) (lf 8043681230626878980140) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 9372063005305799114848) (lf 120410282221763) (lf 120410282221763)) (node (lf 2089167) (lf 74770012176392) (lf 2089167) (lf 2089167)) (node (lf 819738704125280280) (lf 104459510874174) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 548875) (lf 112159246352424) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 8634058105779951190060) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1103475376321282056) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 882780298319101960) (lf 2056439) (lf 2056439))) (node (node (lf 1138699) (lf 954868683179196480) (lf 1138699) (lf 1138699)) (node (lf 1433767) (lf 126458467762266) (lf 1433767) (lf 1433767)) (node (lf 16577716375) (lf 1130512368188047382) (lf 16577716375) (lf 16577716375)) (node (lf 3195139) (lf 693635711844433940) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 7084369463003828371480) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956087) (lf 8265042170506912530496) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195727) (lf 134701180911652) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 882795691481792544) (lf 3244337) (lf 3244337))) (node (node (lf 14698111123) (lf 1144030862041055272) (lf 14698111123) (lf 14698111123)) (node (lf 125908377182341) (lf 9371900864724097204300) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007367) (lf 138001460691006) (lf 15504007367) (lf 15504007367)) (node (lf 3506533) (lf 7305793449980110340134) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597579) (lf 1053936877918584843) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 9372062976718496792620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695947) (lf 134699301928968) (lf 1695947) (lf 1695947)) (node (lf 2007269) (lf 7453376393276635529224) (lf 2007269) (lf 2007269))) (node (node (lf 11611021453) (lf 1008918476045942860) (lf 11611021453) (lf 11611021453)) (node (lf 1499191) (lf 136355146301546) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 134700509560858) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 101165002588180) (lf 3195149) (lf 3195149))) (node (node (lf 1243039678253408274) (lf 9371900836136794882072) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 35738356162593) (lf 9150539929242110165056) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690051153) (lf 1130514568285077542) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522881) (lf 104459510726688) (lf 3522881) (lf 3522881))) (node (node (lf 2214846491) (lf 116559775957036) (lf 2214846491) (lf 2214846491)) (node (lf 15503843527) (lf 8265123246295321624660) (lf 15503843527) (lf 15503843527)) (node (lf 2040009) (lf 138002265931850) (lf 2040009) (lf 2040009)) (node (lf 3252619) (lf 104465953177648) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 15033491552) (lf 10000343173) (lf 10000343173)) (node (lf 1053937981860438154) (lf 123158187999296) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698586323) (lf 1103464382010146836) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 7453151215494289850380) (lf 16577781943) (lf 16577781943))) (node (node (lf 81605370723245044590002182) (lf 1053965465221333003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505322663) (lf 8486403093894271664182) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410684874907) (lf 134701583253536) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 82468741054486) (lf 3277079) (lf 3277079))) (node (node (lf 100615985488019) (lf 1144008871808172072) (lf 100615985488019) (lf 100615985488019)) (node (lf 13624713411) (lf 9371999937318829768768) (lf 13624713411) (lf 13624713411)) (node (lf 1843422) (lf 1130525563669954602) (lf 1843422) (lf 1843422)) (node (lf 3391821) (lf 101166076002340) (lf 3391821) (lf 3391821))) (node (node (lf 999903581552459926) (lf 7379562415175108132908) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 110514274869385) (lf 9150593986731289870426) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742797) (lf 8191020976244990836744) (lf 7315742797) (lf 7315742797)) (node (lf 3539325) (lf 891820490707484740) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1368199) (lf 864791193073483830) (lf 1368199) (lf 1368199)) (node (lf 103365704237220) (lf 119860458373196) (lf 103365704237220) (lf 103365704237220)) (node (lf 102762974726248130400632900) (lf 137998642053140) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007261) (lf 7453250294686092181516) (lf 2007261) (lf 2007261))) (node (node (lf 1187857) (lf 8264916047727113371672) (lf 1187857) (lf 1187857)) (node (lf 136352328261784) (lf 9371900852629469298742) (lf 136352328261784) (lf 136352328261784)) (node (lf 1810651) (lf 1103473179177041956) (lf 1810651) (lf 1810651)) (node (lf 3211559) (lf 891795195497594902) (lf 3211559) (lf 3211559))) (node (node (lf 10330573015638421438472) (lf 954868679756480552) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 55531042086981) (lf 9371927884122838220872) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 134703329247300) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 891802892078989348) (lf 3359067) (lf 3359067))) (node (node (lf 12013854883) (lf 9150485875051465343020) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 9372063010803357253738) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114685615) (lf 74772696530952) (lf 17114685615) (lf 17114685615)) (node (lf 900803497686532120) (lf 891820484265033796) (lf 900803497686532120) (lf 900803497686532120))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 8486511174787770613804) (lf 56628540153895) (lf 56628540153895)) (node (lf 120960038027404) (lf 134702523547656) (lf 120960038027404) (lf 120960038027404)) (node (lf 2056419) (lf 855785093397463048) (lf 2056419) (lf 2056419))) (node (node (lf 614411) (lf 1144019867529101376) (lf 614411) (lf 614411)) (node (lf 91880723694654925561987088) (lf 125359358771296) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135254830104726) (lf 137998776270870) (lf 135254830104726) (lf 135254830104726)) (node (lf 3350935) (lf 81369229426708) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 8265006119719660945432) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372703) (lf 8043699256020504772672) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114603743) (lf 1130496976098770982) (lf 17114603743) (lf 17114603743)) (node (lf 3408183) (lf 891803990382395424) (lf 3408183) (lf 3408183))) (node (node (lf 12684845205) (lf 1026943867054456872) (lf 12684845205) (lf 12684845205)) (node (lf 8412670170696942895236) (lf 9150566957436944203852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 1103492972534120516) (lf 16577781959) (lf 16577781959)) (node (lf 3424615) (lf 91265371340838) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7158066364012550996100) (lf 12885426187) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 116560447045686) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412361) (lf 1103463281961631756) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 999873890375893000) (lf 8121147495) (lf 8121147495))) (node (node (lf 13758472325) (lf 1008922873824018516) (lf 13758472325) (lf 13758472325)) (node (lf 105015777091763) (lf 7527136373262611120182) (lf 105015777091763) (lf 105015777091763)) (node (lf 52233044189259) (lf 1130507970409906202) (lf 52233044189259) (lf 52233044189259)) (node (lf 3162383) (lf 891794095449096212) (lf 3162383) (lf 3162383))) (node (node (lf 14295441557) (lf 9371981900930087698456) (lf 14295441557) (lf 14295441557)) (node (lf 106115691421881) (lf 9371927879724791709760) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332689952801) (lf 1103503965637296166) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342661) (lf 108857020432416) (lf 3342661) (lf 3342661))) (node (node (lf 2080595991) (lf 126455380754476) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 8486511196778003169364) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930564976683) (lf 16442392656) (lf 59930564976683) (lf 59930564976683)) (node (lf 3449251) (lf 104459510726704) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 15301959780) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 136352327729216) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728707) (lf 137998641659924) (lf 1728707) (lf 1728707)) (node (lf 206716307161204) (lf 6272568601973985820684) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1433745) (lf 1144039658134208523) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 7822338321638029361206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 16443179040) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490073) (lf 738672808166719510) (lf 3490073) (lf 3490073))) (node (node (lf 1253401) (lf 13690830888) (lf 1253401) (lf 1253401)) (node (lf 14161600707) (lf 8265060189303468556360) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 134703328297008) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 90165859450916) (lf 3211601) (lf 3211601))) (node (node (lf 10625612834976808763408) (lf 8265006130714777223212) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1663051) (lf 8486529217773582450784) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 675614714117668872) (lf 7315497005) (lf 7315497005)) (node (lf 3441023) (lf 108863999901766) (lf 3441023) (lf 3441023)))) (node (node (node (lf 40134926082057) (lf 954863185621057590) (lf 40134926082057) (lf 40134926082057)) (node (lf 103365704188044) (lf 128656551526476) (lf 103365704188044) (lf 103365704188044)) (node (lf 117112149942421) (lf 1130525562193559572) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 855785093665898508) (lf 2089087) (lf 2089087))) (node (node (lf 5435957261) (lf 100065759117336) (lf 5435957261) (lf 5435957261)) (node (lf 3422904347) (lf 8486511180285328752694) (lf 3422904347) (lf 3422904347)) (node (lf 14832804045) (lf 134701180649508) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 6272640667264605274138) (lf 3326247) (lf 3326247))) (node (node (lf 101715094446217) (lf 1117002666804314152) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111478853827) (lf 9371954905720602493000) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134604253569890156580) (lf 138002266783818) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3277151) (lf 765703201487142950) (lf 3277151) (lf 3277151))) (node (node (lf 8338730055520019054755) (lf 8265060173910305767468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058123378647646346) (lf 1103463281693196296) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974965) (lf 7305649318299359805448) (lf 974965) (lf 974965)) (node (lf 1008889888475185176) (lf 999907975236354118) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 1335429) (lf 819749699509993516) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 8634103141776224976940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465227) (lf 1103489669972656136) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 101164197281800) (lf 1859763) (lf 1859763))) (node (node (lf 1663115) (lf 1008916274136809479) (lf 1663115) (lf 1663115)) (node (lf 11215908654132547092496) (lf 139653010145376) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53332287332425) (lf 1130525562327777302) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 738671708118220820) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 7822320290746845429784) (lf 12013723795) (lf 12013723795)) (node (lf 140200551833759) (lf 8633995066380284166208) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070879) (lf 138001058676774) (lf 14967070879) (lf 14967070879)) (node (lf 3391803) (lf 882798990016725024) (lf 3391803) (lf 3391803))) (node (node (lf 14832279693) (lf 1144037459110920232) (lf 14832279693) (lf 14832279693)) (node (lf 56630151028807) (lf 9150593979034708475980) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711999717) (lf 138001863344196) (lf 16711999717) (lf 16711999717)) (node (lf 3391851) (lf 855785095679164458) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483101701) (lf 13691347020) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 126456051843126) (lf 1400875) (lf 1400875)) (node (lf 12396576851988690042896) (lf 1103472078054785036) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 6051198665889813790732) (lf 7986798647) (lf 7986798647))) (node (node (lf 253969) (lf 1144030862645379156) (lf 253969) (lf 253969)) (node (lf 105015777091735) (lf 8633941017687197483062) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 1130514567479771162) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 999880487445594132) (lf 3293455) (lf 3293455))) (node (node (lf 84022336846697872777953286) (lf 900814488306286632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953567416) (lf 9150593972437638709312) (lf 12953567416) (lf 12953567416)) (node (lf 12986944728738600517712) (lf 1130507971483648042) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260743) (lf 6272640672762163413028) (lf 3260743) (lf 3260743))) (node (node (lf 6375596055) (lf 7084369473998944649260) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 9150611997831264501844) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630362445917274154) (lf 5460866824533992112136) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3187075) (lf 999906875724562480) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 15704580202) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 119860189937736) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 134700106907668) (lf 1744981) (lf 1744981)) (node (lf 136905708437688) (lf 765688905285763084) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1695883) (lf 10200875032) (lf 1695883) (lf 1695883)) (node (lf 136902151184567) (lf 8633995060882726027318) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869909) (lf 138001997414432) (lf 6241869909) (lf 6241869909)) (node (lf 3326235) (lf 7231889371298733047830) (lf 3326235) (lf 3326235))) (node (node (lf 18143619768329) (lf 15301640232) (lf 18143619768329) (lf 18143619768329)) (node (lf 8338874188302428700867) (lf 8043735289215570313288) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772459235) (lf 138002265882672) (lf 15772459235) (lf 15772459235)) (node (lf 3375445) (lf 999900283352629284) (lf 3375445) (lf 3375445))) (node (node (lf 1335331) (lf 9150449846254446313516) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 9150621011627589025888) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1925295) (lf 675614716802023432) (lf 1925295) (lf 1925295)) (node (lf 9060024331) (lf 882809986475393086) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 79791760605869320014209030) (lf 1008906381418037302) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228259887) (lf 123159530176596) (lf 4228259887) (lf 4228259887)) (node (lf 1098995421161226388) (lf 1103472078725873686) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884563509310) (lf 76971720179724) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3288604689) (lf 116558433779736) (lf 3288604689) (lf 3288604689)) (node (lf 172626681348122) (lf 9371972910223507357750) (lf 172626681348122) (lf 172626681348122)) (node (lf 69825498701915) (lf 1103486373316771876) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522857) (lf 7231889373497756303386) (lf 3522857) (lf 3522857))) (node (node (lf 101165338640520) (lf 1026932871938015272) (lf 101165338640520) (lf 101165338640520)) (node (lf 117111747322053) (lf 9371981927318366765128) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789605) (lf 134705074077790) (lf 15369789605) (lf 15369789605)) (node (lf 3440993) (lf 855785095410728998) (lf 3440993) (lf 3440993))) (node (node (lf 125905692565667) (lf 9371864818334892130348) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928820162635) (lf 1103466580228128776) (lf 59928820162635) (lf 59928820162635)) (node (lf 811091) (lf 7231871349203642138632) (lf 811091) (lf 811091)) (lf 1116976279532273688))))))
set_option maxRecDepth 524288 in
private def p34679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x69409d820d0b0611ea823cc1119a2321411a815f11b92016148827d00ce198433181e321f210742fa8587208e44c20c5c291221e031c86286610cc6201407485f50b0e00ac01986650cc603a41fc803104fa083c033818b2222080c8ad8945129642c41ed913c900b00cc01580310522443c063827d041e019c86286650cc2198c193832d0406456c4a2894b100a42cc20e83db0bea0fe42c3913da27a351a063c29104fa4314336866b0cc206b405f916706560c9c15782bf065a0b748a1908f0062009400e81170356080c8b2915b21f6031a8b5cce10362324a8b4c2bf02a9450e8a18c79035e31f28b3c1ad19a206bc0d88cad224e32128b2c1050109458e33286631a8e41246a15161848242c28afc09d0512198c127825304aa077c87c5119a23242da8aec7af0de1456e1188235181133d612f825919e94566336866b003a013486a81a6a2af1b948aac7af0d49454e332866318524124612514180ce08d48a0515181fe33328a7c0650281453669790491a551a4e0328692a297040c06751498fa61c728a3c0e90655451633286632092369a8a1c1b1036e328a8a0c03d00f11abe3e086aea16342c414c50c7855e42da80ac6030cd240543d55091a12219fa34fc69f0fa219fa381c5750c06431c3c346ef812a019c0f1913104861bbc3e08702a2334464378513f80ce44c289ecd2f185244c407d9046a227016405d47418cda19ac026804f03511a5e3a18695819e1a5c360468d8dda1bd434686950d421d04889513b8d76033a889d11300f944e63d7873ca26f14a4249513580ce01a4695513383be094a898c1e3043944be33686610c36183c16b8341064544b61a483a6a257019c331821b216e077c69d91298512094a85ac09919aa06bc0d88cb1216a3222893c09b216944968248daaa24732ec8248cbea24301e4002813ea23f013c042511ba236033a88ec7af0d99446e36691198f5e1aea349c0cf0d761a4c3668144a22f033c35f829b0e271a543895115836e06ec64f511380120e8a888c093012a32b2887c10301f630b2886c7bf0d91442e02691098b4a0222883c065007e03e40af90af80f2033c85786a0a20b0a3403782bd044d440e336866101aa427a684c66312c534166828c0907723422880c587074d43fe0ba8498a1fb0abc19690f4a1f7411414b50f984fa019c33080cf21661aec196869306461bc4157821aa1ef06dc09f50f5852e411410d50f38f7e1bb2878c06b010943be0ab81d6a1db19b433190eb84e609dc04e828921cd43a613b90e783ce094a872c7bf0e71438e21080690376438606786bb0d261cf41d050df8d1a1b840ec50c3a1861afa850c66d0cc2428286ec1d7019e436e85786e0a1b3033c35d90d78d261b340a050d5838a423a869c06702be08d409f821b0d9e1e9c37950d18cda19ac0d250cf827e01e4866c6c90f7e1a82865c6e321931f0436250c78fa61eaa862c6632177027485d5035813e40d2861c21b0d2a1bd2860d049093942fe3ea879f8f8e1e7a85ec6f5019e1a5435f50b58cca42d285dc289049d0816102801f041942e604d90b4818f032406390b783c6086a85ac11d032542ce14b90b1819e1c2c857c7bf0d6d42b607080e3065542ae30c860f092d42a633090a781aa035c19550a580de0a340f28226a14701ac04550a181ae427e1a08326a13b18d483c867ca13701c41a6908aa133008484bc0350405425631d90938cfa42463e8869f0f871f0c334508f8cca423604d8192a01318d4804508b8c32183c1d88431092d422630c860f09310c960e6854a86470c940738322a10f198c33082910bea03a4193471b8c620dfc27b847a8d3b1a7438d50858c62197a0f7c1ef03e2188a82cc30309f6416234dc69b0f75420e83790798fa21a7c83c5081829a0b5a83fc0b1083541f631b8654a0f718d433f505fa0be1c7283cc7b10ca941de1548036a0eb191431682df0cbd1cb62a087810d361cb41995073a07200da838c69f0e4d41be31e867ea0db0754199506b8d3e1c9c19947158fa61c52834c53f0ec21f1c3be50678c62113427c813708f91a6634c872aa0cb13e433a5063875a0d7a830c4ed0ce91d8e3db87628daf1a6c36b476f8ebe1f4c3b7505f8fa61ec282ec031006615b282dc1f50516093282cc0b1034d406e30b86092035415e1818674a0ab0a24125505389da0fac20950518a7e413e3da87b70efd413631e830f0565412e00e8033072509a60f38269049540a61aa9028a093027c215835507f1411e14c90458dda1efc3855043860219d2820c73f0b2f1e9c367458f8762163c2cb8622a07f037c0728036a07b18a42bd903b8cd21e2c3db87c8a07307a40f58622892b193424a807108560ec281bc09f0cc630d481ac42d07f140ce21a80eca06313cc20b502f8c22187424b502d80d60f4c044502b8f7e1d52814c09f08560fc224dc49b0c261252813cc29097a30d2812c66906621f143e38728a0471864305902189f6407e1828674a03b1864305901b8606406627d8674a02f13841ec85cf098219a43b790158fa61f0a809c28b049d40460f6824aa01f189c32b8575201b1ecc3c4c7c70f11402e2798674a013195c33e87b1200f1f4c3e850058c4e12ac32d50038c4e18e432c500188a2114c01b4fff85460c2417c4ffd83da0a1c1174ffb842e08e232ac6270ca9) (ReplayFast.packedGroup 6 0x34aa8eec03b007a31040ca8c5ca3ab1afc8a680e901b6018c332866320920fe46958343069e0e841dc8d26a29b1994331914ca3970cbc14e5175855e071c89380e701c2183c30c9175045945de89386bf1132320a899c537088532d605c8274913303a407386610cc64562438c0e701b6198c85b821b2266321235fd127038a1afc645828518fa03e444c861b0c1e083c16d80630cda0cf46448235065e21c48ea46bf80e61afc61ec0f9221e335235fc89901d2039c03186bf046a08cc66a8cf923961e9c8ee46bf9132071c89381ad00c645dc14290cf196a057c62b8ced032a30f404891a10d7e1bd28d0c0e701b6198c85b821b224344cc66850cf80c644843bc86f50436004400390cea243018c35486d1224145de44c81c5035a018c8bb8cdb01f2057c8d0807895e71994330830d15e5337e670904919bd477636781ad239f018c0af81429133071444c82b1239e476e11a8d54a1b7033c86d81dc9133071489380630cda198463e8c8b01f20a1419e91cd046a0cbc8ea8313113147568938c7d038a322c19781c7193e47540d691d9819e475e35b87bf0e160a728eac6650cc6109c2148c932092323a8e7c1c500c60ac48bb8cdb01f2057c03c86a10f7e1adc36491cf23a709f46aa51cf838a336c0af81ad00c6473c634810b0281474621380cea39f071466d80f9038e364c0d68063032a311c04880cf228b109c2118429228a36228e6cd55056232228e5c28103c6198433186f3044647262c385f4a38f447436e4cf98cc633e469d90e7813a439a39ac7af0e69471610282092387079c13951c1822a45a23a1c7250e8546fe02b826b237b079c101502b819e40ac21e51bb819e110c815d02b0d6d46e607c8ccca36f04340858cab224e320a8dacd3b23670bd46aa51ad813a466a65ac15b1969469e8ab81d6a20b07948825189821e34260af90d08317016c0c54c53a2aa1ac23dac10f027d1bf6045906b231246b431391270c36183c37e82db060e402237ecd0920d6022c3da918900e6314c8d382dd235a46348d987b90f521bf410782bd047246d41868cdaa36b189c1979008a367198c52a518d8c4e46328d8d08f022e06aa8d7c29506691bee02d805703551a6634c86fa8f6b46248d686271a1208dc045906b00e6198c8c687b50f6e1cac62991a705ba46ac52a51ad811641ac039866318a6469c1708aaea3570c34198519b8cc6466a8d4c12902f5469e893861b0c1e05e48b782d48d7f1de435f80cf0846109c214914519c146968ba85f4a33f1f5438fc7c70e3d434603180f90362075c09f90a1a23a1b92628d08f022e449c8508c51196b059463e4c538116198c4848073224e326a49cc59d0411022e8358d090cda32c48cf8ca30116300411a8cb519560af41618cb7067a31e40af89388117467c8688c5300d6013c04280d70115467e684906b21a2314c0ab8cb1055e053463c914300ca050c36487bf0d4246946008237046a329c655805b03ca3314104919f0b06010465c51a582ee32d28d1c75d0e4a1ad28d0c6a10f7e1b240a149398cc2198c49c519f81f601ec1e38cc0a33b461c39546958d2a1d7249cc939061a246a868c12921a1466e0f6828704a5466629484310931465e89390aaa32b195c8c9c6690f661f1c3e2519183ae435e86b86e4a31f1ea437e4ce9809a06aa64dcc9b19d231f40b58bfc99d3058c0b08c049937326c674815f186141ae3318a4120d6198433183131561447e06a80e1223d1a6e34d8766a09f413c2a0506b8cc641ac520518d8c6a195a8c5c5510a511dc63e38770a0d74624835918b0e2d41ae151863d056a04f4835906f0faa462e3e3871f225d46263318661156141ae307861909fa125a382d11d0e091c76835871ca30f1edc3da5185996e449c6455183a2ca06aa32cc6270c6a196422484df0f6611c43b0c7c70ec146061298d3e960b0cb4582517f8cc2198c516830d13b92c163308663160a0c241898b4e960b19843318b05061a2afa8bec33120e341c438e51798136198c8bc517b838a0caa8bcc251049e00c4073908ea24f070c8935177807600f4623819518d144be151831305f542860af815b18ad1f463e987d120f5427e06a90a0818f031c3368661052244bc84f5027a04e3002897c291018e183c33086630c3203a40e481cd0bea45d4897517184f609f468b516d886a14a2106c349002d031e063829122da24ec8b890d122ee0af40458c0d046e33c402d820300620832045c04f011545de063916d127645c414891732286431488886650cc2198c191832b065a03a40e685f50b2a320c68b91511a72019413d9117229b10a4213914ca2eb166c24e51738cc2072415f832aa2e30a4433081c521aa0cac018801d057a022c6068203046e33c28b7c11721a945662ca85f48317079410140c78cda19ac14880c7031605dc8ac81c503494566330916ea08f0b84191418b818e0a448ac808b80d619843318085011603642d285f4818f031c862866d0cd6443c0c5801d21aa44448b69169208e20148ad8057034d45b6148866122d9062e1488661031645b68b6916f86560b74193516d8522183c33086630c3203a40e481cd0bea44f62c9849c8317062c89e916980da07248b4513da18a062c86a9111221e031c8238805041a456a87cc6610cc617d420e9116841b19b433586070c32)) (q (ReplayFast.packedGroup 6 0xd3c20d806d224701cc05880ec9aef36241488d76a187430c0674d77a2e635da84bc4bd030a024c33182f52246425c04e919b0516094c0ef81e7225a451604e86630516094c01a8665227b10bc1fc512d80c619843318da31b5e34bc686843301fa108c14282330bea161c438512385ea061421484bd012619943319121013e10bc1fc80350686448c8928d490516094a892c09321c703f41de90e2a247198c13c827f04a634ea890c0630cc633846a38daf01f202748cd828b04a60ef469781e7050a34340678233007e435e35d915500f91b0636080cea1a3327c25e8c92a17b350c17a8d84a15719943318d851b26412425e8d88a12f458c25e8d4e9b37018c0af81409a0b19b433581a699bf0abc1134b378a6e46ea44cd1550eb11eb6330866323a91a5635b80ce80e7226403940a3a3be09fc69f4073814606b407380db00c6198c3d68b370392366c0398cab199a348c69c914d012603e468d832f222e095412782f51a2d01ce07386630f5a036c03180730d2a33b407c8d051ad20cbc37a81df03c6337a682c6950f5a08d46b44cdf84a6353a34acd9b01d2039c33086630bea161c05181ad01b6018c3328d050d2a328c07c86d119be094c01a81df07f221c404b8cbe99bf444465681e310e11b463328663084e10a489146959a0a366c07480e70cc2198c2fa8587035a018c33280930d2a1b4484b8871084e10a466f509781f63352368c0e701b6198c0ef81e30da11a5607c80931a0a01cc6cd81ad00c6425c34a80cf065e475a84bc0e901ce198433185f501b6109c2149045065e1bd40ef81e304a6458a822c5931ab5341611a8cd501f21a542118d628d2b028c658809319aa366c0d680630d2a03a4331866101ce17d42c98d5b1ac614dc1de844280e7366c07480e70cc2198c2fa8587166e07243d68073035a018c8c28cdb1a0a364c04980f9228a476c4384d9b966e07246cd828523a5366e59b81c91a4609fc68d4d95a24a36d259bc7ad215521c685e821c8f5b01cc0e58c830f5a08d464447ad80e6072c0e68c8b18fa1eb41978c888f5b01cc0e58c8310e20734645828501d2039c03186610cc61eb48e4821c90e3039c06d866303be078c1298c848f5b018c03981cb039a322c0518c79190631f407c87ad050a1bb43df870b053a47323d6c28501ce036c33188710dda1efc38582f5190a093c12a82971911088610f82208deb09f407480e70cc2198c2fa8587043a087e822829c80e7087c0398b371b2a1bd407480e701b6018c330866319aa03ec2fa8587053a1c3c3d786f1043a44c489046d184a63342039c21f0146328c59b821f1b2a087c039832d0da2336a3bcc7c70f5a180a368cb37043e198419182af0da21bd613e8cd48da3018c08781ad23421bd43bc86d1028901ce59b821f014601cc65147b583ce09da039c2b1050a04f40d6806300e6326c3da86cf0f4e1bcc8d08d95846a335259bc21f19992bce1848af28e2319943308abb06262cda10fc21f039a03a407386610cc617d409e860f0c3244f235fc063046600fc03c421f8e2206b435f830b043e028c8c48cb08e231afc051821f02be32ac08790d08d7f087c35f87111a45349e07480e70cc2198c2d185f498bb45543874711814632ac10f815f01f206b407380db0cc6075c373831105ea1e9c68b871104a6093c0f382551a3633c411b82968d7f028c0af80f9035a018c1588cb7021e464210fc32d043e317435f4d0581ce036c33181df03c6460262ec0a30cc20abc19182b1196e043c0af80f9035a018c62e90d703b1317633082af06460ac46c7853d1b151afe1968661043e0abc19183091a450c2e0af80f9046a09f4867421f86161afc049806302be06b435f87b50d921efc3508c5d046608d436687af0dba043c073821f031212f467c8d69047e07348da4c5d82be03e40d680e700c6433c03c827d050200fc67c46bf82be03e405181ad0d7e433c620c27d19611afe05182351961087e0af81ad00c6087c3d386cf0285087e0af80f90d4e1afc37986bd0cda19ac05181a701f206b407480e701b6018c33286630082087c82483f5081e02e46ca8d9b049e10846a08281019d087e003821f160b08d46af421f81d2039c03186610cc6472410f46bf8cda19ac05181a7034a018c039807900f608d41198d5f00aa03a406d86650cc641241fa83f9081e341405c9096861719b433580a3034e057c07c813d035a03a406d80630cca198c6558093021e1ed436486cf0d9a1efc3d387af0d421af436e8189061634bc82483f5081e34ac6998d27077a010403d430b812606b430d860f097a34e40e682db1a462c1418583db019d028e0d680e901ce036c3328663038a071c35f917722ea46946918d39199a44b468b917904a6095401a83f91a5e025c051832f1a35028e0af91dd2372075c86886e7236e1e9c62e86b3032a028c62050c18cca183c3318619012a025c8608d46a34b071c89380e901ce183c33086630c32469261ec0731879477e141827b1aa947562cd85f4a2eb45d40e386bf113234e28bac6bf038a06b407480e701b6018c332866322ea46e46918ccd229a44b468b917904a6095401a81e707f233c469780971a360cbc13f8237216544b635f914d038a348c8dc81ad01d2039c03186610cc6025414180cf0d761ebc39e91d51a5e17d42c3912d0b26) (q (ReplayFast.packedGroup 6 0x87c20e80cd0842107c6ca912504420f7c8248d8905ea35321efc421083e36146d1914505ea45e214fc09300c6033c35d87af0de2061c11a90b304360abc579421f843e01cc330829f05220cac1ef9125057a35ca1efc3df0d7208848b8827d229a34aa35cc0730cc20a4419582af0126018c21a84331a5636ac11a827d0376457c06791191a850f7e6ad8433229a1eb41108cf11a750a7e10f829f235a449421990bc853f087c14f81b9036e44846c2848d19150a7e10f829f16d2061c04980630cca19843318b051b0a348c824914d046a09f46c48d3f019e078c35c91810f8217d43a480dd01ae42c412a825904ae311c680805701760fec12083de960b0bd40498063043e0a7c13f80cf0d761ebc3788b691a2e350c58280710b260ecc1e183b1069a350268bc6610cc60a2c8a685f50b0e44b25b4c1870126018c33180df01d610d421991211a5636141428235019e1adc35d87bf0f5e1c2c37890b1053a0954579824f055e42dc6a1429f9ab610cc8a691b4843f087c1de81870cca1984331829f060e0a442fa85a50b3a168c5b78b6916da18a4804429f843e449403986650cc20a7c0dc91210a5214ac8e6429f877a024c031829f23be033c35b86bb0f7e1ebc350873d23660bd4691823523a601f214fc29f1a2e45d413e8d229a2f0a7c10f83bd0126018c3308663019e2c148a2828b2392434a582c09300c6033c35d87af0de21adc3df870b0d42345c69f823500fa001c10d830905390a7e6aa8d3b228a36d210fc21f01d601cc3308435053e44848eb9114853f10d410f80eb073a01cc30786610c32444c217809300c60a7c8ef80cf0d761ebc39e83bd00c6478c8d28d88853f10bc10f91ad077a47ba10fc0eb00e6018c3308435053e03240dd91211a7235a4193832b046a0cb41578b05043e353a582c0eb01be198c129824f03be095487a429f853e08fc5828cf9a2e233c61408d1a960b0a7c039866101d6360c19582af085e024c03180cf0d761ebc3788cf1160a34ba678c09300c646da14fc0eb00e619846c18327065a10bc06f83bd0126018c33191d904a6093c0f38255215633e413e8cf1007e08dc03e86a50f5e1c3c14f4cf981d6018c68d8d5f19f20d2401f8233225701f435087bf0e720e82855c66301d6037c0398661064e0cb48ec824f04aa10bc03180cf0d761ebc39e86f1225643e48598587046a42ac697512b80e61984075832b055e037c68d8cf9046644aa8ecc0631a76345c13e823523b1360e21780eb01be0ef404980630cc6360c8f8825303ce36d46918d551a0209f411a803f1b0136d61de809300c645d48f64d83885e036406f83bd0126018c8ef80cf0d6e1efc3aa843f23c60fec6918d891aaa10041fe82352162311c6da8d82a3e310bc8f7c09300c634ec69f827f23db478c0674d73886635ca8f5d0a103b944860dc81bb1b25434e35d87af0e7a42ac86991211b1147a60b581d8a3cf1cec8f2c7c10e910fd604f83f49b2b19943318423083e36528f1c0630d761ebc39e83a1224306e4049834905ea44828f0c0ed0132069a8dcd0df0d91061e0c38073237247763328661208b14a43358550844301cc03186610cc60a44193832b0bea0cb415785870b26411469582350441476e06786b70d761efc3d786a10e7a01ec8e9c009074147361de842100c6474c14891cd07420d0c1a491d51b11475e166832aa3a7108433086630bea161c8e951d58cca198c1fcc09f07f1474e1d291cd8e721efc8ddc755088546e621a8186a36f033c35d87af0e7a0ef48d2c3490741367e1df83b91b3d46861e1843c8f5b0a3c3d65189a2ae0772892c6610cc644928c0c0630b0e21c411a9044a24706e40499122a2f30f5c8b19159884235226a6c6610cc610d46a69125851e45626a6c435037245d48928da7091a453468b8d4d1a7632140b1823522ef0ac48674da7a2ee368c20f8da6a2ef10942108daea2eb09fc1428d1aa24b10d40dc809300c6198433180cf0d761ebc39e86f1224a45d46a1912d051647228bac4350372024c246914d1a2e448c642514d8cc2198c14585930be944b603186631a56350c6ad809d0516094c11a81df04394496330843500c6198c8908349074e0e842c383bf0bea0a2c6a65123821e0ac4349511386560b3424e51038076029a871c2f51a8d2c160318b05216d435e11a821ea157107c03183492155434e03190ab877a0e8a84bc0af04ed087e10f90b69b6b09548894d81a1ae033a6bbc7bf0eaa10fa106c0730cc20cac1578d5f0b2a09ec69781e321a633820c3c185030e35dc6c08db5052208346c94db5993e01cc330820d1b260cac19382af065a34246764d81a12e024c33286631b02027c21783f9068636d413c82911b16438c8554db58cc6360404f8665085e0fd433583f9069e106c0149122818f095c0634d81a12e12f46bb818700e619848688d8905220cac19382af065a34246704d77830e06146bb820d1b260a448b98d80841b024c33182f51a9e02748cd828b228a094c69c8db503be079c1428d15046600fc6dd80630cc2198c07e841f10e2033c2c386b90bea1f04219868f041a36aa6bbc06d212e4494855829100e645cc25e8d77013e10bc88180eca24b12f484b86650cc635dc04f842f07f20d0c8968279052244946c5512d8cc612f46bb809f0cca10bc1fa866b07f2) (ReplayFast.packedGroup 6 0x32fc04b81b300ce331c36880cf0d6e1efc370832f198e328c07f8073180201ac65f808b0cd61994660854d0a6e2ccc0ee83d902ae2c6410684168157077c6c48d23015602fa127c28b0be902ae21a8d5519b603fc0d78d2304fa019c0398c1d00d6024c33086631b16201435b87bf0d5a477407380d50bea442c8848c470072014420080ab049e33d205fccdb035e024c6aa80ff00ce09f46c98427019e1af43d38777097a02fc6c5424f813a19b433190e9049d077e25d828b0cc6027412981e7049e09548ba81b90126077c6978d5f1a1a33840338231065e03fc16690b283bf198c25d809d0516094c0f381df004e007c33083df01aa03a42fa8679221201cc6068c05221e456c033832f0de919e6013801f00e6442460a43df8cda198c04e828b049e094c0f3827703be009c00f825522ea06e40498073059a0f7c21a80ed020a325c60a43df8cda0cf48ba81b9012619ac3328739192e041407684330a9a44d41ef8d33199a19e469c43df812606e48ba89930d761ebc378866d067a186c3078af305b61c4425e83df1a2a08c410d4af3812606e48ba89930d6e1efc3858c9f097a30f45794c9f99da345407f82312395325e0398c0d180a443c8ad8067065e42ca39cc66b0cca198466a8d69097a15346b1853716660c345e844bb8cc6198439c80e901ce17d406a80e10976442c68247398e72438a645c1030846033a628c48d05b5310635e80ce987b05d48b24b69883e452a579c66d0c36183c16983390e211ce6336866b0cca198419e8739086a462a39cc2f50e71264e4028d6319ca36ec07f91d0900b107c06781030202335239cc66b0a9a199469d8cd11a9e352433cc32f097a14dc59944bb80e60bd460844b7804e007c1e8808887bf12f486882b11a710bc633c82f1096d08860398c05020230b2042c171010908360269164819b12f405fc5370a0d01ce25d83df097601cc3328663019a026c0c980312252033425d916f00e6083405f80c9060e19b433586650cc20a44193832b065a0abc8b381ab216a1ce421a8529044214ac8e68b051a651ce6332809b00e6064c0849127041a1ce468481bf19d91ce663e81b5193d033610680bf019212ec066807300c619843318cab196208d439c809d218a0a241298255064e0cac0ef90fc8e73033410680bf019212ec039866116d232b2106c20d1326083404f80730cca198c39c8193006644f239cc20d019a32ac658827d0e71083625d820d07bf01cc330828d06560af4193866d0681083661e84bb00e619943308663041a09e4193832b065a0abc402809b224e064c018810904a633e41ef4805819a3104655420d897601cc3328663100a026c0c9803122522bcc20e8665100a026c0398193021212ec89386610cc60a442fa832706560cb415783df044210941068c9295e712ec40282910cca026c0398193021200c489384bb00c6198433183270656094c19682af18a20f7c04a80cf0d6e1aec3df87af0dc21b340eb813f18f920160668cb1197e32ac402841f1981201611a80cd197e025c25d807300c61984067915f0d7632b43d782910de2431c19544bb819a01cc3328663097632dc04d81930066201489e8d88900b033425d9185196e199404d80730326045c634815b021200940188c3d012e201469191ad01460a3c63c8af3037e364c21a912495e7018c57980ce98f3107421287ad1b092bce03186bb0f5e1b3466f813e900b033425d9185100a06c466d4805897635540669185196e199404d80730326045c634815b187a450435087bf0d9204240318140897712ec4028993885e4492402c6630cca12ec82480cd00c6201405f80cb043e10b48ea8af306860d3c8938cb9196232ec6558d9f008208d48954805897645d439cc6630cca4124066807300c610bc8a291d500660d3c8478cb9196232ec655911100820ee407d823500fa1a843df86b7019e108466046fd865e075a25dc805224a2014332866100e641144028739232e45d40668cb1197e32ec65580fb046a12ec2468c79198a06f41588163219d12ee0668cbb229a32b437e8097196208d407d8063043e331c3689160896f12ec25b90148e73264c39c4af3837a06cc63e4993a24e0e748444739900a033465f9125069210940668cb101f632ac11a8cc5019a018c1df83a10e721efc350807f02d6328a051d1df014634ea402c435100a449c307861908661272402c0cd086a087c61e8433083a018c6588cbf198232ec13f8097236d1ae604a869287bf32146848cd0853f4394350421f837a070464f9127198d061e0678d770d6d033661e80cd043e0f7c14f8663083a032c0c380930cca358c8928d33046a20141208992853f0a7c6b143df8d720f7a388caf30e211d26197871087bf087c1668d3f22b2458c1eb84271a9a353a166c41d228a45346d3429f9a920a241ef421f853e087c06680730cc20a44195874904f6322c15780931a660b3464b810f036e1a4a645c21f0e9209ec0398661053e2da6148832b055e0c9c1968b0580c6435a3a4c29f0522087c06683df80e6198419582af064e0cb403186631a9202748cd90c504a634cc12a81df046a09f487a429f819a0a7c1ef91ad1a910a7e14f86b9819a0f7e17a8d8a853f087c06686631a6635246c58285013a0a2c129824f0372077c12a829e843f358c066c6650cc6)))) (q (q (ReplayFast.packedGroup 6 0x1cc81347a380b6080a3cbc665206d01f6031807c80f3018c03c407b80c601ea03fc06300fd15de31485768af318a42bc421b80ce086a053c091014d090e04a82428313024c0c443a380d20e8a1eec09707b90e8603483a0874f01a41d343a580d20e92111c06704450876033821c828b01940a2414380ca050a09fc065027d029604880a48153024405444758c5611d2239c62b08e511c6315847087c3025c1f046578c4e195a32dc6270cb511be315846e8af718a42bd45738c5215ca2bac6290ae9021603680848f171edc3cb47198f6e1c6236ac7b70da91e0e3db878a8e9f1f1c3e247478f8e1d3a383c7c70e0d005e3d780168d8f1ebc36346958f7e1a52398c7bf0e8d1cbe398872e8e131cc438446ff8e621bfa36cc7310db11e063c187808eeb1e0c3ba47678f061d9a3a9c7830ea51e763d487a28f331ea43cc47518f521d423a2c7a90e891e363d4878c8c071f4c30147938fa61e723bdc7d30f251c96392877a8edb1c943b6475d8e4a1d7239bc7250e6d1dde3d387768ed71e9c3b546e78f4e1b9a347c7c10d1d1cce3e087328dd71f0437546698f9e19a23e4c7cd0cd11f163e286688f571f2c33446918f9219a2301c7ab0c05005e34880168d1f1a3c00b46b781f2018c35b4bf980c606bc07d8165046a00f435b4bf5821e019487b4bf1820a01348784b698c864212579c09d20b5201604e905484d3027413443f1813e0fc205dc0990175089e037822687e7027c1f943f7813e0fda117c06f045d08ae037822a845301bc114422d80de08b2129c09d04a5092e04e824a849b027412647ad813a4042128c09d04a11a26330868888fb18c423e44d38cca134a2e5c6630b95135633284d489af199426b44d18cca13421d8c071076105560368154810f01ac043408d80d602322c2c62f0b09120e318848288ff18c423f447b8c6211ea240c6310901022603580888cbf18b432f44d98cca136210fc1b9043d1d3603991528e9305cc8e0473d80de3ff2388c07318691c060398c308dfb01cc61646ed80e630a236dc07318491b3e0398c208d9b01cc60a46c980e63042362c07318191af60398c088d7701cc60246a580e62ff2345c07317f1156e0398c00889701cc60e425b846a03fc0d781e3012609f4033810d02ca00f48a086a10d461a943df87c10f5e1a2c36d86ed0e021b143728017031244c485b8243025a07642ad844b05ee18fc12d84e320291ade8d380788b7315a401b45b781f645020d1c30104dd06860d1867303410a5e13f80ff065e0a5a178c2310531064e07f86fc8283322c21185370d6e1efc3aa8440819f14a422a84d681471c943a64085809e0212045c08b01461bd40678193211d033e893811702fa1eb2051c08b00e6033c0a08c1d0e92363c0458183230a336c63481591aaa36240d88065235a028c35d4141811601cc0a08c291abe33843a480ff065e449c6498c6b021601cc61487ad02ae0194670916b2321050606791ad0cda0cf404582f10e9205040c9c1c7232d0506045866d067a46b405182f10f5a055c2db81bd00ca026c3358665032606ac08481050b72050436787a70d7a1b322dcc06f083a0a3c07645b7812e46b4051808b224e16e457984250b6d16e603485b78156323a178d12700e630548878bfd180a06f419782f117f2042c0ac8073224e2ff4032919085e301cc6088c1517e219b43328661032a045c5fa8273211e09648bf89d5038e27842db85b905e230d2067c08b224e060c03980cf230a30746c48d550e92363c66d8c6902b2348c13e81b1019a1aee6c583db81fe025c5b4853d21be1ada067c08b224e033403980cf185234bc6af916b19c2324c3a482b101fe0cbc3d68c6b0e72055c3648db30f7e1b840ee853d1b5d033e04591270c36183c16d866d067a1c448ba818320d6033404b83db0e7a1d243d6815715e606f435d80d501de201406746bb8116449c30d860f05b619b419e8711030641ac1ed873d0e921eb40ab86f100d60f6404483b3224e03348ba809715e606f436686b70f7e1d5440281c70d76042c6308c6f18e631dc299843d01fe315a402d127019a026c332819302121aea366c097100a033c6b180ff19c91aee0de86b70d761efc3d786e10d9a04fc1588d1b199a454437e4af3a24e31f464481b301fe0cbc86e49938dc2075a3d6c6f100d619b433591828e93045c0bb911f211d1cf6388818320d60f6c04b9175224e03340398c15221e2ff460281bd065e033c35b87bf0dc243bc17247398216056409f46f580e63062378c04f0cda19ac67446d18b5e0b9a066c06500ce320a045c08b019a32fc0558cbb084a0d248d69111196e328c0d980ab197601a46568283196203fc06786bb0f5e1cf4197828f00de1b440f2910104511b4665880ab197601a414791ad195a444465382570b2a43e233cc1e5051e12ee03785950451033625d8d89011646b48888c7919b606bc6aa80ff235a028c0558d8500d2033c35e87a70eee362c8928435019a364a25dc08b235a12ea1efc1710931077e1d58498817f033c35e87a70eee141a055c4330f59022e0558cbf196e45d4658866d067a328c05f8cb71956022c30d860f03be10941ed8cbb18a21d220efc09701fe06cc033832f0cc6445c12a81df195a083604e901283bf090404540bf815632dc336833d195645d46588ca301fe) (ReplayFast.packedGroup 6 0x22a440c09f013a17442ea88809ffb0c0c06f80dd01b6008c04c809b05d646840d081a71a9a04a409b84db09de21163138853107e211442585d71ff933a6171830319d1469e1ec85baa34b112423845bf848216fa8cbc09f013613ac8cb519b89ca1a42674c0990056006c04d8ce90341465e22784d6a323026404e8274a31700ec03c51858ba2090417f85bd0e471e7439148b585c645ea458c7ab0f1a15ca448c01b005a0822441c099013a09ca440c8b5192622c243fc81d0ba2218243dc639056a195443cc69d0f7921d622a84d68ebf00ac06d8155027a462c8c28891230a189c01580db02aa419c06f80dd0046027c04c809d01360c841818d4d234206840d3812909b613bc3af887910fe21d443d8449094211c43b391910f92220c2e98c9311011d7e313809f013a0a8c31c8845107e214c4258449094211c43af87670c0646442a985cb10c146462e787c891232244449c3030675224604c809d11220c141394891a322419c8cb91a11122466c43c84a110fd224644884a11125468604c809b09ea069a8cbd19120ce19cc8cb919b112212842a88892a33718e41518099013a0c247cf8e77056a1c64395833104b220728cbc67320ce21e4250855110fd464604e809b1e0e3e8417a8fcaa317026404d81730341461601580db02aa026404d81a102e645ec433518386020d027fec4a108923ff43485181a19e11ba8bfc6271ae545ee321865ea2f30a1c0f68228a2eb016405d50958ba242528b5c5d104821f0c8a482f883eb07cc0fa8622a2cf07941144ce1869a33828b2c3f307f213b46ca5163812e109c34a516181f603f47aa515f82c6050a8acc5330a11454e31d867c9fa73f4c1e18fdaa2a3079c12547d18fa21ec28a6d00d0cad44c60369130a297155c2bc514188020ff4725513d869210941df8d399a720e8289ace5302c638e2899c2e50cbd44c6038849aa25b00ec20080a49dd70f1c1e18eeaa257016c09d51298f021f22635c04918d5449604e828901d9448e363812ca243048c846851d0645446e085810f1c754466091908ca1b3019486c511580be00da889c5650c9e188a888c0eb01b208a400f8088a1af10ac86b510b8362446c0a15109838a0a241904dab89c636ac29f50838626420a883c4fb017206aa881c75f200e19ea880c5550ae943f63bd87868e07155438150f98f021f6a87bc4f50a9543d62788674a1df13c423d50e9889e1c6a871c44f08f509a61458268a1bf18b433a50dd85c6197a86bc3550761434e3c187a0873702e413b4391872200841cd50d180b2103c1a78392a19f1d9c3e450c789fe13742a050c189d6113c23e50bd8f6636d26bbc5cd1aed42de3b087890ae617fc237440b89ce0dbc20550b5889e1202858c30d05f942ae3318674a143194424e42d58ca20b52845c7ab0f3a1702842c44d08f941ae1c48584a0b71dcc82ad1870cad411627e84d2a06f13b41f584d0a0671df429f502d8ca2053424b5027889a405627c847a898b13fc2624d699ad21dfa809c7670f761952808c4490ee63ff63b184709b7717442e04db58c6a19526d9c289064d36be3d986549b571df43bf8761230e11c42fd86549b4704e42404d9f8ac6158401b4d9b889e13426cac45509a5364e30082fe9abf137c6af4d8f8bd203b26c5d19d0665362609b847c9b0b19243444d838a3a1a22126c1e7049935de04b80951ac535ce8c986549ad3461c32a4d638aae17026afc449098d356e144917a9aab00741014d4d89f6416418191e09a9313b426b4d4380b608226a0c6af0e750e8e1d1829f00f934fe31782089a7703d42028047014d34e614f807a9a6734cc7e183c51f7134ce1dc83bf1f7934be28d8d2b88aa1342691c0532059346e0b981549a2f06f4158813e9a2b1154274850d09a134360c081549a0b00fc03e45b98ad616e2680c5170a910b1e15d82c719f30d641ab862299eb1d0c1d04cf189e6104a676cc01072533a609d84f9034d3396226847a99c30f341d84cdf88461a5266dc06d039203b266ac6490a2e1a22668c03b0786101c03d8c53014933361e3807b0d561d742214cc783960552662c17522d200748784cc189ba1a4265dc4f70ce932e60e68c96996f113438d4cb18a7a10f2655c3450741329e2ee80ec99470c1413a4c9f98020e5a64bc2912065324e2af85ca991f101c0524c8b806a0822644c53d03b1303660686a0990700d41ca4c778d2a1b04350874318ed31f635386e703b131e61e3807e98ef01f4639c009074131be29a81d92142453a635c46b025931a68a791c703113186148832098af1a1c1914c518cee0c8a623d039041530f68aa807c986b0d341d84c3180a243c2616c1c9185304540aa4c25836e043c8a74c218eaa10f260ec68705220ca260cc583072d305619682e682571b1c0954c11835e00f435b4c0da21a1eba604c34d072d3016334872f066530061a983510c452ff603c86a1221a453a5fac04f21e11bce3e487810a7d0516379859702892c160af8bf485b3194416d42d185a2185416c414182060502438c06710e1163e038858e8fa709f4582468d80d21a323e7c1b1220d125624a84968f9b03f48d047cb884644ca3e3c4fd21811f1613f91ca8f830a1489147bf80e2422a39cc1b10e711ede03591088f5f06c46cd430b83620c2a3d4c09122051bbe14086ee8f4f)) (q (ReplayFast.packedGroup 6 0x3b727e7c2b1050a442a76ec071005200647f78f391f9e0e5c76e83949f9f01b40388eef036201bc7ca80270ade160c7b78233007e1afc0f086a10d46443437587af028607f400582b104aa1f3c7f18281100a3eb276ec8b9071219342d84e898ff601c40358e890a7a37aa744c7fb00d601c471946978172106a1d3c697074d389e32d87b1200e3756186907a8ff71fec03583b5077a0eec7164dc381c20094846480b89da35240cc84168ff700a400c83b31baa0e5c2c1862f07260ef41dd84370876370c07280e100de01b40358ff71bbe381470f8dfb1dba2334294865109da19d47448e2705621fec4054e8981c603847444edd8d0e01bc0358e0503c201b46ef80611c4e06f415882851c2a08c43ef90c29bab0ef41dd806b1fee387c6ea8ea58c9222e26eac6311b8616b407280e1119a14a432890c109d6375433a4e89866e0ca26eac303026e0ba26e1c0e501c201ac33086650a521c421d1c8151c35005600a8007074535062ea91c690fb04ec036806b1d1121ce26e9090902b0ef41e18fce900f1a8487283a08fc3350405245ad8fc220542d687ed0b52201a2d6c8150b5a1f8c403c873100e3b7400c80270412370c1198dd490e71f8443e48078fc2205476e806b100e37bc2d7923a900f201c83a806f00d6381400c802710e608246fd87fb846238523f0c8151dba1fec321807100de00640138ea5077a21647ca92510fc13a961d9807100d600a400c8e33076a38b42d48ea49fef01c40358e37077a3fda42cc07100da0ef4777815f1e71205676e87fb0c8622e48bd82e110b220442d4881510fa01c4035802900320ecc1b583971c5a0ef47f7485980e201bc00c8027248a21641de8f9524a316a411982091edd2166037806b1c0a168c42c524f89c611ba926c64505c2197a925c2311c21491e2d48396a48b16bc41d4f7b80e201bc0358e011e873d0c11b8f7a8ff71fec76ecedd0c8622e44204f1b80e201b424c4edd8b5e20ec24f884e90fb16bc40648738b3e16b443948599066085c42c47fba2f621f417091310ff63b72789c2310466385276ec06f1f2e006401385a9041201ac76e8f71046638d276ece8510153b5e62e82989d4b22e41cb4e8581c201b477882b1183a3f9a43ec87d0fc5233607280e100e201b4922852890fb16a4321806b0032009c10488cd10fa375471a8233100d3756036806b1dae37ec0af8f1290fb37542d7887c9bab190c45c48cd803200946e18dd51199370e037806d00d6381476e815f1e351fee321917b00de01b4035802500320b8c3fd8dc31c0a3b743f1815b1d4a375645c813a9b87009400c88b9027623343fb87f3093e16bc3f648cd80de01b403588cd1baa05a474248cd80de01ac0b1815d1b851fee321917b05be0b8c92387fb117301c4036844d09311fee3fd85a710fa1fdc3f9849f0fd921f643e84a70946228243ec8b7095a22723fdc7fb249621f425188b9042e21da43ec87d042e2332925c81309462042923d17b248e01b40358ddf05be0b8c03880250032190c24c844d027637342d187fb249305646f75247a2f60b7c171807100da009400c8ef10c861264226813b1d7a056c2d187fb8fc21fec3f3524588aa1262921ce1f02c23762744cdf11d12371c036806b248305646ec4e8980da37c40358de89be337c40af81651d1137c6749815b1d9505160a282229bc337740ac8dca9b9f01b40358de11be205646e7523f866248f639787dca20f0c14883523b91421fb40ea888ca473057c0b28e8a8ff7085c3fd523789de19d291ac23504663d3a439c873042e2292919c019004e0822918c6a70e7e0ef4346c3a1001201ea10ec68d043948be30e862103ed48b627781aaa4570d141db83a0a453405409d5227887a30f661e8758a44b01340828086a44710cc1d851d7851a475a910c40f243f0d3c1f8521d81aa035c28e832a8997132c846521b83de089a90cc45706ba188a90bc4cd2051485627683e31a5d484e0828088a4230754907cd8b0cb54836311920b885e17141ae83f2a4131eac3ce85baa40f060c17d520580de08a401680eca4071ecc3c48572a403175c20451ff889a47f63288622a3df174c8f751fb809e428a8fcc36b23ef155c2b951f58ca2125a8f9c64b06321a228f8c45509a2435c24e51ef86d215ca8f6c5bb217e19ea2bcc36b216d11962ff84650af1478e0d381a500aa02ea134c269192547861f584188ea71d4c3c751df8f561d4420651dd8ca2124a8ecc4dd09fe130240fc305017209ca011c023103e219a8e9c4e30c560a8c189916aa3a3097c735481f903e45ea8e3c1fb0af53ff627784d499d344a42a04023a366008c40e488189e646da011d1a1104e008a422c76708dd209e27c8303104d20b627d84168047037c06e80db0046026404d8303034e06846a684db09de04a442248298bae220240fcce910ce3ff48e5881e904f18c433a4825813e0274416481f903e18e418191a1238e20a441284e3094219543d987610132026c0d381a109de04a48d28826905b174c2e7882d192620c28e6c09900360274016820904e9472e1808882a38f026404d84f9035204dc17551a1860646820efc64d03bd470627890849ffb33a47fe88669ea3189c18990089ce7097412b8e729cc7398c12c8f50a36f027c04c8416a36b155c2ba51b381ba036c04f86610656) (q (ReplayFast.packedGroup 6 0x36527e8c76108e137666f88dd91be205846f44fb98ca2123416b44cb824a132a64bc06b020a325a7c9c3c70a7a110a0f0c1e1050a086a103c58303ce081a7a1c44f09a53c962b38036981b18d46064f218b26488a267c125099e4232711cf43046a388a78bc1b702be46e45824f11885a13342944eef823a45a2776c4f5203d3b8e010834f2451346e08a82bb1a351cce1e08407008e03dc210834524561cec89c87330eb20dcc251843c9db744e41d04ecd80a60f4c0434ea58ba615ca742c6370aaa480c32b4ddd8aaa1fde7e88656866f1fdc25085ad0ffd0186036833700c237741df83bd1de13776036806b1bbe0eec6ee4e2f89f606aa6e4c4df089211ba60cc7b3086f137c2248436981b41e433d48d1a252151a45bc60b0c0a1272160c2c1056e188a409c1b11b911516101858488f313ec20c44378ec211ba19bc3b308f2018421b83bd077e0ee419b8ff288f3151421b847902b604a4036806b0b5a30322a2c479086e01841de83b9077e04a41d9807100da3fcc24d84fd116e3064409865b0f761ef43c0872f0a8922de0368071093603940708e2e902701bc7cb8c19102515160378f971ee208cc7428544886f018423c812900d610dc1dd83b71c5623441d980e501c201c403680290032126c45b83931c5f4304752852891a3018421b83b7077601ac715847902ba04a41d988d11c5e00a400c91c1248d38be035812900da30360bd87fe91a310dc035847902ba04a403684a5238205ec3f948b7902e16b445b849f094a234221bcc0d00d611e4094806d02f637bc03083b31c6a0ed421b8e2d0fee0cde19b85509b9303fc86c4c0d80d6492423c47fb83621bae085914e8d8f06d40ec45b7837e453a0fed0c10725018603886c71e4a11e4363806100e201b4766810b02521fec0378f170b6e1a8c37590c9007a04b422f8f3700de01c478b82350766038c0148019004e0f0c6e48c19072e3c442b781e103fa095412b824b1e411b1e030807100da1b1c0d88eed078e3bba363c06108f20594038806f00da1b1c7c98eed1f82042c60646c780c211e40b280f9007a0ecc038806f00da0f0c21b81d90dca455436380791c5e3b8c2db8edb238e3e3a771c07100da3ee477191c79832042c22f812c886f14ac21b4c0d981a16da7bdc4ed082d3b061868eb69d4719bc0d54e2f9d8201c47bd8e2384663d4a030c07100d611e470d80611c6510de29b84369c2302540f1868e9b83010c07980a480c30ecc711845f00520064038806b08d638a41c9849f00da376c0ae810b09f6384403580711b8204a46f581ab01e60182708c3b300de01c40358e0100da376c8688e2f1c62025c20f8e1104fa040c86c81b11bd5388e035807100da376c0ae812902f61fcc45ec4f9210922de45b84ab11791ce6021812c866f00a400c84f11d450186035807100da376c0d8810b00de380407180e100c20764372911d0e72345c15783371c4544fe158830a814f097c053510b8f72196a861c72f06614226360875d088141ee0f0821a9fef09047ff4f358d36196a75cc6210c2a127223cc4791d6b13f48984c7d877a3f6a407c3c71fa911e61d98c7d101e3ae475a83bd07720efc79a84791fe53cd62a8880e866f0cdc190487183c621c275acc7d101e3ae41d980711e6a0f141e38eb51fd93cd603883b31fea0f0c75a8fee9e670a0489f4ec1846a3dea75cc80f18fa0ecc038806b1d7238cc71883c11d6a38a275cc06b07663ae471a83b51d6a38b275cc06b07660eec1db8eb51c553ade3e8918c9d6b154423cc029003211e4751c4f307253a7e1db8e109d1f11348774e8b80e201b484440c7818e1b22744c025003218c409d4dcb89be46926e4cf33077a3cd2409c8131ee1370e27b8ce4901f203c4274c7d9b8601c40358dc91d6e0f1c75c46bf98fa1afa6e1cdcb101e370c1dc83bd1d6a3a2c7448e9e9d1701bc75188138466204a6e1c3b31b960ee41df83bd1d824704037806d0a1a3a2c7518eb518323a7c6e18e971d1e03e491c810f181a1afa6e6c6870655372e0358dcd0776372a6e6c06b1b993f4630187b09d7f1cfc89c85972276002c8a7480f8a5616b440784ab10c5203e407806b086e38d26d5c5570b9a15d260ec61d0c221262408c4cd2119203e4078437004e20441df8c1d1b56196c3dd87bd0f021cbc2a2853f09b6137475f8fd1108e438c4204ebf80de3afc7424fe38aaa15ca742c0f900de01b47788f971ff23dc40af81b1007e1adc1968e8506620a148bb4e8580de3e5c0368ef106160abc7424fd18b06350a75fcf711d5708cc7cb4c1d8b5a218a408c80f0b5a204421b80711fe92046255849f095a22f409b87fe901f10dc4078810902f13dc842481180e23ada407c43707720efc75a8811101e205c9198e9e902f3aac0378ea3046600fc75f806d1d1616b460e832d102e196c3dd87810a8a48e40d886b6983b01bc751827d01f608cc0368e8b01c23a5c91c81b1061645dc1578c1d1d65203e0378ea30b5a0e242c18e9f0466205c407865b09ca4142408c3bf07660ee475a806f1d4616b460c8e9f04662042779c1b11de53b761dc8fd0983300a400c8c189023205c6d588109d13160c9194859899a103c0d044379d120f1c42c84369d2b18bc33a47fb80e201b4766815b1d2910ee31a867a886f3a241e183c70ff610dc21d83b30b5a) (ReplayFast.packedGroup 6 0x283a5cec5fb2301283e50785cf0ba227d250cca190b9e17444fb4a19973a175c50c535f89fe27525bacb7512654d7625084a5095224829adc6390c6e2baa9acd04909252dd625184a716e94d5e5dd84ab16cd4d5657c849f15a537666ec8932979f138c26f8bcea69f4d3c59353538c6e2ab29a8c2950661489e9138a69153a127c5435227a6a2489c2558a5ca6a329842528a7ea69f12ac585534d95ce1294565534b89c64d2626f8b32926724cc491849f12594d1e54f8c0d15394d1627192708edf137c3b753439dca3e2470f8fb11e5244fc7e54b038c6a18e431b8b028a8b00d401085610a894d0625588faa67f2ac427f8a90a67b12c4530533b8bae29da7f5c4e509ba29ba798cfeb1fd214f47984feb8a6a14cc7964f2f9e5e3f9c29b8feaa673026c04c81a8825b04b486581d897570d3c1f94a2d945a173c2e889fe945b28b42eb8baaa66f10e49005335895e12ac833892491a312b44684ba99752173c2e889fc975328ac2eb8ba8a64f13e49934a0f941e175c5ca523fa47e19f2999d03904054cc60c184c6944b3a14512532f869e0fda996c63722fd4cae2e987c8a65304a48425327826e120a992c5d51d092e4e27284dd17252e7e99284e109ba2e7a992cbcf09ca2e5a991c64f0ace188a990ca7109c22a2a98fc07702dd4c7654c84dd151d4c6e3139192a63310e429f4bcb97962c642708b32979713742728b1697372e6c2708bcaa62f403432a531580ba0e524ecc5cd13b114e618793150a7214b4199923d20dd4c561879003255a1ec4298900720dd4c4e5ee84e517494c46275844f261f017c02d8480a61b0c3c75b50bfa58a42fc8a9530b976a13845c753098b9e17345c45307885e0fd2982ca0109ba280a981c361260317348a691f6a5ff17543a752cf86d64b3a97ec36b23c22116422878ea0ff13ec83f52fba07647da97cc4df09ce29ba97bc49f06d611ba97ac4df09ce2e62979c7830e554bc602f8396a0ab415496252ef88924602976c36f216d4bae0fd900ea59f4b3c3b2846ea5d307e480752e789be138c5454b9189be139c2718b90a5cb137c2718bd0a5c7128457a49d98ba22762970c4f30a99191632282df05a54b7e2aa8637201d4b762e685d113694b6e31b8a3ea5b3128454c52d783f62562468c1d511a14b5639791aea5a7435c24952d188aa47728c0c62b23014b3e3c691f6a59b18dc32b52cb885e0fca964c62723294b1e3d5879d25894b0e2e692c286bb00d4010835ca58b15642dd4ba18ba2173c4d64a1f8d221e0c75249fb943e17542e989fa943f287c2eb8ba0a58717442e789f886bb0d741a78544a58316142d58392a57f173c2e68b9aa17b42dc85e50cf8ba63a1223ad0cf08e94a4e9498ab0a57b0d5421583f2a57725848a989668fef11243fb52b98aae173495bd03b0ae948262ab85cd241115762ae864d0c4535a633092b68a8335a42a052b78c92188a6d1c03307f10e2e27b838b1b454ad618090dea5671e843c191f6a563189c3148aa4a4d30c2493448ab80c222aa454c06111514abe030888ca55b0c3c93448a780c2229a955c62710c54aa6018803304a603ac1fc529781ce03a494b52a7838a0c9a952c033004204ea951c62f20410e061c086969ac717346b152a18c7a0c3c33e529f8bf2195294ec64d09251fde2ac86370fed4a6e3b3878ea53310bc145929784a600d41fc5267a4ce1f5a94ac14d09354a4e1878a40a5231854249528f8f66195a82ac63520aa1e82946c7b30cb54a2e217921907f1404624f901123b311248ec5289949a292c5278a5714b2416e22491d90c6a416a943c4590c451dbe2248d5f0ede11ba942c3071d6d4a0e22c815121414a0685b87b2a4ff054493ec459024d49ee27f8eb6a4f3017c1044fd39fa6387a93bc021041149d63028674a4e70eac83c5271894211d23e8c7d10ca9170e2ac85c2a4df017c20d526d8706106a935c79d0fb219f2934cd8b2005499e8c3918ca4cb189c3158a86a4c71d3c930c7b3231920ee030883aa4bf18d4807525d8c86188a749cead1d2614dc758489d80c22272845c6292115496e0f6828704a549663208688a33f467c33e4ce799ce14cc29e8ceaa11717342ab908aa4af18d46b95193a326196a92ac6350c722912673cce70a6e36f2918c2e71af5489e24f84a114d1484e25084a3121548467459056a3ff03f491351f9895e4842841c63d210534360e58d0c98df06d46374f9381fa3e4a78bc0f91e2d39ce07e92309cc739cc73151e988aa40b28acc0f923d144862119158992f073489047d381f61f4a053c099192d011602280a69c23019c70851e18b9a47e28ebc4ed23c1452e31891fe991f03dc64744c589ba1312668c0f719a130460b28c108f9704043e547c7827a1f1a3e2c0ff0f89402631390089e23071c788469789f61a5a8a2c5cd229532fe0e491d68f530c3c837479781e21ea2039c0730f2d32b60498097197e02548a28cac8997071c26548258bae2092026c04d24252bce2e38af28f5b0a1c3d65253886a494614580eca49314342a4524783f6202291dc44f21dd48ce0fd85d5220148a60fd85d50476440437cc7890df1480e018801d0411476e8ed8003001e34e28e3c1e5045546e600783a0852f188416b421d84ae0a5a00ac015043944a621a81cd0d0e14a283cc64908aa1474249501f8a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x10e48ef4ee789c613945c74e7d8cb62aca3a8c5cf0ea1234e02c80b911a537667738f8b1f6638847e6913f1e552dbe11b82311bf91fb603088a9114222343f68b21861a47e2469c30511a609bc317828b049e094c074842f006a36cc04590650725234e182862f0cc648dc014c5ab005122fe45f88db0942234a4bac65108b20aac31140298b52198c317830520ca00a24b6c4f9200200dc099847c85a325b44ba42458ece1eec54f900514d500a62ee85d9039e17241238245060a157c3178663045219d426d84f5005209dc2c1922705a11ab627e926685a30b4435693d705a11ab69f18a79153a2a1c9e38a688c6739f47f98fbd1fe203d4200841f0d5a0d0c1a492231fdd0d469f993f126ad0b465dd82d085b344a429481cb05b10b4673e8ff31fe2100453d402989ea136c04e823f015e02d4135804d033e1614960836119c200a41a880ed0c663c140c082d1244e3c140d686be85a313f40e582d11642499c6ec4633835a3c1431986bf27de4fcc85093548d7f3ec47578f891e523f747ae8e1f1fb6059407f85370d7d18ce27e81cb05a22dbc24c863327dd3c1617782e7029305240bd4bdf953a2a4c27f8f0497a71a048a98bd309fe2f7a60ccb8306ce2f225e8c65121012eee53d8a8906ce29aa5ccc65b152a30645444b6f96de196c5c18bd517922eb49b48be696df1ecc3dd87610f022dbc6e48b67171e4c645dd4b6f97a22e645b7853ea7bf02e44164b21a7da2c829aacb0327bd4d3e8ee86510c420b4a8cfc30d233e0bf2576d35515d92c469a78b11165e127c59f534fa69e12942508b0e8c6718cc9ef93f397062f2424f8be6a7bf195c3d9871f27be4fc625284a116ed4fbe5a88b13094a2cc29f6d3e316021f5438f93ed1ffe2bb2580d2a127d618ec58053ed8e3e1d846e48fff15e14fae186867ca7c70c3484e53df9ffe2bba590cb2127be2aee9f18db50f661d846e48f5115754fa67e58fb1065e3ca2706cf79246a38329f3c2ad1801476e03491da92db3ffc4b653e580ba04ea55cc31315714f8e7a88ab885a344a40e582d0a7c313bc0c684d6a143054c85053df966a13fc59f4b2195be2c82570caf115c22bb4569936915f12c869338b21167d046608c811b0c451ab61ee86ad01514f7684681a0a7b713bc26853d388ae0d7a826c4fd23d1096e15182172099073e182826f0b3a160c0ff93d30abe172c217809f060a18bc33185df045216a42d590d70cea1a5c13984ef09f2066c0cf80af009a0fc4014835b01da073c19181cd19b642820e7c1cf0396096c9ecc65109312c865908b35165e4da45884f05a68e3c149338a69150e29e49b48a929e0b29ac54a8a7b26d22a220e7c1cf02a6096e2d982e704b52ece27f8bb316da4f1c5cb425ba44e499412d8f04a78f10e49e353d7949e291c5268a49149613fc9b44b4b8c6e2d2a9eac99d042e2f7a9e9c3050c5e198c9e8c4f50ce94f3e03680e1064e0b429e6c45d09a54f2e32b918d26a54f261898a309e0b3e647d782f51e092e365c6926725e9096e70f8f291f123e84783825b1d5d4f1e1b3849f1fe5499e933843aa78b0c3c84e50438cc613d4821530b860a02bc13952f5a5ea4c2a9e1d39b096226aa9e0c019005201ac038839907a94efe83388f4a77b23fc2588a5c91cf4ef425284a911cd4ef64f284b111d54ee61b592faa1d343a49dc53bb8932331c24953b989ea0dfc38d8451082640d42a7482180c220829dbc23f07ae17029dac0d701aa0ca29d9c2ef05ad16ee2ab85ba9e9f37cc7698f411e9e3d6489f8f0ca7632c0c32a4ad989be139c56c50c3852a430a9d7c5a514e94eb61b08e84a757145c87b538989ea437a133d38904cd48f691e867c971b4eac26f84e117194eae5d984e7172d4ea627e854ca74f0da46a0469f89fa1a7a9d2c62724c5418e2ac85bc9e4b0de483145658aca3c929d1c63925d54e663149398a7431d74374539f92124e768338a84a5d7155c2e692eaa73726bc83388e28fa318d43e8510ba21615d29ccc5d524ad260e2718982a72317349c853978e0e1ca29cac5d50b9a28aa9c9c4af0cb51cc68d1843c8d5b1cc4356510b8f1a442a959d2b3271546d68da865aa72319548dad00d23694b969728bbaa71f02dc7174bb589c613745da477f8f061dfa5b7c43916dd4e362719304a4d749ac9c5c5570b794e263848790a70f138c26e8a7ca70b07ec46f46d98db21e129c1c2170b154e060b981a4a6ff0dfc993537d803e00c409d537ba0ce2422967c36b14b54b0e24f92ce93f74b0c4fd52b98c524ae28ccd199092d4de60d281a726ef015409d5375895a2d929b9c4a714c14dc622b8d68a6df189c92b52d583aa4b54334536d885a0fd29b5c3d706c2104a674c1d519d1102624f8408a6d30d9c21c849f0ee741a46e447638ee61d8c6e448d1887223429b3c4ef21bd4d961b39180a67f13ec86f533b89ca138c53650518e9e1f543405033885a0fca5c8c4e524c5283e5079256970b2864931433583aa0cd256fcb91170910262248367087210246e483d90ec24cfc819475188920f6424f840986ce10e423784090ea21d924e4cadf0bae173c4e44adf95be17444e14b8ba0a21952503cb8b0bae173c5034b8b971617444f94ba197424cec4dc5363829a0b629b0c01f006a0e4a5c2d36109ca13745c25361970e13845d74437886e) (ReplayFast.packedGroup 6 0x11740c78bd52066135a5c1c0b501720c1456f83f701322e0c9eb8be708b22f7a5f3ca2b0cd6188c3288b9986460b9c9f44b8395be02845c1451b81a6161413581cf03fe0d7c05a80b90b3a488c28d8b9897ab13bc9ed84d307e6063c81f451b89de186c04c8bd50a36147c1f980cf031e2f7e41d803697ab185431084929733028456f8b8327ae2f7c30a86211d8213f4249435f90ea489c31780d30b3a15842c2826b039e0d7c65f83051732199433a4bc9831a134a3a8ca6b17aa29ec5e48be70ea22fba5ccc0a101722e6265fc035017201343358cbf27a633e49f6865109220c8c173934286bf1584069858504d6073c019803501720c142ce862f0c421854156835f21ae32fc7b191dd093213340a69378848b3b0454f8bbb04893d8e86b83f5085a477265fc4ef260d0d7e01a8033055a188465f835e97332b7c5c18b9927ad32fe182861b27a21854310804d14564fb421984ef033e066c2fa80e70522466415d922717f33abc7838e1f1f623e2479493e917f12e6646e8bde97072a7c53d8bbb17322e0a569c62f14552b1e5638acb09422b4a4bbc977133a10e44c0497192e613fc4b840d38b3a034a5b7c64f1e9e188a5a6c30d23bd2b0680393ea957700f403d49a5a6c60b9a069c0d310eb13d42a841479512372454a40d38b0615f40a38255009a034c868834f081e45d406b80d9113a47544d282e7045a1eb44b3887512ce08fc55d896491a313944684abba31a1ecc38f89531ffe25424d2c255250525a6186935120e20bf243ac9a505a30c4c186896881a7034c27c862f1456067445e40d381a60b9c1918583028e0d841688c9310ea269455d830d1f9a2b0459f91d316992aee9138c0d09fa251445349a59f3e3d6412b8fae90eb0b9c2c18351268d0b4606982e70b0615f40a3825500b20d8402691790f5a228401a839309f6259412a88a100620b9c02691790f5a08fc1688323244e229c43a8945032a34349a148a7a7c62aea450d29104a10b461a882d1134a1c848c393b08f5b2dbc6f992351e81034e3d6809900b2051c12a838922ea034c2be837d113a022c8f647db889e4f6a3d6c14704aa1f6c45087ad197e0a3419380e9039a0ec424d47ad80b2051c12a87db114202640378f4f0b0615f41b0808b04aa1eb4649862f0ca2188c2238455244e09543d688a71ec62ccc84a8fcc9ec73edc7b182571f4542565e791810ba22aba7e6c30d165d2cce32d87b30ec240246068fcd14fe37241868b329f9b13fc927830d1649229e5da88a717de4f3c5e448a78c4e196c45387b2976b2ed497248a78ec211bc3a785d1178d228601a837b0452035c8ba47db8fb6026402c81470afa160c12a889d01760dec843862f1142172c9118db31f9a22960e6849a9143095444690bb250d227606b80d5064d1f6e02c937509f60dec3ed488d913a22ac9558061111a229445088a709c6376618690948fb7026432887db05de37647a782d28fb701349b18b4f0c4221d43ed53cf8ba246029bac14704aa01648ba839301ae00d41258c931c194d1e7d88f5d04ae3e8294ac241155d3b9e313865b0f664d1c773874ea50f3d3c0fb80370ca24a1a3fbc6270fed4a462e585df0495234e4f484a113c9051e469862f028e43441a7840f22ea03648ea9221089e13e433a819d08f94a0e8ba80d300b202648f6cf4f229541de1868f2e9ae72c0c6b94f4f85524fba6ecc06f01c64f3a515d3750ce9239e94190772295237618690088fb719440a69199093203a41d846bf8d7e303451589fd144e2d2450d8ba90ab218ec3ed91ec8d7f28745178a29145a3b9c996414791a6376446e85830afa01643178e0d017613ec835837b0aa2488c02c8e0d017613ec35f80eb01d210d4193808b0cea06640ce84d51e9e0d840a3822d0ca207bc22389bd25224a544735291937618d4606865520121ecc3b09291061a275a948d38d09fe11bc5004f4fa4464fb40a346bfa446016470680bb09f617d4073828f0522022c33a8199033a033c0a3c82100b2013404c8147006e48bc94881f6828f4a0c173814711ce3c1c7ee81bb0d7d051e0a381789c1b035c06c85f49bb32374469820c928b11549ed48dd8b0615f446980990c5e198c2e585dd0bbe33841258027128a13ec83580b10cea03b40ce81f3004e45e446e85190a9923760d6804d11ba126c78286bf0296239e4738932927f286c27f8a1091bb013404c8cb90396147c16c82e702f23d3c5b79343128e2374256893e928b092c0f98035006245e402c804d22ea0e4c06a84f9064e19d40cc819d09f2419c226914b23820bbc26b81550a523d3c6ec8b6f128e251427f894e96df2dbc70648d38b06234a9f7c2ab006d2036030880ca7db0a3c1145375a10e022a48fd375123e12bc5b05375895212844904b65886a033c07385f4969f06540bd8181029a0b9a5a4c67b0d0218ec1868b488fb71f6c3c0900709ca14fc21c83ff16ca18ac3e14b4b969e2d2c5a8424594f63b9c5c18a89048a4d5c795c5fb08dd2e0e5f78b831e562f229abc6550f7629ac3c09318a6ab0bbc37a513f83aa139489f51df86262b0289fc4390a8d2ee6177934296eb47740aa849a92672dd44999375177142860c784d6a103499c52b4b4f96a22c8c5a08b4f0c4e13942e78d729fe3173c58c4fcd851207241934fb3891e05ea795c5cf0c56)) (q (ReplayFast.packedGroup 6 0x498a5f6ca2d23261d425a5c057060609dc27784fb145616745f68ae1067a2d3c15f8b4a88132ea45438a79152610245344a0f9d6e13fc5074bed80ae0c0c13b84ef09f628ac2ce8ae1067a2eb65a78af18522451a570c55f25222afe00f80352581094650c84db09de13ec12892651742495a50cca19153909469328abf04a22a4a55fcabf09fe0c4c5704abf86262bc2515d30706ba157c40692c107e2007c075824a9143453c0058694901b157c2e582838bba08861ae83f081a730645d6407389f2154202bc0d30c5e0c0c02b84f90cea1994331861700e641ac98380d30c5e0c0c27c86750116185c2c2805920d608848c1909f01750886069862f060613e433a804d0dda025c04586170b0a0df435e859d0cc60cb4366910f018e09541378bbb052245e478291730d8a450c06687bf04fa369c88b407381a60c0c02b804d044201cc1a0804d01a618bc18184f90cea1aec29591bf0d920254331832d220a1b343629171221e019c0f191c1032a04dc3a482eb22860abc18a81db0dca1b848ae8695044610748e4422181a618bc181805709f219d4332804d0dea01cc36686bb221e08842ad81a50e921c043528c9b2252043c63787108443186427c81950b061202039c62f060613e433a91bf0d92025433286630896022c14183d7260e1d3437e83fb01720e24034842106ba1b3c03983b5038208840c342519752203427f90910bfa18ec8b58bec80af034c181809900ae167412884ef09ea13ec55f805921a20e4c01a8561069a2284057826f17760cf414485dd2252336c24d48a1914228ac8ba4abf8b3a16142af8abf06812eee137833d158f0a241294abf867a2d3c14880e9158e0caa49fca2d1ae520364fe8a11141224fc4064a199432495a4b4c23318210b0694a89ba84a31674181804d0c5e19d430b86f50d7a1614868808b0d9a09440d287490581031e33190bb018d0b06307861921361262128d0d10116198c86a8f05209602e412880c680af21d42c191bf01a60c0c026862f0b3a015c0cf81950cea186430786f50d920b048958033022a1a2e3df84988583199430786190ab60c0c9c082f52332125c0e6844a80af16740698303009a18bc4b4868b0cd613bc27d805723060cf42bf8abf05820baa55fc29123060b7419581c902f51c363b08bbb028d015e02b82030ac62afa345d1bf00ae0c0c196862f0cea198c33286cf0dea1b2434580491f66080c12a80b9260e1b3404586ed04f644141a386c5034a443c86a829b021238443864fb386060694782c0350062199484690d501d22fe68ea808a92d3167406983030c5e186430e901d0cea13bc55f9183237e2fe42ce833d12d20bac18a8ac7857e17d48948ac697f3324c2ee8bb986b60fc25a5c435158f10cc24d4abfa37e015c10180bb006a2afc515c5cb1c1925a602b809905ba25a405d81ff067a115c22c90ad006d25a606b80d506560cf20e7c4e526a64d5a069c0d3204e073a466c4f921c522365158675085e4752410d34d09562b1a406d36913dd1afe410880d26a24aba2a2ce1f1f6208d47c443e5861a39f20e7c875039d09164669130839f489c5fc83e50a8a073c069859d0c5e091435f896900ae080c026888d08aa2d2a5a7c2910be92d2e277866509a6066433a488da1ae199426484cd20721f060f28651091e0c8c1738ee51fb63f2c7eb8f071c3e3ec47c4842101f61f0235fc0570406013405d80d9113a0fcc22a81e509de199481c84d109ae2d3c2478bb8848b034c2ce81cf17f222341f28545013216142b182450d7e02dc4b490d7006e1874277818f09a62d2c27e8c0d14ad2236446882092d313bc20946bf848a184430e86bf25a64f6a35fc4ef09fa40cc26b86bf030625a48404b9988620ec24b4cec1252a25a44b242458c22187404c88ab048a02dc01b818f1a92435c52c8b4b983a05445cc4245848a435c1f9842d0925091627784d109fa2acc5a580a104892fe61f284ef0cca073c069859d009a18bc2af858500ae16fc1018bf906a2115433a9039033206746ca84fd1f66499c4994bf980ae0fac05d80d722ce22742778665009a080c33a8199033a365433284c920722fe47d982ee87cb3c141f2854501a63eda7e6d35125753ede27d8413085e0fe27d1c309160d3c16782805707ca073c2ce8e0d01752f7e1a88bde9f3f2b7c9eb4f63a6be275a782c0d30b3a15141f285850c2218749118f05086a124a782c5f501ce44da5efcbb5145a4c6c55943e58a8a073c069859d0c5e157c2c280570b7e0f5c86b8abf09f602c41f28bde997f0c341994bdf80ae198c02680990406009c2ef867501da06640ce8bdf060e4a2465f900917a72f4c3ee872f1cfb26ec9a88964997f0d4473e8bef8f7a1cbc1988967052a26f25efc1e503d22f7c1738bf903020d4449988dd16212f7e16c8f05269d2afe05d80d907e116fe2af85cb03ce4a422a2c1cf01a615121f4cc0d09fa4f6c1eb918d0f661e7c7a889c9157e16fc4df435f806a0fa494841cf8b3a18bc18280b906be073c27a93d10cc619941fb8a2a97ab0c1413741cf839e157c2b1835f016a02e404c8bd50a362f7a5eac1cf0afe0d7c0e7855f0ac6184430e83050b3a09bc1298b8381ce03ac29483b10925146e2778bd4839f489c069858504d6073c0ff835f060a1674317851b17062f9e332923697ab) (q (ReplayFast.packedGroup 6 0x34c02b82831376295c2df85f78afa160c8cb838f06fa18bc4a645bf97522e7c18683e50e521c9c3a790070bee19f2141c02706c2051c06985bf05062b8635687da85074f8c14149cb9b6a1ef439787b1200e0c347e642839b6a1ee43a2862717960a0c49ed2570bae174458f45bf81a636d4013836107ae4f8c3dc87450f6627bc1414147804e286402b8a270abe009c50c89cb127a22a42af802701a6015c317837d071e295c5708c930b7e0274580894d028d2c0652b830d17a52b864548a57071e0df41b0855f0c5e0f5c04f8c9b028e2a741868a6914f239f421c84e50e521d1c900494d91520c34833888d05de0c8c64741478cc625347cf8146927b009c50c8057127a289e1c4841a927b157c0138a19127a272a508c66314323a5249ec0d31432009c49e8a111b6a1ef4397830d26a225744ab86270bae2e42508c36101a62864013893d1b6a1ecc8c3862713de0f5c60684fd0fb62f2c34885d7149127be52787471492291c2729336927b157c49e89cb8b0a438c12849a5827206aa49ecdb50f721d141b08283061a26cc22f91f927350a0e4e889cf127a275c21c83cb00ee419c4724147944e272c12d869d0fba2c02013c0271566009c0a380d30b3a26ec9328a8714ae2a742718aab1bb22aba12ec4e3150d062e1869350828f009c5598a1900ae051c20b818b0b06106a0c5c147004e034c02b83d707d6062c2e481a102520974141476f9f3247447a442839412286c50889ef179e40420c5c3eb07ae157c2c283610306177c2e492a703160a0c3b78295061a398c7cd476f965e1dbc59a4283931a1dbc4ca418b94121dbc50841478b3a009c0698a1900ae051c57085bf00b6062c14191bd07da177c4d28d9509fa2d243ee872f07ca295a570c55f16662b820a3c59d004e034c02b81470b7e17745ef85df0b92459c0d089a5813e22a47888bb31ff24a9c851820303d22d2c4d28fa11f62096473c4b4b943641dc4ef41478abe009c454805715c216140a3809f00a617747ee8bde9667161402e81468d7f4abc18686be931f398c7cd8e6d04be3d2a0e7c09f1ae5051e5a592c0804f286402b8147082e009c2ce865b0f66073c3cf83d71b75229e271898e911b19947cf425d911a3e7473a825d1ead2236446825704be39c2446ce6504b23d320e7d3e3039d102618682fa8443423408b8e2e839f051c0698a1900ae073c110894509fa3032110cc0d09fa167486b805701a628640a381cf0cb61ecc22a8d950306477481f41cf8cb61ecc3b0928907ae10641b08a4b1b922932063c6cd0116031c35e414781a6009c2048147039e28b47d78ee6839f051c069802708123ecc0698147004e10247d79080828f034c01384090cb61ecc3cf859d07ae0d746dd903327c63342013ca1900ae009c20b80270cb61ecc3b08a1900ae0fac0e7841b06c2051a0e7c59d21ae009c1f580d31432015c606841b09fa0d844538b33088e4772013c027006a00841ae820315c1009e2ce8a1901a618bc013888d04d22b82013c0d30cb6167450c80570bba0884013906b14b2177c5f78a7b20e2424454f81cf09fa3652848c8ab013e3c447fc8bb323d2428a838cfb714b141ae4558221013e157c02b85852582014c02e8fdd8bbe2ecc0d040278bba08840698a1900ae3f742ef8c0d09fa365460684fd013e060c7fc8203004e2ecc85191e90cb61ec480386350cfa1ecc186903f8e3e44bc5184ff9803201445d94fdd8442027c2af85852582006402985df181a13f46ca8bb3831a2eca6ddcaad156226f42ac82411b753f6e169936305dd3ede1848a449f673b047d7c4fd12893e7e7a78e809e2f063c9e64e8188aa47f273bc6752362069a71bc0cf09a938461ae83f299a3334422a93db257a4772668c45507d1102656f84089823090417c4b858c4e0d446088b8497bf09446684a1981a613d427d84f909de136c7088251143110265ef84091f3d384627c80d309ea13ec27784db19a22862204c30d081133462ee822115c1323e7d78e7704be3d625d9c10701d928ae14a823c94332f7c7cf830d1431283e7948e1f1fba3f6c7838ee50a6e3c5a141d1bd1019034e02b862f0606034c27a93d1034e06ac8b7833c81a70c0c02b862f01a613e433a863309f20a0a386c047191d0a0e31783030cea185c6d382830b09034e18180570c5e28ac0698675050618ce876833c85070c0c0d381ab1e0a1e8a128c2830b7d034e2778a2b0606015c128820103fe460c139833d0512094c06982eb21460c5c2ee9129020e44c489240d3860609cc0ff833d0512094c2d983072306095427d84ef02ae0b746ad832b034207340bb859d0b06172491386330e1a2a740698bb31d02334471b470d9606402432a870d0f6509469138250927f070c08e81548ea30714846425189f613bc26d8a2b060649946aa8e11225604d48de880d0b3a094419d8307141d094693284fb09de136c16e8251127e1d42128d26509f6136c1284e1194563554277830300ae068484681c5067935560188d5499a333447fc4a2b8606015c3178a2b0cea185c2c28da79d16069c0d5809b1e0a045c8b7805d011635ce1a7803699370d3c60cc42f07e12fb627e8eb696970d3c2c24a2b89f613bc26d8057060609dc5a5833b060e28ac5708a19a44e4994507cbed0813499450c9265141e1022608c4a1140e) (ReplayFast.packedGroup 6 0x3ffc184917c9dcf248c3444ee580a24cca771c03f00f53b46921816b02be3b9275fc22d04520b140f74eb58606069a125c1f504953a6621684cd243d3a36216921e9d0f07b425d4e7d8b22188a73cc03b00f537161eb84d090df0a8c17d47f990de1fe46e2420b80be00dc1be820a9ceb02540498e5a9ce700d401993e69ce306c48f5813e8e6f1cdc35a4e6d860a4e22644c101191139967988f2e9cc707b41438226809f013c09d4cb1877632c270bc34f206537c61f58d489bbb0a3c1164dd989d6407a6ebc0fb1dae01f26e7c41f087d082e02f820a8a9b13c42a6467b8c6e19ea6ddc66526cd363e21683f09b17188430a84969b13362447784a111d5286e5048a1b094623ca6c4c4af0952280a6c0c66321bd35ce27b841a8fb31e643ec4d3987de13425b2c45909311e762ab878d0f3a2d942ba4d2f86020cf2668d03526b1326e28e8944991f018c6c04bb38b323382375c1bf0dd5236e210922a917f10941a483a0912b04340d78188911f14d40da9158910b0d141db887788d60dca437c16502be3a1a3f5c4eb1e851f9e18c82ea8b5b03ec03e432980da373c1948e9902be3a32194c15b02ca3b42071c643109e038c43184af09422ecc2d68649065116b644790670fd50ca642780e310c612bc2508651226213f4194930d10ee419c3f34329917e419c40040e3976621bc44a85ad01c603843288649110a236c194830f05ce3f2a44ac643112921be75a886e912f0a8c903488989ca1d3a437cbb30ca21924444886f2106225a444c6510c92323c184830d1111323e3e888688b8317241f9447184821702088c111021611c25f7c2a30565075e07c81d722ae01ea5f6c183225d2f7e27c905697a713dc23d4bcf8956413c83e4bb381ca19240709131176614a25e5c0f90362075c3729155223a01ec002914e97670c0c3028e8b246d2e46324807100da2e1622a851d0939163687e858c97070a8c18482b296eb17343c4879f22022d9659981f916a308fc1374b4b8b364fb25a4c4211ce51fee0ac87fa88f302e423c45bb8b9a16ea59ac4f91b112cce2e6938a963f198474a4b018b924a6207ac5cd23ed029e0e680a6808b03d4022435d89d20d72576c4ef1e2d2b861ad8ee2828306d40a04ad38c52377255fc0671f9d28b60328ebe944f0f0c020807a9433057c73983bd0b2e1ebc00980051a7128460289072940f18a497f49ef8a7e43e433f44758c5611d24e5c4e10d2125c62788d00929f0a4492c494d9b16195a49ec5e71b1d0f8e1f184d092470c7418d80ec91cf13fc83748ab80a6428a454c05900ba068220cc099013e1062451c15109322e6424b488d8162105a410cfeb2641135e27784d6901b137c97747f982ca05646eb47ef8ff212ac25787ee8ff31fe425888a2886f1ecc21b8a068f83073419344d7a7b6135c69781c701d917de4108aec87d3113c229908c81a713e4800847a80af06ac0d38117225500a67d18b50804f009c27d80570bee106a013c02700ae0c1413b81ff00520c143934029804e0c141f480d309de009c18280570f8207fc01487268fdb158c55f47c1804e015c3b1c30504ed1c9e13986bf8516094a2fbc027060a015c2c182768b7f29fc6e48a8a8a971d8c8ec40278b3a28642a88026892b0904131435d8a1a3652141d2f914fa13845364251861a2fb42a5402784a2009c50c922707123392128c02704a20d445599335153d09460138a1904a20a0c871922685070944069802700ae0a0c52b89bb0bee489a141c28304a2009c50c9227218204dc570838f06fa113c8cb866521ae40cc2be835d09a50a0e12880d3004e2864317855f0506117c8cb844f21820df41c7813705de428c24a819709ae134c1eb90d709fa16fc4548a57111a0c8c1868fc71c2e3c9c0b583bf124516fe1b08eb7061a46343d989ef2785125612880d305060e3c50c8ad321ae430409b837d089e465c2af866500ae069c1aecf1122621254473893e8507489c013425181a6009c50c828304a233942df42518abe09442c2428381a6009c50c835d0e4e0a0c2df866d14321afc2be8a19089a419c8428133071e0df40698a190b061fb43e0824f0bea03745c1828f12da18540fb47c181d23c845b28b748e4f2034128917917be0e3c580908524ce04dc17790a30f5a23744b846bf832e42121aec0d3004e286402b83e90b7e0d740d3838f06fa026c8c687bd0e5e1afc4b68031211a03a40e181c719c2126a2dfcb1115be2e142df43e98c5e42aa1f2cdf11bd249046e3435d9752295c1868a93155629e455783d9217d09a609b90c0804f009c50c8550828f095c19840278b3a051c50c805704d2009c20d835d1565009e0a38269004e2acc1c4835d945a189c53d919309ca2a7a134ca1900ae0f9420d802701a6051c455855f07ca16146aa8663143218bc508826904a2027c1ae90d7089e4c4401b8481207204dc0cb90a30f82134a1f2c147004e0d841c48ab307ca29ec54f86270bae13948c943e5945e27fc50e894f13e2196c21c87b90e8a0f2c03b93be828f16740138a1900ae289c069814714ae0c341f28727200e454c555428386ba0fda0a3ca190506009c0698147127a113c24081390266465c6da87bd0e5e1afc3178c0d09fa1f6c1ae80370ac622349f183e8927b25344e58627179624f24a6d3e31ec63032141c147004e)))) (q (q (ReplayFast.packedGroup 6 0x23ba5d9c4231999075e0eb814983e210cc2cd828f045a451c7d990d700de036c1aa81531696007c16a85af01562ecc1e8860b203a13ec1778675083606740a441d780de036c0f883550b360a3c11681531696007c16a82af03ca10cc86b85af076606b405581c70a32121475f867117660f44137833d05de055c0eb8bcb1942303c6798ca505ea33fa650cc13065e306a607c2f31dc61a84353910d0dce457c6448c949797328466741d793be2f2c0eb8ccf19a6095c6644bcb9826303c12b8c0683af075c5e580411919277e4e989d70942277a50dcd89143545ae248862285ab3d3c16a514782a647d25e4c4ef1791450e27d84129d77450c75d84051ca1450e20383fd1c9d30f607e8c3d1b9d07c6147859b08662d2c7e681f10b9617d289bc51f205143268648d7aa263108429e83bb0885336601083b09943336417a8ca099870bd466141438362050a87fc05f073143b6876843ea0ef0164317863120ed43b63ab91e507b941de1a79076a1c7342c6e7c3fd1b9d43563169230999b03f466650c982d2318a860cc2f02d22fda85fc62d05ce305a363c6e70d8d42f68d1843ea17718b41778c169813016460450b7a1b228b4856c0130741426e186890ea12b14a406f80eca1232bbc1848b30a0bf48cc4aa498f8ba6278a465c0530111006e00d802d04124202462c30d131d212e801905f1ffd20fe425883f09ba220442948c3910222bc46584dd118922be27b8389083122b646188af09ba22b2461c4e109ca230a41fc84b09c220fa840c099013a328a71bc38519c9037e33280df01b6027c04d8e36a0e318a49044f2fa27222fa4c7c099013a263a06ec0dd01b6008c1904da1813e02742e54ce38e863cba645d0d7082d314e01a8033055930ee27c8303163d1ed698b80f48f2f198433a4633860a02e431990208edb0c1405c818f006e1ed440f4769813a027c649475f861a48f465f473986de03d2234cc530f2d0e96543836f14f10bce07e80fb1ac1060624683d482d319bc2a8816902520bcc0bd814d02d204a4179817b0c5a11a41d2876d0c62489c235866f0c5e19c40c090710e7206ac88380b512ba08dc1d483991aad06060b4812905e618b40c082e708d20e943b686050c161d7c25084930ed244a4697475f8c5a0bcc1d28a9d12ca1d7c11b8d610a7a334a3b6c62f0c5a1db42508ad3954a25940fd89ba8edb18bc35bc95d152e07ec4d943a588d211ac0b4812905e605ec0ab862f0c5a18c40a686b7040a301c6648d03007a03e45db922707660f3403d8d071a1e1a84355853d084243943ae8a9d152e0e948678cb08d6f19bc2a886b68d97017c64583968d6f05a409482f302f6060435b86ca8ed313f43168a9d0ce2147454f928506791d7e601853d18551b2e3af862d05ce04a43378671035602bc36546b78c5a18c4913816902520bcc0c082e7065a11a4235817b02ae19bc3389071007a1adc0d54739891a338a35bc62f0c62441c05a848d07520e643178d031b42337460f8209036a355c0f286b7046a3492365c06d0c0a19c4305849319720cf2234c16902520bcc0bd84690c62053451b446982d204a4179818102f604f43168631055e0b9c54386390cae1ec438a8469098719c419e44698c6218b45438639060e0a8c15a44618d3a1e6a179c16908c211ac302860b05e60f441e990ff1add11860b4862f0c0a18b4305846908c2335c0ba849907a201342d88599199630ec0fc86710c62334c13b825f0462250a230cbb708c205a429e84c302ea35e2261c6050c1612641e882f288d305a40ab8ad308d233ec0ba8c7f02161fec36586d321921db4261804d0e7230fa261c3b3096614f4687446988d218bc028820903ce0814261876888d318bc028820903ce081433884688ed305a40ab83b307a642040ba8d6f1af235c429e8421096648ac8728768a1031814305849895a718bc302860b19ae33240ba820500a208240f38499098719c41e88469809a09ca179c1290cde19c402681aa82d305a417944618c6229fa0b4c16902ce04a4337867103562fc460142f385e618b448542f38c5e18b431888ff24262414481846108d2129484088fb121a424431a84fd0a1a24042d28907231a3adc56987b30ee20bcc26150918cde152214fc29f117d42063378d009b730f141e38d9899c7339c67185350a7a36e283bc40f07311f8607b88bf08021f82838c3cd183d41ae2aa88b0a0cb0f346b7504f81fa289a81fc5cd25f50c963378324929b18e44a64c098c5e18c460445158a2a15225dbc66f0aa124ae5db84af125524c625084a912613c6e302860b1e3540ce1c88c1e910b0124442502d8c7e4e0a5a8cb511ffd4046318830520c93fe60fd8daa9fd70a3490d435b86b613241fc4fdda16e36ba7b6cdf9077e3db2641c01f19053d267a490849f9f13dc1c4847a9f9b1924293868890f30c4c31c8bef10f246327e3c36709ce174c85e4fb388aa2ee25f7c21717dd376e0318dda818f19b413780c69bb701940348dda9ba706dc0d78dd29f5f14dc0ed4fa383ca350a7d0c44d1f3f19440a684989f3b18c433284eb0ce910ee27f843a825b042c0d8812c9f3719cc1394f9997f20d3c0454f63889a40b27a6d1e1094a4c5a7a5d1c109e23d2602e847a9e870c4c15182f88237045c08d84d29e5f06cc08086c09e4f18fc10b8b829e2f) (ReplayFast.packedGroup 6 0x10bc2e29164819303240e0868d057e3922162c75d16890ae60da8b36850b08d42d641ad8e4a1d0c72581ad11b639320d6c3b30a7a039c1428e55084606d421e83fb035a40a2142c3b30a7a039c219807107a2164c6708dbf020e392c0b58a270d4e1aac373875d050a027c4998cb911d60772142c0e71c9e3aec20f843c843338f4722816100ce06d413e83da835b12d4283414f81f205ac03d414b945a0e820a1ce4518ae38f407f83551c9e025c1a68e4b1ca2105475d841f1ca614f41e0843d11361d544968694827f38e406dcea71c79002e06d8dbf00160ecc72880d51ca6232c1e08e4a81b7002c72883c71ca5002e72980db1c82394400584231caa073472481cb1c7238f40e3911b0286393420f8e4f01ce14f40b08d170da61d7422283fb226d002e72881ad1c7a002c72481c9038a073471c911b1caa3a9c8a786d30eba1f2a005ce5101ce002c09f8e3d01b6390403381ad050a052c71c81cb166e39520a5c0db1c823944073800d850a003209fce5101ce036c7208093018638ec0e181c51c72003472440e7820238f2005c587028639340058dbf07a238f40a18e4d1ca2036c72080e901aa0ec486b8021069a0d5c7278415010e025c8a08157029638e455f8e49038a073471d84d91caa12f45aa400b8016036c72082850432085472482cb06b2039a005c58702863934074800b19c2392a005ce9b1ca2036c7208067035a010451382c50d42085c88686950126002c71d813f038638e20a1c14f0285088e1da8caa828739440a18e391c7a072c72a85371ca6153c74e83bb029624820a7ce51028638e40e18e3b012606b406d8e4100ce38f408081c91c920a140e58e5507662cda0a1ce531c7a3944080822302c2036c7208143029e0ae20f0c2b103c10f760ba808c86b3433403f42cb839244d2162ce9b01b6390403381ad215e024c71d81c3038a24a472442b98562392210ec0ff1c79053e0d681c9038a0b1471c40e78392071471e83dd1c71036e15c80db1b7e2af425b40db9d36036c15c8e3d01f20724724835901ce01e43548713029e089c73181e51c86087471f414f957a0ae206dc2b901ce038406d8c39186e00fc0208e3f1c96079411482270c9e0b2c0a78cc885733a4c06a801f17fa0ae48784bfd9c7a36fc71c815f17f90b1688d914e857312dc61c8c3702fa0ae41628d2319f2371a691c17d093612dc15e8d2303da3a4a691c1c71c76330e7248b0585ea390a25bc4b7038e068225bc0e7044e035400f90f1096e052c24d435981aa039c6918e39160a330c113801f06b243c2661ccc31a472c142ca8d229d4f05847294d2381aa039c114822d003e00d415790f102ae38f46918dc71ca6392c7268e510286410446d4e9381ce12ea452c1c911492ff66df81ad03ca38fc01f8e931d4e39240e481c51c7a38e488d80f917f93a9e71e81ed1c8636fc0f28e931c7e00fc07c80790d521c4c10ec21d1c893a767298e3d02c238e40e181a09d37394c0b58e3c960b36fc5828e939c7e08dc7224b0581ce16548b343dd960a38ea111d1310eba1b4a0a2c41f068e0f72008c4210eb244e4915400d837a0194158800d22761a4c8ae801104450036005800d02890a6613d825705313a1e0da8e3c966f108c59b48a18eb21d5488e88a09b8f0f442cc9111076136260d9827f0d29332660091149987391c1618e3899432ecc0808f2f0eb244c47294c5784f209ec13e8e431d0e3902607c435085e395472780971c7a06d45e5d13b227222fc5d9c3bb1ca512de25b80d907a200d42cc83b0969b03f403e4b458206110a178c25705e12af61618e4686b710b41ad4871812a21c2377c23104ae1bba507c4211ca124b60d8892c927f38e42468e54926738f408381b319723922496c48d1c7124a671c913522ed247e3468e4691d70cbc724468d9c7a06bc0da81b31c763954724893f02ae05d42468dbf1ca639341df88eb2272455434648eb890e123c61c8c370e1e23ac7f58e4091d724fc0ba8dbf18ae0cb4722823505390d660ba8e4685ab0f3479042cf859e38b41de8ff2859f0ed41dc8e34828324cc48f935d096212ac49440ab859e02ac0e685af0a9e0502167c0ab0b360a3c21990d7076200d41ac822f0b960c7c2fa4141815607140e681c901aa036c2cd828f086601bc1d481f1059e0af418f85f513c22af430e845508b2172c16a803703ca283c8148433060e050447583d102fd23ae878813b07ca3a6c6e38ead1d623a4c01f8bb282830fec1eb812902fa43c41f281a1220e4884475814108d624bc804892c941f0af415783d1141d2af605581f1039a451a478c8f1124f175c4934a2f8baa174c4ff48e98ba623a24f0c44d092d05064f08abd02823e9c7d48f1f1dbe28bc7d54abd9f7a3c8c7dd8ee11f7e28be080810b18dd050604a827b04ae3b547878f6b1ece01940a049e19d3a3a9c12b8ea8937f2bfc1848b4492230c341898abc91e723cc4df831313c123ce18683091399054e0a988ee83e3166c6ee415386122472055c1f102a602aa477d09b122123b67948de902c63b2a16ac01f169500a65a6802883af28bc50e84a11415054e2cd90d7051e32dc22690290a3e451c11641498a3e2f22055c1d700de036c0f883550b360a3c11681531696007c16a80ab0292071c2428ebf1a96330c6c648eb91da23d447988eb20b6)) (q (ReplayFast.packedGroup 6 0x682005c10119bd00260bd82e4800f003c0838e45043a002472680150242001c21880c91ca9001e72880091c9a01c40078dbf1c8a052c7208235043a002c08e8e49224a390c00385871e6643cc3508e53044e31e2003ce51001239340078dbf1c8a052c7208235043a001c7299135078e01fc6708122800f394400a80091c9a052c7208e45001e36fc2468e531caa0f1c29980070eb206b208ec121001204747264121830a390c04e80091c9a01c40059251001e36fc0318e45043a052c720827d001239342158e4f046a10c472a91630e160a7419681851c86002c0908e49037619dc6d941bb9c8a052c720827d043a003c6df8063002a0024726842b1c9e025c36087251ca210c472a91211ca50486722814b1c8209f410e800f1b7e018c0048e4d0856393c11a84311caa458c09041859ca200540048e4d1c8a052c720827d001e36fc11a821d00c60254438913b0b0e455409f8e4b069a488c0078dbf1c8a052c72083b3000d04fe02083c3169904760de81c1127d005672880151caa39140a58e4104fa08740078dbf046a04fc08e8e4900123934038841f1c9e027c65c413f80123934246813e802b108c72840099ca20e74722814b1c8209f40078dbf046a0874005822f077a10840048e43013a0a2c076806d1c7210543ef81da8013052c720800f1b7e391411a827d084208741de80150b0e0e7411780091c920a440f684151c72336c04d809f1c76393c0dd83491caa1a1c5a780070b661d2c0c283e083db052c72080950842003c6df83bd1c8a09f411a821d03b7018c63b4009829639040f180950842003c6df83bd1c8a09f411a821d00c631dc210800f1b7e0ef4722814b1c8209f411a81db04361bdc87986a1050a002467a41db837a38e4722814b1c8209f410e82af123d052e147814a82431c2c090414b82963942064c0c91c8d052e2ca814b1c9a3914005822903da48120a5c599001610cc90240c9819206fc71c414380820f0c61e40e7877a2d32015c29f00f9003e728802b1c72003c72683d10b263c8486b80350286393c5a58e551c820864729400f9c8a315c72880e71c7a00ac71c8e53084206c40b083bb0296003c85b414b82c20eec0a5402b9ca238f4015800b03b606d40d78e551c7612347268ca11022393a0edce450056002c61c8c3703b6393472383d102ea0f740aa90a301b2122415d80210b1d076e0ed8e4b00a60f4c72381752145076e1a283b51c7a10840738e530a7a391c71e802b02ea45a472483a1065e1cfc37381da829706c40a5422f9c9a390413e806901ce107460741ed885e393c21a8e5517660d2404b806901ce10740f68e4304f63a1c87042278056055c89a91691c8d001e11a827d043a00ac005915522ba01fc0038157226a0abc0aa41ad843a110a091ce4b00820f1c11a8c3d1c9e1aac3ae842b21ae33840d68e3c823b38e40de892881b70d3416a40a3836a458a015c0db1c9a283c71e802b045e12dc0518e3904f204240d882f4805712dc0158e41014638e413c810905220a2c7248e43037a0ac435c402b8056047471d812502460f6a015c02b1c8a08740518e39051a39240de82871c8602541ac402b823a38ec0928033003a00940158031187230dc11382290b222dba117c031012a025c721822f1c9d0bd675390d885970a2c117c5c904a50476722821d014638e40db82790126019416586c10e4a0474720822f0562392415782f50016373472a832b014638e40db86770a1238f429b8e508597028c71c811d1c8208bc1588e49055e0bd406d8e4d001610a46e68e54845f036c7268a0f1c8a0874165411d830616540518031051e047411742cb814638e404981b7021209e4349413f9ca2108c72a40db8b263944019813f07620ecc0518e3901ce036c72a82cb1b7e44d422280cb036e38ec1e68e4b144e1aac3ae843f07f6485c75d44458066028c1658dbf226a039c71c8109229e165c3538a2705aa392a165c033027e0b2a06dc0e7006604fc1d883b3014638e40328279037e108c06d8e3d11421f2a09fc0a31c7209e4084841d086210ac72a8e4f1ca206fc04b80e7027e4362003c235050a001c10d4415836238f21acc279021200c434982af04550476155927c8147047471d80a305eb0a441458cc285970f441d841218f8a38f2051c00b01463924090815106550486015802500160b2c07680ef014639241ac8e4100ce047471d80930242047c13c8033187230dc33b86850d0e188c72a81bb05ea393c21384bd18821ddc28542f58b8a1362165c2cb08663932165ce5106b2390425b841d00ce047471d809304f210d42178e551c9e06ec5e540a386b23904033811d1c76024c13c8031037212dc165841d086610d421786c11c9a395472780a3097a0d2417a844507c10b2e165811d1c76047c0908031082a30e461b848f0c46171c58242cb896e047471d809304f206e41ac8e4100ce00cc08f812105961b040518031187230dc72a84bb1c9e12f417a8e4304a6171c2d9862307c20d242488e4c897738ec25d84d987f20fcc27684d28977172458242cb987230dc25d8e550852109c7268e4f059645aa25dc48d141e393225bc0e71ca111162d982531c8510561298b0486b32af41ac43db986e30e43268e7c86b300c4113427986b209e401884ba86b3390413e8e4486af1a142e386228597) (q (ReplayFast.packedGroup 6 0x24ce26083d7228524c612d88ea913721843d9876d0b3a2aa2430c22514aa145c54d81d51212096c59b8aae8edb096c83e8aae8e5b4a0432d46338a3a13ac83c92bd1b3514be1a98b6884b7096c2d78a6684b7096c53b85171536139450c425b90c22a1428b8a9b0c661374548825b0a2e2a6c1128a55089e2cd448481d50eda3cea12dc5171536089452a84dd1522113c59a890903aa1db429785a311362aa479e8ab10c76096a319c72d0b522a8c31487ab0f1a1d3c4308a8512622ac433085a3202218cc55449318e52145c54d822514aa0c34833906d12111cb64308a850a2e16a4551876d1536089452a86670baa26e41829023202236ec59a86611522242455881d5061a13fc39648618b5e299c2d48aa309f61db4316851715360dac43085d513720c1405c90211b7619845488ab10a960f5c20b48618b522a8c2d78a6706d6145c54d84e30c521db43d591810f1a17fc2b9485f8c86147480f92591dde47c238cc71905651db628b8a9b0b5e299c256849f273d19fe31f8bee8c6724c44dc42258c6613f4181867f0a2e2a6c42f8861044a24cc5578a0f156213fc548866508aa251427784d31d2a2a8c5e689b917a2174c53b80b907ce1db413b805b220d2f4633f936e979b3a5455193991561283e4998aaf044a0c0c33f885f10c2303c5fe85e117a124ce31983030cfe217c43089631266303c50789b89267145c54d8ab109fe24ca319c67f044a18cc4dc8bcd155e258c507ca0f0b5e299c2ea81fb207a0d841b5902715092f36112863313720c0c33f8627179a30e455185d5140e1ecc92b907d156217845544c398ca6009c5fe859d17a34cb45544bcd844a18cc4dc867f16c716942d58aa9154618dc5e842258a2e2a6c1128a670b5e2d8c557463390c2217c607867f179a2abc31685af14ce18cc50c8a76979b2f3461bc3071a5d303e18185e71a5e0c6c491909721ce4c2a5fec9b91742175427d8b1f15452f462ea917e979b1f445584bcb83ce1afa5d9d1c504ed15e62bc928c844b145c54d84ab095a08945574b95810602bc0834b5589fa2ac431a825a969b0c0c7ce4b4b860a437a59bc4a127391d0628b8a9b09c64e7233fc3030a2e2a6c27184dd150a3e74548425b95622cdc5a58aaf04b619fc83a830d14a919fe55883131481096e5588b3715522d2c55785a9154615544b185af14ce18b433f87d50fae1e2438c923323de26e453b8b4d0e82242445a924d14aa096c52047418a2e055c810808b08963c443a090a2969b18b40e68305017213ec73b4b4b95624a145a58a670b562a8c5a689631552145c54d8b5516c71284257939e96ab41f43d98789246634bc4dc4b4d95623b0452a4b4b8766194c01385b0966f145c54d85a50b46299c55784ab18190e6e182839a844b22d448441f7844a07da589c30306812c1627392ec957f139c9b24abd875619342268492945b15548164a27a41e295250cc5a90b462a8c4ee8aa8941f16a455149dd8c5215542e9903b23dd24fe2aa91ee926736ec54845178a2e153a498d23312c524b631890f48f5316ac55145178f522abc27e851724ce2ac23d4c7a900e62a123d4c5a91546168c55489630b5e299c28b8ab10a1a2a4432184fd0892137c1b585550c76440c23784a71212493486e8a4114aa40b43ec87a8925712947e341ed83da3fd2494d311188d0ce6180833883d707ac2bf8d42923f0e441cb8059206123be2e685d513b90fb626b83ed029203b2476c6290c562d8a475c5ab004d236e6298cf89143126408a93ba913741e406d88cc90e33c5476c815f1bf920462aa824486a71134842847b00ba0e540198353069e0d342498499039605cc8b481551a36022c8a547df86c2409a3e2c63925911f0615187788eef14748f4476f8a3a115481b47378f1640b21b9c04706e61cdc052474b8bf219f23a1c14b0c3a37c2385c30d26de36d43e887bd0a621a4a37bc4af1b691a4e3978cbe8d1b16e42e5464785221a1c34681cd0d261bdc18181ab0e16191c3a183410c62045c19582dd009e041a3a1c291039a1a1c34686930dee0c0c0d5916f0ce91c8e27293188e170a440e686870d1a1bdc18181ab06564844037860d1d120b745e846f785221a1c3e046c18842286235cc1b103b11a4e75a83268d1b13bc27a91288c8f1a1c0e682911972026c1938eb5234213bc8b6459782ce32222cac5cd2771144e4918fcd1279142e2ca8ddc84b3028412c876e8a13296c26cc36f14b912ee3238688896f31843444491a0520f52244c1730e923f340aa446186120c4c589440387fa100c3794445878a10fe4479157029d10ae0b38c89219631aa20ac0e70842201a02ac1a700aa06921eecbef08c240b21edc5bd0e460be21acc3011f3909d62e58275085e48821a2c51317910bd6250917e85ab0144851426784ce15d2158c4f721bd0a7e2e985cd17290a1e546895b136248cc54742798bbe329a122c36f1d4908be18281a4843b087431a8a94843b178410e42278836105c1a783f8843b18dc9d58bcc843724c44954219838e42320f6c2cf078638ca0ddced111d9063601384ef0c92407c28e8689031a47a42f48320835b11347e7418584823d0a0bdd12f0626060c82287d082a70c3c9a8414b87d6172a091c61f0c220b4a090c0e304890476035896c819323bc1898152802b0c0c19e400f838a) (ReplayFast.packedGroup 6 0x176c35f41a9860a02e423c81a907ae4cc2423c5d90b6121063ff84f31a0120ee2ea85cd13d920ce18186dd89f6360224ac4951b5504ae09586dc8ae31f042b88dc88fff1ffc52d4801a46607ec14a8495892a1e423ffca5d0ffe23b453185db10021fc45b5480186de174c27387f520d6168c5be47ff8bc216c23fed0e704e51fd61b783d91b4d1fce250931a8fe30dbc273903e8da32ac494645b98c6e4b221f0cba307c112ee48f905287ff00641408d39006d0cde17c8622865313ac68042f9803216e20bfc36f161504ee28e92588243407481b40e58632224a071c51d092d038625d830705f218042de406186f22f4a00cc01900c24912037c5d3139501b631089be80d713f487b4019803220ea012c5cf234d0066368812117221b4400c817f00de0b74071884f1172218c4208833108e128480187b30ec2311c036806b2351006600c817f0da2038c9558de309b6213c17587ff117221f43f987f5066e13ec3f88025100213fc31a905b26de0ffc5c54025889201bc8f984fd202e176c3fe401982fe1b440718de300de009400c815705d622e409d887d01c20c64339833d00dd0386423884f01ca0384434852909fe0ca243ec4ef1bc505fe36880e3004a00640bf8157117221f2701cf0d1ebe14dc7ad4df98462302a6f4cde91c4214dc70e43119c0637e41188e1284270a8c10983110565378e03783031d163c6c33a4dd982be05645fb47e389d642d2130d0f30d420a120ddc4210741051e1308c0480e30c240a38ffe80df06ec038806f00da126c32887e308aa188416d887522511b4603986d09ba7173c96441bb837620ea368c9630da1100e2e984028da316ac9e041bb8da206ea50fc5d30aaa287a3f1c07100da4f620ddc1bb02ff1f8c036806b02fd06ee036806b037537467078e9f1c29373611b8e048497172c145824a9b8f0a8c51d4dbf863e3f326d9c4a1135d369e07a8d9ba1a616ea384c6710681125638484949a3719c4751493980a2346c04480d722ce079449c4d238122025c72e44c9899210b45dc40a38a6e028a68dc05103ca16ac1044d178cca188c140c45d08b600da121c0510411078e0f18281048533e60af81651d0506de67c81af036e3b1a67ccef31d8530866e98de3036237422e0c42f0b81027604e92528147107c08080a3184132ee3188cba97a32f448174cf5894a12844f44cdf92ce336e0fd89bc9993115424b4cc3834206ac2778750994f41046124ca1812a09ec89d4ba3a3ce22fa133c5d5052a07ec1334a21838e10b4847803323a927f64fe8ba30bae28824fec5d50ba627f25f5d395144217445f54c77994231dc9b98a7e994323ec481849f11fd31e611f82fc98ef12b42518a5c98df18a481f42278ce6089a38ec3090e3a2d8a635c4ad263d31861a6922298af18dc5474c478942372a620cf4f006e15ac8a54c3d8c4e40fa12dc5d304b52a8e79a8aa2987313fc7134c1d85ce05f2607c6730aa10c9e148832697fb09f4081904f046a3b5a5f7d19d23192f465cc8c1c979b2f343724bcfa0522ee424c4bcda23a30925cec0f123152d8e184886e96ab401c8a9430b9df63bd477b8ec50616379259bc50d25c12c1628e8dd90c921a240e284b6937f185424c4911922226fa3b6c1af0ed92ac62e98b0489130454244444580821112557c1b1239d2aa608091309547138c97b44958ba2125228dc0310a352a6e1819096952313d4924414587fa0512111c42104450876295821c950b198c7364a7781e239e2375c15d0dd5299e0488e7494ab11347a541c3838642e2508c06b1421135e22a84d69483173493542d9886a0b62513c4e32585146e00e851a943319b46d34a0f8cca3a024dcc30104ed258e2798550926314ac9c649098b9a4aca44dc2a926452186102820903ce3e6a3d4c05b20e51db607981d88af301641a7840f0729150614585c904990b3e0b08c6e852f184c14b41ed83da0b3c1df83bb076e38aa0f6c1ed0a820f141e08e308a833fb41e38e2883db07b47f743a387463f5228bc13902661592260c28d0459100e272836f09423f7212dc6270d2245fc3c185f923dd08963e4880d0eea100c260418d84b62abc28b8a9b0af22a142508541060e06341128a268af31504183825b155e145c54d822514aa419c8fc89088a8315e45588649031a096c55786270a2e2a6c2f08689155213f428e8637152213745e78a670a8212845428cb7232a29dc2e987a88af3089452a830d044a295412d8aaf0cee15e40c6920e8af3096c5578b55031a089452a8517153612842578a8512123d8c520929312990636498857914ce145c54d876d150a138c0c68aa310c2096c557889b06c20dbc53b869716c626e2498c18d1546089452a85171536075448485d30baa29dc4dc910701720c1409a8bb29137138c39645798a2e2a6c3b68a8509c60634551886104b62abc44d893114ee174c2bc489b831a2a8c3b68a8506d6096c55788610a2e2a6c4dc85d5113524c61b584e3060a441c05c812924e209dc3b2876703f21e343dd929f0aed226e2718b9d05e91db61128a550a2e2a6c0ea937a8e8313942e9874e831b226c3b8876110c2089452a851715360754484825b0e82419c542859d15521db43de872f126219242d58a67031a2a442248dc9234a0d841b3812914ee441c4dc893309fa1a24183935112c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ac5014b9b9e9a17ec97e4b9397262e6a75dcadf26353ac6600805d07313ab6456931a9d5324442ea88f2925f1294258892e8c07189c2ab930108c6180a5f2cbe509c62f1a753cbc109c62f72751cae909c62bd225cc2a31fee090417f84b916492cce12b8b3283530d840d44997826e13e4117497d89c6265a4bdc97d130a13944bd4e9f9532138c5414e9d978e2cc47fb8a0a9d3729d42738a8286bb063c1ae49d993b22cc2749c95d09422562308ca3b094228da0e4c27d1bad049e30e861f0c22049c0e581c90d113a2e54b84a115012bf631c863715f93a262ac918496732ce42718b288293052428e84b69d0f18e496d4e838d0e0cf2740cbc309422f8273ed2d915052bae57b84a115d539e627c90671cef19341d5844d1142421273ac62f20ad246e99d8a7f09ce29c2487c91b121d39b65d284e717812b9e7368adb09ce2b9a736c4e509c62b5a731cb4109c62cc272ec03308ae4eea72acafb09422bba729c303114a0cf25a1c0d701aa0cac00a49d993b2274a48dc91b030a23924ecc185165923be47789d91685394602d80369c9f12849b74e4d92e2009a5adc923169d2c7e58f8026968f2d1c2e889da93db2d6c4f185cf13d92d6e2e885d716b5146628c854c9c9713dc20b4e498c6a19f2572cae509c22b5a723c18d0ba226ba722c2411095283652784e5149124c6498930509be2832649cc930bda0fc2721c0b3082d390627c8e369a5714746954dc589ea415a473cd15257a239a4ccd2c509fa37124c4c99909c6262271fc1cd0a5138f61868a4e9c77173c0c648a38ca2228a719c1c5064d367e5b5914a9a73387c75781651e51332632980269973173c1ec92c697670ddc4b644e989d219d25d1d17922ce09ba5cac44d0939052622a814896f70c0c916497d89c6139c4be4b7981aa03642944b7786022eca23ec6310c4619ac23e4b738c621994227862296e33d2401b4b61972a03b2562cbf1194521f6562887d16f12d7e96e818c961b47ec37a4ac590fa173c5ac4ab58952129447d49c194aa0e54747486f889e21ba072c2dd01c924a63318ba291cf1434968489785ba2c4a287c50f21ed21be318866512511fae18b80ec8e3b297426f8a5e825b0564096470580d629a22b8c3611d1d120e224857088c31434664417b8e0a3092035c461060601ac0bd871d14c21fac09b8b350906186465d47eb895e23ea38ec3030a6a36d43d890070e3a0c4c53088e70fd6297a38ecdb50f662b34565871d0cca0d6465d89c1158a1e762728a068e3b2b2c6da87b1200e10ec564417b80d6489c0358a330a6a36d43d89007062629844738a5f09de36d43d89007062629844738a5f0f661c7c22a817a8def17343ce406b946614d4189806a88c328cc23085350e3a21bc5879067122612bc37b90830f6213fc3f58b0c90df419c47d8b2114c11c7603984608a6b13ac5354461946618e4275846110de2ad429a8b11161e420c32a84fd09fe1ecc586871f09de225c6ca453596e22d849e28eb709fa14d427f871d16be060c2778d9496e34f142508a60956b13ac2308a3300d621be31c84eb16f62d9c43a835116ee400c27187b322fe1c7c50385d310de27c45ae818313c30c14439c0b909f6069a3f5c313200e452483784fd0fd621ba42fc4ff10e51fae0c187ea8fff139c9d2406b80d63ada0d4c4fb035111863ff846115691ffe184830d15a913ae3ff84f909d619844f088410c8214ba41dc629116113ae4f087ff16e6493441d84eb16d2168c42f483b93c22dcc9268cb914c638cc2d185db12aa291c41d862916e226ac6cf92d511f52dce3ff89e116d2113459a82e496e327a45b8880116e527864f087ff17bf18c43308bde93c334e44f04e338ffe369e330901093c3278447d4d838c92360a4f0ccb91c6627843ff4b0584822cca4f0c9e1055e2c146d349e18cc240444d58649148e29846d38a3303aa176c28e818d041a1a2412089e1057e3c7225cc4b91ac538ce65c8e329c7307549344e338cc21ffc8088e3314c6176c41d4e339c6629a42578a609c674c6c5344e318f0e1e4c5994e2b8482358a714c52501d9388618c80dd1245120e27c847d090611441ca80590355384e00a87e70681378e3a88fcd211936be3a880149b4f29846cfc4dd14bd360653084e514b535368da818c9a73419c3ff4cb5860a32d268bd03924f132e64b887fe988f4b7c53245138bce144a04ec1fb24660a543c886ff1ff5006600c809c9883006468b428180320a025d1c01918811ea600c87a88a2f006428b43ed80320fb2346c0190d19159600c856484f3006413c45138032144a5b7c01916dd2e4600c8d9e9717006484a4b7d80323b9a105c0190415034e00c80d292470064491493d803224f226bc01909ad073e00c81ce92db00644b64b6b80323d3a585c0191a9926fe00c8cb881db00640764037803200da4c7c0192001247e2b493708fff1ffc64d85e111db435c83c48b999364af483c48938baa263a43ec5d30b9a2d6a288c51121ed21a68c085fb22fd2116273836f080617e42fd88451d49218e5588dae8da312a4368484186064cfa3ffca5d108218b43ff88ed0cc240845318a5f09be26ac2d185d514ca1a443c1905e9083297452f8863108223b49138a6310d217544d5486994d2137c348918720fa178453248638ffe213e1cd881f03ce) (ReplayFast.packedGroup 6 0x244c48c88e1094a1ed42d58b5691c318e432b91870ca6189c5c385cf139623845d749198192233483389130956128448a85ab16a524562e78eca9227244c95f89149227128448c490f919a032483386390cae243c3d984a11fe2244a466c0c920ce247446690030f661c7c76b85cf12292476466891d060a400c3d887150c72194c2d58b1f09b616748bf85cf12ae3c9c53a491d8192419c48c87b5122a17345394919a612245648d87c4919b032483388cd1dce18e432a890f12261eca466c0c920ce0c1446686390ca619543d982a3121e16ac48985cf163e13bc2ce8b170fee2c72489c6270e9e0bd42738b18921f2c9c58a85cf11eb139496448e5a102425c07648e1860a3bea466c7c10c72233459c8dd31635233631c85cd123645fa3e0d0670191119e2e68467260116d631c8627109616d43e048ada32e22b23dac5cf09ce1f122a6c9af09c626ca233c46725910a3631c86570f661e7c3d8891b0f6a0a8c7228603135d03260c680c911ee0a34254854d019228da2a6c28d019212c427c854d1c6e28ca2a6c28d09f2032425884af0a9a3a3c1b08971147a15c698086351489153657a8acb0b9a39dc67293ad15ed0326466854d019218e414685710cae1ecc3d8871f200e23847fb93ab254223d2470c6390cae1ecc38f86531fee286a2b8c8cd0a9a0a342b893ab123a03248c687b30e3e243a466cb0f051a12a4525854d91c215340648639051a194c31384f91afa195c8c38e4d070a43a446689011742272c47e48e18a9a032447086390cae1ecc38f8cb491c3153406488e512324e8c470454d851a244c2a6828d095e12c40648639122a13c471b8a46922b275c4a885d109b64b222a6c639122a195c3d890070f661e242a68e8f12e20d8407a8917a5422a9a2a6c54d0519245614684af149e18e432b87b30f123a3c1b080f514a115c648a84a1122d1536257854d09b613dc95f87c4819318e414680c90cae1ec48038d6d0ae23b1427a8d0125422432762c8ff0942240a2b8c6390ca613e46be85711dc224126bec6390cae1ecc3c489030956113447d847b070a0d8407a89049adb0324587c28d122718e432b87b10e2a0a8c18482b502c225322a6c4af0c72195c3d98789089a11ec1b080f5152d032632982e9051a153448989150942245c9d58323019235ac6b68eec9227194c1748639122618c46d38eed064603246b6491389f2245c25589131c6e409c98189188a9b0a342548a4b051a12bc258865309f22c3c4a884f9060a153458f4b0f851a12c43298705161e153687486311b4e3bb42a683230cca4db40454b0f851a12bc52749519c6e2c3a2b8c57126010a36146818c925b08fc7a1428d851a23dc496828d12a133562e889a692a328c432d87bd0e5e25444d38295235e4d448d581d5060e291466a8a3a925b24b414686531afa173c51a8381860a13ec1c04d7d8ca60a3449682ed1afa3b8498d830509b62b9c1c0c381163d24b6146892d147a196c3d9879f0f1217342ab910b01ea28dc0fc836115623b12496c65305da0a347838305125a369c51d8b2114893c1e1468a309df713bc2314e398f661e2469cc57101e925a691291fb0355100e00f90a2851b194c201828d0a8b16ac9d58026851b18e432a87b30e3e100c32982ed0a8a38e41468d55196a25a489585ab05aa34e24b4c62f0ca616ac013866109f211343249039261e080a146ce390806194c176859d1eba25a477d8f89045a0a349f44eaf827204cc5c84e398a8a100c31c86550f661c1c71c81f9135209042e882652636160c05084db0836283271cc4030ca60bb42ce8f5d12a63bec6ee8f888a8b18e432a87b30e3e100c32982ed0a8a3c3c4b485ab05aa3c6a4b4c8df1c7225722a2c65308063b8417689691d5e0b542ce91c70a8a254a757c5ab080525a6182859d0b56009c58f884f1eba1fb413b822b17e2067c0cd8f891c3e3abc79489691e0d3c6e2ce91c70a893bee1188fb09dc30c1476fc4f908c716ac58f41c9846a0722201c463080618e432a87b30e3e3b7c482865305da38e46be8a9688c718e432a87b30f1203d42ab85cd0806189c77d8f1b26363b8423187c09e37100c31c86550f661e246d581f90e3e3c3e1828b509df718e432a87b30f121f7c07a44038ca60bb452886390caa1ecc3c48efb0f3e17342ab8dab01ea07e41b08479080635f686a8d7d1dd9100e07a83610c72409c5278a490806292a77dca511b563bde4a981fb13513bce2718a3a925b35f44964ee78ba2173c4e84e3da2fe0bd49a44d2b9c7a2a7a4ecc79f0e3e274c4ec8241140e358c26d84b907ae34aa770c6390caa1ecc38f8ff7135d3b7e7fb89b49daf3fdc4d64e2987ae326a293c5271c511ed62e687b490d30d9c4344ed589d62d9a3dad3910aae1ed4768c1f906c211e2765c4e50f893b1e080812c9d8b11e451a484589422112761c66520c132c60808cb099eb040467a46c181f21b0228dc0330a3528663358a189a47024c6914ec18cda09da499c4dd12653afe314869087bb18fc1ee4ae180662b82297c6430a5d0bd627182f4823b014c08e43578cc20d5a5ddc30117750fb622a83ec882b0ef420a4d8981fe3622005c1b500150bc613d82f09187465c4614cb1884232c267ac1b51f5d289e2e68a26996b3fdc471406b8ca601aa23cccb5276e11e2469c8d319ea)) (q (ReplayFast.packedGroup 6 0x13e44d24d9ba6c22542154d1971d5907de15481f69afb272432980271ae70c6400a4cb585ba0d0219dc3190675222644489569777419c9a0890295cf0bac37a49c9996a194c4e480c906063b7a4e4ccb501921fb45dd8cb51ae6167443a8ae713922baa6b9c6531ae60c1476f8cb5019235cc3f68bba9ae732d40648d730606194c76f4d73996a21d431c8ba112364b226b6c65311d534562eb93a499ab0a8c17f4cc394fe29c453083670b7d32d632985db11d531f6252846e973b29942558a9888d311a45ce4b678ce609da497c6510c46126415f808a924b24bc5b384a9124931a62be914a98bb387c7ae82371f6131062528dc8981b174c2ea89c29283174c2ea8940972318d48c692c90f6616e450385d3128116e64a485d712fd0cde331833684eb091c13a402f805e4c6a2b6c4a11409086e5c88c40805f16e410d402d805a00bc2b64bb19c46492c7004baf820e24f2131c263272e4d425d2ce311b5517be82c80ec8bdb17bc2f680ec8e2f1d3c38b8f2695d72bac98d458d8c7e085c2c69232971319840fa86be95d72bac9644b8784620aca5acc1fb1435287e1b78a1e96af0a2c8a84b5388aa35a25a3c5db04192c7691c8de095eb148c5e447f98ff23a446f3815b1d91039e01f80e6945f28bc57a435f85f20d7c01b4b178bf2286a587c5550b152bfe5b18af71ffd2bae31b863915d521ee151830910f514062808c0c8cd3174c334488d8ba617544fb43ed89f60fac44683ec95ef08fc0c1874295eb2e942eb8a2295cb18a4835437f86fe35ca1a2c34501d92b7627b90aa95b7435c9118ad9806a2ae256bc313061a2ada3d5c45724b916d62aa858921fa15d223ac7c50b6911963d5847523021e342324acb8ad20d7a55cc56925211c6631e867d0e321f5a414c8290ba617544f9489391262d642eb89ea905328142eb8b88904b42441868ab8904720a44128822924f175449344e98cca13a250dc629256d23b633586650cc6022c7cc88ec8d4b06bc0d8855b224e1a92501d049277600cc6684815902a268a36cc3c30db12806661833c93b33bc47758dde93ab13e427d839093a7456c36249518ac61612407c80f12a127167c481631db1265670083b71bfd25467eb8c7d1c3d247648e8f131bf608d47ab491d9efa37347a349199bf63dc41de8f6e922f179c578491580ba0e5a489c39103d9243e13e890e81e703cc86d48cd919a3812487c0fb046a01e614e8c5d00f123b620d83f4919b3e441dc8f948f83366c6d541dd81f2077236dc3c5077e34cc11b8f648d9f1bf436783b50db50e8e1d187c11dba3872407c80f1c3a0eec70d480f877e203a40ac98107b226523e0c815076a38622cac6290b291b661dc8f0a82df1b640b747b58c561eac3c6836b0ae617fc8c044618ca20534230461191da326a301c66509de3a522fbcb911b3d16ee47e84e1120115c63c4879f01ea4dac2dd450da22615945b743a78c961a221a5c06906960e9a241cb1906de2c9a064c0c90319044e2868d1508aa2332064c0c90226091632985448227044c51e80c912c6044c0648245090615c456c8ae48ae3136c924448392e23a3c1b08570848b044c06485f712c6120c31393a525921eac2fc878d27562bbc571824515fd17de08980c912c6120c313874f0f6646344b88a44892b07ec231c2950929032623181130192419c29ccef3146d12e676880f488c7180c3e085390226194c23184b9138a174498d92c90bee18dc2d08aea88c71f0430181130ca6118c308931b259217dc25085a126b518460898cd488c70c1430185390ca6118a301c7c10226184408986270cb61ecc3a785cd147914e608980c90f6a14e408987c1121e180c2e78113259218dc2ce8aea921f044c98d85cf146914e608980c90a721ed68338ae68c072b5c2508ada8b6b4b8c57445398226120c32986270f821a448c38657263618dc2fb85a515d5120e2e685cf15b911ce32b91871d7d0ad63b0848281c705cc22a864901c50a363c487610ae617fc2394113822606320d4c4a510c505266e58dc9025206a2089c2b501921ed414681ad0c72180c32b87b10e2a1ecc38f81570ca6258c2d585b5004e052429c92c90ba2234c38f830916c649a40d781128b6b0ad43da828d035a258c31c86030cae1ecc38f86530b56009c0a485391c8e4b2229ccff712610ad63da84b90519044e38f863905462d8c2da82b50226112463444b98ca60e02233c04d1bf90a364878b5f01921ed4301890f12c6419c31c86570f661c7c3e284b905ea0a347fb8a14851b18e4233828c897303243da896320ce180c48786390cae1ecc3cf871f122a14e426e8e9d0292280425c8bb0921f1ed43018639121e213c31c86570f62401c48b490f8b9a195c3d9879f0f121fde2ab93011da236aa301c7b50c0606b448786530b56258c0138b110b3a05241518639122638f42e88b470fee2752489c9d3164e2c942e884dd0f89052632481488c07243c47787b50c72032483389630cae0a8c96487b30f622ce430189d8921f194c48783810f69118e27d8462921f1ed431c839b03f2195c3d987891b562942470c55920591ed643a87b4919b4af494e417f86d205fa3dac8e1119a18e40649067121e195c3d9871f122624543da8ff713ed24567fb8a02922718e432b87b30e3e128448a8ff713e523860649067119a) (q (ReplayFast.packedGroup 6 0xc1c0e68bc9201229145da8639056923d630792749113222400a48e98ade2c0c8a6897a91730fac0588f7a91633b1425484af14fd2226148832a9057258c1464829835609ac2e5842f17711eae01a92768df71d2477781a4851b15bc14680550e8a224400a831d0bb624f45e5930a851b194c2b7828d00aa1d149018359002a1d448c1899705d50a36146805503f21bec109918d0f3b177c3d946fb8f3a005402a856f0606473427a86fb16ee02bc4df90f68bbf1e242eecdab03190a362b7879d00aa0054183828d2012084a146d2030cc60c0c8e684f51dda1bec3058d3f16ee177401a8247015e177c346828d07e11e762b78745840a01523a1cafb1caa12ac65b8ad48e7317545ac472386021342136d18d0f7a1cbc75b85370665064644084f307d61344829841700b202cc13687430d1a064413c42b58cae1ecc32986292592281c50581d7139a0ad450944d189da0fac761860b09a235240e38e4304f11bde22786ad8d5a40da308c36b188117e68808b550f0d0e9e18383a68baf085c55044738c4e11cc2fc88b084b712ac12d45b98bb206322c6ce3b14e515b655a93bc8acf15bc6e9450f8aaa1632286c62d0f5507de2b381f68a0718c456e406188a20182125c66304950ae608082b887ff20a41ff450189422a8a08ec37702390f2e0d581170ea1015602a8d7300aa0f2c8e58a9b0a250f2e1e5812300aa176c28085e113f6194c58982eb20ce2b7c74392c88a03176c45c447588ea4c6a1e5c05506063a0c87b434584822e92146d1a10a1e0d12144cc2f1aca08dc6884055851a01540918aa712ce29ec1448a9f108a2a2483384f90c620c040d189b92156404492d8bf107950a261468123154e29ec144818d0a022434368807315111406553807315120dbc980889724a90a261468123154e29ec2e980550cc6209c544836f09ce0a2448684a90e590a261808cb505110f2e4e986cc864b34e40c64289a0860c0400a826f05120c9419543c98dee0632146c015060e402203acf51147901560918055051a28bc4b38a7b19b601d454f84e505fb2c5c9644075851a01d402a807312ce2a244de8a7b06de35043c7876705fa12a458982dd12190bf6273836f1e56218a146c28d00aa0bf41e585d5231a1ecc313888909f20c0c1e444d9a31a0f6650387b2879701cc14643c98c6246343d987891ff231a217ed18d230e189c4d685d300e6466c4d9428d80ea015409182fd051a46343d9891b140d0a3617e828d231a1ecc3c485d503f613649198a070b4a3a6a17ec635135a26bc43184a9112e238a02ac123154e01d409183cb136a35f41e48a7310ae13e4318918d0f661c7c9d284e1151a113c3328303215600541a0818d0a360c1c15b82410a1a0bf40c180548797048c4da83cb024618c418184f917a246343d890070f661e245508a732156063433d905509fa0f5c1ec8945050d0f2e0918d7c8793175c539434b8ca616c203ac8750246189c03a85b9199101d6091887500ea0d2c1e489bd153e37843d9879d14f50f26091887500ea0d2c318863507924bac0c6830309f242aa1e4c9ad024621d403a834b11e218d447a89b286972a9c53986350696175c47a8a9686972854272863109f2367c9d2407590ea048c4a08875024601d45538213951229ec4228a9e80eb048c43a891b0c2223a448d80751a2a29ca03ad18d0f761ec438a87b90e8a1ecc3b086351236161c2b68a15140a271c4fc850100ea16944f5407590561e041b3872308720f241e5846f0a0601d4109834a851b16e48c687b30f120c0c27a897f12b2255c55884e706de1ce4146818d02d242aa4bfc97f130e139c5c84de1a4aa195a6e9c36f06d23b5226cc78909b215ea6cfc30317a1136626c92cf14d913669d384d89afb29cc2eb93a514e6139c5404ce386de15ea4e4c663104d184609189c90c2216e43138cc992ce46343d9888991122572308c1230c2228bc5538cdb25be2ab2308c611160646343dc87990c62048c67188f11b3e0c0c66492eb18d133264db8cc9134d338e8c687b90f3218c427c8303154228f4664c8e118d342ac0c64bd1a15627ea5cecce307412726039861091d323c49d2461190ea2c0c09188e90c224534745897b939225ec74949c9a20239f24bdc6b703f636ca4a0c97b1722259a474c87511d2246c98d4927a7421f2a474c12311d228ba478c5d50ba626b2474c015060e4272446c083020d16e64a085b890d3314c90c48298136027c26a47ef91e2249c474456d8ada2852308c829094210de4468a96871f0c0c5f342a9860a180a122c4e7094a21a2091c59d0b56378466481230cc240443f683050d7e09ba091c24502460e3c2c28dd3115a208c5ce82a8871f27246648123048a198421b838f0fde228a1c7c38f06fa332412289c905522dac3308c68886f419c09142a990460aa2091cde1048a35f466489c90bd218bc32987ed17a2184421b858504520bbc30e861f0ac2048c33085e70b1e379e34391dc886f194c0a08361086d18463088cc897a327246f385850ac205345e84de79bce33244e4862f18c2412c32586611f3e378c31088a919d910de32d84371d75379e6648de10bce384464d4de18bb633225ced2c90c6e2e726efce23176237da6e9c61d1d5e11fa6bec5ab1af9228e226837d114637361c7837d0bed367e26d93a4934b) (ReplayFast.packedGroup 6 0x1dde3bb927302810806498825d1482153410080b903ae22dc57b899d270d22de29288b715ef07e41cd48b78cce4b7c45b88b0933b196c806899c948324c412e854d040202e43338a411112213c7318635231a1ecc3c4879f0fee2cf48eb85d906c23a1459d4a418a9a213c520499d8cce15ec4ce8d4c948321cc54f48b788aa053445b4873860a463418687b30e3e21cc0c18c79103d08061008381152d080627182008b432efc2718bda85030a04850803688bb17a4076421b8b42009a0c7c18f08ba37c2100c381150107fe0ff820104350ffe182827704de02d41ff43db8aae199c52085fd07b524c63168af71262136c5a586650a4924c65f3893095ef0c142a6467d8c7a0c4c33e87d50e3e3d0c57b912e9333199486f467b89b6199c4cc867a960f2fbc0c54ad59496138c527431d863a3f32234d22f0501056e0ad84688d4b1a9435d43818b520e02568d297211d2b3e05c89b8959b1124513485f8c7a0c4c42f4ac9861a098a4bcc18d23c22612489c91309d525ae2d484ea8e0718fc31d8b068d930ecc2c281ed0ac23c82323cf971f8a08d471a455b899a363a25fc4bf0ab637b41dd8dee8ab70ef41df8f3a897f3cdc6f583c71e71029e053864685ef26fc04c8646818f008401a866311da0bdc25f808b158e031c59387aa897f19943318021006600d482481cf0d9d0bde01088ed0cca19843318033006a2c9c38285a304561b144bc8acd12d62b4456a8acf0b9a18ec69386bf0d9a423c36482310ab60bdc38187c1097e2b224bcc02111da00d411586c514ca1984331821712f20c4c5d6844a91db1984026808901b2429c4764b278cda19ac2d48b1e91d3194c47442b5860618bc15a48e991d2489a592c4f90a5d2c5e2e685f8962707e402a467f862619fa586c31307b52c2e3148a62923324647b683c7077637da448c5a911d521f632b918d0c6e2dfa415c30d148d203e10081ff006d1fae2ed8d850a3a4db23d4c27d046241ea2f2c11518021ea208bc1ab034e045c02745658d6e0754290cef714a1145e1e988aa88ef1764155864f023b22f481384770c62176415581370ca615bc0fb851705de148444d811d02720d8427c85a5072a0d34407887d08e615446c0411d826e04e487890a301a2047228bc133027218c42f285e30a2d14862d28b0c8a2f0154448820510561eac5bb8bf9015e1faa155c0dd019107de2ec863103ee19942278b4d232e0e2c06482ab16de0f9c79242ab83ee465c2ec8b4d0192113c1c585650a2e063c15541f7889a0e2c2ec84f90ade46dc0eb81f70a4126164c2895483ef18c401a889b03ee178c1fc41f781164f7c862820503ed2c0e182874295f7176c013458f890a163a576c4e1197119361d5864d11411f363d89007087516de20f83fd0f9910a688690e5085242b42db4ae7808201ec82780f91e312b7e1e383bf046a3f0256ece0b1f5a0ee47d44263852a098a509c6db14260edc7074ab5a4320fc2551cbf104ed284e5d88f52940b3a5c6f6815b1d9d27e62e485f4927343c449c909f05a5158e2b181ff0b0927ae27f90691b95277e31686612041145628a80ec85570aac93f49d386c224ca4e6c62b14b90e3652881d512090dee1bd838d16d5271e0f293ec8e8318a43a0499d86c2475a4c8cbc509c62f8a4c6c99d09c626322a5c69727be0d841eb854a930b07ec4d549839306261426f8990930713744c149a5860a36ea4b9d1810bfe20ea19dc301067525be4b784e312e5267e2b786b709c64b5c2a6499792b607ec4d840d39e92034a232c62906d611924c7d38511c525fe069838782720e1c23f4383870602dc8eb497b86d629b24b6c62909ce287a12ec25d153923ce59784e3167d134618284d08e0718a438148e9977612bc99e48b78ca6489c0ef8e7c914f229c4cf4889a6962222414ca9f09c62a221ffc24707fd09d627c8137060a4c9c1348b35070e18744c7882904e91d0e05a89a48a4f0dac1b48b1481a72ecc06941d783ae15bc05c8305073625b48e241d790ea037406481d705a31764136c6530ade16c20ebc65301ba075c17680c90bb616941688cb71161075e2b781d701ba0324329884683af4dfc06e80c90bb60c8c329856f05ce08142d2852711d2175475481d713be3d647e4826d0d6d149e32980dd05ce03242ed82d186461d0c16885271f950b46829856f040a0c8c1e98fcb18ba0b444b3452781ba15bc75488f3116e149c98d496d89f602dc937494589f602dc93644bb87d612ea4a0d12b035522de98d92df2639222659284dd164d1a0e318844f07d60e2c6f89037031e0be4341824a8a4f1ef439787b30e3e149c26e8a3900e22932293c7bd0e5e1ecc38f8a4f00e228ea292d2e7270e29fa1ffc4ef15da0ffa290c06112d90f8e227831b8a420f8a098c4fb060638bc75a81310ea10a366d1908c81bb0c6c06e828d0ca632dc83383030a4a2d0c65d808715cd149609c938e86370374318828d06060ad627d879681bb0a3415a884f01b9038e40f8bcb0735037615a828d09f6198418186750ca60d04175801501ba0c7418d85270a4a38840588e2f0262038a292c525242a10cc0e188b68a4f0c0c1a084fb20b22c2c9c08527086622da071c0e321191d0e8c6865b0cae18e43a1482b8f561ea215ac28d056a02e427d8eb51a5e356c40f42b590560a3480e8889002a)))) (q (q (ReplayFast.packedGroup 6 0x1140598e6701463e040088d1d1a3e108420f8f831f0a1214245840f241900467c480111bfa3c540b58f870a7a33340518f811e2a00446fe80451f0e034468e8d1f007a00fc7508f4101ae3e0c3608ed9091e121c2f240d781460a02065c0631b120382051cf89002237f40598e671e2a05ac7c3853d1ef2011413180a315ce1a9c35586e70eba0bfc06581dd065a0cbc7bf86871f724ed2059cf15002237f401d8f89008a098c7c3853d029e05ac35186a70d5e1b9c3b68ef9028a3e0406b83fb080202ca0a2c0111bfa3e2401d8263029e1a8c357811b8e1a3e1a008c1051cce3e1c08d8f81080e00447c18f891e2a14f4022826301de1c3435986b50dce1d7421e80cb1912058409fc48d1db1046e0088f83008a036468e8d1f069a0f3c2c74011820a399c78a8f89008a3e1c0688d1d00223e04029811b07f610047c2834f0992385c746855b096a3be40d7813f031204240878337091e3b6209fc6df0eba2aa208dcf8708423c547c4826319621d643ab91390d5e31cc073c1051cce035e07780a480233c540828e671f0e101c0088cb0817f3be4059ce991f09028e0828dfd1f06098c077804100f61a847c390e5044501160228f871f1614dc78a40459f1602fc7c180a31cce3c5404880691f0e098c15c8f870846098c7bc827b1ee60bfc3ac875722721abc02288bf1f0901167c380ef01ae172405980451e82093412a80a881670fec20385c1069e3e02051c0bf1f063e2c0598f8506923c547bc81051bfa01a47c38f8b04c6028c0738f808147108c02085b707fa47fc3ac8757014608dc39a91e504f60dd45d2814481cf3e141a48f15036a3de40348f870846098c07780e71ee63b6c65040e780b23e140828f870236039c135820681cf37f43d680e71e81046e1a48f870846098c40340b39e2a06d47bc80691f0e108c13180ef01661a84355915521ca1d74650811b087a3dcc1a183fb0b8102ce7c3842304c603bc05984428237098c7c38423074102ce78a80691f0e108c13187590eaa44e405991b9001502ce7bc80d904f63dcc2e480b307e600d416540b39ef209ec7b981051bfa02cc7c340bf9f0e3e2c21180bf07063e141aa811b1cce04146fe8f7904f60bfc7b987590b824554059c0b3081e15047c087ad027d046e7c58f870846046c35a875d05fd046e7c580bf07063e141aa80d11ef23c5413d8f730b8217241fd9049008a37042768f411d42046c0f38e5087073e1c21183830eb21d5c8aa873523ca1abc7bc8f8704f6135c733870d0501135e0828dfd04c63e1c06d8f8100820ff409f8347028a0dd411b8ba48707098c7c38b451ef102fe7c38f8b084602fc733810505fe37f478a8f8704c603bc1c1849582d63e221c1c0630eb21d548aa800b000601ea17fc2631f0e03bc22140bf817e3c52140c0db1f0102fe7c581b501223e1c211826301de0bfc34a80bf0eaa12d421e83fb08020a0217fc26300c637f41e8854f113d098e7c38f8907820eec1314281a0523e12131cf8104bb036c7c14201899a070a0c2cf151bfa21c40b28c291d4103863aa8f9281bf037c17f820104c6090478b829501c216a40c240e181be0abc070825d019226320c2c0df0402098c7fb87210f06199c4988557030a15d2131c18d04bb246c292876f1236037c12e82630cfa2244753426381be03841008889176a0c2431e8983052a48fa12ec52501be246c07082010bb219f4731825d15fe1c843c19233114d037e06f853884bb2f842718bc281bf0974292852311d6153406f826301c208045f28991092a463427187bd0be22cb206fc52311d6136c06f891b0402095456583eb031e17642d883831ef61a3414080b10492135a24ac0e104022f944c88b071679098e070820104c6398c24a8ea684c7038410082630b4218d48c692eb0f7a2ce42f8c72f03151686070830d11e5098e10085a10482098a2d0c0e1040218d48c692eb0f7a430c59c426381c2080433388f30b4207ec131454d81c2229c4c688dd12dd148e2d185a9030a148c4be8989114e18ec48d80e112de0c343339101162e11543c3854d0d3e40da291c0e115aa20a4100818b1d3e24c4189d2f32465097618985230b520972291c52304020bfc49885f30be225722f9c52309c624c417f820112b217c640085ef8bb60632291ce9f1262080412a899f0bd606346d587870f26080412086670a450c4e100866706261ecc3cf85db031a0904291c5e120c63a7a189c6530a4a4b3432d87771d3d0bfe56a80e19236261c292830304020954070899b17ce08140c28cfb05ba22c46884185840209544cf88b70d6d03864c380dd01c21494332830302423a8c0c28ea6824318bc80c40e1933a14941008255130e199c15a81211ae6008c06e8ea3131618e41518241251e17c42f9871f0f3e038417f8523030617ba090c3eb1172048480d901d0b964f8400c41858a4a080418989871c9219f43ea898b0e3e06124cec99b133a29046b988289483261c10080dd1d462bf475382a30cae176c00a87b313160c1c38f8c10933b407429289870d5a46343d987b10f3e401c0c6867b1d3d266e292866509b639d24c3c25d12361494332884092fb25f44c3498b97b2138c5de454d9336138c4c542018a4a2674100891b0a9a136c2ed80df0e45267648d80e30a9924c654b88b789c62a02100c2011235) (ReplayFast.packedGroup 6 0x447c28427036a000c22093a103b1021e7c38f83010e0eec7c4408780223e141a4913903763e1a032c1e905590126023800b1cce010c7c3853700223e1400180d108cd011e0218f870a6e04040088f85084e011475083b3008e3e04024834707fa10f43ac873510ee3e22023c0651f060ecc0218f870a6e06d40228ea1079e3e240238dfc80cb0ecc0218f87036a00447c2800306923e240dd873f0dce3222023c03d0145010e0088f850086107c7c3404380863dfc0438065008e09fc7bc40659f1601a47c18065027d021e07f8f78808f010c7bf81b300223e1404b86950dc2000c0c98f788087002c7338f8b000202644df40138b920832008c0131f023c540228ea11f12004477c810d035e10ac7c340138016038473340119f0e3e240058e6700223e2c21684cd24423e040228ea108d601240098ed91e2a14f47634013802208047c540119f0e3e2400185331e2a06d408081d90dd21d740088f81008e1f2a008c1010a66000c0da81d90dd21d741e087ca80173e1c07b80451d42010c0018f8900223e041e0846b0e1a002c3588013224500467c48f8701ee011475080430002039c1a680871f0a100420f80a500221ad41d983c70eba37f422080530f6e14cc5cc8f8a810f039c1a68f891f0e011475080430006011c0438f8b0a66108c0088ccd07f637f48148053079e07f2043c0e7008e3e247c3804500023c5429e80a91bfa014c1e78087091a05f2073cf891f0e011475080431f060eec210801108023e141a78f15084201147508043077600442008f8507f603dc001853d15521d6c37381d90eda06d477c855b1f15038602288bd008a038402c840f069e16ac1cc40e1917a4342023c3b30002232c02340d787f610041c980591ccd034682788990b6d02fe04b841f07fa40aa054c0f1000629dc05f86a70d8e3e2a023cf871bfa0f1c7c4404590ea3e1c7c480a901a23e047c48f87008a0ecc00180011e2a011c1e780851f063b6421081b101ae1d5455440d7a1ca44341d08013229d011e6fe8f871e2a035c7c580d11f023e2402283b3000602fc73381951df206bc64486e5223a038402340bf8202000c01d8a770d461a9c35786e7014a44b43b683fb017d03866fe80d71f163e247c38003032a3be40d78c890dce12345a48f8281af3e247c380450002035c76c80851bfa3c541d98927111d035e7c38f89008a0ecc00181bf01ae37f4070910d229e3c54002843e81af04f427e80d11f02035c02240e1876603f421185332375035e1e7849a81a33e247c38045076600040688f8b1e2a035c76c8085088a37f206bc101084614cc06b8ef9021e0b3a06bc1950196399a068cf1506c2011400080d11db202140c040d183623e1c7c4800319121b8c357870d1cce06545e68ef88167329c1114045808a45ec9138f88808b000c7c38f89008a02cc0688137124103467c380a91f1102ce00083c1078e3e046fe805d011101161d98f891f0e117c0018001089a01147c18b35204e3b346fe8b490ed612cc054c53d1e29011e6128ed8808b0f34813400380063c52008c0f7217a0292001c157000212546fe80031db205645fa8ea08017101c1b94003892a37f40008f8902ce021475040019ef2000c7c58f151f0e14dc211826300020b1437440018002399c0228f79020a000c7c58f15036a3e1c29b801101de035467a81d9065e055c7bf82c9030900060018f8b1e2a3e1c29b842304c603bc0488047087a1d5c3aa875b0d5e1b9c67a80a50002002c7bc82930151011e7c384071f02011c7c380d907f6100490f8f84808f12d478a8f8700063e2c211801101de035429b81b501663dfc0238ed90a0e1c9437481d902c23e22065c4070e621c32059c0031f163e1c0598cf5065e3de2059c0031f163e1c1318926808f047c0da82c902aa141c0ab87250dd20762022cf8700063e2c78a8537020a37f413180ef01b23b6443886b90dca1b848aa842915ce3e0c7c0859319c1000e7c380b31f02000c0238dfd209e1a8435390e5221a1b9c1118f83091a3e2476c80451efe06f478a853d22b1011e00180b31f023e1c0778105008e399c78a8f83091a3e2476c853d02361acc37386b88007000c78a80471f0612347c481611db1011e0598f81020a399c0238f87080e088c39d86af01cd000e0ab80b31f0200447c38dfd01963e0c2108871023e331c7c482c90e663dfc0018e66819712344e240b39f0e02cc210825c81673e2405980d11bfa032c0b58f1481a3004430a86211f0e03440298f150a7a035c24c834d16d61a1c85340d7820a399c7bc80530022185431082631f0e034468e8d1f0592047c24693bb1f06020c0b88ea100861f847c2834f039e28440f9825904e2429c9d589e8819702cc0088f8701aa37f478a80cb1db20b242468f8316921b9c64481af1df2487488c40cb9f0e3c5402286d30eba3e4a022cf15036200441318f8701de2abc3d78c25055e001477c8c97065a0112059cf151efe02cc6fe8053067e3e247bc832f04fe06cc0018e67012200441318f8701aa034429e80cb02ae059c0b08ea11db212346148f8316d601a41a18b9c81970244079888b111a1fa2059c1b30006399c1318f8700763e2429e80a3829e1a9c37391588007098c7c380ef020a37f47bc8f15065e06cc7c480450006032a022c53d02d646240a740119f0e)) (q (ReplayFast.packedGroup 6 0x38402489b30bb6063412080f78d6e2e92070c653153203dc2aa81370c6e189c429884d10a22a7c9e587b30f721d843cc81ad0baa17344d9818d06021c8c2818a8b14fe1124308836506e21de415282a70d1e1cec93380e10b1106b696f81f90ca604dc567856f0d6d04de53881370bc22a6407b836f17be29fa09bca71026e06342ab85d3153a2a7c589925e826f15bc33180fd153203dc1b7882714fd046e06f93a481ff1adc96f40fd953a17ac54f918d0f662a5c07e80ff040a4e9402a81f701bd03fe54e866310a6169453080ff15161c8c1ac8a7114fe489c55840ff8ec218448088a7e81fb214c2ea85d30b9a26cc538818d0bb616941808723153e29842818a8b231a29fc34d861081ef2a7431388530b0e18dc2aa80f70baa174c32b812d136629c43d983010e461e243b08503151615dc53f85bf116207e422482dd03461de4328814d22f20a8416b40f79d0a2a72078c44d12fd039e629891e81af4894455841a81531d043d940a180c203f447e80a9120a018405d890b0142240c27285af036623ea054c8fd0312240c27285a9121616ac47d9005230e189c054818d0b9e1a42054c5db00c3039c06b81d9037602a447f80bb1216076447d806101ee03c407f40f786d602ec485862d0ade13cc59b85a31202241c46f8dc901ee1d94855878d060a350447140d781ce23f40d785a90236035c4834101a53624fa073c10111fa07640734101835a241409b810101e206320d7c90b035e06ee48580270176241209bc4f70aa1039e1fd80e7120606242788905017614bc48540e787f623ec0738891120903fe2d7818d120616a448280ff026d04060ec80610176040448580ff089a2f4c15888ab0e0103fe05d890b11f6040448188ff159a03fc4cc8900826f24140ec80e711f503c605d890b037601840ec88fb09f6155405d890b0c5a42ac18288e30baa04dc41d87b506c203c209bc90309ba037c480844d037e205a030c1d911f61f940f4890b0b52190c2d18905120e07f463b8137089a018440b84f701ee3d244198133125244ca0fec96303b223ec0f4890b0b46241c2d488fd01ae07ce278852e83d302ec25589050312240a0ecc5af121606be05d85ab120904de48180e791fa13942b780e70237241405d85a31215035e48280bb121616bc47d88ff09ce2772050c0a1023502ee32980d70ca606bc05d890d11c617542b780fd026e052417e41af835e176c48641af835e0374024890d186e402208dc1bb023623ec2d788fd0ba618a448581d9219e461c1b789cb11fe0ca4480411b8cc223f449f878d0f720764316811b1dda238a0ecd2cd121506ce1b48c6f0bdd046e2ed811a826f23f427285bb09ce240c19488fe814315bc07e80a111f9046e0c4818d11f2241412a88df0292118a073c9dd120d035e073890d01ae178448340e79216035c4838635025a169447d836b0235035e48580e711f2035c46e890c81af18dc09680d701fa23f41b78da711fd039e4858637031a155c2e6900f259a07e43d9879f0b7a08fc58281a311c502ee485863511c6039c48581b311f246343d9878911c604dc05d8906837f065c6f8413791c615bc06e918d0f66281c327813711fa16ec27388ff10de015209bc663026e18c437b890109ba3714481413791fe137c09b890083670cb4485918d0f7a1cbc3d890070c6a238c2ea88f92592375465f817d0a62240a0d7c8dd11f1028633089050ba606bc0d981f902920c040df88ff0b5e23ec1b490df00e626e426d85a3120602844838439081a1d4c49f41b3836607620f3cb050319076648285d311f60da42bd87870ef606bc46f907511ee28b40dd41bf92da06ee2d18906836706bc46f89050ba641d42d388f7120e44043c3877b145906be48283fb1216037402a80490409064e51690fd1fc5063e47087d9254106262d48544830b090456441818ac216120bed3a509b609420b8c6511fb5053e317855c8297337c5534149931e24120a2c06116e104fe9128116826f4074356412da602063208dc47711fd0406338866d2042040207bc3b301fa161c706808d031a24142ac890d0c7603dc3ca8589073a24140718205131e246207ec6610bb6063407e85af11f616a448280ff21be0c14080c8e3131e0d1207fc4f709da13cc47f8901159a240a07ec5e1120e242c31b890b01fa195c3d987e50bb606342f38dbf127a13ec058907f0ae2105c482834f0c5e0dec2be8b5307f103f607e890b03ae24142ce80ff120e23dc46f82eb042e0004260833e81ff03f448581d7120a167448388f705d2142c07988de81fb23dc2d189070c7e16bc47d85a911be241410b85550bb6162c0c6879501ef1e242b891e109ee23fa079c217000103c667288fe81cf063497588de81c3141465540d7831a195c3d9879f160a238a068c18f07d63dec9ef83ed016e0be41af8249029502ee91988de815316a448240a588920522051c2d51545021e39e826e80930c646974047852a0c3c91f4045878e3d52021d01d15ea13ec20c907f127900462e8824105462c32005c6370e0500060008f14800710d43438b4e8003000c02181b51f0e040429b81d90dca021c0218f870a6e04040058e6700923e0400080a307f6016405d804709fa00447c280451d420d3406b845f09f21f6c11781c31db204b401e84668147010c7c385370202) (q (ReplayFast.packedGroup 6 0x8e42ed86bf015e3e6a090c1af047202c40d782390bce1984317812120fe15f41bd8a0f0bb6089a0d7c1af03ca16a42d588af01be1da4330922726364a8c43f41e58b52219a0d7c1e50b5216740d7886683cb208c1828882835f07a4964863710b9069e330862f12ea192c5b580370c4607947ed82db090e47ca08fc5550e71045e6318c650ce9007627d91fb018e007438d40c797e2045a00ecbf1223e0fa40d3400f801e00744ab8875035e16a42d78b2512aa25641c893c6811b023485180d919b100762d185af0501003e2d185af050200542d185af018e41d400789170761003e2d785a3001e0a4c08f400f8c8612645b284550b4616bc8bd85a9003a081483a84c1164a0c0c171875126f213d40078c77123900762d785a3018e18b4790838f003a4ad4149829b0935007630c86630cd600720aacbf1186209da08fc62d060642ac2d4864322f60b8c83a8e5302aa116408f851b20ba00743114293a0ea45ec27a84ef0c860b8c729815508b20a4c249429b89ea13bc149d1290029031e321917b05c641d431680c711b63972140c62d108220cc27d838f203a00768bd9075018e183c18182e31406022c37d868a801f16bc181917b05c62fc400a91fb12d2428c00784ef003a4f72028c27700a22182138c6c50de223b2131d203225509864668995078a0efc7c7425d8d323fea12cc44d114109461188df4849b34cc6e84249852a01dc0ea823d0d3246ba11dc305215508e62f38dbf08b908be1899350830b17440c2422d89ba13fc82840478c7a011a108c66515a1081e256913e840313b41f141fd89da0c6a0fbc1c5223107a645680de83b30e1445141bf8c52287a0d9c6290fe106b61818a00826f0c1447241118b9a1fda07ec03f04c21ea2024d3d515f1009607080f7035e2a7409b815712ba005c51d80dd05d62a5c2ce8a99042e06ca00bc1af153a03dc07e801700922a5a00bc5ab01c203dc180813702ae028c0d78a9d01fa2a6431b8a61096219543d9879f002e0384331866507020634545802514e1005e07080f7035e2a7453083011d2a005c09189b908221b2200bc0e101ee0c0474a84db035e04dc4ae8a9d01fa29842588077153218dc32a87b9231e1ecc3b0862f065a0954426885103f2160c33c823d0476085410881ad14fe191c0f68fd31c5a040c91182c706da0d8c14d89d90e1e044400b40258ab2009207ec59d035e2a7407b85e1153e46343dc80e106022a5c07e83c8826f240c0d78a9d01ee04dc0ec80dd03d104de0d78a9d01ee06fc2d58137152d06fe48181bf035e2a7454c863703b203dc06e8a97035e2a7407b80e106022c7c27c82a911d2404c66141d9912e03da0dfc1bf152e0e0407041bf835e2a7409b80f6835f03dc0d785a30b5e038407b830102ae41d40ec80a3037d07668e3873d034506fe07080f70b4616bc530895d00ee41d454c8a3b042e055c3628e05202231da0d9c3390982000207fc2df067502963b08771014903de07b8a990bb2063407f8a6103662a740df8a710b9e07641228a7e83b303dc54c81d903d3167454b41d983662a7407b8477153106fe0d98a9d01fe063407b8a9914c203841c088e9152e11dc06f8b9b14fd06ce07b85a3153103fe07b85a5153103de07f80f7153a2a7c695900881ff03dc54f85af14c216a454b80ff031a06cc69591530faa1e2449f80f514e206ee1b08dc28367298406f859514fd03fe2d48a970aaa03fc2d78a6101c218b433181b314fe0dac182924d18ee36ec81085bf14e21d943c691ee8367198c0d6d01101c103fe5278a3b01ee2a7c4ae818f031a198c0d685af14c216a454b80df01c218b481080fe835b293c07b8a9f14760c3c2d780e1060a4044191874311da112a07fc9dd14e103de07080f713be176c07b85a9031a29c407b8a9701fe29fc3fa8a8b134a038207bca9d0c4e18dc07f80df0cae1ecc07b8a710bb606342e7874e81ef2a7431b86570f661e240708381060a02e454b827703f203da07fcda701c103de6d585ee81c306b454c80f701c22a744d985a90b5e2a5c530895d0d6e08142ea81bf0366172c14591790bb62a7c07f863b249a16d41ce81bb05be1eb420192908367038454e85a9152e06b454c89b312ba48cc3c886ff040a1adc2d78a6101ee187c2b585690366076445a80a100ee08ec107821714760b7c32287ad100a01340f441b381c22a742d48a97035a2a644d9895d24661e4437f82050d6e16bc5308a4f052a08e411e9223036506fe0708a9d035a16bc86b81bb035a038454e85af0b5225745308a97153226cc0fb81bf245107de0ec81ad01c22a744d985a9040a1adc4ae8a9901ee083c10b8a3b05be22d43d68bf10b9207a612c8e6083b3038454e85a9152e06b454c89b312ba48cc3c886ff0d6e16bc530823d037f01dc0d741bb81c22a742d48a97035a2a644d9895d24661e4437f82050d6e16bc5308a4f052a08e411e81b395be3d5a0d7c8b5120506b607085a3153903de0708a9d0b52063454b89b3048215bc07b40ff947615bc2c389b312ba1adc102822d0a1e064c10b83b51e89038607f89b301c217442f740e181fe176c0708a990c6e26cc0c685590cae1ecc120879f0b7904de02480dc81ff26cc329813701c22a6447580ff152d04de2ea88eb152d03862f0859d12ba26cc54b8a9f0c6a4bac2dc40498ade) (ReplayFast.packedGroup 6 0x96a0bfc11b03ae0aac06e80e50ca62c440fa81bb162a174c0bf8e850bb22caa0ddc1d701ba21144e88ab716120c1431c85010a4e19542ff87b303761e2438f8b230aee07e4496826e83eb046c06e86531622037c0eb8b19090629fc2e9872c823706ec0fa8203040e046c2d282088237174c07292cd219e4b7c3d9836f03f21c7c08d8a0b1e1e2bba104c20703ea00944228a82840f07d42e980e501e6409c73c83611d0a26da101c1f50ba60374072820301e6409c73c83611d0a276a101c1f5037603741018b41108a2cc2101c20301ba292a101c0df03ea174c06e836f1d0a393c2d28b3a83eb06ec0eb8a7b03ae03740f7cad7201107664ff89c313e6463418784a10f661f4438f84fd09fe27d42778bed1b2906ee2ed82aa81cb07d407281ef03b211dc55681bb264907d60f781d901ca07d40128203174e13941ec9067272624da101c47703b107d60ec87df264907be0f781f500aa09542b7820483eb07bc0ec830309ee46343d9879f0c622c1463441ef83b207bc8c687b30f621e7c80381f509b203dc26e8a4d0dee113c0c6867b08ee294a0fac1ef0c6a175450692c883df18d432b87b1200e1754964802503d31c2c2968dd483b3037c07285d5004a4e943f98a8881cb00940f4865b0f661ef43c4879f0e5e07bc06f80e520ce028419a85db03b1039601284dd01be039412a8839141a2934341818d048238a46b141ef83d20f6432d41e983d21ecc01284af0142419c06f8a0683d3009425780a10ade12ac27592cd20ce077e2d28e7c83b3063459985dc81cb037401280e50cb61ecc5038bdf01bd039625780e5014106be31881411af5069e103877f127d068e016820882430d3498a40f381e613e418281a5024240420a7c8db07610486833801b089a46cc332860f0cc6280c04590a9185a26fc24b40f3917a0654182813304e603cc00d910909f218c485590110422022a079c3591b5d03c658e8a04803b00748084089a38609da042c81901e6221a016c0350ad6091c0d3401da0ce006c3308663196e19943358ce5265e022c578860f089a186c30b847d0c9a338412c401b889a04840d7801b20ce007465b902706ee00b433283f7011619943308651010a125c24c8431039a21d4294408580be19440a88227057e24e2016c01b0c6207648138651089a345a00ec1d9045213e400e86310ca2006c226903903b24c3c104401d8bc6006c833844d0cd6076416a86f5003a3e8c15e8f990901007600d9067089a19ac00e8121035e0764016803305aa00d433286610ca20c1435f8d4304e64704240857905b2080c5ca402d889a19ac98786170c62178c5fc91d5125e022200ec66b089a0eb41d7847b089a006c335930f03b20e545fc86650cc2258c71f844d0c2e419c0d781210ca20c1423e849702a20074113401ba0ce07640d781210ca21134318801b005a369c042402d813200b47608622810b006c0f4902706ee11341c388bd026603c40a786510c6200dc042917903de0bbc56286f4810b11340f48387204e0ddc45e8133006e03c465b81210ca218c40d1849723ba4af404241a381e2053c0d78651276604840f48cb7204e385c226838706ee22f4099803701e219443188085810a07d45ea4085844e022c44e808481e318c409081df0ca207a40d7844d003607648a5802d01e207d40d141df83d232dc0d781210ca20c1422686610c2e1994335919108fa11ec997808b02662a6c18b83150a2a46640428226803707a465b81af02421944226863103be0eac55e81510036185c332847d26da24bc0458203213e021200dc1e9089a18c444d80f103b2006a0f4c14f060a07a413b82af050248949aa428184aa0cb41378277235a489436286bd0d9a1ea413e915b221e43ea0f4c30504de0a040d7914b0b221134318889b029e0484563865103d20b4a140c1d90453053c2d842278cca080c1a78cd084071bd48b4808a83b3390427c8305029e2c7a044c6f5213e02220a7c1af02421134318902704060e241be8385029e185c3328b690b3e4cbc045892f057e1efa0a7c203204e06bc182844d2296053c2c0919103b1080e27c9027035e048410186170cca2da411380b91431089e328844d0c620d4c99783cd125d080e18284f921bd07fe010889083d334bc17741af8c3640420d3cc190b9504863319010815b00fc20a40218242179c01785db1756326c0178dbf0bd2179c2c18137005e04842c18123024200bc2ed85a9035e1984317857d12ea37349328ba9173e0d8401085ab0c96378c54e8a69115233b431091dd09fa2a1c24f880d0de610e45cb402f8b5206bc010864b005e2e142f381210b3a080c2ed83f5050208e42bf81e9015a069c001849a83d3080c3258dbf035e08e42f4859d03d200840178b850bb607fc6aa85ab0cc218bc11382d51dca4f740bb8296844f06bc6df8bae83ff0c142b180af0e4d00be2d485db035e080c0a880210bce04840ff85ab029a0b54114802e83ff192c31787eb1c220fd416481fe805f06bc2d583a30242167433082270502203c4f6829301be00ba149c44d08fe04e42fb42818ac24f4a114c2bf002a0bba113c3a314d1080e01085850c3a379c32585850c3e16a42f4859d03d200547ed41e98452459c4a841e599361d42010c1af0b3a16ac2f383b1006a008463085610b0a080c18286611d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x27920e2c1890b61021e8e38086833314240a7c36912f503ae2d18a8e817b49340504045801e03ac33b80bd0ade168c52689b1040a265c143895b0f220a5437f823d008a3d5a09dc1c5038e4962092c5510ce6028a028c04d00a103ae33b80bd07661904330856f0c5a0c148e690df0b4617a4075924d020a24f40578051020d04162f386611f9a053c45240eb8cee0c142f381051b7e03aa082c56f239a24f409b80af0bb61ff2075ca950c8203160079132817b2a5405e80c509d616bc54940c58b5625ac5b640c38046144a05ec0bd14be030c2d58a8c818729bc2e9856f0186087432b92c90f660a0c3c48da708ee0a1a061ca6f0ba6208496485a518ad02f605e84eb151a16945478637259a1ecc2ed818d0b9a4b2426d8570817b16ac52f40978766009a04ac2c303e1024e04482428123112455f408f98e22fdc0b18c4e806713ec85580e280632e8498d400d8ba2418a003c007001a1ecc019400d8e3e00340188093012a42c42ed886a801b00340758091116602f43d98747012e023c45d40bd817a02440618006812f003407580911166174c04980950f121c7c04b83611b2615ca04bc771012e43bc05e409781d602444598093012e111c22788c709c2131a05ec00d01d60244459800700620cb406480e5119e20bc42280bc812300346bb87a10f0603d41b08091204e0312048c007001a35dc3d0878301ea0d84018832d0192461c8c687a50eea03ac049809727563a3c473809081d700340038031065a03240498097031a35dc3d087a5230e1e0c3ba918d0cae196c07a83611b8603149d588c11abe12a410e84611005031604b809501be422a061d18d2756236205ec01b1175003600680c311222352006c0c3000e00343d09187231a195c46b86370179003600380c3018a216c07588d724c2003401840eb800e039e329821a818b025c04a85c2818721540038031065a0324060c189004100c601880070067463443585e1006502f62ce885a812323246af88c080674b3442d4031906e1ecc0198031017a0d6442a87070122025440d85d5248e099205ec85510861e7c6bb818d0bb61d1c1c7860b011e001c43586ad1079023e04b80910ba6102a018c7b30f3e00c442a8d7713920632018c771006100ce3d980330c5e1e7c04b80950312023c2ed85e1031a170c42d408f8f66005c3b88093012e21ac262838f109100ce38f8093012a335441a40318126025c4218d5f1091004e3148668800f21940f181f5000d003604980950e3e42c2003c00d000e18ec0498095233e20da003c00710d500362d1885a800f003431686610c8200c42178007006649644a78013011e21a42ed9164811f0c7c04780ed055e024c04a8a671dfa041415f82bd061500ce3438007001a00c40098a67085e1904330862d011e024c04a813b1f9a48848138ef5006602f49458c53206902f62f680e701620fc2019c0950126299c217813b24423bfc32086610c5a49345f88de50bb602540498efd017a031406080c32516412481a82bb1e021b649528cf923b5001e018800d002600c4019842f0c5a001c26681c70996446414685c51ad1001e21786410cc218b4048809524b2253c0e28321099e08247358eef056e395c31185c5051a2f9c0cb80071cbe05640504031801a024c04b809500622d1c7814031801a00c4019c6610c5a06640cd8674806319043168097012202547378d23041a00c492c84cb15e6092a018c091012e02547378d23100a00c40f2400d8c5a025c048809503de269401982031cde348c0069259129e1d440fb8031024a0d5c129400d81d626940f782031a46070c0198097012238cc73d849b012e024469181c31cb202547378c4b001a093c2d785c70762362c286400d817a031404b80910b0e166c0068e6881d726940f782030122025c04a8e6f01d6348c074908d0062094c0929119189618b42e3925c8407086404881ef012a00cc5338c43134a0c1499f8202843326945804211860a1b72019c9a503de190c01980e9038e072c69189e1179d00ce4d281ef0126024404a82270422363c01982191602396a108c6430c5a025c0488095189639bc691908d2232132c0188623086a14a46d382110d7e157c42a422793be14a4216882c8413024404a82e11cd507be0f78cad041213bc5a5420983de32b405c82092022084606f88431092024c04b8d5f0c521dd4995883c841316a442a4207839a2e2a101c1c3205218b43218eb9093a2ad407484ce83df066c316823b03dd07d627a81f5150a07be5a58097012202543328cad0406310c0f78c4a840732b478286650172080c5638253011603ac1fa4203995a449c04b8095190a351c3e38a211a9d07d60f18837103602440c488550b46216c2aa8267101107be954821083c7003c43241d98606180a0bdc1d5218d01ae0bf80f302f6174c072817f023601ac4f483691d0a11dc50b406b82f6046c2b7806b09ca096a0bdc0e501ba0aac08d85b303ae07644f189c313ee18e432b87b30f621c7c38a84ab0c7227444258b8316c60c2443d81e323f205ea0ecc0f302fd06ee229844f08a200b4581803682ff00940dd8845023615bc03581bb06d614042ff84a10cb61ecc3c4857703f205fc38f81d70556037407281d9060a2d442ed81ef15c507662ed81d88377075c53681bb023615bc03541bb81be) (ReplayFast.packedGroup 6 0x35fc17382bf19d60cbc6c841e3865a19bc2a4853301ed07665fd8c17217605cc6018bf7036a165a0d7c533084618bc318844308820ecc1e383c107f640ca0b2c165035e301c11a8cee835f08dc6fc4165982633dc1198d1882a708dc2d6413799ee03ec316828500f633bc0ab816319f60bac1618c7e809704dc60f804b180d04de020803f1a0504b60ab862f0c6205940af8c4f04c631fa093ca2f0e9d038e0938a650b46038a093c13702a606bc096863b024e038c2d48b0b14c606342e681e3230607620f1c0e30b522c2c16f81d99056424a0d7ca3302a606340d7812d12aa063c52341af8b0e04dc182808712aa054c071862d071e06345198a5f042e09c44139021139a2bb452d415381c616a45318663026e054c52d901112da29720a9c21101c504de07185a9024e298c4aa811f135504c6181882709f225a435e4127824e04b6071896b14d5049e071800f12aa038c52385a914c620ac31d811d8cce454c2fc923f0fae08c43c58b0e81c729a408e80e3024e298c15580970f661e243cf85dd0a6a063431a80f5025a29740cc811112f104b671c8096824f0624071c12714c6038c534811d14c600c40134127823a29a431382ab012e461c09386910b9a0632093ca6901ca26ac06f8a69023a006c155411d95f61c145348afb024e13ac08e812d03de04c409b8a6909d627c44698153139d05fe22484ff13a637220a9d3e314d104de27d8305017208ec1cd8089026e06ac09a8d3e826f0bbc0d7413189f629a404b901d060604c405c89b9112e015a098c9f113d21ab43e689e6825b29a457d811d024e025c3d98a63025a006c4f1874113d104b65348afb023a025c8c38a630c4e037c34885d314b5047609380970f62401c3d98a63023a02840398963025a0c1465a853514c61e240cc8a5b10561d2c752412d89d6224c0f1412794c613ac12a80e50baa29ac9d2807314ba1c7427381f514b5048e4b8804281c7030401340c382fe037c23a40438086176c06080c3060a4734048c5e9060a0242061c6272756037c04b87b30e9e03045af40918472179c6df80af0ffa04da021c5db00630054064402389ea08ea00ac0150416008a00ac023056a008c0c480230182008c091801516ae42646498661104e16742d580df0086009425580308087037c4f68aea80470c740118745002a008c0218d730185010e181905901620882011cd2f0086008c06c893c810b480c02a408186060f2c75a404386064732011c923015e041c1818341002a194c011813102ee020402a88610355008e1818e12802b14742ed801501c647cc06e81d9147a18e428880250b1a0bd43198a80802b14440ec91f301ba010c4fd845527b6008c09381830bc22bf4905842f002a02441f9868505ea314c5b98ae901be1f12021c1d916be47cc06e81d908aa4f6c1f381fd09de0c0c01185110cc2209c47a80df16fa02c45bd80432592021448a412789de134c26a861308b610bc34483f320b2248a048cbd7142a2f646e38e88810b49cc57e4037852a09740a9402f9122021410580370b060624048802f019102464488085070216a42d5818904120aa4534818d14f2489c5438a930b9e0242042c5db11210126521821712c900de1c08037031207fa01bc5a904160b9c2d5850b006e01343b140378ec600dc09185ab0b5216740c4800100920c1476f8027163e412c868819f09de176c0968d0d1c0637a41198977102a3f6201bc5ab0ec616742d481231556158c115820b0b0a15841738085060a009c0578b1f016a066c0cf8037024e24f2105c20b1121086e02689b884330a2c21789f88417472c33085e91b4e144c2d592a3002a4c2c2ed8ac721ce366a104cda70041060618280a28043176c61d8189004203242d488670412082c1be8180841719242268189004216742d585e7076222f483388a08413113432486610c5e40e46aa8209041611fa104c05b0cc24cca0efc0970f6606ce313874e81cf32dc3a2409781ce025c2ec93ca8227115c1aa8f9e812f025c4b182090432039c8c681df012e062432d811308ee4bd410d8b5d170206cc76a421b894a2e3c5e385671879086607380970312196c8c68a63094a12c45e0893523823a3c7d08963024108262d281dfa796039e9d580978ca6077c104809703be082432b8637231a08640ef80e7041108662d58b7e8413082400d865b0cae18dc8c682190956086c2d28a2901ca2fa210dca6301ca27c210ccbdd01ca2872104c65b0cae18dc8c6865306a2169474041df84120094010865b0cae18dc8c684a10956077c76a42098cb6009425790670141076e24f87b4800f001c0ed4203800e323a0fbc007102507c60039088830f001c0c341e5800e445a0c8c0070f9d05e600390b2825b0f940bc80a0823b0b440c8811d0ade13ac0f28a6b031a463431a87b3025a0d844c281f108ee06620f8c79f0aae173423c41e589ea07942b784eb10fa1ecc52e818d0da215c452d41e58ade13ac43e87b30f120c920c8c19103de11dc0f2419182ae15bc2758a6b14ba15b431a86d12722296c0c681f10cb2297c0c881f587d62b6425d41f18ade13ac535918d0f661e242b68a5d0252441c4d585d50af611b498d41ef803626aa08ec11d04d907962ea8c46823b07e42ec864f02ae15bc27585df0f66463432d811d1249078e4f889e30ffe)) (q (ReplayFast.packedGroup 6 0xfc6eb82550095006604a81c700be006403d82f3005602c402c402b803e059406583b3013600ac01d803f187d026e00f816501960ecc6ae8d2d1a16312413e803f04be375a02cc0cb0bb616cc04a81c700be006400f816500f60ecc337862f0c6201641cc855106862de425a809b1b5a02b4685409b884a0f8203dc05f012a071c04d800501960ecc6118c27084a0d2403d85b304f203bc61590ed08022fcc0ca90c080f7007c11f80cb0b4a0254337862f0c6201ec1b08435049e010c03e8165011f1eac8df841721fd01f6317862d134624244d0407b819618b400f85a5184e02543378631183e01ec0b28435049e104c615804307fa260203dc0051846304c3178671237e08145f991c504aa34ec202805b0d622fdc39a8885185d01e604a84fd0ce2301c137804a80bf01e402f867104de007c0b2809509fa19bc31686310aa2012c4b28e931a21017e338862f0c62017c3d5820503ea471203cc0cb00c700141ea40358c5e18b4014811b1221007e00280cb0766025427e862f0ce218c42d2867927da37748bc826f003e00d40258c071a1e33dc683916119e633ec031842104f60b0c15e8c7f19fe06f4650818722720fec1cc82231a05012e317862d0c6201e2002c0cb012a13f431786710c5a18c400285a5009619e48bc8c0704de01e6569804300f9012e002860d0ce218b4025833d02e242fa025c005019630bc6158c030a7a19bc2a88c13181609f403381510b4a012c60f83b3012a1a1c14881cd000605348948bfb20a605840d880bf184e485c5ff832b021e0abc193832d1ce1012e1e680ca80831a1c148820680730b9c6b5400581960ecc04a82f30b4a0f341d480051b3a35946db804100723444144815302861aa46d88713026e0a6400190351a96360c10c40399aca032c2d283b30c5e08144e38255039234d2002c0cb079a02543178671000a01e401c804b238a027c1024079800a05a406583cd0b4a0bcc0a680950c5e19c403c86a1221a01ec10289c704aa056c047809f00b6471204fc09f017202bc24892bd0a3e09e2047c08f18be31b45fe8c5a80f7001406583a90b4a025427e862f0ce218b403d8137000640d46c18219015504de04a84fd0c5e19c431685db0b9202ae1378ad300fb499c0a5407b800a05a406583cd029a02543378c5918fe058c6128ca5242e065420d407981960ecc317863100f6055c0b1808f190e098c0a98136800b032c1e685a505e6053404a8431076619bc31786090ce218b43188413028e001433c9179051e02ac02585cb04de1d642fa915500862b4c09b400582d2032c17983b30c5e18c403c875922aa001403d807d02ae023c1318164828f025427e866f0c5a18c406f8a911a022e32055c0cb079a169404a8431076618bc30486710c5a18c433c9179051e172c055826f240a38340218ad31a1e438c681407981960bcc1d9862f00f2081412a800502b6051c06583b31ac2373c6ae415b81960ecc0ad4005800a01046ab8d991a4a365c646841f04fa058c0fb8cdc82b7355c0e48d24828f07246968dcf1a6101e606582f3076618b4025816500fa1a848868079036a051c6e7815b1a6232540b58aaf121e0abc60a8d78828f032c1d9816500fa1aa438986a121e644346488d0b1a5a058c61280fd05e207844878cbd055e35146c3832d221101e606583b305e6012c0b2807d0d4243cc3128d571b3234946818d97191a107c13e81c903c2058c0c8814700f1056e06583b305e6059403e86ab0eba1a84879862f0c5a06d46e78d311a1e325413e81c903c203f40b1807904aa2534569414d891a0252065c15b0196038c0a683bf078e36920adc0cb01c6053406d8db8829b032c0718c2b07760f0461180db183d032e61780950c5e18c40ad8431035e35946ce839118120d3461a848d07f6313448a92f1193231c40a680cb1a2106be07183c31b6d056e6d480e3077a36da0a6c59902c901e607d80788197097c0ad4095812a032c61740958196181430582f3035e05346db81d90c5a038c0ee83cd1aca36f46bd8d9d08460bac04a8041057e34d40e08d8c83bb18143058492800f08d400341c1838209fc11a820282e7348411a8d52829b032c6db81af029a0bcc06581dd21aa05cc38441dd8196181430581d98786367406d849282e736f4211815702e6339c638844311322aea0dacd611826050c6ae41af8c0a182c24b41418b2616c2065c6050c16032c09e849681970504065815185e6040c6094141992a05040b48c6c82830454318815127ca05020a8c1731af10506337862f0ce218b4318912b26ee35e4687841b04ee0bbc02a8ad2819719bc2a4862d0c6205446198bfb084614cc0d7875b0dce07640b48bf7022a06d49f2814126ee307c1d980cb17e506d60b9870882a3078c1e381510a6606bc3ac875b22aa1b9c0f78157209e3b8c53b8abb03fa06d462a817318f506d60da81dc83fb18bc3188d6f19f6311410287ab03eb02e487f41ef878e038c30286310c16125c24981ef1aa243248328115225601040a98cfa83df19c431682ef05d60afc19e4151878e181431686310c16359c64e81ef1afe124c1758169012a0abc0a88c751a6e44ac07e8d1283df0f1c07185a503de35fc0ab8d6702e60b7463a8ddd007a243c69b41ef8c1a18b46bf82e7057e0b0c9b141e38c5a0cb40f18d67193a) (q (ReplayFast.packedGroup 6 0x1864662849680d301a4335866506060cf45f8808080d31bd4332866306060cb410580af0896022c824806901c602242bc86ce81130c0c33580891a8606aa034c3d70e9a01a4332866304aa1b3413f910f019a0fd49b6841d043e0792066c66b0cca198c65b80b9103e4aa44a040af8cd61994331825506060cb404091050df61a9405780b904d61b340669171221e0bdc388930703ca109c37640db83f201541d28aa4819f1124271822481970c0c03840bf8cca01ea05dc9bd12ce291452c809d155902ce05980bb017e095c7b283bf1ed102fe7d283bf15b902ee05983c507722b7412b8f6e816702ec05982571c160edc70440bb9bea095c70340b39bee0edc6fd40ad83da0f54071402384c224746ef8a130db60edc12840038006008a055c00310d100ce0018032814f000c082409f8006236a04dc003047502560018b88811f000c3cb408780063ac2041c00309d101fe0018be680fb000c6e2407b80063bb203cc003049501d6001900a80e3000c8554063800639ca030c0032041017e0018c9e80b3000c08c40538006226a027c0030ce9012e0018622808b33040124015808a012c0718037002a013c001806b00460322027c04f146e075c60682451469013e02180c90b6618e432b81d70f661ec43de87890e3e1c5439788f1009e0da486791ef0af618040d4882506620acc3778ffe809f18e432b87bd0e5e1ecc38f878914da0dac2bd80711359012e01b806b002a0324027805303ae03cc52a835d0095014e0718037002a292c1b584a500d6013c288805303ae0e444318b230a220c8c56b8fde80a718d431c8ac2809f038c01b8015002601140218a4b094a18443b387bb1b6a400c5614045806e01ac00a80c9008a04e409981d701e6012e74789c11906073c55c4045806e47040354037802a294401b9067002a00dc27c804501921924025908504b230b42468d848097192422684f9210a405412c8497069a17ac5cc4045954e28f400a8037008a03dc47492ad20ce0e32022c073006f00540718a51008628f45538a81061e129484e401980060e3a00ac01501ba01d455340138032003c5268019006e004a020c01701be127c2374037800600dc00c8045152a0cb451c895b008249342d7806101c601dc186804b13620c1477680a30896168c843404b800e1a640c5404192b600640228a950082063402589b1132e0612025c041031a00642d780f301c629f406f85948083000c00c86630b462a3c02089b10476408480884db14de06fc53e40418032256c0228a95061a08ba01bc95b0032011454a8041031e063401b82af060a01042c38087042e00640228a95061e0cb419180030cc64084808823b0ade16bc4ea81991f1901060758018806f00640228a950b462a3c4d8895b132e00da01dc4ad01c5006601d8a93152a010c6d3820912e2006201dc03b149a2374549403f81720dfc2d8403b80062a4c01d803f0606012c019803b008215545498015152a18d402a829f25d1012e0018a930076010406e803f012e1ecc3c486632042404453e881114dd00fe001803e8083000c0208a930076037404b87b30f3e1e2400a8a950c6a0c0c547847714fa225c05d86d114de13ec0888c688083000c549803b007f03742b783030e8a00fc27d90aa807f025c3d98789132e177201dca93002a23ac5464035800600d201cc46501c500d6607900a80570dac071401f89fa0e9a00cc9b101ca2a32009c5a91519001e0fd8a2a800b18a42e98013204a20ec81e869d0c022e1a001c007000601340018005003205dc68d4019800619bc3388631027d001e0038435000a000c33786050c1a19c431680a7067a00640ba8177010630740d2933905b6071c14780ec8033000c33786710c62031a003c0050c62000c3378671018e000c302860b02ea125a002cbb7000a000c30286310c160f44003849921920454027400780060f4c6b78d7b07a235e433786050ce218c43058cd70a7a29fc23583df022d00166bc80071ae200146bd40079af2038c00383b51add001e001866f0c5e18c40298391072e0d3c0268416800b000c06d83d11ade0f040714003976e025400381cd0032032c00f85a50cde181c305843500821a1c14880032252033c1f78df10b820cac44e82af065a001460b8d5100021f4c69e4005865a182c0028f9f055e001c00c82bf020e41dc01c802b1ac235646ab8caf19a600d4643403980320014317863118462fec6158c1f17fe01e460180b3240644ac6ec402b8032007c002802b1a5234946988ccb190232a401ac15f016500ae06583b301fa1f4c050812d199d001e003801f0c1a18b40158171007100ae0038d53003e348413e8c1b01f605cc06583b30c5e18c4196829d0e1e45541428d0500fe00f467f815704c6319a003c671067a00d404a851d0056032c00c801f000a0ecc306862d02e242fc17382f31af2354465980011ae235d420f827f0372001a01ac8750c0a007c306862d006a130c7ed4035819619c419e803480570f5c04a8435003e18bc338862d0c62010c2ed83f90f562c040b2826f1342268c56987c08033025400c84cd0c0a001430581c309310066065806300be19bc3178631011e007c0b2836100be08fc06585a5012a18c421a801900fa010c1274019819601ec00f8165000a0ecc04a84fd003235646948d0704fa) (ReplayFast.packedGroup 6 0x32dc2d8402d89f200540658653011623ac0168cb7011100b6329808b11d6025c3dd8781230e189c021801300de01cc0128cc1104628bc01687ef095e05ec00b402d802a00fc0ab802c80df194c04588eb0111010e329808b11d6025c3de872f0f62401c3d9806b0c4e09a4039802500861d3c3f7806f002d022e2ed8014811300c41a54083809a024a040c0030029016e02d81ac8063176400ac0311122005201bc18b1369005e01f8a50802b21d40408015002e020400a80970f62401c3d980370062020c0458089007e21cc528408b8c4e022c021874e810300dc018803f0102009404c8cb70172441c27d89b9083604a40648361012e1ecc3b09345165221cc5e04099804a020401880550192025c3d890070086025c3d9862701161d3a021c03f0cce010a040c031006e020404b87b3060a189c00e80df0e9e022c05c89452389022e01f858c811300fc5534083812e1ec4803803f0032005c009843b154d0206182803f01920064009833d154e0c1c040406f807e01bc5ee818b142901be01f8b2103aa46bc5114037806e037c0378b5f03bd01be5af80c2806f00fc037803701ce0322037c627012e461c012806f169a004c5af8cc080df025c3d980250f62401c018806f196e038c2558b5f007e00c4528803f0e162a9a037c03f0c4e27ec3a7804389ca4c4c0f48b1a806300c409180248063010c6d3806f16be010c04180310bd2025c3d991870c9600fc3138cc10e9e004c461844f15ea0804083838b01da0de45b580b11c962dcc1eb8553136a00c404b87b30f3e11c40c640838062025c3d9803f0c4e27ec3a784e514e501be0108042808b0114329808280d7194c035806f01070824475406f807e257a035c03f12be01160218d6c807f00fc0798044807f011401f82ab000601aa01fc03f012e1ecc3c4806f03f236ac0228003031900fe04b87b30f1201bc0fc8083007e02240458a49007e01bc0fc80970f661e24044808b0086237453d4089812e02a43d9406f90ea037c01f806f274a010c109406f80de011401f80830086174c2e68089031a29b400b8a490942389c27e83fe8113174c53d406f808600fc04b91870c4e004c0378a7b0c4e025c8c3806f010600fc53680171492128461c4083807e01540228301007e026405285d3019a020c04440cd812e1ecc04c80a9814a1d0453f40a5807e29b204cc1f9008a00fc04b87b30132038c052836f008629ec18080970f62401c03f8875002610ec00b40a58f1215dc2bd85550ba64eba04cc0450602025c3d987610f1200fc02a81f9013201c426d814f0aee02942ff8c7c814b1e242bd85d314d902663ce8096807f0264331804500f6011404c83050152075c04b87b30ade03dc06691cd007e034405284d1002503464398a4a807f01142b78653007d033605480f7008a02640eb80970f6615bc32980cd002602940688a89007f11dc01f40d1909e0112066c3eb01723dea054c099008a0c0405440a589ba1284052409983ae025c3d9879f0f1201140c685dd0b9a155c25c4045808a06342b780990e8a02be18180a989f601c2022c0a90026026406e80970b9a461c31380450132037404b87b30f1236ac0fc896300a902a600c80998ade03445af80a901de0264313874f01a6037a04cc0e501de0264068879f0f1202bc0c680f506c233c41eb8e2a8153194c23b80a9196e03340e280e4819b0334069c09901a626f2066c09901a203ac04b87b1200e03bc2b789a9137a2d7c0d981e901c102a604c80eb012e1ec480380ef019a03ec054409981a203bc3c4856f0c4e010c27c80fd232e02644fd883f0e9d026604c8881083603941b080f5106103f6068856f01d603f40778b5f2756039402184770f1204141b0907f0471041e27c808f0fc6067420d410581ea289207ec0d101d6025c8c380ef0ade189c4fd80fd0e82272c0098511004903f62b780d113f6010c23b80ef0f1229d47f189ad06c23a3c07240d18bb621d406880a901d6025c3d8900701de03ee0728627137a23c407081e90e9d034643a80d10bb603944de40d190ea03bc3b8876101f632dc01280e51b6613ec8db80d1002630e40bf8a4a81f721d407289a911d24f8a069c0d302fa26a2077c7b3012e03ae43a806a819b048c05740a980d603944eb809701522742057c0d30c4e02bc23b80eb02fa26a452480cd14a503ae3138a7b137a2ab4066d2cd264a461c06640af81a603ac5248a7b061a02bc4ab40eb81d605f4525892b06de038c86785a514a503ae544836f09ce11ca069c5d30baa26b42ea81d7012e1ec480384f5135226f49d48dd4819b0d844e5923b002502be8c687bd0e5e4d444d6408b8ba6338a016c073005a16ac65b862717261a4421b808b0fdd00b627c8cb7037600b4069408b802616ac65b87d704ea10ec2ed8a2e81130a0c0ef4051876619846d38305009e277c0288912810349ec012406990ea0c0c33186610cca19ac0098069073609bc0408897067a0d045788d5b1c7e0fd40d281770f4d0206034830304ee2fc4034830304de46b412a832d0d9a1b14033827d22b61a9488782cd02f101a603481570cd61994330866310ea0c0c1968897067a2bc485280811c7e02e413583f501121aec35286cd0d8a1c44376910f22e2019c8b18992811301a43328303067a198443a889715e238fc1a090a90c1e)))) (q (q (ReplayFast.packedGroup 6 0x13841ed8073047e207a017c30d0e9e1f0c84990710faa45242fe8681097a1022013c01f0026002c037889125620114016830d0459007e00f818d017e009401384e5003e0634020800b00de22449588045005a00ba020c0450c761764049401f8cca002c037889125620054022802d061a007c3a787c320e2424c3ea914907ae010200fc25500f6007c06f40418d0217f427e806905f500be1869092805b00bc016818c805f17442e785cd007e01cc1c08014805b008c00a85d50ba600fc013c03100e5008e0008890803f03cc01f4017804e000600b802d0002008c2d7801f0b52176c4fd84fb249a035a011c02d0002005c2d482050b5e038c01185e12756010456d89190d6e12fc0ea802e808300b400b85a9003e27ec2d785e10082318486b91428083005c01685a9000208142d780e30c82008c9d589190d6e197c170814903aa12fa016c0170b520c148e680010bb6024200fc0012756009401680170b5e16a401185e10cc2007c0308da71502493407180a114da069c541401f802e16a400f895f002e00b42d4801f1502493427c80230b5e038c19689b501420e348d7872b0daa4ca4635401f803e18a4011802d002e16bc0718041135e13e492680a103aa12b44688077135a035c6f740418046005c2d780e303f6092405e401f8c52008c01680170b5e038c2f089591276258492680a103aa12b446889570082004c26e8ce9003e3012020c661002e4cfc22781070bb6202c1b0818d07ae3f8c8698e2a805b005c2d780e30082127c9d585a90cc200b403083051b76004c224845f01be076c55f8a7280834eac012402fa49a0522016c0170b5e038c9d580230b52117c06f802503b618ac00c89b525aa02f200bc5e12756024c000802d018200542aa802f08be037c0388001005a176c00b402f805e000401680c1002a178402085d500860152020c02d0002030404785e10126000406093ab002a00bc2aa8a1b0086037a017c001005a03040428073000200b406085e101264eac00a8555011e0222016cda700b61984030802f002a1784049896d00e5008e011806f1ae60002011c023005a03fc000402d8046369c33080610b5e038c0168527060a01fc0098a4b089217849d5800114a629240808040805b16a45284023800241d42d48a51000241d42d485db11de008c29091010f0e1e4c0f389a8804717845294021949229d451a809d1359006601b85a912bd00261b480e28003000432080c5000216bc0718083005a006432085a90bc219848bd80a7096e0124004849902ea070c0f6806311520e5a004c021000216bc32085e1014e00b425b84cb001201340d04009800216bc32085e1014e00b425b8487004200248bd4021800216bc32085e1014e038c01685a90cc212dc02480511bba45ec04193ab02ee122403684990bb619840718205041a04d402f8447090a008c12680b30041020e01680010c82113459a91328093027c5cc402d801e000200cc0010bb6006464d86410cc202ac96540219286252c4a38a271291006600c802d000216a410285e11bba13b48db8021009204ec57a8469115202dc20d4049800216a43308641009217a427691b70bb6179c07684b720fe02c4031841706b6031459a891510b100b6427802c809316bc000402d9b4e000432085e10cc216bc016809f244500b600085a90bb600b43d592cb193500b600085a907220084651804d015900862ed80010c82115404a40018bc2377401085e101260124000802d05cd008603985e11bba026404185db005e16ac0718021041a1784049805b06ce01240458f750b063cfa04cc5e10126020c2ed802f004207e43f6822b0b56038c10693ab004a012404584391eed020e2f08093002a4ac42e98099011e002c041803700d61c5c0374099802a174c2f080930aaa4eac044c02509ca286a041d3ab0cc2404406f4071811e286a034c1831ff900ce21c80e28017002c10580f300d201841c880330602082c041821a80670504056400b801606342d28093060201c427d80f309b6082c00a855500e602242e9883a8017002c1808032801716942d9830104160cb412a8d2f0522460c5d1800b01421f9c70685f502aa107421982eb055e0afc8758ddb01e601a4027819f033603c43fc8103013209ec0f28c210fa606da04cc015174a036c484400b9a5e0a448e5800b01aa03645b0400b8b661694697918305ba082c00a830101262dd43ca91cb16b6179c0058049161d025e2d28092802b00545524049802a0122049c0151555023e00a8ad2811700541604089802a0e92042c01513f900a600a8028810300544334073802a29e2037c01514ad01ae00a8a4280b700545434055802a2822022c015156500fe00a89ba806f00544b2402d860613ec0474017802a03045f54015808a005c00a802d015e006402a8085034602d402d40318cc60182016c02d002600c401b8025007e2944186927a806f020400b4031807e022c553402d807e022c5538017002a198c03d803f14a200fc018806b061a03dc5508b2110f2028475b904d1479005e022808b007e2a9c0228031007e2a8400b887900d5005e0228017007e28f200bc08b0ca623ac00a802d09f6032c045803f002e00dc553402d8116025c3d9802d0e8a01bc01b801680df00fc3138e6d024d00de04b87bd0e5e01ac01f80368087) (q (ReplayFast.packedGroup 6 0x1466e4804980920142027c03f0046013c00f8044809f0104021804f007a28b43cd869d0cfd013e00a800d01420104021804d003a00ac0348063060a028c3808e2d009e1b2c1c8841116cd01763ec8a2c80b715541ee404b806229d2005c67709b6012c005844b0de20074476405383f626da001c00300490056029801480a301440054029a20e4f7c34b834f1229009e0148fb7007d00860108027123900863238ddf00da0c42007c00f0041016600780ba80af003c1c64055801e3bda005cb4b0015014e170800a809b003c525404b801e0c8a022c00f14a5010e00789528083003c528403f801e296201ec00f146100ee00789a88073175c51e403780a2026a009c00b002a00dc00982e1014200ec0078039007a292c1868fe6807b002c01b80130b5e002c00a82e10142128c01e81d51e7500f600780a112a601a471a8bf105aa060473f8f711f8a097c4d44013805200dc29580df0072004c759803d1dd200fc7f3810b003a018451b812f0d8644343fd86eb0a8643e4837403f801e012a01ec039002600dc295803f005219dc00a8eb31e5a3fa40e58fe702ce02840ba8e2501f200f40218f09008210d402f40439fce12347888fe1227a3f92020c10d0256225201fc4fd0052399201cc00f002a00e433b82bf064500e6005800f002600dc00a80391496010417080a103aa00fa020c00f18a100e6005800f0cee005482380a1094600fc01c8ef08027002c0078677002a010c00990470141006e00e80608027003c00a815705ca00dc29580df007604a400e8013149625640ea80690089004e01b8043060e14ac06f803b025201040288055009a004c27e853f003627ba021c0370086014c01dc01d0075014e0078043025200dc29580df00a613fc020853f14961e140ea869280a7010c029805500a20abc01b800f02ae4df479d81d500ae0c140ce89a90f4639fc7b8825f1f89015e79d9379018e042408a8e351a123bc202ac00f02ae014400a8037032e065406380571c6a3dc479d815f03aa3bc44a982c31d55014e00780430097055c172801480870284005801505c200dc0148fe7008625642d780608087002c00a803705c200a47f38f3102ee1bf4021800b0cba07ac02c8065009602642c1808720460812022c16f0a8d00fe767803f1e75010e7128f61046e3ed201fc15d02c23a5a01cc1591d7900de43a8024805f17544b9402d8016047c2d48a3c8053003c18693c8804f01c46ef400f801e002a00fc5a3001500762d7800a80371df42fd8fd0802b45ec00540098ba60022005c00d001500260048ae48017000443a801d01be0054932802d008a016c01287c90eea002c03582dd012a006c22484ff101a033c1b0893300e5006e00e83030035002e43a802500b60074005803f00020114932802d23a6217c048818c80370124028804e802b000400e800b002a23ac1024015803a002c01b802701be00fc00d8043002a047c04b801e80370074005801a804f00740008189011233f403e401f80b600b49138038803b01bc43a8001003e00fc0229265005a037c3a78729031600da00dc023011d005e26f807501bd00460308dc8801b03cc00b820520ce005c008801b001a0284013800b003a470428c8c2923f60bac0478ed31be6058c7ae401d80360034175801b004e002c00b801d011e3c3400b801b0016023c00a8029031a4ae429d80248053006c00b8011108d009e006801b05da005c0008029064602147ac401da0ce006c00682eb1eb603cc00d808f002f004400d8016802316ac008800d1cf1004600d8001012600740478205004e006c00e80150aaa000400684f901960042013c01b001a0b9c19180291eb100460c6806b007e0044022401b801a190c83380c4801b00342d4800d002e16ac006c4f900a6215c017800d0b5e0152006c053003626d4842802f19ca4934013818d0482003c5288025071a257c8d787290f3e168c0068aa080ab258c0f9405399ca421402985530aae06346d0802680a700bc32885af0a5e33941bc800f00360154833908523f604cc5b485a30002081402e83610252113401280a100761c0465d819d1916126409e874900f2014c4944079804a08145af818d0ae631bc3c786d702da14ec2b28f70804f04cc02e86510036113449482f9004e01e202ac02f0ca245ec4b185af06a5014e40e8839118a21b2017c02f210a04e4099801b00a6409c1bb8361010224a4000818d002a023c8a28083006d014e0179067210a006c17780a1011e08148fd808b006d00be8139085089a00bc8ee8053079a0482029c01b20ce0272017c30301024214099802f00aa0124027402f8606194400d844d01aa03a418b81c70396478c7cc8499196e0de4017805317310156842813310ea015475a809f17be017a04fc01b20ce03648ba809d996e023c1028130813312140564095804a484c02d409180a2032a03ac04900e9022e0348df28113007c047408581e6023a041c01f007e01bc02285f10f2101fe1cf80e280ef0ed407140718776038a036c3bf01c501a603b80e280c7129c0714061893e038a02fc4b50a51015625a908c8027134c009405189de004a026c45500250126332801280870004475404189be27aa017c4f70289009e0898ae0803f002c037889125620054022802d003e004c0138025061a13d404d818d005e) (ReplayFast.packedGroup 4 0x40018a890056007c01089bd00b2002c00a80690141000e006801d003e00840028015014201a40018009135e2a0c00392328013007c0018021003a001400a80a100d200ac00589b70aaa18ec00785730cce0c340049152801f0084560878680173504003c6f9000d000e006801d000a007c0018a8300163a6c18280168017003400a80a1150600ac0318c6f12e606342e9804a80070084186863b0042454c3ee872f0016001400a80a10c52424c19985cd03aa000c0c64009801a007431d85550fae1e2c2c4807f0b1608540338005002a0284010875f001207540e881d303e2004a005c63b00420c3408e40058002003c002802700150016006800f0042007400f802d061e4a8431e87d50fae1e243b0878b145a2a0c01580f5031a198c0088025006a001453a4011801a2a0c0088036805b003451b802b147e00246378a3500620632007c00d003e003c06f802d0042011c950805d136d00b64d3802d147d003e01d8963001a199c00e801f0332003c74d84e7032628da01dc00d003a007c4b1819911e2003c00e801f0012014c81e4021803a008401180408043007c0228021000200fa010c00d0aaa010c026802b009e00ec2ea80550af61e1c3bd856f040a18ec2c4902d0b160e7401e820f002a02840318f690a2e0082027c001009d))) (q (ReplayFast.packedGroup 3 0x1c51e8015024a1c0403d400b801200949d58587000a000c0108023154e001c51e8015014201a470a88ab011a3f147de80771f8500260118008800f085c00340098042161c0018001154e18ec0048015147a00e4003c30f000d00260018001154e008402b875e800b000c00493ab000a0092004c00d0006008c5538a8100120054050801d00c500260108003147a0c3c00f8aa10072001e95087190fae180439b4005801a008c00d8a80800700342b78001003e00740018a89155a00ac0028007002a028403180090eca1e34408802914f50026006800100a22a22003c0030002291400f8aad004e016a002c00d003a) (q (ReplayFast.packedGroup 2 0x944b6896312ad001600189608003003400e800312b2007c00c8961005625b44ab896301be0004006800312b200bc49d4001801a000c4ac801d004a018406f800112ce008c4af802b0092152c27f87730066255a001c0050006008c00f8aa0800b0074010800b052a002401293ab000a000c0118aa7136a) (ReplayFast.packedGroup 0 0x3e00140068001003a000c4ac80610032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34679 : (runProg 6 (evenMask 217) (s34679,get4 s34679 0) p34679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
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
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h107 h108 h116 h118 h119 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u128 := (R u120 (R u119 (R u116 Z2909 116) 119) 120)
  have u104 := (R u120 (R u119 (R u116 Z2910 116) 119) 120)
  have u88 := (R u120 (R u119 (R u116 Z2911 116) 119) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s34679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4046,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z909,Z5269,Z909,Z909⟩,⟨Z1928,Z5968,Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z6811,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z178,Z4348,Z178,Z178⟩,⟨(R u7 Z1141 7),(R (R Z5376 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,Z6182,Z2187,Z2187⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),(R Z7031 u108 108),(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4791 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1541 126),Z5501,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2409,Z6368,Z2409,Z2409⟩,⟨Z3517,Z7336,Z3517,Z3517⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5146 u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1750,Z5704,Z1750,Z1750⟩,⟨Z2596,(R Z6560 u28 28),Z2596,Z2596⟩,⟨Z3762,(R Z7589 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4206,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,Z5301,Z942,Z942⟩,⟨(R u7 Z1984 7),Z6000,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z6845 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z247,Z4486,Z247,Z247⟩,⟨Z1235,(R (R Z5403 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2254,(R Z6234 u80 80),Z2254,Z2254⟩,⟨Z3351,(R Z7097 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z428 65),Z4842,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1600 u93 93),Z5606,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2441,Z6414,Z2441,Z2441⟩,⟨Z3593,(R Z7427 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z5181 u84 84),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R Z1787 u43 43),Z5739,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2695 116),Z6618,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3805,(R (R Z7648 u28 28) u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4274 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1032 29),(R (R Z5323 u26 26) u90 90),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z2054 u56 56),Z6052,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3045 121),Z6888,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4587,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1374,Z5441,Z1374,Z1374⟩,⟨(R Z2316 u61 61),(R Z6276 u104 104),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3390,(R Z7167 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z515 u43 43),(R Z5062 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5637,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R Z2477 u64 64),Z6464,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3649,(R Z7491 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z725 7),Z5210,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1829,Z5778,Z1829,Z1829⟩,⟨(R Z2744 u61 61),Z6724,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3868,(R (R Z7713 u88 88) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4300 u26 26) u90 90),Z88,Z88⟩,⟨Z1089,(R (R Z5356 u26 26) u90 90),Z1089,Z1089⟩,⟨Z2140,(R Z6128 u88 88),Z2140,Z2140⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6949 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4755 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1430,Z5462,Z1430,Z1430⟩,⟨(R u62 Z2356 62),(R Z6328 u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3469,(R Z7240 u88 88),Z3469,Z3469⟩⟩,⟨⟨Z553,(R (R (R Z5083 u26 26) u84 84) u90 90),Z553,Z553⟩,⟨Z1712,Z5665,Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R (R Z6514 u88 88) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,(R Z7534 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z814 1),Z5246,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,Z5846,Z1897,Z1897⟩,⟨(R u120 (R u119 Z2856 119) 120),Z6761,(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩,⟨(R Z3978 u84 84),(R Z7777 u104 104),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5275,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1945,Z5976,Z1945,Z1945⟩,⟨(R u121 Z2951 121),Z6822,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z190 u84 84),Z4366,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1169 71),(R (R Z5381 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2230 107),(R Z6192 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3260 u128 128),(R Z7043 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z387,(R (R Z4795 u26 26) u90 90),Z387,Z387⟩,⟨(R u29 Z1554 29),Z5587,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2426 u43 43),Z6376,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3534,(R Z7365 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R Z621 u14 14),(R Z5152 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1755,Z5711,Z1755,Z1755⟩,⟨(R (R Z2634 u52 52) u55 55),Z6580,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3776,(R (R Z7593 u28 28) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4228,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z5306,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),Z6008,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6856,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z271 u14 14),Z4506,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u121 Z1276 121),(R (R Z5408 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,Z6242,Z2258,Z2258⟩,⟨Z3357,(R Z7120 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z440,Z4861,Z440,Z440⟩,⟨Z1604,Z5611,Z1604,Z1604⟩,⟨Z2451,Z6422,Z2451,Z2451⟩,⟨Z3615,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z5195 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u107 Z1793 107),Z5748,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6638 u108 108),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3830,(R Z7663 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4283 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1062,(R (R Z5341 u26 26) u90 90),Z1062,Z1062⟩,⟨(R u57 Z2089 57),Z6078,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6892,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4647,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1379,Z5446,Z1379,Z1379⟩,⟨Z2332,(R Z6294 u80 80),Z2332,Z2332⟩,⟨Z3422,(R (R Z7191 u80 80) u88 88),Z3422,Z3422⟩⟩,⟨⟨Z525,(R Z5067 u84 84),Z525,Z525⟩,⟨(R u1 Z1672 1),Z5645,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6476 u104 104),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3663,(R Z7502 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z748 71),Z5218,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1839 u52 52),Z5788,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u119 Z2761 119),Z6741,(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨Z3876,(R (R Z7736 u28 28) u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4310 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,(R (R Z5361 u26 26) u90 90),Z1107,Z1107⟩,⟨Z2149,Z6136,Z2149,Z2149⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6965,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4773,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1443 u90 90),Z5467,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u126 Z2377 126),(R (R Z6336 u80 80) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3475,(R Z7260 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z561,(R Z5089 u84 84),Z561,Z561⟩,⟨Z1724,Z5681,Z1724,Z1724⟩,⟨(R u121 Z2550 121),(R Z6524 u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3725,(R Z7542 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z845 65),Z5251,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1903,Z5856,Z1903,Z1903⟩,⟨(R u120 (R u119 Z2860 119) 120),(R (R Z6783 u28 28) u80 80),(R u120 (R u119 Z2860 119) 120),(R u120 (R u119 Z2860 119) 120)⟩,⟨Z3997,(R Z7788 u104 104),Z3997,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4150 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,Z5290,Z921,Z921⟩,⟨Z1968,Z5984,Z1968,Z1968⟩,⟨(R u121 Z2955 121),(R Z6832 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4432,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5393 u26 26) u90 90),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u107 Z2235 107),Z6210,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3321,(R (R Z7071 u80 80) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z402 1),Z4812,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u29 Z1564 29),Z5596,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2430,(R Z6386 u108 108),Z2430,Z2430⟩,⟨Z3548,(R Z7404 u80 80),Z3548,Z3548⟩⟩,⟨⟨Z638,(R Z5165 u84 84),Z638,Z638⟩,⟨Z1759,Z5725,Z1759,Z1759⟩,⟨(R u116 Z2643 116),Z6590,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3783,(R Z7608 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4240,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,(R (R Z5314 u26 26) u90 90),Z971,Z971⟩,⟨(R u71 Z2021 71),(R Z6016 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6864 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z288 78),Z4532,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1358,(R (R Z5414 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2262,(R Z6252 u88 88),Z2262,Z2262⟩,⟨Z3375,(R Z7134 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z467 78),Z4884,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5616,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2458,(R Z6430 u104 104),Z2458,Z2458⟩,⟨Z3620,(R Z7458 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5200 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1814,Z5762,Z1814,Z1814⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6658 u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3858,(R (R (R Z7693 u28 28) u88 88) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4287 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u93 93),(R (R Z5346 u26 26) u90 90),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2117 121),Z6104,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6896 u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4666,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1388,Z5450,Z1388,Z1388⟩,⟨Z2342,(R Z6304 u80 80),Z2342,Z2342⟩,⟨Z3428,(R Z7199 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1694 65),Z5652,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R (R Z6494 u28 28) u88 88),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128)⟩,⟨Z3675,(R Z7513 u88 88),Z3675,Z3675⟩⟩,⟨⟨Z764,Z5236,Z764,Z764⟩,⟨(R u116 Z1854 116),Z5822,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2781 62),Z6748,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3880,(R (R Z7743 u28 28) u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5366 u26 26) u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2159,(R Z6154 u108 108),Z2159,Z2159⟩,⟨(R u126 Z3206 126),(R Z6978 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4778,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u29 Z1458 29),Z5486,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u126 Z2386 126),Z6352,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,(R (R Z7283 u104 104) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z574,(R Z5119 u84 84),Z574,Z574⟩,⟨Z1732,Z5688,Z1732,Z1732⟩,⟨Z2566,(R Z6542 u28 28),Z2566,Z2566⟩,⟨Z3735,(R (R Z7557 u104 104) u108 108),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z853 65),Z5257,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z5874,Z1919,Z1919⟩,⟨(R u119 Z2868 119),(R Z6790 u80 80),(R u119 Z2868 119),(R u119 Z2868 119)⟩,⟨Z4006,(R Z7804 u108 108),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4184 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z5294,Z935,Z935⟩,⟨(R Z1975 u118 118),(R Z5992 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2959 121),(R Z6840 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4467,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u56 56),(R (R Z5398 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6218 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3333,(R Z7079 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),Z4832,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1586,Z5601,Z1586,Z1586⟩,⟨(R u107 Z2434 107),(R Z6406 u88 88),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3575,(R (R Z7418 u80 80) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u78 Z686 78),(R Z5173 u84 84),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1763,Z5731,Z1763,Z1763⟩,⟨(R u116 Z2649 116),(R Z6610 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3789,(R (R Z7633 u28 28) u88 88),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4264 u26 26) u90 90),Z35,Z35⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5319 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2041,Z6032,Z2041,Z2041⟩,⟨(R u57 Z3022 57),Z6884,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z293 78),Z4570,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1369,Z5433,Z1369,Z1369⟩,⟨Z2304,Z6264,Z2304,Z2304⟩,⟨Z3384,(R Z7154 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z484 78),Z4900,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5632,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2467,Z6440,Z2467,Z2467⟩,⟨Z3642,(R (R Z7470 u80 80) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5204 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,Z5772,Z1822,Z1822⟩,⟨Z2738,(R Z6678 u104 104),Z2738,Z2738⟩,⟨Z3862,(R Z7705 u88 88),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4294 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R Z5351 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6114,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6911,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4719,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,Z5456,Z1392,Z1392⟩,⟨Z2347,(R Z6314 u80 80),Z2347,Z2347⟩,⟨Z3439,(R Z7217 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z547,(R (R (R Z5078 u26 26) u84 84) u90 90),Z547,Z547⟩,⟨(R u65 Z1701 65),Z5657,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R Z6506 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3691,(R Z7522 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z780 u14 14),Z5241,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1879,Z5839,Z1879,Z1879⟩,⟨(R u120 (R u119 Z2852 119) 120),(R Z6754 u28 28),(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩,⟨Z3884,(R (R Z7754 u28 28) u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z162,Z4332,Z162,Z162⟩,⟨Z1129,(R (R Z5371 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2180,Z6172,Z2180,Z2180⟩,⟨Z3230,(R (R Z6997 u28 28) u108 108),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4786 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5492,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6360 u88 88),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3509,(R Z7322 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z593 u80 80),(R Z5137 u84 84),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1743,Z5694,Z1743,Z1743⟩,⟨Z2585,(R (R Z6550 u28 28) u104 104),Z2585,Z2585⟩,⟨Z3756,(R (R Z7578 u28 28) u88 88),Z3756,Z3756⟩⟩,⟨⟨Z864,Z5262,Z864,Z864⟩,⟨Z1923,Z5960,Z1923,Z1923⟩,⟨(R u57 Z2939 57),(R Z6801 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4024,(R (R Z7843 u104 104) u108 108),Z4024,Z4024⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4047,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5270,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1930,(R Z5970 u80 80),Z1930,Z1930⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6813 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z185,Z4356,Z185,Z185⟩,⟨(R u7 Z1143 7),(R (R Z5377 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2188 u108 108),Z6184,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u119 Z3254 119),Z7037,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4792 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5502,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2411,Z6370,Z2411,Z2411⟩,⟨Z3519,Z7337,Z3519,Z3519⟩⟩,⟨⟨Z599,(R Z5149 u84 84),Z599,Z599⟩,⟨Z1751,Z5707,Z1751,Z1751⟩,⟨(R u116 Z2602 116),Z6572,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3763,(R Z7590 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4212,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z943,Z5302,Z943,Z943⟩,⟨(R u7 Z1986 7),Z6002,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),Z6849,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4488,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5404 u26 26) u90 90),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2255,(R Z6236 u80 80),Z2255,Z2255⟩,⟨Z3352,(R Z7102 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),Z4847,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1601 u93 93),Z5607,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2443,Z6416,Z2443,Z2443⟩,⟨Z3594,(R (R Z7436 u80 80) u88 88),Z3594,Z3594⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5188 u84 84),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1788,Z5741,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6632,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3806,(R Z7656 u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4275 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R Z5325 u26 26) u90 90),Z1046,Z1046⟩,⟨(R Z2055 u56 56),Z6056,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6889,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4624,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1375,Z5442,Z1375,Z1375⟩,⟨(R Z2318 u61 61),(R Z6278 u108 108),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3412,Z7175,Z3412,Z3412⟩⟩,⟨⟨(R Z518 u43 43),(R Z5063 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1659,Z5639,Z1659,Z1659⟩,⟨(R Z2478 u64 64),Z6468,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3651,Z7494,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z742 71),Z5211,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,Z5782,Z1831,Z1831⟩,⟨(R (R Z2745 u55 55) u61 61),Z6735,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,⟨Z3873,(R (R Z7714 u88 88) u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4306 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5357 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2141,(R Z6130 u28 28),Z2141,Z2141⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6950,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4768 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1439,Z5463,Z1439,Z1439⟩,⟨(R u62 Z2360 62),(R (R Z6330 u80 80) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3470,(R Z7241 u88 88),Z3470,Z3470⟩⟩,⟨⟨Z555,(R (R (R Z5084 u26 26) u84 84) u90 90),Z555,Z555⟩,⟨Z1714,Z5666,Z1714,Z1714⟩,⟨(R u121 Z2542 121),(R (R Z6516 u88 88) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,(R Z7535 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z823 1),Z5247,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,Z5848,Z1899,Z1899⟩,⟨(R u120 (R u119 Z2857 119) 120),(R Z6764 u80 80),(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩,⟨(R (R Z3986 u26 26) u90 90),(R Z7778 u108 108),(R (R Z3986 u26 26) u90 90),(R (R Z3986 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4130 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u90 90),Z5276,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1949,Z5978,Z1949,Z1949⟩,⟨(R u121 Z2952 121),(R Z6825 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z191 u84 84),Z4421,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5390 u26 26) u90 90),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u107 Z2232 107),Z6200,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3317,(R Z7048 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4797 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u29 Z1555 29),Z5588,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2427 u43 43),Z6378,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3545,(R Z7378 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u78 Z626 78),(R Z5153 u84 84),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1756,Z5713,Z1756,Z1756⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6584 u104 104),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3778,(R Z7594 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4231,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),Z5308,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),(R Z6010 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6858 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z273 u14 14),Z4510,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u121 Z1277 121),(R (R Z5410 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,Z6244,Z2259,Z2259⟩,⟨Z3359,(R (R Z7123 u88 88) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4863,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1605 u93 93),Z5612,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2454,Z6424,Z2454,Z2454⟩,⟨Z3616,(R (R Z7450 u28 28) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z5196 u26 26) u90 90),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u107 Z1799 107),Z5749,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6644,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3833,Z7664,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4284 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u93 93),(R (R Z5342 u26 26) u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2100 57),Z6080,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3057 121),Z6893,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4652,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1381,Z5447,Z1381,Z1381⟩,⟨Z2334,(R Z6298 u80 80),Z2334,Z2334⟩,⟨Z3424,(R (R Z7192 u28 28) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u107 Z526 107),(R Z5069 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u1 Z1674 1),Z5646,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z6478 u108 108),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3665,Z7503,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z749 71),Z5220,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1844 u52 52),Z5817,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2770 u118 118),(R Z6743 u104 104),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3877,(R (R Z7737 u28 28) u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4311 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R Z5362 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2151,Z6148,Z2151,Z2151⟩,⟨(R u126 Z3198 126),(R Z6972 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4774,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5468,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 Z2380 126),(R Z6338 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,(R Z7268 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z564,(R Z5090 u84 84),Z564,Z564⟩,⟨Z1726,Z5683,Z1726,Z1726⟩,⟨(R u121 Z2551 121),(R Z6534 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3729,Z7543,Z3729,Z3729⟩⟩,⟨⟨(R u65 Z847 65),Z5252,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,Z5858,Z1905,Z1905⟩,⟨(R u119 Z2862 119),(R Z6786 u80 80),(R u119 Z2862 119),(R u119 Z2862 119)⟩,⟨Z3998,(R Z7791 u108 108),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4162 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z922,Z5291,Z922,Z922⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5986 u88 88),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2956 121),(R (R Z6834 u88 88) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4444,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1184,(R (R Z5395 u26 26) u90 90),Z1184,Z1184⟩,⟨(R (R u107 Z2236 107) u108 108),Z6212,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3322,(R (R Z7072 u28 28) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z405 1),Z4826,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u29 Z1566 29),Z5597,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2431,Z6390,Z2431,Z2431⟩,⟨Z3550,(R (R Z7407 u80 80) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R Z651 u93 93),(R Z5168 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1760,Z5726,Z1760,Z1760⟩,⟨(R u119 (R u116 Z2645 116) 119),Z6592,(R u119 (R u116 Z2645 116) 119),(R u119 (R u116 Z2645 116) 119)⟩,⟨Z3784,(R Z7613 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4254 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R (R Z5315 u26 26) u90 90),Z973,Z973⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6018,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z3018,(R Z6865 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z289,Z4539,Z289,Z289⟩,⟨(R Z1363 u28 28),(R (R Z5417 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2264 u43 43),(R Z6254 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3376,(R Z7140 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z473 78),Z4887,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5625,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2459,(R Z6432 u104 104),Z2459,Z2459⟩,⟨Z3633,(R Z7461 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5201 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,Z5766,Z1818,Z1818⟩,⟨Z2719,(R Z6660 u108 108),Z2719,Z2719⟩,⟨Z3859,(R (R Z7694 u28 28) u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4288 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1075 u93 93),(R (R Z5347 u26 26) u90 90),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2119 121),Z6108,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z6897 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z319 71),Z4670,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1389,Z5452,Z1389,Z1389⟩,⟨Z2344,(R (R Z6306 u80 80) u88 88),Z2344,Z2344⟩,⟨Z3430,(R Z7205 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1695 65),Z5653,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z6498 u88 88),Z2507,Z2507⟩,⟨Z3677,(R Z7515 u88 88),Z3677,Z3677⟩⟩,⟨⟨Z775,Z5237,Z775,Z775⟩,⟨(R u116 Z1860 116),Z5830,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2789 62),(R Z6749 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3881,(R (R Z7744 u28 28) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z141,Z4322,Z141,Z141⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5367 u26 26) u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2161,(R Z6156 u108 108),Z2161,Z2161⟩,⟨(R u126 Z3209 126),(R Z6983 u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4782,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u29 Z1459 29),Z5487,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u126 Z2388 126),Z6354,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,(R Z7294 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z575,(R Z5120 u84 84),Z575,Z575⟩,⟨Z1734,Z5689,Z1734,Z1734⟩,⟨(R Z2581 u52 52),(R Z6544 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3737,(R Z7568 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z854 65),Z5258,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1920,Z5954,Z1920,Z1920⟩,⟨(R u119 Z2869 119),(R Z6796 u28 28),(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z4010,(R (R Z7808 u104 104) u108 108),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4191 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,Z5296,Z938,Z938⟩,⟨(R (R Z1976 u104 104) u118 118),Z5994,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2960 121),(R Z6841 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4469,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1206 u56 56),(R (R Z5399 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6220 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3337,(R Z7085 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z422 65),Z4834,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1588,Z5602,Z1588,Z1588⟩,⟨(R u107 Z2438 107),(R Z6408 u88 88),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3579,(R (R Z7419 u80 80) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u78 Z687 78),(R Z5174 u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1764,Z5732,Z1764,Z1764⟩,⟨(R u119 Z2658 119),(R Z6612 u104 104),(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3792,(R Z7634 u88 88),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4266 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5320 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2048,(R Z6042 u80 80),Z2048,Z2048⟩,⟨(R u57 Z3029 57),Z6885,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z296,Z4575,Z296,Z296⟩,⟨Z1370,Z5435,Z1370,Z1370⟩,⟨Z2306,Z6268,Z2306,Z2306⟩,⟨Z3385,(R Z7158 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5633,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2469,(R Z6452 u88 88),Z2469,Z2469⟩,⟨Z3644,(R (R (R Z7479 u80 80) u104 104) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5206 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1823,Z5773,Z1823,Z1823⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z6680 u104 104),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3863,(R (R Z7707 u88 88) u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4295 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1080,(R (R Z5352 u26 26) u90 90),Z1080,Z1080⟩,⟨(R u121 Z2126 121),Z6118,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6920,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4730,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,Z5457,Z1393,Z1393⟩,⟨Z2348,(R Z6316 u80 80),Z2348,Z2348⟩,⟨Z3441,Z7220,Z3441,Z3441⟩⟩,⟨⟨Z548,(R (R (R Z5080 u26 26) u84 84) u90 90),Z548,Z548⟩,⟨(R u65 Z1703 65),Z5659,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),(R Z6508 u88 88),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3692,(R (R Z7526 u28 28) u104 104),Z3692,Z3692⟩⟩,⟨⟨(R Z782 u14 14),Z5242,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1885,Z5841,Z1885,Z1885⟩,⟨(R u120 (R u119 Z2853 119) 120),Z6757,(R u120 (R u119 Z2853 119) 120),(R u120 (R u119 Z2853 119) 120)⟩,⟨Z3885,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z163,Z4340,Z163,Z163⟩,⟨(R u7 Z1132 7),(R (R Z5372 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u108 108),(R Z6174 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z7003,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4787 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5493,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6362 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3510,(R Z7332 u88 88),Z3510,Z3510⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5138 u84 84),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1744,Z5697,Z1744,Z1744⟩,⟨(R Z2586 u52 52),(R (R Z6554 u28 28) u108 108),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3757,(R Z7581 u88 88),Z3757,Z3757⟩⟩,⟨⟨Z877,Z5264,Z877,Z877⟩,⟨Z1924,Z5962,Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R Z6802 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4123 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5271,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,(R Z5972 u80 80),Z1931,Z1931⟩,⟨(R u121 Z2949 121),(R Z6814 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z188 u84 84),Z4362,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5378 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2226 107),Z6188,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u119 Z3255 119),Z7040,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4793 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5505,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2415,Z6372,Z2415,Z2415⟩,⟨Z3521,(R (R Z7343 u28 28) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u29 Z615 29),(R Z5150 u84 84),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1752,Z5709,Z1752,Z1752⟩,⟨(R Z2611 u118 118),Z6576,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3764,(R Z7591 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4216,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,Z5303,Z958,Z958⟩,⟨(R u7 Z1990 7),Z6004,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2965,(R Z6851 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z269 u14 14),Z4494,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R (R Z5406 u26 26) u90 90),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2256,Z6238,Z2256,Z2256⟩,⟨Z3353,(R Z7103 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),Z4848,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1602 u93 93),Z5609,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u107 Z2444 107),Z6418,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3613,(R (R Z7437 u80 80) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5192 u84 84),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R Z1790 u43 43),Z5742,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6634 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3808,Z7660,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4276 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1053,(R (R Z5326 u26 26) u90 90),Z1053,Z1053⟩,⟨(R Z2056 u56 56),(R Z6062 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3048 121),(R Z6890 u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4628,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1376,Z5443,Z1376,Z1376⟩,⟨(R Z2319 u61 61),(R Z6280 u108 108),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3413,Z7176,Z3413,Z3413⟩⟩,⟨⟨(R Z519 u43 43),(R Z5065 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1663 1),Z5642,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2479 u64 64),Z6470,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3656,(R Z7496 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z745 71),Z5215,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1833,Z5784,Z1833,Z1833⟩,⟨(R u119 Z2757 119),(R Z6737 u88 88),(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨Z3874,(R (R (R Z7723 u88 88) u104 104) u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4307 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5358 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2145,(R Z6132 u28 28),Z2145,Z2145⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6955 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4771,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5465,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 Z2362 62),(R (R Z6332 u80 80) u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3471,(R (R Z7253 u28 28) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z557,(R (R (R Z5086 u26 26) u84 84) u90 90),Z557,Z557⟩,⟨Z1720,Z5670,Z1720,Z1720⟩,⟨(R u121 Z2547 121),(R (R Z6518 u88 88) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,Z7539,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z840 65),Z5248,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1900,Z5849,Z1900,Z1900⟩,⟨(R u120 (R u119 Z2858 119) 120),Z6767,(R u120 (R u119 Z2858 119) 120),(R u120 (R u119 Z2858 119) 120)⟩,⟨(R (R Z3988 u26 26) u90 90),(R Z7782 u104 104),(R (R Z3988 u26 26) u90 90),(R (R Z3988 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4142 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5285,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1950,Z5980,Z1950,Z1950⟩,⟨(R u121 Z2953 121),(R (R Z6829 u28 28) u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z192 u84 84),Z4422,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1172 71),(R (R Z5391 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2233 107),Z6202,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3318,Z7050,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4798 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u29 Z1557 29),Z5590,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u107 Z2428 107),Z6380,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3546,(R (R Z7401 u28 28) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u78 Z629 78),(R Z5155 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1757,Z5715,Z1757,Z1757⟩,⟨(R Z2637 u52 52),(R Z6586 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3780,Z7597,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4232,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),Z5309,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),(R Z6012 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6859 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z284 78),Z4524,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5411 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2260,Z6248,Z2260,Z2260⟩,⟨Z3372,(R (R Z7132 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z462 u14 14),Z4866,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1606,Z5613,Z1606,Z1606⟩,⟨Z2455,Z6426,Z2455,Z2455⟩,⟨Z3618,(R (R Z7456 u80 80) u104 104),Z3618,Z3618⟩⟩,⟨⟨Z705,(R (R Z5197 u26 26) u90 90),Z705,Z705⟩,⟨(R u107 Z1805 107),Z5752,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2706 116),(R Z6654 u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3835,(R Z7669 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4285 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,(R (R Z5344 u26 26) u90 90),Z1072,Z1072⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6086 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6894,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4654,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1384,Z5448,Z1384,Z1384⟩,⟨Z2336,(R Z6300 u80 80),Z2336,Z2336⟩,⟨Z3425,(R Z7195 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u107 Z529 107),(R Z5071 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u65 Z1689 65),Z5648,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6480 u108 108),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3670,(R Z7508 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z751 71),Z5221,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 Z1847 116),Z5818,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2777 62),(R Z6744 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3878,(R Z7738 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4312 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1110,(R (R Z5363 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2154,(R Z6150 u104 104),Z2154,Z2154⟩,⟨(R u126 Z3199 126),Z6973,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4776,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1445 u84 84),Z5471,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u126 Z2382 126),(R Z6340 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3498,(R Z7273 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z569 u28 28),(R Z5101 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1727,Z5685,Z1727,Z1727⟩,⟨Z2556,(R Z6536 u28 28),Z2556,Z2556⟩,⟨Z3732,(R Z7547 u104 104),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z849 65),Z5254,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,Z5864,Z1911,Z1911⟩,⟨(R u119 Z2865 119),(R (R Z6788 u80 80) u104 104),(R u119 Z2865 119),(R u119 Z2865 119)⟩,⟨Z4002,(R Z7798 u104 104),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4166 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,Z5292,Z924,Z924⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5988 u88 88),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2957 121),(R (R Z6835 u88 88) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4462,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,(R (R Z5396 u26 26) u90 90),Z1193,Z1193⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6214 u104 104),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3326,(R Z7075 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),Z4828,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1584,Z5598,Z1584,Z1584⟩,⟨(R u107 Z2432 107),Z6392,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3572,(R (R Z7413 u28 28) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u78 Z683 78),(R Z5170 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1761,Z5728,Z1761,Z1761⟩,⟨(R u119 (R u116 Z2646 116) 119),Z6604,(R u119 (R u116 Z2646 116) 119),(R u119 (R u116 Z2646 116) 119)⟩,⟨Z3786,(R Z7614 u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4255 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,(R (R Z5316 u26 26) u90 90),Z976,Z976⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6020,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u57 Z3019 57),(R (R Z6874 u104 104) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z290 78),Z4540,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1364 u28 28),Z5431,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,(R Z6256 u28 28),Z2295,Z2295⟩,⟨Z3380,(R Z7147 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z477 78),Z4893,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5630,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z6434 u108 108),Z2461,Z2461⟩,⟨Z3635,(R (R Z7463 u80 80) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5202 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,Z5767,Z1819,Z1819⟩,⟨Z2726,Z6664,Z2726,Z2726⟩,⟨Z3860,(R (R Z7700 u88 88) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4291 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R (R Z5348 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6110 u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6898,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4679,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1390,Z5453,Z1390,Z1390⟩,⟨Z2345,(R (R Z6308 u80 80) u88 88),Z2345,Z2345⟩,⟨Z3434,Z7207,Z3434,Z3434⟩⟩,⟨⟨Z540,(R (R (R Z5076 u26 26) u84 84) u90 90),Z540,Z540⟩,⟨(R u65 Z1698 65),Z5655,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),(R Z6500 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,(R (R Z7517 u88 88) u104 104),Z3689,Z3689⟩⟩,⟨⟨Z777,Z5239,Z777,Z777⟩,⟨(R (R Z1866 u104 104) u108 108),Z5837,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u62 Z2790 62),Z6751,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3882,(R (R Z7749 u28 28) u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z160,Z4328,Z160,Z160⟩,⟨(R Z1127 u118 118),(R (R Z5368 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2162,Z6158,Z2162,Z2162⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z6988 u88 88) u108 108),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4783,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u29 Z1461 29),Z5488,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6356,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3505,(R Z7295 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z580,(R Z5126 u84 84),Z580,Z580⟩,⟨Z1735,Z5691,Z1735,Z1735⟩,⟨(R Z2582 u52 52),(R Z6546 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3739,Z7570,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z856 65),Z5260,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1921,Z5956,Z1921,Z1921⟩,⟨(R u119 Z2877 119),Z6798,(R u119 Z2877 119),(R u119 Z2877 119)⟩,⟨Z4018,(R (R Z7823 u104 104) u108 108),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4192 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z5297,Z940,Z940⟩,⟨Z1977,Z5996,Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4474,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u56 56),(R (R Z5401 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2241 107),Z6222,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3339,Z7087,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),Z4837,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1589,Z5603,Z1589,Z1589⟩,⟨(R u107 Z2439 107),(R Z6410 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3589,(R (R Z7424 u28 28) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z695 78),(R Z5176 u84 84),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1765,Z5734,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6614 u108 108),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3801,(R (R Z7639 u88 88) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4271 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5321 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2052,(R Z6044 u80 80),Z2052,Z2052⟩,⟨(R u57 Z3031 57),(R Z6886 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4582,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1372,Z5437,Z1372,Z1372⟩,⟨Z2310,Z6270,Z2310,Z2310⟩,⟨Z3386,(R (R Z7163 u104 104) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z493,(R Z5060 u84 84),Z493,Z493⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5634,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2472,(R Z6454 u28 28),Z2472,Z2472⟩,⟨Z3645,(R (R Z7483 u80 80) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5207 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,Z5775,Z1825,Z1825⟩,⟨(R (R Z2741 u55 55) u61 61),(R Z6690 u108 108),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3864,(R (R Z7708 u88 88) u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4296 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R (R Z5353 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z6120,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3106 116),Z6926,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4751 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1426,Z5458,Z1426,Z1426⟩,⟨(R u62 Z2351 62),(R Z6318 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3445,(R Z7223 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z550,(R (R (R Z5081 u26 26) u84 84) u90 90),Z550,Z550⟩,⟨(R u65 Z1704 65),Z5662,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R Z6510 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,(R (R Z7527 u28 28) u108 108),Z3696,Z3696⟩⟩,⟨⟨Z783,Z5243,Z783,Z783⟩,⟨Z1894,Z5842,Z1894,Z1894⟩,⟨(R u120 (R u119 Z2854 119) 120),(R Z6759 u104 104),(R u120 (R u119 Z2854 119) 120),(R u120 (R u119 Z2854 119) 120)⟩,⟨Z3886,(R (R Z7763 u28 28) u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z164,Z4342,Z164,Z164⟩,⟨(R u7 Z1135 7),(R (R Z5374 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2185 u108 108),(R Z6176 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z7012 u108 108),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4788 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5494,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2401,(R Z6364 u28 28),Z2401,Z2401⟩,⟨Z3512,(R Z7333 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5141 u84 84),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1746,Z5698,Z1746,Z1746⟩,⟨(R u116 Z2589 116),(R (R Z6556 u28 28) u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3759,(R (R Z7584 u88 88) u108 108),Z3759,Z3759⟩⟩,⟨⟨Z887,Z5266,Z887,Z887⟩,⟨Z1925,Z5964,Z1925,Z1925⟩,⟨(R u57 Z2941 57),(R Z6808 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),Z5273,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,Z5974,Z1937,Z1937⟩,⟨(R u121 Z2950 121),Z6821,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z189,Z4364,Z189,Z189⟩,⟨(R u71 Z1167 71),(R (R Z5380 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2228 107),(R Z6190 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u119 Z3257 119),(R Z7042 u88 88),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R (R (R Z386 u80 80) u88 88) u104 104),(R (R Z4794 u26 26) u90 90),(R (R (R Z386 u80 80) u88 88) u104 104),(R (R (R Z386 u80 80) u88 88) u104 104)⟩,⟨Z1553,Z5508,Z1553,Z1553⟩,⟨(R Z2423 u43 43),Z6374,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3528,(R (R Z7358 u28 28) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u29 Z618 29),(R Z5151 u84 84),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1753,Z5710,Z1753,Z1753⟩,⟨Z2613,Z6578,Z2613,Z2613⟩,⟨Z3775,(R (R Z7592 u28 28) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4224,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),Z5305,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z6006,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6852 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z270,Z4498,Z270,Z270⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5407 u26 26) u90 90),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2257,Z6240,Z2257,Z2257⟩,⟨Z3355,Z7110,Z3355,Z3355⟩⟩,⟨⟨Z436,Z4853,Z436,Z436⟩,⟨(R Z1603 u93 93),Z5610,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u107 Z2446 107),Z6420,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3614,(R (R Z7444 u28 28) u80 80),Z3614,Z3614⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R Z5193 u26 26) u90 90),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R Z1791 u43 43),Z5746,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2700 116),(R Z6636 u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3823,(R Z7662 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4282 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R (R Z5340 u26 26) u90 90),Z1056,Z1056⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R u121 Z3055 121),(R Z6891 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4635,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1377,Z5444,Z1377,Z1377⟩,⟨(R Z2320 u61 61),Z6284,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3415,(R Z7189 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u107 Z523 107),(R Z5066 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u1 Z1666 1),Z5643,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2480 u64 64),Z6472,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3661,(R Z7497 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z746 71),Z5216,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,Z5785,Z1836,Z1836⟩,⟨(R u119 Z2758 119),(R Z6738 u28 28),(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨Z3875,(R Z7734 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4308 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z5359 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2147,Z6134,Z2147,Z2147⟩,⟨(R u62 Z3191 62),(R Z6961 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4772,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5466,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2365 62),(R (R Z6334 u80 80) u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3472,(R Z7254 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z559,(R (R (R Z5087 u26 26) u84 84) u90 90),Z559,Z559⟩,⟨Z1723,Z5671,Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R Z6522 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,(R Z7541 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z843 65),Z5250,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,Z5852,Z1902,Z1902⟩,⟨(R u120 (R u119 Z2859 119) 120),(R (R Z6782 u80 80) u88 88),(R u120 (R u119 Z2859 119) 120),(R u120 (R u119 Z2859 119) 120)⟩,⟨Z3990,(R (R Z7787 u104 104) u108 108),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4146 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z5288,Z917,Z917⟩,⟨Z1957,Z5982,Z1957,Z1957⟩,⟨(R u121 Z2954 121),(R Z6831 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z194,Z4430,Z194,Z194⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5392 u26 26) u90 90),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u107 Z2234 107),Z6208,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3319,(R Z7063 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),Z4800,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1560,Z5591,Z1560,Z1560⟩,⟨Z2429,(R Z6382 u104 104),Z2429,Z2429⟩,⟨Z3547,(R Z7403 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u78 Z632 78),(R Z5156 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1758,Z5716,Z1758,Z1758⟩,⟨(R u116 Z2642 116),(R Z6588 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3782,Z7605,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4239,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,Z5312,Z969,Z969⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z6014 u108 108),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6863,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z287 78),Z4528,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1341,(R (R Z5413 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2261,(R Z6250 u88 88),Z2261,Z2261⟩,⟨Z3373,(R (R Z7133 u28 28) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R Z463 u14 14) u26 26),Z4867,(R (R Z463 u14 14) u26 26),(R (R Z463 u14 14) u26 26)⟩,⟨Z1614,Z5615,Z1614,Z1614⟩,⟨Z2456,Z6428,Z2456,Z2456⟩,⟨Z3619,(R (R Z7457 u80 80) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5198 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1808 107),Z5761,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6656 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3854,(R (R Z7688 u28 28) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4286 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1073 u93 93),(R (R Z5345 u26 26) u90 90),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2115 121),Z6102,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z6895,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4659,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1385,Z5449,Z1385,Z1385⟩,⟨Z2339,(R Z6302 u80 80),Z2339,Z2339⟩,⟨Z3427,(R (R Z7197 u80 80) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z531,(R Z5072 u84 84),Z531,Z531⟩,⟨(R u65 Z1692 65),Z5649,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),Z6484,(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128)⟩,⟨Z3672,(R (R Z7512 u28 28) u88 88),Z3672,Z3672⟩⟩,⟨⟨(R Z754 u80 80),Z5235,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1848,Z5821,Z1848,Z1848⟩,⟨(R u62 Z2780 62),Z6745,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3879,(R Z7741 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5365 u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2157,(R Z6152 u104 104),Z2157,Z2157⟩,⟨(R u126 Z3205 126),Z6976,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z334,Z4777,Z334,Z334⟩,⟨(R (R Z1446 u84 84) u90 90),Z5472,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6350,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3500,(R Z7274 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z572 u28 28),(R Z5117 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1729,Z5686,Z1729,Z1729⟩,⟨Z2560,(R Z6538 u28 28),Z2560,Z2560⟩,⟨Z3733,(R Z7548 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z851 65),Z5256,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z5871,Z1914,Z1914⟩,⟨(R u119 Z2866 119),(R (R Z6789 u80 80) u108 108),(R u119 Z2866 119),(R u119 Z2866 119)⟩,⟨Z4004,(R Z7799 u108 108),Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4182 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,Z5293,Z926,Z926⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5990 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2958 121),(R Z6839 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4466,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1203,(R (R Z5397 u26 26) u90 90),Z1203,Z1203⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6216 u104 104),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3328,(R (R Z7077 u80 80) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),Z4831,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1585,Z5600,Z1585,Z1585⟩,⟨(R u107 Z2433 107),Z6404,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3574,(R Z7416 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u78 Z684 78),(R Z5172 u84 84),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1762,Z5730,Z1762,Z1762⟩,⟨(R u116 Z2647 116),Z6606,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3787,(R (R Z7623 u104 104) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4263 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,(R (R Z5317 u26 26) u90 90),Z982,Z982⟩,⟨Z2035,Z6030,Z2035,Z2035⟩,⟨(R u57 Z3020 57),(R Z6878 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z291 78),Z4562,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1368,Z5432,Z1368,Z1368⟩,⟨Z2297,Z6260,Z2297,Z2297⟩,⟨Z3382,(R Z7153 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z479 78),Z4897,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1633,Z5631,Z1633,Z1633⟩,⟨Z2463,Z6438,Z2463,Z2463⟩,⟨Z3641,(R (R Z7469 u80 80) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5203 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,Z5769,Z1820,Z1820⟩,⟨Z2729,(R (R Z6674 u104 104) u108 108),Z2729,Z2729⟩,⟨Z3861,(R (R Z7701 u88 88) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4292 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R (R Z5350 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6112 u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6905,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4691,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,Z5454,Z1391,Z1391⟩,⟨Z2346,(R (R Z6310 u28 28) u80 80),Z2346,Z2346⟩,⟨Z3437,(R Z7211 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z546,(R (R (R Z5077 u26 26) u84 84) u90 90),Z546,Z546⟩,⟨(R u65 Z1700 65),Z5656,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),(R Z6502 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,(R (R Z7518 u88 88) u108 108),Z3690,Z3690⟩⟩,⟨⟨(R Z779 u14 14),Z5240,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1871,Z5838,Z1871,Z1871⟩,⟨(R u62 Z2792 62),(R Z6753 u88 88),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3883,(R (R Z7750 u28 28) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z161,Z4330,Z161,Z161⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5369 u26 26) u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2171,Z6160,Z2171,Z2171⟩,⟨Z3211,(R Z6992 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4784 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u29 Z1464 29),Z5489,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u126 Z2391 126),(R Z6358 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3506,Z7320,Z3506,Z3506⟩⟩,⟨⟨Z586,(R Z5136 u84 84),Z586,Z586⟩,⟨Z1740,Z5692,Z1740,Z1740⟩,⟨(R Z2584 u52 52),(R Z6548 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3754,(R Z7573 u104 104),Z3754,Z3754⟩⟩,⟨⟨Z859,Z5261,Z859,Z859⟩,⟨Z1922,Z5958,Z1922,Z1922⟩,⟨(R u57 Z2933 57),Z6799,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4022,(R Z7827 u108 108),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4196,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z5299,Z941,Z941⟩,⟨(R u7 Z1981 7),Z5998,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4485,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1208 u56 56),(R (R Z5402 u26 26) u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2253,Z6224,Z2253,Z2253⟩,⟨Z3341,(R Z7090 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z427 65),Z4839,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1598,Z5604,Z1598,Z1598⟩,⟨(R u107 Z2440 107),(R Z6412 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3591,(R Z7426 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z696 78),(R Z5177 u84 84),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1771,Z5736,Z1771,Z1771⟩,⟨(R u116 Z2694 116),(R Z6616 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3803,(R Z7643 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4272 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5322 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z2053 u56 56),Z6046,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3033 57),Z6887,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4586,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1373,Z5439,Z1373,Z1373⟩,⟨Z2313,Z6272,Z2313,Z2313⟩,⟨Z3388,(R Z7164 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z514,(R Z5061 u84 84),Z514,Z514⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5636,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R Z2475 u64 64),Z6460,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3647,Z7489,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z723 7),Z5209,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,Z5777,Z1827,Z1827⟩,⟨(R (R Z2743 u55 55) u61 61),Z6713,(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3866,(R Z7709 u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4298 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R (R Z5355 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2136,(R Z6126 u88 88),Z2136,Z2136⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6934 u80 80),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1427,Z5460,Z1427,Z1427⟩,⟨(R u62 Z2354 62),(R Z6324 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3449,Z7230,Z3449,Z3449⟩⟩,⟨⟨Z551,(R (R (R Z5082 u26 26) u84 84) u90 90),Z551,Z551⟩,⟨Z1706,Z5664,Z1706,Z1706⟩,⟨(R u121 Z2538 121),(R Z6512 u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3707,(R Z7528 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z811,Z5245,Z811,Z811⟩,⟨Z1895,Z5845,Z1895,Z1895⟩,⟨(R u120 (R u119 Z2855 119) 120),(R Z6760 u108 108),(R u120 (R u119 Z2855 119) 120),(R u120 (R u119 Z2855 119) 120)⟩,⟨(R Z3903 u84 84),(R Z7772 u108 108),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨Z166,Z4344,Z166,Z166⟩,⟨(R u7 Z1137 7),(R (R Z5375 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2186 u108 108),Z6178,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7027 u104 104) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4789 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5498,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2404,Z6366,Z2404,Z2404⟩,⟨Z3515,Z7335,Z3515,Z3515⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5142 u84 84),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1749,Z5701,Z1749,Z1749⟩,⟨(R u116 Z2590 116),(R Z6558 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3760,(R Z7588 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z897,Z5267,Z897,Z897⟩,⟨Z1927,Z5966,Z1927,Z1927⟩,⟨(R u57 Z2945 57),Z6810,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34679 ok34679)
