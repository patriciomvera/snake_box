import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s41858 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 7010510430214329516058) (lf 90117)) (node (lf 162734700544008) (lf 1008908577555300376) (lf 162734700544008) (lf 162734700544008)) (node (lf 99739700883462732043010058) (lf 963870381855916086) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526567) (lf 137999045009434) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552966797) (lf 100064886702104) (lf 7305703380186586021930) (lf 112711552966797)) (node (lf 7583703087) (lf 7527046286976412385308) (lf 7583703087) (lf 7583703087)) (node (lf 6107619411) (lf 136351925076026) (lf 6107619411) (lf 6107619411)) (node (lf 15906676909) (lf 999883787524096026) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546408279781031942) (lf 102263910252602) (lf 8781695136252470034526) (lf 84023517546408279781031942)) (node (lf 11732417495893935505438) (lf 1026906483659063324) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526426882073) (lf 9150620998433449492552) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754200477928) (lf 1130511271360757822) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10805829783) (lf 15033491552) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 116559775957036) (lf 125908377247941) (lf 125908377247941)) (node (lf 1008928926440472734) (lf 1117009263874408532) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277083) (lf 8781541966586139164680) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3490145) (lf 8560036935707285307424) (lf 1335443)) (node (lf 837765199746654346) (lf 109957203165208) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13758980293) (lf 123157516910646) (lf 13758980293) (lf 13758980293)) (node (lf 66528037642343) (lf 1130512367248523272) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695889) (lf 1138712) (lf 7305793455477668479024) (lf 1695889)) (node (lf 3959873587) (lf 8486322014807327686684) (lf 3959873587) (lf 3959873587)) (node (lf 14564368595) (lf 8412679173491640680512) (lf 14564368595) (lf 14564368595)) (node (lf 1657386792662171752) (lf 1130496976098770982) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 32437673631771) (lf 12886007872) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738356260913) (lf 1116978477548830748) (lf 35738356260913) (lf 35738356260913)) (node (lf 136903762043093) (lf 117661435084876) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056429) (lf 1130525565817438282) (lf 2056429) (lf 2056429))) (node (node (lf 53330676293657) (lf 136348770959466) (lf 53330676293657) (lf 53330676293657)) (node (lf 118211393167559) (lf 8486529189186280128556) (lf 118211393167559) (lf 118211393167559)) (node (lf 17248821471) (lf 117655261233238) (lf 17248821471) (lf 17248821471)) (node (lf 3195179) (lf 91268860657676) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3506539) (lf 8560289137286418513952) (lf 1122313)) (node (lf 15906218155) (lf 1008923970718318616) (lf 15906218155) (lf 15906218155)) (node (lf 7449731147) (lf 7822284280641524072506) (lf 7449731147) (lf 7449731147)) (node (lf 136904835916005) (lf 1130511268005314572) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288473609) (lf 900814488306286603) (lf 118760409858116) (lf 3288473609)) (node (lf 135252682399910) (lf 7896071240443822080028) (lf 135252682399910) (lf 135252682399910)) (node (lf 103367511432038939215151174) (lf 1116998268758081600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 1130511270018580522) (lf 2023635) (lf 2023635))) (node (node (lf 837755303000948874) (lf 116557561413716) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4765294659) (lf 837764095804915756) (lf 4765294659) (lf 4765294659)) (node (lf 52232909840411) (lf 1035940071998275660) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 7010438362724686807048) (lf 3260675) (lf 3260675))) (node (node (lf 1008911880453079184) (lf 954848888546885656) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729259986953) (lf 7822257256844736544822) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369789603) (lf 868442) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 7453367388276404027404) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155211) (lf 3473785) (lf 122056931524646) (lf 1155211)) (node (lf 7449468967) (lf 15033171992) (lf 7449468967) (lf 7449468967)) (node (lf 15101190345) (lf 116560715481146) (lf 15101190345) (lf 15101190345)) (node (lf 58830516477995) (lf 1130512368188047382) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1269907) (lf 963870384875814966) (lf 127558247841886) (lf 1269907)) (node (lf 137451504222362) (lf 8412634117704157593628) (lf 137451504222362) (lf 137451504222362)) (node (lf 9076798002144061571270) (lf 963880278534307912) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 1130522265537675312) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832378013) (lf 1117010364392734806) (lf 14832378013) (lf 14832378013)) (node (lf 55530505183301) (lf 8265042159511796252716) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305045) (lf 1117009263874228308) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 8781415865796572561416) (lf 3162383) (lf 3162383))) (node (node (lf 3691307043) (lf 1008900880973791256) (lf 3691307043) (lf 3691307043)) (node (lf 14564270277) (lf 9150485880549023481910) (lf 14564270277) (lf 14564270277)) (node (lf 1062977070778040516) (lf 126459138850916) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3408201) (lf 107762206408726) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 8560036932408750424090) (lf 548875)) (node (lf 58827831877675) (lf 900825483422728216) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 963870383332311094) (lf 113813212455107) (lf 113813212455107)) (node (lf 135805189808295) (lf 138004682154094) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046286980976582794) (lf 116557292929048) (lf 118758665027626) (lf 7527046286980976582794)) (node (lf 4362477585) (lf 8412490002516081475612) (lf 4362477585) (lf 4362477585)) (node (lf 14430134467) (lf 900825486107148352) (lf 14430134467) (lf 14430134467)) (node (lf 62129856929895) (lf 1130494776672829472) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 963857191810515078) (lf 102263910383674) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691405487) (lf 8412724189696705167388) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526426865737) (lf 13422641224) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056315) (lf 1130525565012131902) (lf 2056315) (lf 2056315))) (node (node (lf 12819095707) (lf 125353654567012) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964839618) (lf 963864885371519020) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 122609909481630) (lf 117654858448982) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522845) (lf 82472767504396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3391845) (lf 107762877497376) (lf 872488965)) (node (lf 33538393350187) (lf 954875276826345496) (lf 33538393350187) (lf 33538393350187)) (node (lf 130305886871749) (lf 9150611981338590085174) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121032807) (lf 1130531058946473992) (lf 8121032807) (lf 8121032807))) (node (node (lf 1302663) (lf 864776894657298439) (lf 7969903263730184568880) (lf 1302663)) (node (lf 30239992635415) (lf 7084387479601361141788) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368581) (lf 117660629778496) (lf 14564368581) (lf 14564368581)) (node (lf 958563) (lf 1130507971215212582) (lf 958563) (lf 958563))) (node (node (lf 50031738724379) (lf 954873077803057163) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187619047702560) (lf 7084369473998944649260) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123709622493385) (lf 112157702963276) (lf 123709622493385) (lf 123709622493385)) (node (lf 1941725) (lf 1130534363252768862) (lf 1941725) (lf 1941725))) (node (node (lf 87046201075363972919787536) (lf 136348770959472) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127008023109831) (lf 125355869110316) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101304993) (lf 136353804124246) (lf 15101304993) (lf 15101304993)) (node (lf 3457325) (lf 7453250294686092181516) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899151881) (lf 3408241) (lf 7010528451209908797478) (lf 4899151881)) (node (lf 130304007577741) (lf 117655261069336) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695947) (lf 864793390553235514) (lf 1695947) (lf 1695947)) (node (lf 1117020816129425608) (lf 1130525561656688652) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879456909) (lf 94567328989228) (lf 111063962566726) (lf 11879456909)) (node (lf 1531963) (lf 8486367050803601473564) (lf 1531963) (lf 1531963)) (node (lf 122610110881991) (lf 136352327729216) (lf 122610110881991) (lf 122610110881991)) (node (lf 137455464104146) (lf 1130525563669954602) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 33537319477275) (lf 116557561544788) (lf 33537319477275) (lf 33537319477275)) (node (lf 13356277955) (lf 7379562415175108132908) (lf 13356277955) (lf 13356277955)) (node (lf 104576584816600607743361050) (lf 13691076684) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3514795) (lf 7305604282303086018568) (lf 3514795) (lf 3514795))) (node (node (lf 1368227) (lf 1026906483658555416) (lf 1368227) (lf 1368227)) (node (lf 57730333745161) (lf 837769593363054646) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876069) (lf 1026943867859796064) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 84672461881366) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1155085) (lf 3219847) (lf 7969849215037097885734) (lf 1155085)) (node (lf 12819243183) (lf 15301640216) (lf 12819243183) (lf 12819243183)) (node (lf 15101141137) (lf 1035930175722438714) (lf 15101141137) (lf 15101141137)) (node (lf 1941613) (lf 1130531059885998102) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 1026920779927552054) (lf 7969885260326791331908) (lf 14161240211)) (node (lf 4362575917) (lf 7896161312436369653788) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061472918) (lf 1008916274136957000) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 16845881406) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302559) (lf 123154631229530) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 7822338316140471222316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832803997) (lf 1008922872280514644) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 107761266884616) (lf 3293455) (lf 3293455))) (node (node (lf 127005875298467) (lf 11543085080) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502109321) (lf 8265060179407863906358) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731273252903) (lf 1117018059967430756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 127553416003606) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 104463939911706) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 1008911876090232856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112163810721930) (lf 1035927976699183158) (lf 112163810721930) (lf 112163810721930)) (node (lf 9076843046387410583718) (lf 1130491476527284232) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 253963) (lf 9328869400) (lf 7969876238833885413418) (lf 253963)) (node (lf 106114751783085) (lf 9150359765465805717532) (lf 106114751783085) (lf 106114751783085)) (node (lf 51132995625029) (lf 8412634137495366893632) (lf 51132995625029) (lf 51132995625029)) (node (lf 13503521126143398363182) (lf 16845635616) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 18143619768329) (lf 12482723851) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911309487) (lf 123155772080156) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332287234073) (lf 7896161338824648720460) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056379) (lf 1130522266879852612) (lf 2056379) (lf 2056379))) (node (node (lf 14966841503) (lf 15301959780) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 1035922479141044268) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585320401457348696) (lf 1008923971389489238) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277089) (lf 6493947545257412608012) (lf 3277089) (lf 3277089)))) (node (node (node (lf 73735) (lf 3539301) (lf 127554087092256) (lf 73735)) (node (lf 11068532865974057410602) (lf 963886874261880856) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 13758931085) (lf 126456051843126) (lf 13758931085) (lf 13758931085)) (node (lf 7584161893) (lf 1130491476795719692) (lf 7584161893) (lf 7584161893))) (node (node (lf 1695903) (lf 85771235835932) (lf 108864402407486) (lf 1695903)) (node (lf 11437512784544503578662) (lf 8412553052910864777244) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775721031) (lf 8486511185782886891584) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 1130522264866586662) (lf 974931) (lf 974931))) (node (node (lf 85232590831888008332066826) (lf 13422911560) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744801) (lf 8412535047308448284716) (lf 141300197744801) (lf 141300197744801)) (node (lf 9150593986187843240136) (lf 1008918473831350348) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 17248821441) (lf 6272523563778688778248) (lf 17248821441) (lf 17248821441))) (node (node (lf 106113677893777) (lf 16644104312) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486466157489772093574) (lf 94565517049900) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9445746397716005191840) (lf 15033172058) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3359035) (lf 7453277316283856453644) (lf 3359035) (lf 3359035)))) (node (node (node (lf 109960827576454) (lf 3359091) (lf 8781415882289246978086) (lf 109960827576454)) (node (lf 3288719403) (lf 7114276888) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 8265042167208377647162) (lf 13893198023) (lf 13893198023)) (node (lf 136355080093896) (lf 1130491477466808342) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187977) (lf 11543085067) (lf 130855172161606) (lf 1187977)) (node (lf 34638576050203) (lf 105563585773596) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804250415255) (lf 9150503904843137646664) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 11812167728) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020239958042) (lf 14228217940) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 13624729795) (lf 8265006130714777223212) (lf 13624729795) (lf 13624729795)) (node (lf 6241869901) (lf 8265105231896812109908) (lf 6241869901) (lf 6241869901)) (node (lf 3260681) (lf 6272640657369000624136) (lf 3260681) (lf 3260681))) (node (node (lf 15235080355) (lf 1116978477548142616) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 7379562420672666271798) (lf 13490512069) (lf 13490512069)) (node (lf 13134604257418382426180) (lf 123152819372128) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195205) (lf 87970996813846) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42334217805837) (lf 3441021) (lf 7305793449980110340134) (lf 42334217805837)) (node (lf 16040452267) (lf 868376) (lf 16040452267) (lf 16040452267)) (node (lf 123159128408208) (lf 123157785346106) (lf 123159128408208) (lf 123159128408208)) (node (lf 7315742765) (lf 765696606900404250) (lf 7315742765) (lf 7315742765))) (node (node (lf 1745053) (lf 100064887177270) (lf 8191327254005001420868) (lf 1745053)) (node (lf 1564735) (lf 954848890023739420) (lf 1564735) (lf 1564735)) (node (lf 48934106603593) (lf 9150593976835685220424) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583272) (lf 16845979722) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6375612447) (lf 136348502523994) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 918828889097732140) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690034719) (lf 9150611997831264501844) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227927) (lf 122054918258696) (lf 3227927) (lf 3227927))) (node (node (lf 1035927981061849222) (lf 963870381587218456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638012041) (lf 7896161326730020814902) (lf 15638012041) (lf 15638012041)) (node (lf 131407277777123) (lf 15435907174) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539277) (lf 8191210135125922136086) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597575) (lf 3342687) (lf 122056126218266) (lf 1597575)) (node (lf 102815948431523) (lf 12885426200) (lf 102815948431523) (lf 102815948431523)) (node (lf 51132458639373) (lf 8412724203990356328502) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129454243941) (lf 9127763976) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187979) (lf 9329000472) (lf 118759067680816) (lf 1187979)) (node (lf 97318457409680) (lf 7822239228152575868956) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308438262509879364) (lf 954868681635692608) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16040706222) (lf 1130514567882424352) (lf 16040706222) (lf 16040706222))) (node (node (lf 1261056276323049494) (lf 963875882433953856) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 864796144299262110) (lf 1035913683719208988) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 103972048106303450790821912) (lf 954875278705459276) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 892989) (lf 1130522267014070342) (lf 892989) (lf 892989))) (node (node (lf 35736342732825) (lf 15436144742) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768226848774) (lf 1008900881645305900) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025212121) (lf 1026938370301657174) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309863) (lf 7453178237092054122508) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122439) (lf 3359083) (lf 7969876233336327274528) (lf 1122439)) (node (lf 11068532865974057410572) (lf 116555749425176) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8707854107422429315212) (lf 12214730806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642313) (lf 792710508485935116) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140957193) (lf 10470121500) (lf 127556100358206) (lf 1140957193)) (node (lf 135802505322663) (lf 102265050841116) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470487) (lf 9150611986836148224064) (lf 52232641470487) (lf 52232641470487)) (node (lf 679987) (lf 1130500274902138922) (lf 679987) (lf 679987))) (node (node (lf 102814874558611) (lf 112159515033676) (lf 102814874558611) (lf 102814874558611)) (node (lf 140750441922720) (lf 7084387488397454164012) (lf 140750441922720) (lf 140750441922720)) (node (lf 1117015867454570696) (lf 1026932872340865100) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3195139) (lf 7453115184498247565320) (lf 3195139) (lf 3195139))) (node (node (lf 864779649745649808) (lf 819740897712504856) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729259987013) (lf 11543642156) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778806307) (lf 126450951569498) (lf 6778806307) (lf 6778806307)) (node (lf 3244351) (lf 108861046964236) (lf 3244351) (lf 3244351)))) (node (node (node (lf 106507) (lf 3375481) (lf 107763280150566) (lf 106507)) (node (lf 3154468903) (lf 1026943867054456856) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 918836585679126586) (lf 16040714439) (lf 16040714439)) (node (lf 59930564976683) (lf 10067288086) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1204243) (lf 918834388602028086) (lf 130855440597066) (lf 1204243)) (node (lf 105015911211163) (lf 8265042150715703230492) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653068487) (lf 954873079279550536) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 1130511270421233712) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397517) (lf 1035945571368353878) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 9150449846254446313516) (lf 15235375299) (lf 15235375299)) (node (lf 6510321693) (lf 9150548947436481200212) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 8560036922513145774088) (lf 3244301) (lf 3244301))) (node (node (lf 1876131) (lf 900814488306286616) (lf 1876131) (lf 1876131)) (node (lf 15638012103) (lf 8486367065097252634678) (lf 15638012103) (lf 15638012103)) (node (lf 130307766132933) (lf 136354475212896) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227975) (lf 8560036930209727168534) (lf 3227975) (lf 3227975)))) (node (node (node (lf 81000834017453136398098442) (lf 3383707) (lf 8560289140584953397286) (lf 81000834017453136398098442)) (node (lf 8781505959783715651750) (lf 6715389547731715719196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 126456320278586) (lf 5839167571) (lf 5839167571)) (node (lf 7315693645) (lf 1130507970409906202) (lf 7315693645) (lf 7315693645))) (node (node (lf 47832447000599) (lf 12214255627) (lf 8560289158177139441734) (lf 47832447000599)) (node (lf 35738356211743) (lf 8265105201110486532124) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526963769431) (lf 1026930673720262728) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956299993) (lf 14899126366) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 4228112407) (lf 737291) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 8265096202707324796972) (lf 125908377182403) (lf 125908377182403)) (node (lf 12913148743045081579550) (lf 126458065109076) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522841) (lf 7453340364479616499720) (lf 3522841) (lf 3522841))) (node (node (lf 7046832167) (lf 1116992771199516696) (lf 7046832167) (lf 7046832167)) (node (lf 50033081294923) (lf 954863183674900534) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407277777095) (lf 136347495825514) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473749) (lf 87971265249306) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 7305658335394219212826) (lf 155653)) (node (lf 1333122667527847944) (lf 1035930175722176536) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 99740291179273090748661770) (lf 8265105215404137693238) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 127008828350631) (lf 137999850315814) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 774704907479523466) (lf 102263909990424) (lf 7453277332776530870314) (lf 774704907479523466)) (node (lf 4362477613) (lf 7895981168451274506268) (lf 4362477613) (lf 4362477613)) (node (lf 14430150867) (lf 7822320312737077985344) (lf 14430150867) (lf 14430150867)) (node (lf 15906480301) (lf 1130525562596212762) (lf 15906480301) (lf 15906480301))) (node (node (lf 118209782145171) (lf 1026922978950807610) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732417495893667069982) (lf 85769021243420) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332287332425) (lf 126457259802696) (lf 53332287332425) (lf 53332287332425)) (node (lf 140754200477912) (lf 1130512370872401982) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12819112095) (lf 15033171979) (lf 12819112095) (lf 12819112095)) (node (lf 954875284611965122) (lf 963864884297777196) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 123160269340830) (lf 14227996756) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375389) (lf 8191327221019652587528) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3514795) (lf 96767761055776) (lf 1597587)) (node (lf 837764100167843978) (lf 1008916274136809496) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14832738507) (lf 8486529194683838267446) (lf 14832738507) (lf 14832738507)) (node (lf 62129454243913) (lf 1130514566271811592) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1302667) (lf 819740903148535836) (lf 7969876242132420296752) (lf 1302667)) (node (lf 1499191) (lf 819740901605031964) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 8486466149786613104704) (lf 14295916741) (lf 14295916741)) (node (lf 13577312605488510992432) (lf 1130500274633703462) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50029859676187) (lf 12885426187) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356260897) (lf 10469900316) (lf 35738356260897) (lf 35738356260897)) (node (lf 123709622509769) (lf 1008918473160212556) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056413) (lf 1130534361910591562) (lf 2056413) (lf 2056413))) (node (node (lf 87045020344130017658339344) (lf 1106026) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127007486189767) (lf 1026915280154820652) (lf 127007486189767) (lf 127007486189767)) (node (lf 15101321377) (lf 14362165334) (lf 15101321377) (lf 15101321377)) (node (lf 3260715) (lf 8560036924712169029644) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4899020805) (lf 3285391) (lf 8781695102167609573408) (lf 4899020805)) (node (lf 130303739125901) (lf 1026938369496236056) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 864793389076840506) (lf 6375989319) (lf 6375989319)) (node (lf 128108608659657) (lf 1130512367516958732) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288604689) (lf 900814492802809900) (lf 122058944790596) (lf 3288604689)) (node (lf 135252682399894) (lf 864776896402423836) (lf 135252682399894) (lf 135252682399894)) (node (lf 103367511432038939215151126) (lf 12885770304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056419) (lf 1130512369530224682) (lf 2056419) (lf 2056419))) (node (node (lf 837756402512576650) (lf 1008922874092453972) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033730115) (lf 837764096207568940) (lf 5033730115) (lf 5033730115)) (node (lf 104576584825608357357961290) (lf 126457528238156) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3318163) (lf 6125012661583527231496) (lf 3318163) (lf 3318163))) (node (node (lf 1008911880453062800) (lf 963856087935844376) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57730333745221) (lf 837769592289312822) (lf 57730333745221) (lf 57730333745221)) (node (lf 15504007363) (lf 917594) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 7969876222341210996748) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1269899) (lf 3506553) (lf 127554489745446) (lf 1269899)) (node (lf 7449600047) (lf 1035953265466703896) (lf 7449600047) (lf 7449600047)) (node (lf 15101173961) (lf 8265105217603160948794) (lf 15101173961) (lf 15101173961)) (node (lf 109412288176133265261609034) (lf 1130514567211335702) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1728659) (lf 100064618561590) (lf 130856782774366) (lf 1728659)) (node (lf 4362575931) (lf 918820093004709916) (lf 4362575931) (lf 4362575931)) (node (lf 8191327264458147414166) (lf 963880278936961096) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 1130525564072607792) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682637) (lf 14362402902) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042054213) (lf 8412616112101741101100) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305037) (lf 14227816532) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 96766150443016) (lf 3211535) (lf 3211535))) (node (node (lf 3691372583) (lf 94565113888792) (lf 3691372583) (lf 3691372583)) (node (lf 15638012101) (lf 109963377180726) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 125351842627684) (lf 1892455) (lf 1892455)) (node (lf 3490121) (lf 108861718052886) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 93468823470106) (lf 286739)) (node (lf 58827831894059) (lf 954868679756480536) (lf 58827831894059) (lf 58827831894059)) (node (lf 927853687049044106) (lf 9150548930943806783542) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870068535266394310) (lf 1130480481410842632) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918828892453707914) (lf 116557561364504) (lf 122057199960106) (lf 918828892453707914)) (node (lf 7583834161) (lf 8486276978811053899804) (lf 7583834161) (lf 7583834161)) (node (lf 14430134419) (lf 109964048269376) (lf 14430134419) (lf 14430134419)) (node (lf 62129856929871) (lf 1130496975696117792) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 963870385950048390) (lf 102263910432826) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115691405471) (lf 1008892085552283676) (lf 106115691405471) (lf 106115691405471)) (node (lf 48933972287513) (lf 1117002666804641864) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007723) (lf 1130531062570352702) (lf 1007723) (lf 1007723))) (node (node (lf 14966579355) (lf 125353654616164) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964864197) (lf 963864885774172204) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1843297) (lf 117655261102166) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 7453160222693544607756) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3424613) (lf 108862389141536) (lf 4630585349)) (node (lf 26941055131661) (lf 963882476215304216) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 125356540198966) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047274569) (lf 1130534357481406472) (lf 7047274569) (lf 7047274569))) (node (node (lf 1433735) (lf 963856091224653852) (lf 8191327243009885143088) (lf 1433735)) (node (lf 34638307581975) (lf 7379535384781250838556) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804037) (lf 1008911876090445888) (lf 14832804037) (lf 14832804037)) (node (lf 958547) (lf 1130511269750145062) (lf 958547) (lf 958547))) (node (node (lf 50031738740763) (lf 109960491778120) (lf 50031738740763) (lf 50031738740763)) (node (lf 1441187619047604256) (lf 7379517379178834346028) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136904298930389) (lf 1117004865827717196) (lf 136904298930389) (lf 136904298930389)) (node (lf 140754267504860) (lf 1130534363923857512) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 106113677910173) (lf 1106032) (lf 106113677910173) (lf 106113677910173)) (node (lf 7896134315035445444742) (lf 1035922479409578028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17248821465) (lf 1026943867054456922) (lf 17248821465) (lf 17248821465)) (node (lf 3522861) (lf 96766418878476) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79791760533807327459983364) (lf 3441009) (lf 7453250308979743342630) (lf 79791760533807327459983364)) (node (lf 15906218125) (lf 1117010363385823256) (lf 15906218125) (lf 15906218125)) (node (lf 1695943) (lf 9150449853951027707962) (lf 1695943) (lf 1695943)) (node (lf 136355080093924) (lf 1044912087619141644) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187981) (lf 94567329038380) (lf 118760544075846) (lf 1187981)) (node (lf 34638710399003) (lf 864776897476165660) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610110881943) (lf 918844281186779208) (lf 122610110881943) (lf 122610110881943)) (node (lf 991349) (lf 1130531061228175402) (lf 991349) (lf 991349))) (node (node (lf 51129505521691) (lf 1117009265149542484) (lf 51129505521691) (lf 51129505521691)) (node (lf 13624713411) (lf 7822284272944942678060) (lf 13624713411) (lf 13624713411)) (node (lf 1810525) (lf 1117004865827897420) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 7969687068957837836296) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 1035913683047514136) (lf 1400995) (lf 1400995)) (node (lf 12101532535098123534404) (lf 837769593765707830) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 107598678076773038304280644) (lf 125359358771296) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522881) (lf 7010456384819777716246) (lf 3522881) (lf 3522881)))) (node (node (node (lf 24740152582149) (lf 3375485) (lf 8191210143922015158310) (lf 24740152582149)) (node (lf 16040468655) (lf 126451354222616) (lf 16040468655) (lf 16040468655)) (node (lf 123159128408264) (lf 102261695660090) (lf 123159128408264) (lf 123159128408264)) (node (lf 7584194667) (lf 1130534358420930582) (lf 7584194667) (lf 7584194667))) (node (node (lf 1286291) (lf 1035927978913873974) (lf 8191246189211708604484) (lf 1286291)) (node (lf 4362575901) (lf 954848888949997596) (lf 4362575901) (lf 4362575901)) (node (lf 9076798001593970114710) (lf 109958277054536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1117028512710705334) (lf 13154345028) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2214846491) (lf 126452897726554) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 918828888023990316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832738461) (lf 9150593983432754987092) (lf 14832738461) (lf 14832738461)) (node (lf 3326223) (lf 108860778528776) (lf 3326223) (lf 3326223))) (node (node (lf 127005875364007) (lf 864791188308672536) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595131529) (lf 8412634131997808754742) (lf 128106595131529) (lf 128106595131529)) (node (lf 61029808136231) (lf 15301738596) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 130851950936086) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3244383) (lf 107762474844186) (lf 1138823)) (node (lf 90068884532267570048622602) (lf 1026926274868150296) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 113263322349706) (lf 100062672404534) (lf 113263322349706) (lf 113263322349706)) (node (lf 9076870068535266164902) (lf 1130494775062216712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647179) (lf 123154631229464) (lf 104465416306736) (lf 647179)) (node (lf 106114751766673) (lf 94568469331996) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632900) (lf 918839884214009920) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040902862) (lf 1130507970812559392) (lf 16040902862) (lf 16040902862))) (node (node (lf 48930482233367) (lf 12483387450) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911309471) (lf 8486529180390187106332) (lf 105015911309471) (lf 105015911309471)) (node (lf 66526963769369) (lf 954875277229064268) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007725) (lf 1130525565414785092) (lf 1007725) (lf 1007725))) (node (node (lf 8191210140627843104918) (lf 126453166194790) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98530627489893313900199942) (lf 94565114265644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944728738600517664) (lf 9150593984532266614870) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211559) (lf 84671790792716) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3359079) (lf 130852622024736) (lf 188423)) (node (lf 11068532859376786292748) (lf 1008922871206674456) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14832738445) (lf 100063075188790) (lf 14832738445) (lf 14832738445)) (node (lf 66527500738633) (lf 1130494775330652172) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695919) (lf 85771235967004) (lf 111063425695806) (lf 1695919)) (node (lf 11437512784544503578646) (lf 837755299711893532) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775720983) (lf 1008911876761583680) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007715) (lf 1130525563401519142) (lf 1007715) (lf 1007715))) (node (node (lf 85232590957989897477251082) (lf 954875280517398604) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197630113) (lf 8486322023603420708908) (lf 141300197630113) (lf 141300197630113)) (node (lf 1008925627905638600) (lf 1008918474234003532) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141303889002688) (lf 6493884492663606050824) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 123705863938193) (lf 16643981323) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486466157489704943750) (lf 1116987273641803820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859683) (lf 125351439925338) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 8560081960708442816524) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13422895238) (lf 3391859) (lf 96768163708966) (lf 13422895238)) (node (lf 3288719399) (lf 7516930072) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 900822187572265018) (lf 14966972619) (lf 14966972619)) (node (lf 136355080077512) (lf 1130494776001740822) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 11879587985) (lf 11543863340) (lf 118760812511306) (lf 11879587985)) (node (lf 94905178124558541550665770) (lf 7527172387765978988572) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122609976631495) (lf 112163608428616) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147495) (lf 16845766704) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280076) (lf 117656804606038) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161600707) (lf 8412580083304722071596) (lf 14161600707) (lf 14161600707)) (node (lf 6241869853) (lf 8412679184486756958292) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 91268592222216) (lf 3326217) (lf 3326217))) (node (node (lf 15235113123) (lf 10469212184) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125765) (lf 7822284278442500816950) (lf 119310502125765) (lf 119310502125765)) (node (lf 13134604257418583777348) (lf 15033253984) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3342661) (lf 7010483406417541988374) (lf 3342661) (lf 3342661)))) (node (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 7969876236634862157862) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 136347495825432) (lf 12819226791) (lf 12819226791)) (node (lf 123159128375440) (lf 125356808634426) (lf 123159128375440) (lf 123159128375440)) (node (lf 7584194661) (lf 1130496975293464602) (lf 7584194661) (lf 7584194661))) (node (node (lf 14228357266) (lf 1116992772206690358) (lf 8560262135479863541828) (lf 14228357266)) (node (lf 35738356244535) (lf 954848890426392604) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426882133) (lf 123158724870216) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264583256) (lf 14496473176) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2080595991) (lf 136348770959450) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 918828889500385324) (lf 125907571876035) (lf 125907571876035)) (node (lf 52232909938767) (lf 125358553464916) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277079) (lf 127552476479496) (lf 3277079) (lf 3277079))) (node (node (lf 1035927981531652230) (lf 1026920777309929496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906121) (lf 8265096208204882935862) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608643271) (lf 1117019159479058534) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375445) (lf 7969876227838769135638) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 127553684439066) (lf 1204363)) (node (lf 102816082649251) (lf 918844280247222296) (lf 102816082649251) (lf 102816082649251)) (node (lf 12249124504285601153092) (lf 8486511180285328752694) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 66527500755045) (lf 16845438984) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187975) (lf 136348502523928) (lf 122057602613296) (lf 1187975)) (node (lf 864788446912544912) (lf 7896026204447548293148) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308438262711230532) (lf 116561118134336) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 131407076245678) (lf 1130522264463933472) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1261056275853262856) (lf 105562445135936) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 864796144030826654) (lf 126454307012636) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 103972048137830297584074776) (lf 9150539935839179931724) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 761917) (lf 1130525565549002822) (lf 761917) (lf 761917))) (node (node (lf 53328528777241) (lf 15435874315) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768159698950) (lf 1008900882047959084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101321437) (lf 9150611998930776129622) (lf 15101321437) (lf 15101321437)) (node (lf 3408169) (lf 7969687071156861091852) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1237127) (lf 3391851) (lf 8191246169420499304480) (lf 1237127)) (node (lf 11879686315) (lf 1117009263874179096) (lf 11879686315) (lf 11879686315)) (node (lf 1695823) (lf 136351656640566) (lf 1695823) (lf 1695823)) (node (lf 8121098345) (lf 1130500272888872972) (lf 8121098345) (lf 8121098345))) (node (node (lf 2214731789) (lf 819749693805658123) (lf 130854635290686) (lf 2214731789)) (node (lf 135802505322647) (lf 7379562406379015110684) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907527) (lf 125357211287616) (lf 65427317907527) (lf 65427317907527)) (node (lf 111830139851395718072385586) (lf 11409465386) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6862900449933387776138) (lf 1117004867103031372) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153027620231053472) (lf 7379535393577343860780) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1117015867454554312) (lf 1026932872743518284) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3219847) (lf 8559919828922833928200) (lf 3219847) (lf 3219847))) (node (node (lf 1008894837821505680) (lf 864776894657298456) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 40136939708425) (lf 136350985551916) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181492323) (lf 15435874394) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 111060070252556) (lf 3277119) (lf 3277119)))) (node (node (node (lf 221195) (lf 3408249) (lf 108862791794726) (lf 221195)) (node (lf 4228243499) (lf 123152416636952) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 8265096210403906191418) (lf 16040845519) (lf 16040845519)) (node (lf 61030076801099) (lf 16845553686) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1812127763) (lf 918834388870463542) (lf 122060286967896) (lf 1812127763)) (node (lf 137451705688234) (lf 900805694897848348) (lf 137451705688234) (lf 137451705688234)) (node (lf 122609976533143) (lf 9150539933640156676168) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 1130512369932877872) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361549) (lf 117656804737110) (lf 10537361549) (lf 10537361549)) (node (lf 8338874188302428700867) (lf 105564659515436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241820749) (lf 117661971955796) (lf 6241820749) (lf 6241820749)) (node (lf 3260685) (lf 93467615510536) (lf 3260685) (lf 3260685))) (node (node (lf 1876141) (lf 918828887084204056) (lf 1876141) (lf 1876141)) (node (lf 13490512009) (lf 864791191529979958) (lf 13490512009) (lf 13490512009)) (node (lf 15906709733) (lf 1035953265735155812) (lf 15906709733) (lf 15906709733)) (node (lf 3260743) (lf 93468555034646) (lf 3260743) (lf 3260743)))) (node (node (node (lf 95118293082253) (lf 136348770959367) (lf 8781650069469870669862) (lf 95118293082253)) (node (lf 1450033) (lf 6862963500321660567580) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 102262098444346) (lf 6107603027) (lf 6107603027)) (node (lf 7315693613) (lf 1130511268944838682) (lf 7315693613) (lf 7315693613))) (node (node (lf 84022336846697872777953286) (lf 12214951990) (lf 8781650087062056714310) (lf 84022336846697872777953286)) (node (lf 34638576148527) (lf 8412679153700431380508) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287348761) (lf 9150611991234194735176) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775456473) (lf 16846143582) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375596055) (lf 1138778) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 954857686116761644) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025162959) (lf 116555749605460) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162395) (lf 7969849198544423469064) (lf 3162395) (lf 3162395))) (node (node (lf 7046750217) (lf 12214255640) (lf 7046750217) (lf 7046750217)) (node (lf 58829979623499) (lf 954863184077553718) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407277777063) (lf 917610) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490133) (lf 8191075029336124031002) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 7453232287984164061210) (lf 286725)) (node (lf 162734700625928) (lf 102261695397912) (lf 162734700625928) (lf 162734700625928)) (node (lf 99740291233317385855918090) (lf 8412679167994082541622) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805726941351) (lf 138000118751274) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 918820095555379338) (lf 105557411430411) (lf 108863060230186) (lf 918820095555379338)) (node (lf 7583703085) (lf 774704903854850076) (lf 7583703085) (lf 7583703085)) (node (lf 14295916739) (lf 8265042170506912530496) (lf 14295916739) (lf 14295916739)) (node (lf 130307430383788) (lf 1130531060154433562) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 118209782210711) (lf 1035930177937129530) (lf 118209782210711) (lf 118209782210711)) (node (lf 11732412989545260630046) (lf 1116978477548650524) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526963769429) (lf 109958679838792) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905708339416) (lf 1130514569895690302) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14966595743) (lf 15033524320) (lf 14966595743) (lf 14966595743)) (node (lf 1026932878649893058) (lf 8265105209906579554348) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 123160269275294) (lf 136353669906516) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440925) (lf 8560262102494514708488) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597603) (lf 3539297) (lf 8191147090228696973344) (lf 1597603)) (node (lf 837765199679471754) (lf 1117002666804314136) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15906480331) (lf 1026920777712959542) (lf 15906480331) (lf 15906480331)) (node (lf 7584161895) (lf 1130522262853320712) (lf 7584161895) (lf 7584161895))) (node (node (lf 1433739) (lf 819740903416971292) (lf 7969885249331675054128) (lf 1433739)) (node (lf 34638307680295) (lf 9150404801462079504412) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510599237829) (lf 963875880890449984) (lf 121510599237829) (lf 121510599237829)) (node (lf 1657386792662171696) (lf 11141079078) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 32437539397651) (lf 12886040640) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356162593) (lf 136349911810076) (lf 35738356162593) (lf 35738356162593)) (node (lf 136904298930391) (lf 1026932871938129996) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105581) (lf 1130525566756962392) (lf 2105581) (lf 2105581))) (node (node (lf 87046200935750735069642768) (lf 868363) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127008023060679) (lf 1026915280557473836) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101305049) (lf 1117010363386036310) (lf 15101305049) (lf 15101305049)) (node (lf 3309867) (lf 6494019602851450667020) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1677860873) (lf 3309935) (lf 6494019617145101828134) (lf 1677860873)) (node (lf 11879686285) (lf 1035945568885194776) (lf 11879686285) (lf 11879686285)) (node (lf 7449731143) (lf 8486367067296275890234) (lf 7449731143) (lf 7449731143)) (node (lf 136904835915977) (lf 909804098797781004) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731940489) (lf 954857688062918700) (lf 127556503011396) (lf 9731940489)) (node (lf 135252212498582) (lf 8265006121918684200988) (lf 135252212498582) (lf 135252212498582)) (node (lf 119311441748167) (lf 1116998268758130752) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056403) (lf 1130514568553513002) (lf 2056403) (lf 2056403))) (node (node (lf 1286173) (lf 1026937272333533268) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 9150422824656682041388) (lf 5033746499) (lf 5033746499)) (node (lf 104576584825608357357961242) (lf 112157703094348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 84671522357256) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 85767946993688) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 8412553067204515938358) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007331) (lf 16643981402) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 7969903243938975268876) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1400971) (lf 3539321) (lf 130853024677926) (lf 1400971)) (node (lf 11879702699) (lf 125351439925272) (lf 11879702699) (lf 11879702699)) (node (lf 13758963857) (lf 963872582355566650) (lf 13758963857) (lf 13758963857)) (node (lf 109412288176133265261609002) (lf 1130522263792844822) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 10403111059) (lf 100064886997046) (lf 130857453863016) (lf 10403111059)) (node (lf 4094124077) (lf 918820093407363100) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061571222) (lf 9150548940839411433544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 1130531061630828592) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832345229) (lf 14362001419) (lf 14832345229) (lf 14832345229)) (node (lf 55531042086981) (lf 900814490588217388) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304989) (lf 8412724220483030745172) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 7010555456314998652936) (lf 3244303) (lf 3244303))) (node (node (lf 6912663591) (lf 94565516541976) (lf 6912663591) (lf 6912663591)) (node (lf 13490495625) (lf 7822338321638029361206) (lf 13490495625) (lf 13490495625)) (node (lf 61029942616135) (lf 1117018059967381604) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162443) (lf 118757322850326) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 7453250302382673575962) (lf 548883)) (node (lf 58827831861283) (lf 963875879145439256) (lf 58827831861283) (lf 58827831861283)) (node (lf 927853687049044106) (lf 117659958689846) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870068535266394278) (lf 1130485978969063432) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 139275) (lf 117656804573208) (lf 127554758180906) (lf 139275)) (node (lf 7583703057) (lf 774704904928591900) (lf 7583703057) (lf 7583703057)) (node (lf 963886882651390098) (lf 7822338327135587500096) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 62129856929839) (lf 792721503199559712) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 963870386419851398) (lf 1116994971498381370) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115691372719) (lf 1008892085954936860) (lf 106115691372719) (lf 106115691372719)) (node (lf 66526426865689) (lf 13422690376) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007707) (lf 1130534361105285182) (lf 1007707) (lf 1007707))) (node (node (lf 12819095703) (lf 1117018061242564708) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 117659287601196) (lf 1630279) (lf 1630279)) (node (lf 53332690051105) (lf 14362034262) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211553) (lf 6125012663782550487052) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 118757993938976) (lf 4630618117)) (node (lf 33538124898317) (lf 112156226453528) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832738501) (lf 1035927976967716918) (lf 14832738501) (lf 14832738501)) (node (lf 66528037642341) (lf 1130485979237498892) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695879) (lf 963856091493089308) (lf 8781695110963702595632) (lf 1695879)) (node (lf 65425170161703) (lf 7822257242551085383708) (lf 65425170161703) (lf 65425170161703)) (node (lf 990910679573217476) (lf 12885639232) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1007735) (lf 1130512369261789222) (lf 1007735) (lf 1007735))) (node (node (lf 50031738707987) (lf 13422878792) (lf 50031738707987) (lf 50031738707987)) (node (lf 1441187618913386528) (lf 7822239236948668891180) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 136903762026697) (lf 13690945612) (lf 136903762026697) (lf 136903762026697)) (node (lf 17249018081) (lf 5682227753418909384712) (lf 17249018081) (lf 17249018081))) (node (node (lf 123705863954589) (lf 917515) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486430125394151096454) (lf 1035922479812231212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101272225) (lf 123152819290202) (lf 15101272225) (lf 15101272225)) (node (lf 3359031) (lf 7231916387398939181068) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9664798854) (lf 3457393) (lf 8191120071929467584550) (lf 9664798854)) (node (lf 1062946280693907596) (lf 14362001432) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1827023) (lf 105565599039546) (lf 1827023) (lf 1827023)) (node (lf 128108541542600) (lf 1130534357749841932) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10805715081) (lf 1116987274916986924) (lf 122059079008326) (lf 10805715081)) (node (lf 34638576115755) (lf 864776897878818844) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804250415303) (lf 8265060189303468556360) (lf 135804250415303) (lf 135804250415303)) (node (lf 958565) (lf 1130534359763107882) (lf 958565) (lf 958565))) (node (node (lf 51129237069837) (lf 14228185172) (lf 51129237069837) (lf 51129237069837)) (node (lf 14161584323) (lf 7896071249239915102252) (lf 14161584323) (lf 14161584323)) (node (lf 6510321755) (lf 13691125836) (lf 6510321755) (lf 6510321755)) (node (lf 3211529) (lf 87970057289736) (lf 3211529) (lf 3211529))) (node (node (lf 1859747) (lf 85769020735512) (lf 1859747) (lf 1859747)) (node (lf 99135754527523827993837576) (lf 9150422830154240180278) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13134604257418583777378) (lf 1035951066711900256) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3547567) (lf 7969687076654419230742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 24740957921293) (lf 3391869) (lf 8560145025396877279270) (lf 24740957921293)) (node (lf 11745452199) (lf 15435874328) (lf 11745452199) (lf 11745452199)) (node (lf 1008919579920498832) (lf 12482986042) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 7315742821) (lf 1130491477735243802) (lf 7315742821) (lf 7315742821))) (node (node (lf 14295474323) (lf 1035927979182309430) (lf 8560181070686570725444) (lf 14295474323)) (node (lf 4094009373) (lf 8265096193911231774748) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 13422510152) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 13288513606) (lf 2039929) (lf 2039929))) (node (node (lf 2214846487) (lf 126453166162010) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115941660810297348) (lf 8265060173910305767468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826911) (lf 123159530176596) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 111059801817096) (lf 3162391) (lf 3162391))) (node (node (lf 819750800901554310) (lf 918834384642424856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638143177) (lf 8486421108292781178934) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798918) (lf 136354743648356) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457357) (lf 7305766419586253045782) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 111061009776666) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 105560230330392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 100063075057718) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 1130496974085505032) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647199) (lf 125353386082328) (lf 107763951239216) (lf 647199)) (node (lf 864788446912544912) (lf 6863008536317934354460) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308438262711230546) (lf 112163071557696) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16040902830) (lf 1130511269347491872) (lf 16040902830) (lf 16040902830))) (node (node (lf 48929945346057) (lf 900825483422728203) (lf 48929945346057) (lf 48929945346057)) (node (lf 864796144299327662) (lf 1026906484061798428) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 66526426767385) (lf 8265096220299510841420) (lf 66526426767385) (lf 66526426767385)) (node (lf 1007677) (lf 1130534361507938372) (lf 1007677) (lf 1007677))) (node (node (lf 1318945) (lf 126453166243942) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 94565516918828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457348640) (lf 123159664394326) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227943) (lf 7231817308207136849932) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3408231) (lf 7969849211738563002400) (lf 319495)) (node (lf 90673421238059478307651596) (lf 1026937269984591896) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906480269) (lf 12214681654) (lf 15906480269) (lf 15906480269)) (node (lf 8121032805) (lf 765688910721662988) (lf 8121032805) (lf 8121032805))) (node (node (lf 7600842271574581133446) (lf 1116978478823964700) (lf 118760007204926) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 837755300114546716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 1008911877164236864) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007699) (lf 1130531060959739942) (lf 1007699) (lf 1007699))) (node (node (lf 85232590957989897410068490) (lf 112159246467148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624206496) (lf 819749697698054188) (lf 106115624206496) (lf 106115624206496)) (node (lf 1117015867454570708) (lf 123158993305676) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162371) (lf 76974940848136) (lf 3162371) (lf 3162371))) (node (node (lf 123708011454621) (lf 16644137080) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 11543593004) (lf 1646665) (lf 1646665)) (node (lf 6913040483) (lf 125351842578522) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 104463000387596) (lf 3522875) (lf 3522875)))) (node (node (node (lf 109960827576454) (lf 3473779) (lf 7010555472807673069606) (lf 109960827576454)) (node (lf 4228259887) (lf 136347495645208) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 9150485882748046737466) (lf 16040714443) (lf 16040714443)) (node (lf 61030211084363) (lf 1130496975025029142) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1319057) (lf 837769590141796359) (lf 122059347443786) (lf 1319057)) (node (lf 94905178124558541550665754) (lf 7896107269240841109532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976631447) (lf 7896161336625625464904) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147479) (lf 855780694075883568) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164998020038606860) (lf 1026938371845161046) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15235342531) (lf 8486367059599694495788) (lf 15235342531) (lf 15235342531)) (node (lf 6510321749) (lf 963886875604074580) (lf 6510321749) (lf 6510321749)) (node (lf 3178765) (lf 7010510420318724866056) (lf 3178765) (lf 3178765))) (node (node (lf 1417379) (lf 819749693805658136) (lf 1417379) (lf 1417379)) (node (lf 128106595147973) (lf 7896071254737473241142) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241507) (lf 1117015860944175200) (lf 15638241507) (lf 15638241507)) (node (lf 3162439) (lf 91269531746326) (lf 3162439) (lf 3162439)))) (node (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 8191246172719034187814) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 917528) (lf 16040452263) (lf 16040452263)) (node (lf 123158994157712) (lf 1035930175990972474) (lf 123158994157712) (lf 123158994157712)) (node (lf 7584194637) (lf 1130500273828397082) (lf 7584194637) (lf 7584194637))) (node (node (lf 1237015) (lf 1116992772475125814) (lf 8191327255104513048646) (lf 1237015)) (node (lf 35738356244527) (lf 116558702215196) (lf 35738356244527) (lf 35738356244527)) (node (lf 48934106603545) (lf 8486529204579442917448) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693419988130267224) (lf 14496522328) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 4228112411) (lf 737287) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 9150503889449974857772) (lf 117111747289283) (lf 117111747289283)) (node (lf 105784551419033653416149022) (lf 1035944469642133588) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326231) (lf 130851011411976) (lf 3326231) (lf 3326231))) (node (node (lf 8486322024707295297670) (lf 1035927976698888216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262138234951729288) (lf 8412670160794827784246) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608643239) (lf 15435956326) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391829) (lf 8191246163922941165590) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 8191210137324945391642) (lf 1335435)) (node (lf 6862972516324592599178) (lf 954873077803057176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124504285601153036) (lf 1008906379203444790) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 57731273498697) (lf 1130507969201946632) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1302673) (lf 1105944) (lf 127555160834096) (lf 1302673)) (node (lf 105564995960976) (lf 8264961085922410414108) (lf 105564995960976) (lf 105564995960976)) (node (lf 121510599237843) (lf 963875879414054976) (lf 121510599237843) (lf 121510599237843)) (node (lf 131407076245678) (lf 1130525562998865952) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1261056276323049480) (lf 1035933476740448320) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 860289795624386718) (lf 85769424027676) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709622509781) (lf 116561923440716) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020074998952721350716) (lf 1130534361642156102) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 53330676293661) (lf 15436177510) (lf 53330676293661) (lf 53330676293661)) (node (lf 118210990497987) (lf 9150593961442522431532) (lf 118210990497987) (lf 118210990497987)) (node (lf 15101321433) (lf 125358687682646) (lf 15101321433) (lf 15101321433)) (node (lf 3457321) (lf 7453205258689818394636) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1368199) (lf 3441003) (lf 8560181050895361425440) (lf 1368199)) (node (lf 97318390292621) (lf 14227767320) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 7379562422871689527354) (lf 5302214727) (lf 5302214727)) (node (lf 7584161865) (lf 16845471756) (lf 7584161865) (lf 7584161865))) (node (node (lf 3288473613) (lf 837764098019508268) (lf 108864805060676) (lf 3288473613)) (node (lf 135801968320663) (lf 7527136358968959959068) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 1035933474928508992) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056439) (lf 16845717546) (lf 2056439) (lf 2056439))) (node (node (lf 711654513434574986) (lf 13690830859) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 140750441808032) (lf 837764094731173932) (lf 140750441808032) (lf 140750441808032)) (node (lf 52233044189211) (lf 9150611993433217990732) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227907) (lf 5682272789415183171592) (lf 3227907) (lf 3227907))) (node (node (lf 1008911880453079196) (lf 900805692213133336) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57730333745223) (lf 7084387493895012302902) (lf 57730333745223) (lf 57730333745223)) (node (lf 15504023779) (lf 7517061210) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 118756651761676) (lf 3309887) (lf 3309887)))) (node (node (node (lf 352267) (lf 3424633) (lf 111061815083046) (lf 352267)) (node (lf 7449468971) (lf 123152819290136) (lf 7449468971) (lf 7449468971)) (node (lf 13893214409) (lf 954865382698156090) (lf 13893214409) (lf 13893214409)) (node (lf 61030076801067) (lf 1130507970141470742) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 5570256915) (lf 954863185621057590) (lf 127557845188696) (lf 5570256915)) (node (lf 137451705688218) (lf 9150485866255372320796) (lf 137451705688218) (lf 137451705688218)) (node (lf 135804653068439) (lf 116561655005256) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 909823889604427824) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832345243) (lf 117657073172566) (lf 14832345243) (lf 14832345243)) (node (lf 1613893) (lf 7527172396562072010796) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 1008922871206723668) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 7010528434717234380808) (lf 3293453) (lf 3293453))) (node (node (lf 15302230178) (lf 954857684640038936) (lf 15302230178) (lf 15302230178)) (node (lf 128107668906183) (lf 105565330604086) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241477) (lf 1035953266137808996) (lf 15638241477) (lf 15638241477)) (node (lf 3293511) (lf 96767089967126) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112710479126669) (lf 85771235328024) (lf 96768432144426) (lf 112710479126669)) (node (lf 3288719405) (lf 7084324429206577840156) (lf 3288719405) (lf 3288719405)) (node (lf 5704933443) (lf 12483117114) (lf 5704933443) (lf 5704933443)) (node (lf 7315497005) (lf 1130512368456482842) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517438318590189256710) (lf 900822189384204346) (lf 8560289168072744091736) (lf 84023517438318590189256710)) (node (lf 34638576148511) (lf 963856089681149980) (lf 34638576148511) (lf 34638576148511)) (node (lf 66526426882121) (lf 125357748158536) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185305) (lf 16846225512) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6375858207) (lf 123154631311456) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 954857686519414828) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025162911) (lf 1117009263874359380) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195163) (lf 7969876220142187741192) (lf 3195163) (lf 3195163))) (node (node (lf 7046832137) (lf 918836583665713176) (lf 7046832137) (lf 7046832137)) (node (lf 58829979639883) (lf 9150539923744552026166) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805324288199) (lf 16643981418) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539285) (lf 6272640667264605274138) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 548869) (lf 3342681) (lf 8191102050933888303130) (lf 548869)) (node (lf 1400875) (lf 12482723864) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 963870382929657910) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143297191) (lf 138002266234954) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891648401546) (lf 112159514787864) (lf 111062083518506) (lf 918828891648401546)) (node (lf 62126769446957) (lf 8264916049926136627228) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 8486403099391829803072) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 1130534358689366042) (lf 1957999) (lf 1957999))) (node (node (lf 819742003734659206) (lf 102263641948218) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405495) (lf 10469720092) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287332377) (lf 1117002666804592712) (lf 53332287332377) (lf 53332287332377)) (node (lf 140754200363224) (lf 1130522266477199422) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 10671579287) (lf 1035953267949748324) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276696404162) (lf 8412679162496524402732) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1008928926440472734) (lf 1008923970718351446) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490077) (lf 5682272791614206427148) (lf 3490077) (lf 3490077)))) (node (node (node (lf 873787397950750854) (lf 3375461) (lf 104464342564896) (lf 873787397950750854)) (node (lf 1417261) (lf 13422362648) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 1026920778115612726) (lf 13758980237) (lf 13758980237)) (node (lf 66527500755017) (lf 1130525561388253192) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695883) (lf 837755301926486044) (lf 8191246178216592326704) (lf 1695883)) (node (lf 34638307680279) (lf 100066027552796) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832836821) (lf 9150548936441364922432) (lf 14832836821) (lf 14832836821)) (node (lf 1657386792527921200) (lf 16845684774) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 50029725442067) (lf 918844280247222283) (lf 50029725442067) (lf 50029725442067)) (node (lf 1441187619047702576) (lf 6863008545114027376684) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136903762043081) (lf 112157300310092) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105565) (lf 1130534362850115672) (lf 2105565) (lf 2105565))) (node (node (lf 87046201075363972919820304) (lf 1138794) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127008023044291) (lf 9150611975841031946284) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709890961569) (lf 14362214486) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391789) (lf 93467883945996) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 93469628776486) (lf 40133852274697)) (node (lf 15906250925) (lf 117654858416152) (lf 15906250925) (lf 15906250925)) (node (lf 7449862223) (lf 864793390150582330) (lf 7449862223) (lf 7449862223)) (node (lf 136904835899593) (lf 1130514566540247052) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805715085) (lf 94565113888779) (lf 130855037943876) (lf 10805715085)) (node (lf 1107989974220062870) (lf 8412580074508629049372) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441748119) (lf 12885819456) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 1130522265135022122) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 1035944471588290644) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 102266124582956) (lf 5570617411) (lf 5570617411)) (node (lf 104576584825608357357895706) (lf 1117004865827848268) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3482023) (lf 7010456377123196321800) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 1008892084880637976) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 8486340043499488362550) (lf 57729259970569) (lf 57729259970569)) (node (lf 1035953273856082082) (lf 1026943867457142880) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473729) (lf 6125012669280108625942) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1663115) (lf 3187075) (lf 7305766428382346068006) (lf 1663115)) (node (lf 11879702695) (lf 125351842578456) (lf 11879702695) (lf 11879702695)) (node (lf 15101173905) (lf 117660227125306) (lf 15101173905) (lf 15101173905)) (node (lf 109412288167125515646877738) (lf 1130525562327777302) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14161207443) (lf 1008906381418037302) (lf 8781695118660283990078) (lf 14161207443)) (node (lf 4094124061) (lf 112160655638556) (lf 4094124061) (lf 4094124061)) (node (lf 9076770979996205891734) (lf 117661166649416) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 1130534360165761072) (lf 16577781943) (lf 16577781943))) (node (node (lf 990879889489084556) (lf 14362435670) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681115943860034904130) (lf 109962706092076) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14832804045) (lf 1008922871877861460) (lf 14832804045) (lf 14832804045)) (node (lf 3260687) (lf 104462731952136) (lf 3260687) (lf 3260687))) (node (node (lf 88859811120685952352403462) (lf 1116987273641295896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906181) (lf 7896125297933001785398) (lf 128107668906181) (lf 128107668906181)) (node (lf 61029942616103) (lf 15301689444) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 122055857782806) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 96767358402586) (lf 548899)) (node (lf 90067113590792198824411146) (lf 105559156588568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113263389532298) (lf 1026920777310224438) (lf 113263389532298) (lf 113263389532298)) (node (lf 8781695141208057757862) (lf 1130488177992351752) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647185) (lf 9060433944) (lf 130853293113386) (lf 647185)) (node (lf 62126769446929) (lf 774704905331245084) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (node (lf 61030076833871) (lf 1130500274231050272) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7896026205551422750854) (lf 12483354682) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691372703) (lf 9150593952646429409308) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526963769417) (lf 136352864600136) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007675) (lf 1130512371275055172) (lf 1007675) (lf 1007675))) (node (node (lf 14966579351) (lf 15301640203) (lf 14966579351) (lf 14966579351)) (node (lf 47834058006599) (lf 1008900880974168108) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332690018337) (lf 8412724221582542372950) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 6272586616372495335436) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3506533) (lf 122056528871456) (lf 1105927)) (node (lf 59926403964941) (lf 13690830872) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906480325) (lf 1035927977370370102) (lf 15906480325) (lf 15906480325)) (node (lf 62129454227529) (lf 1130488178260787212) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433759) (lf 85770967400476) (lf 107764890763326) (lf 1433759)) (node (lf 65425170161687) (lf 837755298638151708) (lf 65425170161687) (lf 65425170161687)) (node (lf 1761367) (lf 8412724209487914467392) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 1130514568285077542) (lf 974947) (lf 974947))) (node (node (lf 85231410240267290920763402) (lf 13422362635) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691323553) (lf 8264961094718503436332) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904298930377) (lf 8412724216084984234060) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018049) (lf 6124949611188743929864) (lf 17249018049) (lf 17249018049))) (node (node (lf 123708011454623) (lf 1138800) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486466154191170060422) (lf 126455380754476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17248821409) (lf 1117015860944044122) (lf 17248821409) (lf 17248821409)) (node (lf 3408183) (lf 7305703363693911605260) (lf 3408183) (lf 3408183)))) (node (node (node (lf 109960827576454) (lf 3482023) (lf 8560054953404329705510) (lf 109960827576454)) (node (lf 1433647) (lf 123151745499160) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 900822186095870010) (lf 1958095) (lf 1958095)) (node (lf 1117020816129425608) (lf 1130488178931875862) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879456905) (lf 11543085063) (lf 127556637229126) (lf 11879456905)) (node (lf 34638576115739) (lf 9150449837458353291292) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311441649815) (lf 918844282260521032) (lf 119311441649815) (lf 119311441649815)) (node (lf 958549) (lf 11812118576) (lf 958549) (lf 958549))) (node (node (lf 51129505521677) (lf 14227767307) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235326147) (lf 864785692495446060) (lf 15235326147) (lf 15235326147)) (node (lf 6241869909) (lf 136353133035596) (lf 6241869909) (lf 6241869909)) (node (lf 3227913) (lf 7010483398720960593928) (lf 3227913) (lf 3227913))) (node (node (lf 11476983971) (lf 85769423388696) (lf 11476983971) (lf 11476983971)) (node (lf 12101532535098123517960) (lf 102266795671606) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13134604255219359170628) (lf 126458870415456) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3178821) (lf 8191048005539336503318) (lf 3178821) (lf 3178821)))) (node (node (node (lf 42333143932933) (lf 3416479) (lf 8781505954281794551846) (lf 42333143932933)) (node (lf 12819226795) (lf 7517061144) (lf 12819226795) (lf 12819226795)) (node (lf 113263389507728) (lf 1008908578629353530) (lf 113263389507728) (lf 113263389507728)) (node (lf 7315742797) (lf 1130494776270176282) (lf 7315742797) (lf 7315742797))) (node (node (lf 1745043) (lf 100064887128118) (lf 7969903274725300846660) (lf 1745043)) (node (lf 11658630518499585654812) (lf 8412670146501176623132) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 53332287348821) (lf 1008916274808094792) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466164312) (lf 16845946950) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228128799) (lf 9329000538) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 8412634126500250615852) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690034775) (lf 1026937270790029396) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 118756383326216) (lf 3211543) (lf 3211543))) (node (node (lf 1035923583015338118) (lf 954863182198259736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270217) (lf 112162400469046) (lf 14564270217) (lf 14564270217)) (node (lf 108203214782563847118798886) (lf 126451354255462) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490125) (lf 7969849206241004863510) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 118757591285786) (lf 1335431)) (node (lf 102816082665643) (lf 105560632983576) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 12214550582) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 1130500272620437512) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044590002182) (lf 126453166161944) (lf 108863462883376) (lf 81605370723245044590002182)) (node (lf 105564995961004) (lf 7527091322972686172188) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544308436063486623812) (lf 8265096213702441074752) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 131407076245678) (lf 1130512368859136032) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 48930482233353) (lf 900825487919087680) (lf 48930482233353) (lf 48930482233353)) (node (lf 864796144299327646) (lf 125354795368476) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 103971162662587912732344344) (lf 954875278302806092) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 893021) (lf 1130514570432561222) (lf 893021) (lf 893021))) (node (node (lf 35736342749209) (lf 1117019160754192486) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217821732469624815622) (lf 11543461932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401323098144) (lf 1026938369899003990) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260711) (lf 7305604284502109274124) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3457383) (lf 8191210140623480274976) (lf 581639)) (node (lf 11068532865973856059404) (lf 116555346771992) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 1116992771199991862) (lf 130305886822541) (lf 130305886822541)) (node (lf 7047258185) (lf 1130496974353940492) (lf 7047258185) (lf 7047258185))) (node (node (lf 1187857) (lf 10469212171) (lf 122058542137406) (lf 1187857)) (node (lf 105015642742935) (lf 9150422815860589019164) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470535) (lf 123158187999296) (lf 52232641470535) (lf 52232641470535)) (node (lf 811091) (lf 1130534359494672422) (lf 811091) (lf 811091))) (node (node (lf 102815008792731) (lf 1008918476045942860) (lf 102815008792731) (lf 102815008792731)) (node (lf 140750441922736) (lf 100067101294636) (lf 140750441922736) (lf 140750441922736)) (node (lf 1117012018962530504) (lf 8486529206778466173004) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3187075) (lf 7010393326728413020168) (lf 3187075) (lf 3187075))) (node (node (lf 123708011454609) (lf 774704900767711256) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933166964805) (lf 1116987273641852972) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181475939) (lf 15301640282) (lf 7181475939) (lf 7181475939)) (node (lf 3309885) (lf 107761535320076) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1138699) (lf 3252619) (lf 104464745218086) (lf 1138699)) (node (lf 7449485359) (lf 737304) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 109963645616186) (lf 14966972615) (lf 14966972615)) (node (lf 61030211084331) (lf 1130500273559961622) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1450129) (lf 837769595577647158) (lf 127556905664586) (lf 1450129)) (node (lf 94905178115550791936065562) (lf 900805693421453340) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 118211661586583) (lf 8265096218100487585864) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 1130507971886301232) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805813403) (lf 1035945571099918422) (lf 10805813403) (lf 10805813403)) (node (lf 14161633475) (lf 864785693971841068) (lf 14161633475) (lf 14161633475)) (node (lf 6510321741) (lf 963886876006727764) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 7305658325498614562824) (lf 3195149) (lf 3195149))) (node (node (lf 15369347235) (lf 864785690750451736) (lf 15369347235) (lf 15369347235)) (node (lf 14564270279) (lf 8265006136212335362102) (lf 14564270279) (lf 14564270279)) (node (lf 15369789637) (lf 15033303136) (lf 15369789637) (lf 15369789637)) (node (lf 3211591) (lf 7010510428015306260502) (lf 3211591) (lf 3211591)))) (node (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 8191327237512327004198) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 16643981336) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1035930176393625658) (lf 1728595) (lf 1728595)) (node (lf 7584194605) (lf 16845586458) (lf 7584194605) (lf 7584194605))) (node (node (lf 30238650343447) (lf 12214919222) (lf 8560262136579375169606) (lf 30238650343447)) (node (lf 35738356244511) (lf 963856088204754972) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332287348809) (lf 1026930673317609544) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956300009) (lf 16846094424) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6375596059) (lf 1106010) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 112161729380396) (lf 125907840311491) (lf 125907840311491)) (node (lf 12913153249393756454942) (lf 1035944470044786772) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490073) (lf 7305766411889671651336) (lf 3490073) (lf 3490073))) (node (node (lf 3288653833) (lf 100063074762776) (lf 3288653833) (lf 3288653833)) (node (lf 1663051) (lf 8486457137089800208438) (lf 1663051) (lf 1663051)) (node (lf 135805726957799) (lf 136354877866086) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424597) (lf 8191327228716233981974) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 91270202834976) (lf 1597579)) (node (lf 783720904639398026) (lf 963880277192015896) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124504285601103884) (lf 1008906379606097974) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7047274597) (lf 1130511267736879112) (lf 7047274597) (lf 7047274597))) (node (node (lf 1433745) (lf 196619) (lf 130853695766576) (lf 1433745)) (node (lf 105564995944592) (lf 8412535038512355262492) (lf 105564995944592) (lf 105564995944592)) (node (lf 119311307530437) (lf 8265105220901695832128) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856913457) (lf 1130534359092019232) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269787) (lf 1116998270033264704) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 10469851164) (lf 1581121) (lf 1581121)) (node (lf 119311441764553) (lf 8486466156383682871372) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105595) (lf 1130522267282505802) (lf 2105595) (lf 2105595))) (node (node (lf 35736342700049) (lf 9329049706) (lf 35736342700049) (lf 35736342700049)) (node (lf 127007083520195) (lf 123156845821996) (lf 127007083520195) (lf 127007083520195)) (node (lf 123710025179297) (lf 126458199326806) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522857) (lf 6494001588452941152268) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1630343) (lf 3457387) (lf 8191327234213792120864) (lf 1630343)) (node (lf 11611234445) (lf 117653784674328) (lf 11611234445) (lf 11611234445)) (node (lf 6375989323) (lf 7527136375461634375738) (lf 6375989323) (lf 6375989323)) (node (lf 8121032777) (lf 1130507969470382092) (lf 8121032777) (lf 8121032777))) (node (node (lf 2214731785) (lf 864785695783780396) (lf 111063828348996) (lf 2214731785)) (node (lf 104465886920854) (lf 7822284264148849655836) (lf 104465886920854) (lf 104465886920854)) (node (lf 65427317907479) (lf 126456722931776) (lf 65427317907479) (lf 65427317907479)) (node (lf 2023651) (lf 1130507971483648042) (lf 2023651) (lf 2023651))) (node (node (lf 837756402579759242) (lf 963886877550231636) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1597507) (lf 8486340038001930223660) (lf 1597507) (lf 1597507)) (node (lf 52232909905947) (lf 125358016593996) (lf 52232909905947) (lf 52232909905947)) (node (lf 3252619) (lf 82472499068936) (lf 3252619) (lf 3252619))) (node (node (lf 8265006124671624773776) (lf 918820090991050776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933166964745) (lf 7379535399074901999670) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369789635) (lf 136347495776346) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 127552744914956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 614411) (lf 3449251) (lf 118758396592166) (lf 614411)) (node (lf 4228243495) (lf 1117015860944044056) (lf 4228243495) (lf 4228243495)) (node (lf 15101190349) (lf 954865383100809274) (lf 15101190349) (lf 15101190349)) (node (lf 61030076604459) (lf 1130511268676403222) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1237139) (lf 954863185889493046) (lf 130856380121176) (lf 1237139)) (node (lf 1126004372998013082) (lf 109961632350236) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 135804116066455) (lf 8265105225299742343240) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 1130514568956166192) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805813389) (lf 117656804786262) (lf 10805813389) (lf 10805813389)) (node (lf 46734412161093) (lf 7896107278036934131756) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 116555346821204) (lf 6241755165) (lf 6241755165)) (node (lf 3326221) (lf 7305676339897124077576) (lf 3326221) (lf 3326221))) (node (node (lf 1368103) (lf 94564040146968) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 8265042165009354391606) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 9150621013826612281444) (lf 15906676933) (lf 15906676933)) (node (lf 3342663) (lf 104463671476246) (lf 3342663) (lf 3342663)))) (node (node (node (lf 112711552868493) (lf 94560952975371) (lf 7010555475006696325162) (lf 112711552868493)) (node (lf 4362477615) (lf 7379472334386467536924) (lf 4362477615) (lf 4362477615)) (node (lf 5704933395) (lf 12483166266) (lf 5704933395) (lf 5704933395)) (node (lf 15906676941) (lf 1130514567479771162) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546408279848181766) (lf 918836587893719098) (lf 8781695132953935151192) (lf 84023517546408279848181766)) (node (lf 96111964126363120197550110) (lf 117658213859356) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 48934106505241) (lf 1035937872975020104) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153058410315186392) (lf 16846274670) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10805829787) (lf 1117015862219309152) (lf 10805829787) (lf 10805829787)) (node (lf 125908377215173) (lf 9150539918246993887276) (lf 125908377215173) (lf 125908377215173)) (node (lf 123160269340878) (lf 14227947604) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244315) (lf 7969885227341442498568) (lf 3244315) (lf 3244315))) (node (node (lf 162734700625958) (lf 954865381221548056) (lf 162734700625958) (lf 162734700625958)) (node (lf 58829979607107) (lf 116560447045686) (lf 58829979607107) (lf 58829979607107)) (node (lf 128108608413863) (lf 16643981424) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359063) (lf 91269800181786) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p41858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49c604b83950eca49be42b87d8a4db00d401b8eaca4d73b6c934c5eb068a0e6a904c061241131de1048c76a4cf1c7c38886bd058a0cf418a5265868a498e25e839aa4c30084112525f89b6162292ec441088a496e76f91a31db5496632f83450a82101a900c063240148f68d18f1aa2cf459c914920b247a3af292bc77101f5494e223914d1d9148f677f8273007a1c7c388805d1da6494c19e831506320a8c15b809d02d206440c48e5b009a48f2929ced31dfe459c91482730e22060c18e82a3056e38f472d803d24a205cc06d8033017a08ac12e805d24a6035405a843b012e1d9439f8771020211342258efb24ab12f4777525380ce232432f8ef0a4a3481473b523b80ce47a622480b4a2cf09cc77f871f0e2247a48b38169032206340c48183067a0c54151923aa49f492c04b524790ae1dc291dc06124763b4c923924d807a0132925c77110ae1d92923d2431cb648f670d803304ae03047488e77247a044406d8767231a03ea8b3c27323d20724030923b007a3bfc38f871106320c7405a833d05460adc0ac924303de491c73b8ed30d861af48b3844b0c15459e12b843b007a17fc0268e5b0066036c8b380c1012e3bbc3b2873f0ee2040425e9249889a3bea8b3c6c50d7a388470a8449089a459c71184eb1c4e197c25e8d88a48f396c0b98e76a48b197c731524380b60174739524180c2057c041523f90ce1db239dc0330e7547fe04b91ff0e9548f672d8efb0066111c04b478190861e028f4c71f0e22027406391e8a4771c440e78224a4730f441c252378bc60e6a91ad2250f1548ce18f82a3062948c60b980faa45f09cc162521982be06e20acc159243148b60fb8ee6a45721a43be52298e421c44126806504de489e0e58224a44b219c3ea52238efa48864348762a43f060c3888269065e0c6290ec78b03491cde06d80330e6d47ae38f871123d5486e04b91ff0f154866388813f80c604fa8fed1fd028e018472651f58d7a00ec01e82c523e9485e04e82948e77036c04b87378ec21d8c3b287370e761cfc3c5877d0ee20694098856f01f948560fb8eb6a42706248f1521181be041a907c76d10ce1d2a906c87910a1482e388920780ca481a904c427081d45fe033917e8e871d0c3cc483b90de20ea900c7112401481e1378220a40b1c440318157027d0fa61f48052a407018c900c0e5028547fe4338760a3fb05140a391fb810639328fcc443087e47de78e91a31e4547d638880a901560c728f9c09f063947c601e827323df07240f640538072014a8f6c03d04e607240f7484d8d461d1e3a3884ca3d7027c06791e9867a0c628f3c0c500a1479639186c506fe12b28f1c711062f018c0a14315862e02bc18a51e181620c628efc37b23bb159c25651db8a421c0a0e8c1d10d9146ee2b591baa3b3191437f46f3892a1fec37987498e92218a8ebc5590336164a8eac12902a146fe8df87b0a3a706448e48318a3a31b8c38151cf8dc61cbc38151cda306009a8e5c1cb03b91f0619482b30f821eb643c87aca39302cc2c351c783220c6a8e2c6cb0de51e163c287f790be1fda404c80910f21e0a3bbc7490eed470e3f991c190f220228dfc87910b11ffe43c87fe85bb1c4416e51bd8042008c2e351bb836201f40b351b98dba13ec07c84c2851f0a3c0cf832ca36f09b410f51b58dde11d62c8885d10be207a235c46b014211d28d9c5e10e5212b28d8c6cf09e211e424951af80460e0a8d6c1cb05c146ae16e82e100ca072c137821ea35300e48d3c0cf0099469601c83f300a5102e1a8840aa347019c2288351082546863968706a33f1cb432942e18e220b828cec09d014216128cdd17d0e09466622b818f232f136c2c05195814202c40dd5193807e0eb437283aaa32300e4066804ea31f1f6c8c6c8430ee5462e01f845123130eb42fec5f30bfa1b228c3c0a7015a009a8c2c71d1056217c4385183839a1b228c0c03f08a20eaa8bfc453082545f6370857ea2f70fbc027517988b602d28bbc0e3091945d635f86c709c945ce2269171830a16028b7c72f0e0d45b636f8704a2d703348b4c0390099459e8a691508387037c07941bd838602740de51658072458e1f88050a2c314bc383515f8d061caa8aec5a322b7113423951598e2231f28abc6530c9a1b7c381871f0d910fae01c83eb00a113a6135869a8817019c228840a89c713a436084e2a2ab16bc2d4872aa2a716842cd872aa2a3388c2a08e26a29f139427186e50b05451e033834b228d160e225803f07a20d241d6457f8b0602c42bf514d830a168c8a5c44d0b09452601c80d107ca013a8a3c4210892102a8a2c44b07b60eaa8a1c489091644fa8a0c71d064e21b443787c2a27f0764013513d8dae144c379513b8d061b1489cc56b0e5544de2a8870d07f619bc89ac5430e3a2024899c87910d544c636586f10b9a44be42d882990de20a2896c23122571c743d4884f10e544a636291278d0644962b1872aa2471b040c3818905854486386855107f6152288fc46108d202d288ec6cb0daa1404379511b81d204f288cc6c70d821844305827503d9445e36586d70de5445617582ed16ad444e56682e9151d44462428487004d443e33b910d850e1a9a885c70f05420bcc17182d2a213073c13681f4a20f1534386856f0902150a882c6750aae106a881c2870cee08c2377c6cb0ddd) (q (ReplayFast.packedGroup 6 0x3c34223865f012e3c143b291a30826215c781833f0fb2498a9a9c09d015e0a729a8c18924024d440fb9204a6a348040c58e6725d6062472e825f02fe394405f811f261a05a405880af014600c4388934d012e1d84433875525b238b401480e10282051403a8073082a089c20792df1cc6395432f934f8d3239aa9a6c05d00b2395411e8e2ca5d710fc2218e6323463982908c1450281481676b82ab1cad1a3e12c81c700ba1d9c3cb809703ce178c347869d23f23ca25dfc12f2652491c3bf48a7914e1af402480451d4e07dc7698efd26623af490280ab015e09a477482c1177e484472d5251a5c6311a5dfc2ab022a044477b8e91177e4942902d3311d7a096402e86bd25d63a4490f8ee905824d2c72d82ab022a3bdc5df8e7702fe48125dfc71105a20fb45df52218022025c9108738a69700ec0c092108f4b205c3d252eb80621af408881171cb64bac77b80df007605ac9a08efb26960424085818d05814d2e25784cf1dde110c04b876510ae1f641cc85e30bd61a5477f53498e223ae49a3c065244d4d1606f9340a67f4cfc743533183964cc29a1c0b308e54d0601d818f0996042299fc2d11d994cf62098edea677099475047df8f7e1f7a11ec0610e2208f4110533988764a9475b933784d61a6293cd279012d488e3b1809692070b4404b9223025d229e30b81fd03f618d4314863f1206229a0acc0bf01723a240ac8e32a5d33ae41688ed69c7b019498048a79d4e3b4c13388a71563034c14e48a784ce4c1c0e493311d7a017401e92f91d224ba407a920101be0adc9758ee905a23a4439186c30e421c4471e8167028e2ac455588a70bc20dcc89f52e98d7a1c4472d82c302220bc418c92e9013a0a5411382451c7a051c014932c920700c418f8ea7007a3b4c0e4826725f207bc15193311d7a240c178921f056e4ba47488e5b01b604449879335828a051c999d3051c79240e151831f0d861af438f87210e220b0c19c8ee901ea037c0c0810901a64bac0ba825b05a20bfc3dc88570fb24ccc03389011212240c47e8ef107f617841be88fea667009c05a833f074e10ec1ca8eeea6631c4403293109ccb3a6c732532f85a204ba996c031017201cc025932ba5561d62994c0db01f54c9e168820ea64b1534240856f0a894c8e2b78dcaa64300f497c531f84d20c6298ec05d041d4c6e0ff93198f3a218298bd2fd012d4c561338295013a4a52989c2e905060cb2988c26504494c0638893008f6721bc3d9530f806202fc0b681a301f6491c3c7530d9cee48042b986bd252e0b0a985c27306314c263d2875d902e1d72983c0c9048a0a52982c06101920914041530390ba1f12980c1cf04da089297fc3bb1cf5486e37889a38e3a216c437886c8f3b213c3ce4573a5d245644d187111cee018c90092d901c205048f1814502ae02bc0b4818b14e24bec2b9921b0222012461a89a30d7a1b1407c82ab1b46342474484eb074a07ca90dc71f25c64b94178833b186a0aac97c8e128ae73a6c73286bd0d8a38b47288e671c1a016405d8031009215cc6d184eb07ae34222b9d2e3186a0bec6e0856f0ae6486c0d352fd90861d9a74dce9b1ca2045c7064e9b822a044c7084e659cca3a6c0888e24a5f70274054804c8de71b2c23d850d0a9e1bca3a4c7490ff54be613391ee901721bc40552f787b211ba974d2e91dd14bd61458326a5e706842cb52f181c2050a42ec85f10b94bbe3b48096a5db487c91452eb9cb6480473b47f590de1fd2974d2971ced4b9e1128ebea5c70c7c9719158a5cb1c4462392e3986a0bcc66152e19e0a110478652df80c61c441118221004202bc8f1415982fe056296ec61b226148060c39200a5b3018c38892d8a5b7018c38880291c7e4b66070815b028149060639240a5af10c404352d584ee4b4e2278698a4ab39cc32f8e7e851309ec14491671d4e07dc0fc8e1b1dfa45948f5c09d019a47aa144c2891d4e07dc9588e1aa2a3454470742898e2209dc1448319063a0adc92a92d1889e1a7292ac71f04f60cf435e86c50c0e45342758e5b1df649545c6428984ee482c13d871f0e2202c40b48189031a06440c1869d24860cf49338607062a0a8c5ad8eef1df6110c13f82891cb639dc25e80db25414b3e22780b4a59b09441298ea0a597116c2c252a3888610fc95152c9813a028c04152c788761a62949d2931c9e05ac72852c5812e48843d052c38892104a960c03901a24afe1ed8054a3cf1114220843b00724a7493a8e4707b6479a95ecec523463b0a95dc40f253a105495cc02900e94ade0e385eb03cd4ad606080bd1c154ace066804ca56300e4957c0d100994ab63c792ab90ae1d3a954c03b24214a9e062804ca54b110422292a39d5e468c75652a18066025c92581008f6321e43d8529f81620c7294ec0672346103c2138e42a53717946f7529981860304708529783124a5607091e2a52705b40b98e6ca52312cc6c4528f8e221af40c182c506394a3675785eb1e2d4a2e4348756a513482471952879cde39fc2f591a31cf944ce35d871d22662142942ce4324be3922906c5cd0d76483441352838196020a93bc3db24ed4a063c9927f90d21e8293ec1b50679497e22b925ea4f705ac0a3809700ea49e63b088670ea949de01d804ea413112490452758882111478b47458fbe025c3a2876a8e7f1cfc939c765012d) (ReplayFast.packedGroup 6 0x1dc43c680fd26730694257858b0afd4c5618f871104fe0a8c18a81111d521a3e1798a0684ff0c7c08880bf02b205a4018868f25b639bc02d93290eda1dcc43388430eaa1d9c98a809702b239bc02d831f017e0274057827f1d464c1414a8e33044e4b6601492d8a62b4a8c75981911d520c9499c8ea2a5b7056404e80af03ee4b6c14e8e74a5b705a40fb8111017e00c402d93290ee6210c3b3879726a61d5a96cc14700e549960948b1e977f4cc4766475782d202c40579349038e096404b81e724ba178c34e8ee68d1f0c7c0ca81590e46059c3478bbf00b61c8c0ca815902ce00c40888169177e4ca40fb877110ae1dfc06d8145015e1d5c098812f0a8239a49a48ee3040e06449744e69815e4c1a5dfc159015e07dc73447578e4606540ac8167028a044407a8169015e00c40fb8e690eae036c5df4e69a60e39d23abc72302b2059c05781f70eae4c1c76f4757816202bc0518711081e0204983822124ce4ba2347c723032a05640b38145022202fc07a8169006239bc02d80db26521dcc3b8884310ae1d9c3bf812f02621a3c9048eae8d1f016c0b486bd0a823acc0c882c71d524b8c17a83fd012d05660b480b1015e028c35e8711240206240c5817f0d1e39a49b78757058e05647548eb31d124db49b48ea125be08941138021004a050420981451d5e017c9328325182e3a8c9aa823d108638cc3ad8072a4cb04449b6815903461e44421875b25b201cc7194757816202bc71e937524ae4d9c3ab525780ba016402f924f9c6e48469048ec48eaf38f49b78e6902fe06240b480310eae3afc74580bf0222493c04b87652422215c0019256a49f38f405880af04c61a6476652119cd205fc71e8e8b022202fc0c48ebf26ea4dbc0b4809d015e028c01887110ec21d9443388570eaa1e2c3b880fb2422036418f832502823ae40a2829526ee089c03947579cd205fc3ab81111d211d5e98a936f1cd206240b480310eae000c96d80fb04b6493a3abd31526ea4dbc734818902d202c405780a9014600c438887570282008401180d9082603ec3b988430ece1f6c04b825b04ba07bc7828f0d0bc6181c9328f02a62b02e49b1475782fe010498a935d03124c549bc814526ea4dbc08f930d02d200c404b876726ee210c3ab87bb045608241828ed6a6f3096c1288ed6a62b4dd40c48169016202bc018931526c64ddc04b825b04ba1a647865377a6de39a40bf876710864ddc9aa8a56a6ef4b647185363823e4c340bf80b1015e02fc718920926c63a6298ac14502fe062438f8757044e0ce498a475781724dd49b78e69031205a405880a9006201cc99687590eae0ed442b88690ee21d8c07f8097095e12f412d825d1e063c3430383b0a6eb38f49b78e6902fe062c0c48169013a02bc05180310e223c2474e8ec9017e044402e825b26ea025c3b0876510ce215c3aa878b0ee2484407d831f064a03640018ee302820a540a292d9044e01cc7245375831602c405793731e42468c78d84450d323ca29b9c0b1015e10f42208f1b1e524dc6303869ca6df4dbc0c582a30d1e47bc759536f8d1e02bc051871124c64da49138ea0a6d31a3c95181891d52056408f930d02d202c4057803100ba096c04b876510ae1f649b48eaf0cbe1a6475b536d80524b64719536b806200ac1e3804aa6d31a3c9518e690162028c01891a308263ab419f834b097a0e4c1dd8eaaa6cf111c34c91f8a6cb098c76653638cbe1a6474f5237816202bc05480a31e0a468c2098f03004a0cfc25e923703e94d4625e8c66a4c70a8c8f7c0af015247ba734c68f023e4c340bf818b031248040b480311ca6394472e8e671c7a02fc9758e5500ba096c04b876510ae1f649a882a326c6398c32f8e6b25f239a493181fd1cad4d8e05880af0152028c01891a308263984012833f069607d472f85e326c30eec1ca535f8bc607ba9a8d2010316399c97581891cba1a3c7298e3d1caa096c0bf8e51017e05a4018805d012e1d9c42187bb26a2395c1928302a6a348040c58e6725d6062472e868f1ca638f472a825b02fe394405f81690062017404b876710861eec0b4809d015e0c0c9a6c31f05394be605880af0bf61a72931d2010d1e394c05492f88d1f047c986817f031606249008169015e028c01886bd0e22077c16392630d1e394472e8e67017e097c9759351269a4b6404b8e2d0ec200a44338755266239540708141028a01cc1048bcea6a3480434781f71cad1a3e0bf804126a21a3c9aec0bf25323a3a347d35124c648040c486bd03be0b1c08f930d02fe062c0b480b1015e00c40fb8ee31d1e4d24347884326aa305a9adc44723f14d46057809d26a20a729abce9923463a5a9aac7910ee605a405180310e22044407d80ff01b215bc0a0814503494d460bf935724c600c418f935104be4d540c593311d924cc40b480b1013a02bc14c8699048a3b3471b844700b2025c181876710861eea9acd3311d154d5e04e80af017e02e4718824505314d5612f9263023e4c340c58169016202bc018868f10861eec181521182d2028c0188711022248429a8d263023e4c340bf818b031205a405880af014600c43888e93017e04449988ebf0d1e210c3b98791242303ec0d180d92421498e08f930d02fe062c0c48169016202bc051803126a20aac7498f0903ee078c0f280bf1dae4cc475f805d0d32))) (q (ReplayFast.packedGroup 6 0x3c4a021d2eb03c206040c6816900621c7c223873d0676010c96c805b012e1d9442b87d906464d3c7448ea91d5e4cf47515357864a32b29a7c0af03ee4d2299ec3250a8232b296cc1591c05010e39e81590086380e73781f71ce91cf622392eb02b205a405880a300621cf49869331248639cc92a80970cbe468c2098765250e39f419f834b10ae39ec3ec93608e7b07840c0804326b2111c97581690062016c04b876510ae1f6402183230ece210c40a876110ce1d5405780a30e22380c39e85411d8a088411e822725b2391a39ec169016202742bb858b0b1e4cc4761873d1d8d380e22392eb02d200c402d80970eca215c3ec804306461d9c42188150ec621a43f381e1031a1b0c35e87090e220e3430a933d1c063aa47578541068a101c63685790aee36ec2dd8655059e0b2c25d84b70b1a44ca99ec5eb26624cce76285411b750c8e05880af014600c438883f70826009419f834b044a3b04750853d2579010e22392eb02d200c402d80970ece210c3dd876510ae1f643b088670eaa07840c0818d0162028c19191a3081e104c20a833f0696482499993350086390c0a392baa66b016c7558e330056051c03a404380b600c42f5839500860eec93d8e40a66700c47448e971d2a14f62f59360864705a439b832325ce3c12191c7090e220b441808c6d060a31f419185410a7e14f432e86571d5e381c15682a522651cde38887371d254c5632f8c6aa5d707840c0818d04fe05640578711017e030405c8e6d1d263a7474f8e8f1c6208f49048e8b0e6f3a64168865f0a8231aa0f0c1e1015e028c3888737244e395239bc1e1016202bc9a781e11ca6096413f8e6725d6056472787371cc64b9e2a092db8cbe370239bc1591c9e016c0b480b1014600c48d1840f0826398420a8023067e0d2c2f58e5f00560eec1ca87d50fb2219c42b87cf0eca0da404b848f017e02e47288e2d02be03ca13fc1e102b21af43888191031e0b1c72e8e4f1ca607dc72b93311caa0b4413f81e5179d09fe0f0818f1ca607dc72b8e6902b2393c0c88e5d26623954168827f00b6097c0c28e51017e05a4018871125b61cdc63c52db9cd61b0c35e8711042a31d43d0861510d2468c3b18e630882025a39bc6c30d7a39ac30a865f2346398a13fc0af01461c440e281c7044a39520f0c6bd01ea09fc0f082f1058e1cda947c441088a4d5a39bc1591cee07dc15580af0e6e0b449a493311d7907860f08ee890a7197c75f41e1815e03d40f08852982b06140c88e9290a74a3c74847b990de214c35d475d8eba1e623cbce83030a39b23abc0b10e9f02742d6873d87ae11ca39bc711179d0e3e3888c1705e631b213fc1e11d12061475980af01ea4a3c75486bd058e056473787110d8a078c75082d1179e31b42a08a071d5e03e48d184eb18cd078e05780a30e22489a0f0c27f071e3a9c0c880bf02b205a405880a300621d3c39b87570f1e1e4442b88430e7a1dc43b3879703ee078c0f08e751dc6016c06d8097002210fc19f933c8f2f044405f8169016200c40008003005203f40fb81e31dc6025c25e843f253a3b7a3abc7370e9e1d5c3b988430ece02fc0ac8169006207dc0f18e7500b6025c92e92d51dcd1d5e0b480bf022206a439b819102b200c40fb8e751dc6036c07e856f14ad1cde0c88efb02b239dc02d8111017e05a405880a300624cc499a8ebd03461cdc12c8791012e210c21f84430eb64aec778474f82b239dc0b481f7022202fc018805b01b64ca49878773028a051c42187670f2e4ccc3ab438f84fe04440ac838f0e9e07dc3dc8e791dae036c98781451827051c9828e3e8f731d3c1c781f701ea1af4163827f02b202c405786c30f724c3473a93311ce61a6474392550cbe468c943861518611ee60b48111017e097c0ca80b1015e00c438f805b01b64ca498787730ee2210c42b92db0ece1ee419d809705fe1a641688129177e304c3458c148e9f0e3c0ca80f502b2064c13f811102d200c47378ea901b64ca43a7930f0ee238cc0a288570f724b2411f8ea104b64b5e16882fe871f09fc1c78ea69cd302c405786988e9f0564737805b04fe044405f8169015e028c0188711028e068c39a879105a2210c750875b0442089c01480728e6b036c02d9355025d0e3e0ca8159022202fc0b480b1015e02a401887230e3e0aac73c92e700b6036c39a814502ce39a40d1833b0f1e1e4411e885710863afc39e874f0ee21d9c12c80fd012e12bc96b804b00220ed41c7833f07563c0a96bc09d014600ac780824525ad1cd6155873484ff1c4418f827f05460c5498a82ab1cd21cd697392b902b239e406d805b032a03d40c98111017e05a405880a300624d8c025874b10ce1cd43b6801101fa0cfc25784130afe3c142c5935ca6c702740518029005638fc9b18f00a6bb056473c805b017e05a4018804b0e961d3c43388570e6a1e3c00881a506864d9c78052e7815e028c38881c5038e4b9a95cc19501ea05640c983b525723c041dd83c51e063c1c264859d0afd4ae60ac8e7901b6016c0ca80f50326044405f816901620274018935d01fa1db443387550f164d9c0d2858b08da105421892b91c7d4d9e04e80a3028e38fc9b1c43101094d7605880a9095e15fc2ce8f07096a3c0c1a483aa9cd31c8c0ca815902ce1c44151831501ea07dc7349204a6ab1dfc3be885710d2) (q (ReplayFast.packedGroup 6 0x5a401880970eca215c3b88e911cb60c8c25e8efa9827051406e82af18263a4a2c6d2531cd2000c0ac80b1015e02a405193650826498c1a58e7a880f105420743238062044407e40dd82b2000c71e924324a605a40188e691c82025c3b38843102a1d9442b87710ec621a43f3877d0ec2219c3c587090e220c8c9b2934d1d9a381476283451d2a3a2c97f93750e6a3b242a084070aee31b409885790cb619542c682cf0596037425d9132a6eb0abc0a29304a69b39a4191936502b2000c71e924324a605a40188e41012e1d8c43487a105a24d34107822726e94d36734832326ca0b440ac80031c7a490c92981690062390404b876710861eec157809d015e02a40e28e3d1c8207b4151934d05fd4dd6157936f813a02bc14c536d863e0a529b4c6c50ada1af41c684eb0e2231b46338541097a398a9b2c0031c7a05649b0d30d24aa3a1a9afc65f080d1cd60ac80031c7a39cc0b480310e694bfe0018e3d1d160564739816900621c8c71b8167028e49ec7648735831e395408893290e6a0bcc0d1527b8a822c1a74ac1690302061472a8ec9097a15042bc4e4184b64d92191d2531cd205640018e3d248605a405880af0152028c01883f7081e104c2109209082a0c8c7668ec104c6498c04b4323867e008c012925302b2000c71e924302d202bc054803104b6025c19192631cf63904168802925fe49ec0c08e94a5ff15b41c686bd0e221b1427593511cbd498e3b288570fb20cfc012803107764d7c1ca432382b2000c71e924324a605a4018825b012e1d9442b87d9015e02a4931818526be0c8a931c159000638f4921925302d200c412d80970ec2219c3e7872302ce498c74a802b07760da497cc48f01e5498e12d925302b2000c71e92430062498c0c78e831e264be4724526384b6494c0ac80031c7a490c01892631cbe38b472792f9805649ea931c159000638f4921925302d200c412d80970eca215c3b8876110ce1d2c05780a90222498c73d802b0776012a931d329054607b2929ce69088a3bfa91bc1110e690c0e60a8f0903063a72157c00302b205a405880af00620abc73a83031dae060c0c6819122ce3a3c72b8ee30d3a4be49b8811101b6178c7728edb0782110c25e80fd231e0e62181c2af016202bc181925d0d323b9a8fcc14715550c0e0018e3d055e3ae40ac8e7505a202c4057871106063b6c8d18edf26e23b9c8f7c65f18f91a2e12d82d1001a003c09a83ff04290c0e0ac80031c7a490c1578eb904b605a401880970ece210c3dd876510ae1dc40ac82af1cea000c71e8eb905a205a405880af0152028c01883031d1e1a2c771818f1cae044406d926301f51a2e71e8eb904b60b443888c6d060a15041518edf08260c8601281ec86070e3435e87110d8a06040c28e5709d64d4477142af816202bc34c868b02b2000c71e92430062459c91391ef055e000c71e9167244e1a2c19084bf06051e5e1688c4c897f1104929430382b2000c71e924322ce489c0b48031012e1d9c42187bb055e498c181432182b2000c71e924302d200c474f933f030a3ca48fc80970ece210c3dd926305fd0abe0018e3d22ce489c3458159248605a405880a3006248dc1578e871d3e4cfc0c081851cd63ca406d91f9012e1d8c3b2886910ae1df43ec81350a823c8c8d184131e3a0cfc1a584bd07260eec78a42af80620564001868b22ce38f491392370642490c0b480b101464da425f865f24a6025c3b288570fb20abc73687971cfe06048d184131c9e39f419f834b097a4bfc1c943238162028c0188f212346104c78d833f06960c8a929d28f088e4d82157c2d102b2000c71e924302d200c404b876710861eec9318304854f0abc1539132897f490c0b486bd0e121c443628e8b1ce638149298181030a025c72a8ec90ec61d943b380db10d2215c421877d0ee2205425c8ec5257a468c25e84eb02020bcc63344b981b6150432d8655026a04c42bb8579059e156425f84b922654da692181691cee4b8c15193691d16494c0c081851caa3b2406d92a1097a37042a092bca6d30b448ac5361888a061491e52e7a3463c8291bce3d248647be60a8e931cf23c3475f8f090302397406d92e703c305a40f080970eca215c3ec8f05246e468c1518f03097a4a82345d3610516000c05880af0d32459c38f819506764d8471e92271dd23bfc00191ef02b2000c71e924302d200c434580970ece210c3dd82a306051a2e3458cc2a6cf0a0c663536382224c3a9b0c003016202bc34c91670e3e065419d8cc7064a3ba29aec111265149d693a8f1d087a3c8a9accf09031e39729a7c147064a2b4299ec761012d4bae9048f04a5b30c941688b38a44f4de412a8ebe800702c40578699000509fe77285f91db5078621f84431e0a468c781400383c206340018043808609841318ea880873adc12f8f0c80074bac0f08181031a09fc05780a30e22010c75b8e9f1e1a3ca4001873da44e3b32001c1591d0e016c0b4803123f2025c3b188690f421df4058809d01460b440e3820f044e47f4097813300061504791840f082a49ec0f1d2091c99010e97581e1031a09fc0ac80431d663c2474181e31d920b4439e8441088a48f691e8f208e7b078c76481c702b23a0c02d81690162028c01880970ec61d9443488570f421f6410a865f1e42468c2098f1b067e0d2c2f58323a6c2) (ReplayFast.packedGroup 6 0x47f605880a900620cfc00383ab076a012a8fbc0dd1ddd38260018c159c7a3af2153c767108620543b188690fce1e843be924302d202c404e82a7026604c40068c1505a23c0c78691a326be3c1260ac767108620543b188690fce3b0c95e8e8b1d92100420a85770b16163c76383d708d90a9e0b4809d01460514153853f0ed63c0c74991a3028e3c1471f865f080a1054042476b8e2219761688c6c8a7f3a7c78691fd05a2089c09a800b041d0a9e7458ec90aee066c52b412d8ed6025a002c0dd02b2000c71e924302d202c405780a9014600c40028181030606142c68c130606397c16880970ec61d9c43488430efa1eec734812d2346064c19082a701b604ba153c2d10e12154c25f8f211c0e14fc8ac8301060a195c32e82eb054d12fe168871123dd0c8673385411cc5064e794854123ed04b671e830305a23c6c2a08f17060a104c1518320800b03740018169016202bc0c98191031e0014609812d182a19848d1937125c20b4491b8e09097d48de73584411cc5382601892368cc3063c0c880dd02b2000c71e924302d200c474b8e610cc2036c0889354982b38f476193710cb1304e609825b04ba3c0c9b88f0c982738f475f8ec326e23902096c0050326063c0c880dd02b2000c71e924302d202c40578031012e1d8c434877d0f4219848d193710e6a04b4097800b01b608549228e6a825b064c00287350eca215c3b8876110ce1e2c0c8856d02d204b416893391d251cd63b288570ee21d84433878b0322000c71e8ebf0e6a3a2a330ce611d863c0c06d932e800b00147348661097f12fc74f466181ba051415780b1013a051c3308441253a4db2330c14723fa09147264659a57a11047664005832606440018e3d182600140a4ce4126fd00160c98191182604a40a280dd055e05640018e3d248605a404e80a30062025c3b087630eca219c43488570e961e2c3be87a10fce1dc4919873b2346001474f8c151d321a2c32f8403042610540388227011238c2002c1270aa604a40a2818f03220374157816900621c240a4814724a604441919329095e1204151857f0b1606a432c80050cae197432f8f051c0e0a9a002c11102b2000c71e92430062085497180052572012a32cc2a30e12382478691f725c6198432c82a6a4a74c14716473b828a1cea919c159000638f492181690062025c3b288570ee21d84433878b01ba0abc75f92bd260a4bfa609c14501ba0abc00180b1015e4dc439dce970e6f051c9828e42832703740ac80031c7a490c0b480310e220c0c72f87370326494c77f825d012e1d843b2886710ae1e2c3b88c130e76399c9198e9c8e77304c0018e3d01ba0c0c0ac873724a63bfc12e8e5f248605a42a0935923463a6439d8e62a6b303740ac80031c7a490c0b48e971cc21cee088873a982705640018e3d2486037472f816900620c0c9298eff04ba025c3b188690f420514094935918263c6a9acc145055e03742a0935923463a640a3936da60a391a9acc54101623a5c78b9259828e4a72929c00301ba02c405793711ddd1cde00180dd1cbe38f41818159248605a4018818d0b1a0b4412d80970e6e1d8c434877d0f4204bc005820f044e05640018e3d248605a401880970ece210c3dd82af013a02bc9b683009cbf02c4057869926b63c6c9b992e68e6f05140018e3d01ba0c0c0c6858d04b60b440ac924302d200c404b87630ece21a442187a10f7639a439b8f1b1e52304e74e91a3028e3c84724865f2592089c10947378b1a096c168854123ee0c046098e9723461cda609c7110332281a2c6cf031e12468c2a08f0486074af42a08ec881bb05640018e3d248605a40188e6924a603747438e730b1a097404b41e18cbe3c1206ec30303c21c44636830303c2496406e81690062304c72f8191182a48dc72e4e5f860649649298e6902b2000c71e924302d200c477f8e5f012e09749be8e9581b6395272fcc130606397a609c30324b2494c7348127182606449be8e948607496406e8e69071a000c71e86bd0d8a06540c1818506063afc786937b1cba13ac25e8f050cbe15046c441e183c2496406e92531cd205640018e3d248605a401893592706025c9c0838d0d7a1b1427593771dfd4e0e92c8159000638f492181690ec621a43be813101b6396a9acc1e124b203749298e6902b2000c71e924302d200c40969359012e4df49c0c19126ff3afc12e8f0ca6fb000c71e81690162028c0188eff04ba3a2c72a8ec9097a15041918ec50ee6104c421833f06961f6c1c983bb1d814d6606e81690ec21d9443388570f161dc472f856d0322305499cd35902224ce41914e5f8eca215c3b8876110ce1e2c92c815902d200c438881931d22397c919c111034648cc9944e5fa4b2494c00180b1015e02a40518e670a82398c20992630696397a92cc0dd24a639a40ac80031c7a490c0b4803101ea06349ac8ebf1e1a097404b876310d21f9c9bd92591e094dee0ac80031c7a490c9298169006203747348f0d1d7e097404b80b1015e02a4051841324c60d2c78041e181ba39a41c68159000638f492180310d7a1b14094812526f606540c08183030a0c0c72e84eb1d7e3c3425e825d1b12197c0f0537b982606447348c131dfe06341c680031c7a1af436284eb1d2a4dde12e93759caa3b249a6c4bd1b193a56609818d0006494c0ac8e3d2486)))) (q (q (ReplayFast.packedGroup 6 0x19c059841306960cfc12791a326b605dc02d8031012e1d9442b87d90a7a09a4786873f0bd63a9a29ecf251dfe00c42c68ea90a7a3c02181c0b3049e1af48d186c30c2a4d6c0bb805b00621c441688303012e02e494e81e318f217ac9444303849e1af4361861502ee1c4497f876710861eec35e86c30c2a0c0c75b4e5fa4a6000c72f81e11d29397e1538f251dfe097492991a300ce4d6c0bb805b000600c404b87610eca219c42b875523d23c3490491470892103c209841500320cfc05a8e5f01aa17ac99a8e88a3d3494c39ec00303c3019c22480d703c2104a181c71118f2079418242a7a4a6468c79280030d7a1c4436282a70e7a38f41818ebf04e60c7418c916705460adc18f921f1caa13ac74580db097a4d8c0948c668e7b0a9c75e873d04de099475481f71dad1cf675e925300ce1c4497542a7a4a6019c792935b02ee016c01887210e7a02cc127840f08261054012833f069647a471e826706063b0475c802b07760304153809700d21d8412688670f9e0dac2e481dca3d3494c033873d0166104c012824f0e2247a4132822325223a569048e94a523089c79286bd24a6468c361861526b605dc388926324124a4497fcc7d18f21a2463f529180b600c404b876110ce1d54033840f082a04a403c8e3303ee38ea931d22d1d6d47a67928ecd252202e4153473da4a6019c792935b02ee016c01891e90e7a00f471e83031c82025c8a384491d82498c20951e980ce000c38880b701720a9c112801723d11cf6792925300ce1c4439e929125d7089401292c2a5b300a403b52b98d122c6a948cf2526b6016c0bb82f1008600c404b876110ce1d5435e925323461b0c30a80670e220c0c75085eb18f204a415384490052101c03a473d80ce1c4439e52598e22011450352538a823bc2922c0a1053948ce79186c30d7a1c4430a928d18f1484622a86989e4b3c94969826b04ea3b8c8fec1f71d6547de2f186929e4b4b4c13a826b049e02cc052854102ee016c3a791a3081e48242108413067e3a5434985e30e7e3c367568ecb83ee3b6a39fc03108861cfc72f4e95818202e471d4e5f80621f641ca83bb1d5607dc76c4a059d721d5e0fb8ea08e9f09d4135873b9dbe07dc757473584564b62330c711268d17fe1c984af02110c8693c807283c3006405a419384ee1a620acc71100ca09c4112802508aa104a06ec24f0d31011e227800584e21a62001c0af0162056400280b9000638bc904869926c9000e00280b9016202bc38880dd030606140f0929d03261a6400180471e123c8479482d12629011e0c9871118da000c05780b1000a078434c819301724a7406e81850306060435e86c505a239747868f050cbe011c27292911e0d011e06e81830162078400182d10e9e3c0a001c0b1000607840c980dd030a060471e80a91d86395476480471b1a12cc76383d719da0eac1d883490bfe3b041e38eca808f000c00281e11c7a03740c28ec90302395406d8ec30326023c0b480310d7a1b1425784e50af20f5c4098ced10ae011c3b880fc8327001405c80b103c24a7406e8185030606040018e3d0d7a1c44362858d06060c8416881931e4219842728f1f0966319a330c1e101ba02c400280b9253a064c3a78f168327078406e8185015e02c4001800501721a640c98e3d0606060c2c682d103020c8438885410cbe3c6c3ab8f25022a28120f0c0dd030a060c0c080050172000c71e87111cd2198439a865d0d8a1af41c684eb1e1239747868e3f097a48240f08d888e6b1b1435e838d09d64dd2330c6c501ba061435e8181071a13ac0c18005017203040018e3d054e0c8425c82d10e761cd42a086611dc51cee39d8e09a412392239dc71126a11cd69b48f208cc3001405c80dd030a02bc2a08e49260a06ac98344b99e1238fc2a092ea86430c849048e2c854f3b2471b85412421037600280bf1d2100160018159016202bc06e80051cfa468c9b89364800b03740ac80031c7a490c0b480b1015e00c400282a70302060c0c28c131cbe025c3b1876710d2210c3be87a10fce205439a9371097204c47048e9489731cd48d184b90cc247dc06d813505a24b6c78246619cd6198478644b98e12381475f92bd1caa3b2476680db026a370417384b88e6b39847618f030cc3036c157c2d102690a9e00280dd02b2000c71e924302d202c405780310e220a9c0c8818f182639a4157866123461cd4704877d10d21d8c39d80969c1304c409980db05a2397239ac0af0162000c06e81911826056471e924302d200c432c8735012d0abe73482a70322001406e80b10e22051470482af0a7e468c39dc65d25c114fe74b925924e90abe0a28e091cd202bc058800301ba0a9c0c88c13031e001415781591c7a490c0b4809d0062025c3b0876310ce21a43a5877d0f421f9c29f873b234647dc06d813505a23a4c78292b902224d7c003804aa3ef39747318e5b8d164d7a704ce69015e02c400180dd054e06446098e3d0cb248ca153c0031c7a0a9c7348eff04ba3af2153ce690006037472f800502b238f492181690062025c153818d1dfe05640018e3d248605a401880970ec621a43f380051c1247dc8d18e5b001a036c9af8e629cb747dc7048e91234605640018e3d248605a401880970eca215c3b8876310d21f9c3b088670e96001472d8323022212bc8fe935f1de1) (q (ReplayFast.packedGroup 6 0x196412d805b02ea00c404b876110ce1d9442b87d904fe3c3c015876310d21ce43aa81c70022049c95d427f80620e4c1df83bb0b3a3c42109c65905a205d4153805b000600c413f843b0b121614257858b068e084c78b803f24be13247318f1f01b6045407e876d0ee2219c42b878b0efe04bc483914d1d3206a40a383251c8e3b7c03082671d2931ee13a9370920f398c17886bd0e223abc16383f985562f3a109c2a70cb209fc1a38003087616142c5858905a2096c0ba805b00821c4422083f907fa316448389091d8e1e5493a8e0724be13243b68773229a119c43388431d3e399463d80b50f161e8c13381a904260a1c7734ec78e22000c21d82f10d7a3b1c99b92751d823adc92f82ab058e2f22763c2f100061af438f87111d8e497c16392e3188e453419d4ec785e21c7c3888edb229a3a5c19d874f864a311a1a3c38d087a49d43a792d284ff196412d8175054e016c0018031012e1d9442b8771068e09fc25f8f1724be115c731858901b612bc26480fd022a3c7a13fc3470cb2096c02d81750062025c3b288570ee20a9c3458e070f2a09fa703c0030d16162425780311e3a3b0426480db01fa0454793427f854e000c3458589095e196412d805b02ea00c404b876510ae1dc41688ee10a7a3b04703869303ee07ec13f4e0784d6381a760cf1d24be39aa29ec17500b614f2703c68b05e2000c35e87110d323c7401f925f1d2a0b1c73582ab11ad1a2e22b845b1e390d1e32c825b00b605d401880970eca215c3ec876310d20b44153856d00061c2434584bf1c0e3aac2c48585095e195c1a383928caf0efc2ce8f1e868f1e843be805b001a003c1a3812f042a083c2a982ed0cae44d2755c44d054d1a2e755868b1e46390613a92d28d17196412d805b02ea00c404b876510ae1f643b188690f421df415380030d163b0405982750b1239042c24eab9d561cec32c825b00b605d401880970eca215c3ec876310d21e843be820705e20a9c001868b089a1cf42c48279095e47dc1cd4ec18cb2096c02d81750062025c3b288570fb21d8c43487a10efa0a9c345873c9d570a9c755858d1e453aae32c825b00b605d401880970eca215c3ec876310d21e843be82a700061a2c226873d0b1216141358e41895e0e4c2ce8905877e3c9a39ec003006211342c48585095e0e4c1cd83bf0bc61a742ce8f268cb305d4153805b0e22196403391a308a6104c012873d108a4c040ac822504ca3c342229262908b019c22984130696000c2c2840f07ee0bc408f87230e3e4af4760844507763b349049211229a118c71b816704d63a2c19d81471d720c9455d473d8006114c2c484af00ce104c1a5833f004a468c17880310e221cf49808159044a010c13280970eca215c3ec92631e1a00c41c9839b077617ac755473d88a6019c209833f07ee00c495e873d0fb2215c3b28097049e48447204659854e000c3b48905108a111493a84410cb200fc0329301254a07dc76f82651d292116482826302ea0a9c02d80030062025c3b288570fb21dc44228e3d1d8a3824761925f08ae39542c480db095e132407e81151d8d382671e8345089a1cf600180310b1216142578393077e1cf2422c905054e21149988e09054e05d4131805b0062025c3b288570ee23b2c770c00300623ab492f84571ca6162406d84af099203f408a8eb09d97098c01880970eca215c3b882f1000619840598589095e3b2c92f84c903ee03fe01892051dc2395c08a80fe9c13098c0ba873b00b600c404b876510ae1f6400183451c12198405985890b0a12bc1c983bf1e0316747584e09868a00c404b876510ae1f640018e089d2b115c72fc0d701692116131805b02ea00c404b876510ae1f640018ec51d42397c761925f08ae211472a4e5f800600c41a28e098bd60e6c2578a05889a1622482c2a70ed23b3403293011d6e2efc91648458b12036c15584af25411da622d87690f2b09d434c47698b1a011c5024691887a1a4239fc25504be3a8a39ec59d1d8d1a460238ec48b1b116c99b453d81b60aac95044b98a7a016c0ba82d1097114f605c8e0889733ca412e91a31e3611140338031012e1d84433875509723b8c9048449080e392225cd1a309723ca478d844504ba00c404b876510ae1f643ca858d1e52097478d8445000600c436186bd0e223acc30a81c70bd6079c482839905460aac257810d1ccd12e68d18f1b0776451c78943038bca31d2180c5eb18e908f6132823c854f3bec792800324a60a9c18183010a7a02e425c827303c2459a29ec2a71e4a494c18183011dfe0974033935b02ee016c01880970ec2219c3aa869122ce3b5c29e84b8880f08ac2034691a4a60c0c2c6c003060b099c0f0430182ee016c168873d04ce3a54033873d0166104c1a5833f004a099c12d820723464d6c01887210e22025c2c687650ece1da442b8843102e1f643dd8845060a0c04904824d168e397c348873f050e3b6a72fc2a3007a178c0f8473f80621a441ca828707763b6239ed25904b600f410391a300ce4d6c00180310e421c4404b876710861eec39e83012412451c224824d081e02d463f8b4708ca0a1c76c8c5707763b6a2c6d35b04b600c404b876110ce1d54773806703c614f61158449080f101c96c4303854e494c7928e5f060614f405c84b904d23a5229ecf2524a60a9c72f83031dfe) (ReplayFast.packedGroup 6 0x49d4033840f03c2451c2ce846304ca241c99f8c4e8cb319649ad8f29088a11049738c128cb310ec99b400782ea016c0188007089a163402180970eca215c3ec87710cb23c047708007089a05d402d8031000603742c68043012e1d9442b87d90ee21964780876110ce1e2c2c2858b0b1212bc02086bd0a7a45342ce873724be0b1c7288e65071e06a239bce971e32045c0d281450e6d19660018589095e16140188e070b3a241432c400781ba000c388873b000e035c636897712f602d4168933a800f05d402d80310e764cdc02180970ece210c40a876310d21f9c3b088670e9603743888eab0cba0e3401f80031d8e001c99892bc9d8f3b2406b8e42800f05d499b80dd0af215dc2c580d7000e0ed423940078b1612bc06e805b000e100420a8470914f051c93d400799da00fc01886c30d7a0cfc00383b30096183432288a71b893aae06e86c30d7a18547558c128e77113c0218ec708961cea763c17500b600c404b87671086205406e86c30d7a0e3430a8ec71d663adc758c5791b7612c41c885e51d6233b41f68eb49d8f0374755c12701ba1c4432e8bbe84271b0c35e838d04253a5643487e69c87019413280b498f7019c2074c138d861af478e86151b7637043448dc291074b6c75f473b81ba1c4463682d126623b0a32cc38d07260e6419f83451e2a4a3479142a79dfe084e30a81278bd636ea06ec003054e049c06e80b7017e030405c81e304263a541348061089a3c4206ec2a700061c7c388873b110603741398319229a0cf206ec8830e7638f406e8eab024e3c0c76b91a318f6489c970865891071cec15380031d56161408f80410e461c44133914d18260c7415b859d01ae399476380611106059c094887c98273aac06e873b04ce1a640018305024e4b84609473b81ba0a9c001873b1c864534777925f24cd3b2e3c581a89c871cec06e82a700063aac2c28589023e1c8c35e8711229a09a42ce80d7063a47d416280b509b6018474b8f191c86059c08b814710f91cee39d868701ba049c7818ecb23464b8239dceab1dfe1cec0c98efe8e770a9c0938eab000616242c2933701ba162c257805b00823aa47818ed70e76078c8d1925f008e45349668e9b02d63c1472e8ebf0cb20ff406d81c706461db43b9886710861e2c3d181a502520852609cc130cb13b2e021865981ba0a9c0018eab0b1212bc093805b00623c0c92f84c91cba3c1c06d8173022a048e04b924b01f9037615380031d5616242578585024e016c018812301ba196477f9167088a3b5c39d81e304ae0efc0b581171d27025c3b0876510ce215c3a587d90096001c1c94659824e09d434e85fb25aa3b5c0fe8f0a81bb048c75582a700b600c406e8eff088a3c0476587d910ae1d9404b816b042645340fb8e8881bb0a9c0018eab0b0a049c78b8eab0246037432c843d054e000c2c28127023e1c8c3908699014a09dc1388ed71e0a3afc904914d081e38fc12681671d26118c0a3822b14fd196615380031d56161409386591e2f0efc0c9873b8b3a3c1a32cc123054e000c7558589095e016c0188659012e1d9442b87d907260cfc1a28f150e75196609382a702d61a6413b81e3a29a3a4a091c38d054e000c75585850b12049c02d80310d7a1c443628123060a099c8a681e31dfe49d4789825d1e36025c78b86591e093c6e08f871102d64a4c74982b706393c5e1a28267007a12bc00180310eca215c3ec839b0bc607bc00e80d71d8d3c4e71e85850b121af438886c51d7e19662ce831d056e139a0f1c2670d31048e7558127054e016c0018031266e3bfc2228f131e021f6442b8765012e05ac091914d1d323a4c13481e082473aac99b8eff088a016c0018f1300620a9c78087d910ae1d9404b8123025605ac3ea88670eaa047c391871107ee19640f18069005201d41fd8ab3229a059a780c445071a000c2c484af0b0a00c4780833f068a3c54946865707313c5603384129e27093c12e826100863a8403280d71e2347d405a4f01888a000c2c484af0b0a00c41c9839b077e17ac7804ecb84ae09847514127854e000c35e871105e2049c05b80bf018202e410981e305a23a540308ecb089a3b1c94e914d1d323a5c744925f266e0b1c7288e9f1e1b0aac76cc65f17913b2e1538127017e02e474a80610182084c0f182d1016e000c7558ec724121962763c03d04ce02d274ad14d1c6119661c686c30d7a1c4499b8615229a3a6474f8e890cbe0c02109d14d1d1d078e8a68e8b047a38c2093c65905a2084c09381e3054e114c8d18207023e1c8c39087111d2a4cdc76d929d00d208ac8a6824d1d2e059c0a38a7a9d2b114c8d1811f0e461c4494e8069229a14fc0b38ab883c7049c15382130cb20b44222827f03c5314e13a921084ff019c22984130696000c2c2840f05a2081c178871f0e421c4499b9209229a1674231824d067609fc4838c5316760a1c61e4907877e0eec788427f8e46047c0b387111db238ec74783bb23f1078e03382a708a6104c1a580030b0a103c08f87230e223c5421381e3077645342318e9f02ce47e2093c2a70006084c22985850b1212bc033841306960cfc20784152346196412d817500b600c404b87610eca219c42b87550fb21dc413f8f0f0056049c77083051db64a741158076824f084c03382a708a6104c1a591a30006161419f8589095e))) (q (ReplayFast.packedGroup 6 0x1e06e8007008a295a003c007001e02240a48eff22ce03fc0fb92a482930224007843b0325022606e8711011219740a441e3864a310a0a4c00f02924d6c9708eff1e12468c222853e8293003c0a48275258d052612e865702920974044800701ba000c35e871f0e220b440f1914d067604cc62182c7064a497c74b41e383c647f412e41e3801e09740fb92a282930974044800f0876037408f80030e4610f422181491e123c142c281e3229a019c9049147081e167423181671c7e241c0a38ad68293003c221843d000e0374168814904fe0d1a0a4c2070e421c447909209049a39241158b3c82670e3c6564089801e001c06e871f01124d6c07f8133088a110491e914d0a7e0cec94791a326ae3c12099cecd00ca4c0490a40ffa4ba3b9a044c00f008e3afc04492bd087e1da4764408988861a444228ec8801f001c07f800f0112459c25c4089a5aa003e07f800701ba016c0188149026638f491380970ec621a43be87a10fce0b2c18282130ed63bfc78191a31e0a196432f935f080a00340078415026208440a28227045638fc065808884270c14165814900b600c407f8007026638f491380970ec621a43f3876110ce1d5406e82131dfe1db47828067241211242038e3e8427084c182cc1502650b2e720813381fe19542bc814900b600c40998043012e1d9c42188150eca215c3b880dd05963adc7568ea11dc20c14759457981fe15e432ac65505a2195e0fb8ea88cab037439d457981ba04cc35e86c3071a18540a4805b0062010c04b8767108620543b288570fb215e475b8ea10caa3c047588eb28cab02cc330457982661af4361838d0c2a0374093800724c50b2e0fb80fe826704cc0a4c17502d6078c15341338292001c9bc80ff01ba016c0188711012e1d8c434877d0f4207dc75482d1120204d4099800b028a083c113822b250638ca0a4c0ff008e1d5a07fc00701ba03fc0a48ee722ce3a8c1658edb24b615e475c865f03f63b941ec8ceb009229422bcc26f0cc10b2e8b38ea31dce1b0c35e87210e220e342f586151b7231a416582070cbe082476f8b9124120932165ceb904de4d220a4d2d501ff001c06e805b00623b5c0ba825d1dce098c04b87630eca1d9c434885710861df43d087e70ee220541658edb24b603fc71e8e5b1d7103fe2258ed71dce05d406e8ea301fe3b8c0a48eb9060b15dc330858b013e370422586c30d7a370c239868907b218346dd42cb800e097406e83051c7a0b2a12ec00701ba1c4412e44b983ee3a9a07fc0030b12136c25784c901fd0976023825c860b0e3435e86c30c2a3a8c0938ee685971c4412ed2e918d905263b58ed6800f03740018007007a099c0a4843b0af105260038267000605240ba8f1b243e45341534149800e099c71e803d01ba047c00187230e22052425c921f06320c7418f82a3056e097434c8eff0596035c0f080b500c225bc0b3865f11623a640a38e468597000c7458e5501ae044406d80b5261e01840a38e3684bb016c01882cb060a097404b876510ae1dc422588528973052400382671c7a00f406e8003097215e606b888289730b2c3b5844b1e050c16227844b1e390b2e2258ec28293001c13380dd00b6000c388838d02920bc418e82a3056e12e499b8eff0596036c1828efb0b123c4c257825d254112e60a480070006099c388831d056e03742278eff05960c1492442af855e025a182c38d0d7a1b142b684eb26990b2e0a480070006099c388831d056e38f406e805b006239540f0825d1cc6025c3b682af9d2a1d8a0a4c00704ce38f406e805b000600c42bc93370292025c3b1876510d2215c3f387d90caa0b2c15784b90b0a0c1439b8657068a1db439e42cb80b600c40038e3d0af24cdc0a482ca8af3001c71e805b006215e42278149012e196c2268f088cb71d8c43487e7089e001c71e844d097115e600382671c7a037402d80030062113c0a480970ec621a43f385790cab3afc77f81e10eda3c122bcc05b00620b2e04b80dd0e2219743b38843102a1d8c43487e7000e099c71e80dd00b6000c3848711177e38142bc81e118da37042bb84bb096e3b1416782cb0cb619541a284010aae44ca157c76510ae1f643b188690fce1df40038e3d01ba016c001803109721624257830507261cdc00682ae8973037402d8f291d9212e43b68f20910725ec05a48539cc24d7474b476d868a4d7a39dc71118d91cde3b288570fb238f47048ec4854f05d40bb8f08842703743b54007800e09a400191f501ba084c15380d703c24cdc05a8eaf1dfe01944b7865f1d410a9e00380dd04264cdc77f8269000647d41538eef2346035c77880b500ca25bc32f8ebc854f084c0038269000647d406e86c30d7a0e3499b8eff0c2a17ac4b68e5e8427084c2258eee84273a9c35e844f0d860e3430a8eff01ba049a003c00701ae037400182a7266e3bfc1098f03007e468c7828659016a0994441465980ca214c4b742139dfe084c75442a7800e3aa406e86c30d7a112c22782a71e05001e06e80030d7a05d4003843b0cb216242c2858d0b161cdc29f91a324be13241639237071e1cec95282ab182d1cee0208e071e4e45343b68e9b1d3e219c765453f8876000c2c280dd023e1c8c93a8067081e48248a3914d0b3a118c0b38f0f0a7e3c641e28ad68e6f10ec001858501ba047c388838d088a) (q (ReplayFast.packedGroup 6 0xb2c02a83008607118c02843018b3a000c3888e111c4a4a641928c4718860fec1fe8c3f0a7a10c42318e0d1c3e30f492f83b71c410b2e00381270e7e1c7c19d844f0b0a162c10782ad8006015470b423d8006015470a420f806a05d402d87230e421c441268167055a0b440e382cb047a0c04718822b017a2d0410783fd25890c0618082d1047a1c8c3908711064a311c1fd8c3f229210e2180c0030e22384439a8e0a8597000c9588e16855b05d402d8eb91c6e3a2c0a380bd064a0a9e0d38acb15861e441fe931683c71d9c04b41278e3e001c19d806b00aa1c8c3908711049a059c09382d103c608f42a08e9d0e6a392211ec71118862cf4192822b1c61078e3888e8f1c763b8c0a38541155d049e75c8e371d163b240a383250a822b0a035c0030e22385470b8e1122a20b440f1405580724a9a003ce77000e01ac093805500064b047114127a662001c11e81490d7a0b1c97d8126847b0154003809d0302063c93b80030e4645447138e110ed6385411e816704ff229c70541e1800645443b58e1480ab001c02a806b80064bec70e40558d7a001c05893370d86185402a8eaf1e464a3415380b1266e3c8c94686bd0d8618543918181246636ec16881291d8a2c6c11e816680ab001c05893370d7a02740548055058e01ac0c282ad26621af436186150e22049c0f0916304fe3ab47508eb505a2197c18142ad8d7a1b0c30a80030e461c447158eb71cd63c748b182ab1e5617a45e38c11267e04a411e8167154101ae00380b1266e0274054804d00d50a9e16382ca84ff0aac18082d11ca9078638882ad02570b4476c412780063854168838e80ab001c0589337015e028c388818f00d609fc02a81e11d91001e388800700ca09941128017024e035c22580b480ab015411241278e22001c0328265044a005c0a491a700d6037606b8089889a02d202ac0cf00a901ae35e86c30c2a000c7098e2b1c4245440934055802e0132007d27900ed001e36186bd0e22001c02a8e7702ea05cc1538f051d523afc77f8e5d24be197c30a8f03001e17ac0958c7480ab015473c858d011101562c682a6800f490c00180dd029239dc1828055007e001c70e80cf257d004601f92be800f1af4163871105a2001c75783f91cc5001e35e82c7000e0e34168838f019e004420982ab097e39aa008c2d10e22235446b8bc317920ff42a083470cbe0ffc06d8eb71e521a2c0e38589095e14f408087730ee2210c42b87410f461dfc008820f025e01ac113814523f501560018055097346a470e40558d7a05243618615060a39dc06e82c70e220b4402a8eaf1cc63c8c94682ab178d015618281491cee0b4435e80dd058e09fc1c7844d019e00e435e86c50b0a1624273852300a90c0638882ab1cc239ac1a38300882712fc75b438f80061c447098e0d1e1a38aa182c1490d7a037416380031c2a3afc7508e550072033c15592bf055b1b0c35e8ec30c2a0c14618414385a2244a06ec143029239dc06e82ac84ff0b4438891ef04fe3ca2156c0030d861af43888e131c3a388c71582d10cbe31ac8a8925f0c2a0c0471042a58a82000c388865d1c3909fe2a0876a83c31b0c35e8ec30c2a0c1499941438006385406ec0cf008700ec0264007800e096c12c8ea8800f09fc75f400380064a5c0038e768007001c00182ad1cf1000e021800700060a948d181e1007a38f406e8c53028605bc04484530b0a0e3c90085a31cd9050e8d18067000e000c3888413028639f2209c06700061c442098143000e000c0188e751c9e490c74380c1088a025c3b288570fb2112478a833f069639ec1dd8393095e12f42c48e828827001c0018031240239d49218e870182111404b876510ae1f642248f1500460cfc1a58e7b077617fa0a1c14300464b0a152c2a503c238f415684b8868f0d1c735440f9dbe3ae432f8ee683c3010c15681e0880f0aac08042a580061c4412e82a4871f001c00186bd0d8a05e40b780891ca216242c2836b8b3e139a156c71100c6000c97842a5889e010c0038e75054a09d434e85fb03fa3a12152c04303c3001c70140dda6f2489c75c4043800e4c3400187110292010c73c8eff00c6050c01180dd0cbe4b0c78240dd808603741328ebe8087052400180431c7a099c94a81e08087101c00380030e22010c15280672346104c73e802302850a960a48003252a0e3a021c1490086101c003800300621c442bc8589095e14fc1fb8067081e104c20a802500460cfc1a591e31cf63a1c737928700560eec222839b0faa1f5c3ee886710d2205c3e787390f320dac1b49311000e4c3433685b71c0200c438492431ce6071c95b801103f60ab4152847f241915e635e81490d860e3430a8043080e001c0018031011214fc1fb80670826008c19f834b23c639ec7439287077611141ca899b0fb2215c3b2809701724824717453f8292101c00192950d7a1b0c1c68615000e000c7438e6f0972035c2f5806504ca266405a44b9800e4d820f0c007261a000c74381e124a9101e059800303c2052405380030e224bc41c7c007261a3a1c9989254868f197c72a42cb8596398a182cecd0bd63a82165c2ab186109fe12f8ea084bb018c9784213a44a1d2a0a4c44f266d037600380030e2239e475f806324c2050a044c17902fa399c9008e82801f3aa477f86c30d7a185478185eb1b71) (ReplayFast.packedGroup 6 0x1e7a3bec7cd0f111de63e687788ef7208c4104773904620423b8c8230ff51db641187ee8ed7208c3f1476990461e1a3b3c84f107d1d9642788368ec7213c3f64761909e20b232dc8790cb51d5e43c88388e9f21e441947418f7e206239fc7bf100d1cf63df87d285df205c177473b9086205239cc84310091cde42187908e6b21a43e8471d90ee1c72384c8750e391aee436871c8d3f21ac38e469190e61c72345c8710e39197642a86ba8cb7214435d42ef8f6e0bba32cc0db006648c232bc70d2649195637091da8bff01948db458d807e45122bcc0d522b9022e030808a810f018404341ed807a07b2206c06708191046033841083eb00f40fa41f1807a07c20f7c03d03dd07ce01e81f2844b0194112421d80ca087210fc065043d088603282208447019411143ad807e0eb2083c03b020d043601d810c821f00ec087408580c20212041c0610105042e01d810a821300ec08442df8e220b7a16dc71105b515de031911a827b018c09e413b80c604ea0a0c06302810ebe01f83ae876300fc1d843ab807e0eaa29fc351230114f601e9108897f000c71344b980063892209c0031c2d103e0018e14880f000c70843ff8006382a1fec0031c390fe60018e28876709dc967438f8cfe1caa1a3c11703490c1642787a8860710d48aa43018e624492165c5270dc21bfa156c0df00764bec08342a78e62449a152c5a322e509fe0c2859f037509e62d181bc847b00fc1d941e1830a16220cfc8170f7905266e0926522b104ce3df87e882570c6404e829c824f219c3bd4007800e01ac07092fb23c501ae0018e1a808f038401340079cee01ac003804700063874066924c80d7011c03580cd249a001a035c047000e38f48a681e0809f060405a4047800e38f401e8003008e01ac70e8f051d7e390477f865f01a2013c77f8ed70006387436186bd07e20f6c785860b1e061a7c94d406b8e3e011c19d80071c7a1c440358edf1d323b14192879681ff07240ee406b800e011c38f833b00d600f4957406b9c7a000c70b806b060a09d422d8698808f000c25c8003008e46a471140478292001c8d48046809b0e9427340479c7a000c71584bf1c29001e0238e6f000e39d40018e0f01a207e48b28e84808f011c003804c812f00e40689162809b0134754405180720142026c0031c3a034476b81f922ca3c2a023c04d229a013402380030255011e093804d008e001c00180ff0602067c04b916b1c4d025e220873f02ea1af42a0813312ee0b1c0c092b300b6025c107c0c72431025e4ba8661256a027c04b81c10ece162c42188150aed067e026916b03c104ae8b58e22824f1c7c003833681ff000c8b58e2a809b011c003873f0d7a1c7c19d820f009a3abc76f8e99006a0c94061823d1e42063c163819f1cc5013610780af000e011c026818f0cc21af4163871f06761cfc38880ff024e3a247458e9f1ca20aac0954127826605d402d832501864b941fe83470066025c3b388430f76049c32f8ea1033f0aac5ee412782ea3adc76682ab25ad03fe388840f25d24942026c71f000e0cec0238127009a3a8c74780ff1dc600d40cf420f8e3e001c19d80470e7e05d402d8003041e388c7578edf1e463a6401a832501860a94032823d1e4209e4034844d0b0a09fc3c888430ece479c04b42799d321c8c7238167071d08f60018e2300723a640ba805b0e461c449ad8097195a31343b0812910ce2b443c58167034e03142c7917b1e3d083e38f80070676011c107823d009a09e4153800300aa3842153c0650e7e05d402d8003064a030c1538eb71c264a94226858504fe1e444218767012e00cc936925f1ca50a9e061832500ca05d402d8035054e110404b876110ce1e2c156844d04fe1612156c17500b6030c01a8441012e1d9442b87d9000611342c484af0a7a383492f92691c410a9e01a80c3064a01940ba805b000638ac22685850b1212bc13f878f0f22215c42187710ece025c21e8ec101b6101a13fc58b018a00e40d381450606021213cc56d0e7e05d402d872302ce198405985850b12162c25782791d123a7c9478e31006a02f404b853d0eca394442b925f0fb249a474b427982ea016c19280c304f238cc0a388a9054d09e60ba805b006a0a9c0a38e4d088214f404b8e2d0eca4a1442b83450bd61f641cd404d8e3e001c19d804d00aa000c708915126ad013633080ab013e1c8c0b3804d0006384413f8e26847b1c7c19d873f1d463a3c07f8ee7006a067c77182ad006a05d402d8e3b0176025c3b288570fb219840598589095e14f472b925f24d5067e39f817500b615046568a570342067c2bb809725fa2052107c71f000e0cec0238279047a049c1828039041e01840628088841f001c023871f067608f439187210e2209340b383f90596049c38f800706761cfc22685850b16083a1fcce8b269e38da1c7c14715a10c1600187111c563854708865f05a21d3a11ec711081e4ba463e4047808e39a411e42cb9d121cd4719423d800e000c11e8e2322d60a9676282d11dbe1c7c19d8e99064a1c44626423d847a0b2c8b5914d00060a947134301800645ac70b42cb800645ac70a423d889e001c001871f0e220cec11e8e131d423a8c744803901a20b441928c4718860fec2a08c3f1d660c0c2c2423d8e3e001c19d844f0e7e049c2c285890b1612bc107823d05a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3cae23d84949e5311e427a84949e4f006c0794f2587f6199a791c72902cd39c62f886c890231c3c032806305ae39c4408484d909a1a42790c6910ec2172a492c92511f53c7e1268f1d814a026414e42d38e1e0b941694f1b8d221d1c352496f825225ba464cf1b133e19dc4644f1b8cd619c44654989931219cc336899e93132624335898a9e033c04808492585e6249278cc24705313c5e33888ee8f5700a4025932b0f5525f64a4850512f91f0617186d705420bcc3e047498e921252789c6e10e053c4600d80a3020d3c3e052809905313c363a386909e1738743454f099c76124a783c6cb0dde216c782c8290d761acc2e64f0390ca1bc2780cfb5028e409a77dc26d039e07ba778c0d304ce0a62777c2671dc50b4e33882090d3e1ec416941d383a61b22772c80b103a164a771c1c903dd21de1a488769dc3036c0914edf80be10fc3cc4edb83fa418a76cc18905b204ea76bc18301693b360c280b49d9711641d84ec984ca0a62763c44b08dd3b16132823b04413b0e0118e8f222203ca760c6330c5a33fa75fc6731ce93af631086270c3633e275cd12f0de13ade17483289d6b0e740134ea980763aa22e8c5b70ba13ace365911705d2268a758c2e9050e4502757c6a31d5b1d1c4304c4398860e4a755c51b0e7e1d4a754c03f09c53a8e2a084009d3f08ac74f4ea18456314a74fc07326124c72097c17301b604ba74ec26905293a6e3bd87089d33019413780b49d2f10d471f41238066048a747c5c31d171b9c3644e898142027c34c407f85261a0c03f824c9d0b11142f28394821f061c072810e9ca711447294e8385e239ee10382da853f03240434297853e027c14b4e79860e0b6a73bc2690639310606e833c955b2ab41758c409ceb16d42e64e6d88f213bc24a4e6b8b6a4832733c72f0e5539962b08c749cc715842564e618d7a1caa72fc4ad1cbb1b1c2f04e5b84de0c6a72bc45b0d35395606584709ca70d441d64e518b96393e3d0883c9c9b1a44724c7470d4d38fe06580869c771dc43844e338e5a1caa702c66d1c0938c63fa88290b961adc2494e2f8dd213aa716c6e9058538ae34887670ccd38a670f84949c4f1cc40da83389c4b1da43844e23903a1642710c37f2365387e3b88863238938763fb84949c3709bc18c4e17903a207c3fa8e1590ba125435891c49c2717042df80269c0315647004e118a0a1252635c54f18d5383e98183289c1b06cc0d680b49c170a1c11a4e0993461bba703c1cb043d107602f80590839381602f805d19d5380e42e883c9c03016c02c82eb033a054a6dcc85d238933ae2db866698eb1cc43954c6b88f61522634c061018e02d232ec56b237602d4030816687a70d241e983aa85ff1d9432e417d82fa05cc17f417d82fa3f2c0bd901c82fb05e40ba817d1f9d0bfe0bb81751fe102260c280d50111067e12a832525de067c17f4c53817a105c016800e989f00ac1dd83951887084c0254c3f982a42941e290a0982b0eec1df90a2982709ac9684c118d0610e25e1c269053120de039883703492efe0c38106972303840bf81570275208e1a484db10452cf614c8aaf816611ba528c5ab0e550fbe1f7805092eb06442c3496d81ae0a62483c5c70d91241612292409207118c02848a986aa0d4c3644249a482057c12488a891ab017412d8902915310cc8aa81bd114f0ccc395488388960eb243cc3d7076121de1ea83ac90eb00ec0c680b490e7012c438d32b00e921be2d181c090db063c083486ba47e4872434c54d0d15219e1358294809f00ec027485f815e06e242bc0d70539213e19780d3109d2156059846c90a7159c395485185c20c62427c2690539211618580b481bb09a40c880dc9057064441548438a3e120c8ef483f86820e4a1d9c18d00760eca41cc10900460eaa41bd28b0f1920ce3e88386905b156c38e42bb85761b22415c27722f1208e22b83aa9043112c1d54819889611b240bc09f013a0c6240ac24b0e5510ce065816508660212408c7b10d3d201e8c181dc900b1e6490e480184ee1a6a0d3c78b034d1fee1a4823c8fdf135c3df47ed88b20c0e1a483ac837f021418181be8fd3112c11e47e7831a4aa23f2c7910e391f8e33986ba8fb3032c21880868fab0d241c347d381aa06ea3e8c34f069a1b223e5c7cb02111f363b687088cb3044432c47cb8dd20b02007c059001d1efe01f91888f7b0d448c547bb80ba4c9a3dbc05926591ed638891aa864705b419147ab80b24b62025c0310095199e38586668ccb1c2c33246638e16198a2a3c70d0a8d150e38685428b9f1b342e745d18d9a1742097c05b025d01de02c807684230174108413180b604c209ac05b02690e5e01b8396872b00dc1ca407380b201ca201c05f08050e4e01b8392873700dc1cd4399806e0e620f3c03503cd0406019810081fb00cc07e40fb806603ea200c05f0801101602f840480eb016403a407980b201e224bc6cf092d126e367849a89331b3c24c44958d9e125210ac05d04291bc636586f085a71c3c16945498e1a15222a2c70d0a890b5e38782d685ab1c3c16a46f58d961bd2249c6cf09251ea688a91128f4f0ba488145d38d9a174a2e5c6cd0b95173636685cc8f47217c40047a190be20aa35dc86f0d751e7e43787a68f33219c99e479790ce1f923c8c7cd0f951e263e687b48f0f1f343d5477f8f9a) (q (ReplayFast.packedGroup 6 0x109423748958776000c1da80ad013600fc01d859d0b5a16942d58ff520760444444872b06c611bc33f8894a42b184c2ce83b50b4a16ac90a84a921854856861800300320e1c1c78382a41b1bbc32d8858a413044c25a888ca40b16dc33685cca4031b1c35f84e6a3fb44e40794613876a45ca307c6130d7e183a8fdcfe1022240a28fccfe5022240b28fbc4af0b0d47d61a28400a3df03e48f4c1e51fa9479e33d85d2a3b703c40dd51b781f23cfa880c6e311b543ee145832c989f0d0462750f990ae42aa853c857214d246608a888c910f221c87c803b007e138c01e90db219a3f9c83084b512321b7c371895792ae07944704919a1b600fc866803b1fce12d427180ab0e061cbc4af891910ae0a2c84d50f9815a02a42c25079a0f200ec01c907b9ede044c79f507980723d32475c111205d221e8b9889d015202b4293858707da00ec83c91a7236e23ac4438956a0f302b4055803f007a178c34d90f920f241d42f2907aa1f3440487c85e721f544062f485eb220146ee86685eb21c546de05680ab007e00f436f91ab8d32184a8d3c03d00761b8c162481b903646e28c5c03f007600e47f18f6b022240aa8c4c03d00760b128c0c5bd0c2145ee01f80391ed645e60fb909690371ffc40d5173815a026c239516587e601428b1c341076e0e4a8aec569095945668c383aca2a311641d65145816202840e0513384ae02f49394e9f84a23a7a080c17301b6040288dc489220b0d64364508784b2079a062c0c500a141be0d0906d9c1e1bd2834c5231d52447a12ec25d02cd419e3b3880ea0a3216c41485caa09f20240a950098e221caa7fcc6d30ddd3fc62418fd78dd21b223f4c7e907e93c5e29691de9dc30d8c4cbc5b70b9526160c18e9892fb0bb44be48938b7a224a4bec67d00e21a443b1841e92571ba427047cd8aae1f3488248f18d1216ec33148ef8d06020412648ed86e6009a474c67b05d20a0c11c4897925626bc44b88ed12fa23a475f892b11e226bc44b897d11d219cc47688ef0e5e20a442480a501460c7419b827b0d4525f60ed806c92bb431c7ba83bb21a1225e03681db11e21cbc44b86e11116256632688da912f3c444ae8897014a244c051806500c6256407c8fdb1f920b4418e8fde92bb01b40ed895c92df3d4c82c83bb20b525760f288f112de029c0528697122624ac47889af003a07b478880a3003e0194370823d063a25f437d895d134e2614344905092bb3f5c837906720d21a2425a895c930b018c168905f12ce3f1c25a900292fb0194031904f20120b44836496f8e5e236c38183ed0c9923c603688f112d3076c3254949a08e417432f906491e324ac052801d03da252447889411329252649580a7014a019c0328949211a435c34b89930cbe43924a4c92b014a029c34b80a5003a07b44a088ef21c9250e3d0884a91df1a24477494183ca418a49cc625132d24ae4d7892b0c4a2672495c92b0dbe26bc31d89b49257185c03688db125626a431a81db131524ae31d861711b601b4473c63103b6263246fc6df11b71cbc38048c99fba414c1559092917342347df822b213901b603689129167157479448938c861782036c89300da26d2458c6cf1e1522963b8849491271cbc05280a301320c7414c83369117149c789488781f23f9a440c9850ade25ea43ec0a5102300740f64789814e026423942d585320cf2169ce9b0b2508be2928f1280db23ec788901d11a601b4169887d117220441178e6512d108be36580a500c2019400e80630aa604a415082e50e1e402c7c98fc9045e1c743c482d5055607b47ff481191a601b478882d311720a8417286cb0e1e018403186690e4a25ec2a981290e3a20447c98fc90f1208ac16a900f05e20aac19c8ef11ffd21f60368f2705a703c416942fd8ee2124a169c9371286224c47386d70de625a2036c8d300da0b4c17e82e50d961c3c07888b110fa153489e885b0d7619c445942fd91720bf42aa854d12810bf62c582e50e1e0bf444385051101221e4458671129122060ca911b0b2b1dec2cb42fd8b160b9438780a7014a028c00980630cba221c33e88db11150b4e17286cb0e1e3c5c45280f111be155438487711102155416942fb8aaa165a169cfb511c901b603688e5025205142c580a30132018c7fc888080db3c4446988c90ab201b436588d305ca1c3c33d86bb10b644f4450406d8dae15642c582e50d961c3c033806100ae01940318ff10e121aec3bd885b227a471428784f912560a842ac820905a6402c7ed8fa7210e0bf417d806d028e3b8421f8594925713b40a2806100c625f44ae892b090625bc8ef89391f253fc603380610cd219f43388ff1132225242b383810871232646985050ab223ec17286cb0e1e445c42d88c90d75446e17286cb0e1e218c38491171e2d3fe60dd819b1ff1445629484aca2271b5c898493780c2018c49b404d8dca013249cc0711271442604c9168a20718d44c850a59b721a2a851c2851c933854724886093471b2c4d150a18b6e173280ec0a50146019c18e80069347268c70ac63b0de125be4b788b2926f15940da816691b7155446d49338dae1bca46dc6cb0a0a1c2434587711c29222e365888b11be250c4d1913c910f0b9438786cb110e236c49b913d10ba3fc4345855501e224ca7f8c67112713f3e31885cc9f970fec2a14fb58a0e) (ReplayFast.packedGroup 6 0x49d628184ef19c149b670791169c571c2c715526b8ce61c72934ce4f0b99499e3358de8a4cb0a2c726526384ca0a72930c85b0ddd284e0cd8a12a4bf1e140a8525d8c5e3b8292dc4f71aa9492e1f6924aa4b3073c1368224a4970f5c307519b87b2185432551618a0614142778ce4a267140c2778a1ea22b13e45184de59bf219cc6f250f389f2429212ec56504b925f62af897ca0df144c8374837817620da46ac17511a9196605f8658a0ef110c83b50518c36414274fc0bd1d3d424602c9132928318a44a04347817e0d1a2e8c66d0ba1166e17390f2898313042cd4fb58a9e3ed2770c66d1dc13b0630d8ec0883b19d420e47bb84b61eea3dbc0290f6d3afe8d0919a9d0f158488a4e7f8316424273ec18b027939ce0c0810891e319ac4784e6f8c323afa736c5551cd92efe0728bbe9c7b1cb48b0415980b6017c73f91a31cfa01747398e3d1cde056474386c30d7a492a92ac7110282008c09f80b11e2a0624003513d8d9644f2117c72d045d494e0c58576a03b1c4480e52518d6e1522926c09f0142087c012840ca49717ac30a899a87a7115c26483d2a49307240f652418e521c9492052438a561c0a920c4ad247b1b04381523792564d2a919c51f095948c630f867b1ce93a4e13381f2988720a43cd40099d2600040048c42a45b07240f84e039c064712756c6a71d5a1bd234bc45504e21a5a843c1c7210d2ab655682e305ce2afa913caff05ce319a90fc7f50929487686b90e50cbe42322e8c3650ba1486690c921d0cea19cc69c521da432378c33c8d44a43319ac337866d1a7548565bd86771af5482637486e7075d47e631786230c72377a8eacd030d1234228b2c6e70b7a182a680c63b0c4a34028a8c2e104761ed287cc63d0c7633ea75ec6190c5e18b46804cf599f63af467a50f792861a8a879c55323a943be36487d121db171401350eb86922082874c2e10639429e2fc91508bff073c2ff486b8bba077432982410dfa1684395842d08d5033606691648cb305cc088886b0cb1083e0c0820ea123114c2c24695831a0c6a349c69301661a52845c05b01b605cc910507989ea13ec2808d6aa0ef016c01b84b102ee1d148b140cf819e459283ac6790b95414636985b520a21bc2839c679226141c62a7847b092540ee33986a09d373a6c2cb4ed98b3a161a091c16d0186048a444c32d0b2e1dec3e4475f8cfe44e22d2d0e321aa197c84545a18b561694395417b82f612f407e447f850e0ba4196439ba51601ca129c5ad037500be20b8074801f0ed4056809b001e11ca00cc5db0ca5003e00c800f0b4200e42d68f4c803311fc00780190b42094c1da803f007205c40358f6b1ed2110c1a085a5073600bc4448f34805f1d7c056809b007200bc00a8059017600b4096825f04b211bc7b38f5b082a01d40a281471db23d121cdc039007e3dac01d8f3f097a110c05680ab0fbe0e6c2f185eb0d363dd2444c5ab0e5602b404d843508dd184e01f803d0dca184223fc00f007a00e47a9400f807e00f423f905b0b42003c30985ab0b4a41da007c889005611fc2d08253076a02b4055809b007e00ec01780171fc6486481d817b08de432481584150d0610d421f80bf043e3ee48428259001e08ac14c9096a07716b48b94889803211fc01f90bc8e83218437a447f8032168401d83bb08fe184c81d8fe088ff094c1da85a100320eec1e09071097a110c056809b08e622340bd84ed0b16149428e889b11121bd442d87f5092e11fc23d80fd0aea1d043ba507180763f8281dc1110b5a40a281cc2092215294601f803b0d8e1afc27544a58ade258a00cc3b5003200e403585a1015a026c239907114a100661da80190b42129421683829fe73fcc7b583c521793fce1df83b71ed13f0e1dd90c0982b159460a4c3f8daa471260ac56101e524660fb90988b433fd4129856d1d520ed4056809b007e00ec01c85a11ed63cfc7b783b71ed211cc838915524123d322d0cff50ada3aa41da80ad013600fc01d84730b42432c7f184b3123116862b68ea9076a00ec1dd83bf1fca430425e907122aa47e4446459b8b3643a41e490ec8b370f141e390f689830eec1e083bf21e5094e1da8613098241e461f83bb077e166c12983b507760efc2cd85a1000602b4055809b21d611ba2cdd2270b3643c2129d079187e184c26085a1077e0eec00183b5015a02ac04d803d007600bc00b872b20e243c47f99073182a168c90c80c104a640e423790ef02da10543418435087a087c7e1903b212130fe260803f187e432a838c0ad0136485261fd079078a184c26090750b36168400183b5015a02ac04d803f08de429c8388c3f21d7457c14c5071807e00f40fb9070a07700a481d50a781360ed4056846f0c26130483c90750b361684217907780061caa83ac5a100060ed4056809b007e43d41e290eb243e48722d0c0ab007e1cc483a90770b42429a83bc73101560efc2d090f8a0eb00f483a83bf03ee168483b5075807e00f40fb85a120e9489e00c84ab0ac60e0a83cc6130982489c2d190791139489e01c8f70a43f006421684ab070548763959215885e11ba260c613007213042ce8f70a07708ac0074ff5807201aa44ac54f1e5513063099215078e0eec44a851d0a5613b401f803b0b3a16b47fa903b0222226c44686d50dde21643ff84c10902223a90cc0ad0136))) (q (ReplayFast.packedGroup 6 0x504e078872f28231c0438386e10a654fb69f68d08a81f1c2c932540b9af2326c5c08d83281633728b9c67f22e64f742f0540d8cae348468a8d5aa80b357c9c486bb109237ec6848df10c465012a05c623221d502668e8d631af2360c1fd88f09abb1c2c5b987090ee61aec4249409281650348878d5ca81b325468a8caca817353468a8dc2a81350245c04e5b85c2396c16e54098e161aec4248d791936360c3449407850e1a8aa02cbb51986443c6fd48478e9e211aa01d3e11732374414286171c9950063448dcea7ff1a4c84f53fd8e4a0cf29fdc35f23614fe61d2868726054fde2de93f2a7eb09d40f653ab83964eaa9f9c3a526054a9636a92a49a4706841964d139a46344a9f8c47b07f6140c1af849308361d8c3fc53ef850e0cb29f6c50306be4cf223ac47523894fae9f5867d0cde2dea9f5cd170ce22da29f4cc6b1a9e0fec6fe4d5d96ee2e5c68ac47b2241344e68a85570a9a344a68acd150aa235729f3c5bd1d154e263859388a7cb348c6798db127be142499e53e38c7e33ca9cdd39b0cde19c45b553e1a7c219bc3388b6ca7c334c433e8b98a7bf34d41af8cf2a7bb17042df93b8a7b71414284850d1445485690a866b0ce22df29ecd1a309c14f5e6b6850f19b94f566b6851314794f0609c813700c617042df918727824ee29e9d34b229d4f362e09370a51b0a0c1935161850e3932678ccf122c24a349e652858a9e4a126b5c1cb277d33c66b593d319e14efe9df93b89ad735446b584fd19ad4f4e279850919bd4f461d5860ea79f018c00e937099e333c42788d929233417c48c8f6ea79b356427b8cdaa7971b5c3698c30a7934c94183813702120afa711c6570ade388a9e3c5bb0d121992852c6cb21494f1639285e0a787102423953c18b0a29429dfc0ab043d03260648298a77b018c03282dea777144c27c850f143d4ee601393b782724dc29dad3b50a02145466f53b5944613f452053b38382059a9d8c0b301420a629d7c70d0e1636fa96dd2db08714eb61438326a757099410f53a98d3e470489053a78e2217043645385a70a19c43358bb8a6ff15bc711910696e74dfc33786710cd62dca997c511265d4e969d28dbd0ce22e529d2c66b0cee2e4a9c3d3870ce219ac5db53a3a74619bc3388b74a7472ecc33e8d46a7431904382539f8ce219ac59a539d83620cea9cdcb930cfa349a9ccc5c10b7a45629cbc66b0ce22e6a9cac4830a4212b29c9c6110c1a11641d5539183220b729c7c67f256d4e3633f9346a7171abc33153898e1a370299ec70d26794e1e6fc867717654e166fd86771769357e2aa854d1abd43be38890eea65339e41839328a6ff4dfc6a2867d17614e0e2ac855715c54e061a58410a6ff19d433b8b709b5f120c6d747a38f4620329bec6d718694dee5da867b1bcd4de62408542a0cf15bc6064daf8a42419a587c6e70b8a1b22582cb051b5e154c5874b058a9a15645825377809204729bac5ff05b54db636386c126d94dce174932ea6e30b8416e826f043d2b0e561854d15894db60f486149c131b2c704536986ba3ae29b2c34b07094d8e36b9072a6c31b4c6a1535f8dca1b229aec31105b534be69785570ab22b82697cd2f0abe2c229add35b1a6a157c588535b8aae156457353599ac6154468e53578e221b8c3644eb98cda3ae44cb53558cf61aea9a8c99705fb0bf4417534f86ca0d8c667534d889231ea9a4c3651e114d1e38891388f8b153c2ad8d2c8f431e843e2533f840e0b8299ec47b1e114cee1b28e30a6730ba43844d238a9e156c2aa8d22a2371ba488d53378dc21b22675c20719d54c3e987882ea66b39e418386e326514cce2ad8690a6631d3c42c52dd8b6a1b4c96e532f83423a6a996c6e705894cae3c893129e131b3c78453298bfe0b02993c6e5074a1382882c35722092dbe3368b6ea64b0c1c16e4ba3974619ec33c8b7097472e8c33e8d3896df19c43378b6e991b11dc24a4abf991a157c55f53178cde19b4697531581960212988c66f0cda2b82987c7710935171e1ac85c6a61b0bc419353098cf2414271dce3b09354c0e372860aa60305fc0c182dea5ff0c4c16d52fd85b6062409e52fb8e1616dc3369185a30a1732978c35701d2461c78a5237a46e138a975c44908e54ba636f8614a5cf028478a52e5833a066452c52e38dca1852970c0ed004d4b6e2248f149427284c56352d981620c6a4e6c19d1399011e03384ad0696011a96bc62d0c5e341a96ac00f125943ce36a90f2a59b0084011822501663c5295ec0af01624af2711c80b1c454a6e339929aa58f141470886f4a58b047c0b352c38c7a1a82960c46501694afe244802699d719b467547578eae211a94ec3591e29384642d87f51c21494623980d502cd1ee638585bb0da61ee494e50678dc21382715c4990d571dc441746a99c561aa4355866720ce1522715c69f1c56470492852bd844a009478a4e038da6380c47852bb8c423fe295bc37d11254ad61ae85e0a5670b0c957c18701ca04f28e1d107238639b2953c0d508e54a9627990a4a54718b4351529d90b61bc294dc62d25331aec94bc85b0de94a3e32085bd251d4a4e41d88490d414a46370852709c14a3e36f860aa267141c899528d89f2143c66a5289804e4a1e24586c8a50b11ec63591c309254a0e8e08c6aa4f702bc0e052798d1235e293bc3910bd9) (q (ReplayFast.packedGroup 6 0x1f3431086d30d1236e442586a08caf11ec2a693cf13564f74352880d0f6a076408f93b90cae31ac6d383f70eaf12241ce835a8a870b4c2a18b73176a37ec3ab8a708a870b4c5b985431b862e5c3ab8a568a872dcc0788d1305a60a049c485431702360c51e87578a2636b22a1c47b0a0a150c3ab863b103f1d2437a47cd9b5a2eba3abc47b1a9a29d4352880d1a2a047c992893318711a962828e1c8a8714145b986cb0a861f3428286cb07f6380c9bf87570d4a190c5368cbf26e62eba352c5051c061b2c3528ce913d22e345d781a1074a165c981881d103e1a1c41d938b1b7133a65c793730d0e29349f98a6c8d4b4f3c3888921197e32a437291430d91150e23d8b731772331c1748f0a85a70b4c6e982d305021a941be938d0cfe150c6fe46a585a637f46e08b730502191c0788d5f271235fc5da8a710d9e141c9b98cc30e5e0b2c6d187b5023e388a169c2d31b620b4c14086a506fa4e3433f85431b891a9616986a51b892e3e14382e91e351a9614080f11a26191c9cd93891ac62e5c52b8dc30d9e141c9b98cad0e5e4cd41658c170e02363436f87b501f22e3c6dd42d385020b4c3528dd90cfe4e341be85438c8e1cbc2a146a585a637640788d6d0502191c9f080f11a264e245cf8d3514c2375c14286a5196e1cbc99a82cb18421c046ca86df0f6a03e46e78b8f821e18947f446a58d9e0ba434f914123820bc46ae8d1485a70a0407882d30d4a4e343978d85271a1cbc9c3867f256e2eec53b8df71bfe0a1431286890d4621243fa8fb48d4b03c45c78d85171e4f3c9d182811a9e26c45dd8a7727ba141c6748dff0e8e0fec2a6828526fe36a435286170d4d33a63fc8fb48d4b1d9c3a388f10d4a4fe46fb4b8f85a60a0407886470e5e0b2c397854d0e0245bc36f87b509da047ca06880d101e1fdc3b38f2b28110b4e14082d306fa4e3433f87330c8e150e3da85e100c604e409b85bf277d0b4e2a6938901e22dcc1698cc91776361417486cf0d3e1c748e0879127d2047c16e82f1275a37fa169cb730a9a4e2407882d31a3a326c5c083fb05d228f46c1829703420a1c98987c30d764d3476e42d3a71215345b986cf0f9a0a0438882970ae20b4c2a1856f0ead1f3664a8b77051a28ba2a1d38916e60b4c2b786cf0c8e15341fd85430a0e286452689e905d20b2c3e6872525691d5e9e793cd2782258c9ee454396e61d5c5ad8b8d0516150a3abd389050a150c65493731499150e37085270d9242a4244841085a71b3c2a68543192a2ddc51782e90a0e0b4a2a1c47b0d9e15341fd91370a86202c40e85910a0e286417489e88ae3331c5dc8a75051b0ba40d0932b0e390a061468dc10ae20a345c793890502374a2b8c28d0eae37f2146c28d0ae233b45cb8db10a1e19c431f8d6b1b85233e14286a28ae30a343ab8dc4851b1d5c5c7938901e233a49c2828127c62e7c6798d6d1bae0a142848eac85034e1418f80f1028a0b2471d828d0502360a177c4890d910a3623d80f11c7615348b942818c7e143c2a686cb0dea3ab442d886110c60a04142828d0d761d1c3bd88d1119e0bbc9618591088e15c497751738c7e4b1a71dd3851c7545862828dac9c7733745b385051a1a36b631d8d6b850a3ab2674c0f11bb2343c5dd89b11b0a4e1c2a693f108f6140c6a78ce90c2e37fc14286a7243e21226aec11f05b92e3e3ab8b8f0e664e32674c67f0f6a04e49e793dd0bc20ddc89f4b8f81e22e3c6b68b8f27c21d5c6ec8b9f196e0ba49f24b8f81e2344c3ab9389171e4fac6c28b8119ba326c36582e9265e28f25c7c0f10eae2dcc36787b5023e344c9c48b8f1b8a32b46768b9719d2370a5c7cb730d9e2e3ca0d8c951a9e35345bb8ce98c7235aa5c7c6cf283a4fb4669475799d21d5c39787110f6a176c0ae872a8eaf33a438887570ad64e3433f86f70baa07642ee87b502b61b2497884388eaf03c43ab8d6d0eae33a45b980f11a26185c9c486cf1aba2e3c6558dad1ad70ba48b04d5da71233a40788d130eae1b3c6ae87b5023e34d453093df19e60fec28592849abb32cc5cc82e928051d5e67480f10c8235746bf940b0eae50226aec0f10f6a047c6898ce90c82185c3678d6b282a2dcc6ae94049ad71b3c5b993891ad6506c6a68b771a923254174940e9ad71b3c684941d1ab933a6a098ce90f1245cc1bb8d6b05b60b840c48139277d33a66748e3b1a69505e8e085449c7703c46748d1d19d234b49c4941319d203c46898cd30a061b3ca0c8b7316ee32546908a2f05d215bc169c1a105a533a6a0980f10f6a047ca0c94171ada10549f080f11a264e24a118ce9171e32ac1af941f05d238eaa11c41527c211ec679835f283e4a1478483fb19660ba45cc541f89e2142c5205417a826105407894190f6a047c6899417283e508c66e54198f6a04dc09c93cf28324efe89f8017234e4efaa11d4211c46356aa10c4f70a2228c2a0fd41701e21054a0987b5023e344c9c4941b283e19bc33e8b64a83f4e24a0980f1082a344c3da811f282e506c36793ed283b322c1748b66a8331224a0c53bfa79e009c9df80ab06360b6a9f6d3ed0d3e470468a541b88f61b3c20a835f0a06124c942877116e60fec3848cc305d22ed2a0bc0f11ac6505c67654198e221b849e086c8a82f10549cd80f12826344c1af85031c76505665682e9172d38ee36793891c75) (ReplayFast.packedGroup 6 0x1d9c6a74229a79e08a49a493dd0ba237f29eec55b1a9d17462e88d4ea79f08a49e6d3491b092e8e1748ba2a73b1dc49ce53498502159438886851c6508a61149348a79304dc9c85349a69237f29a8d4170d3d4d2614093b71b5236146e28dff08f2153c45284631a1d08a614093490451351e6e0854f1afd08a61148ba51a8e153c6bf854f0502326c5c08d8308c6337431790a1267b20a4424910e9a8f0a046c68dc11ac6370c23c846319da0d8c92e882f0ee2125a246c6df091908a693482288cbf117c2c442299a8e2e9411482811afe330c5da82e9267a0d8c2318d0884530a045d28d470cbe08a473dc463198e2ee468682e91cf547662318b668cbf08a4140846308f622945b3847b114a118c32f48a586c618bc9a8465f88f61b344528c8a891b1cb429791d88453360c24686df170208a46bc448d891a047c38686cd1702326c6ad8d1309021dcc32f85489a8f49a46a35349836a1cb419c833d061225b26b0c0a10b11351e6e08d63195a351c23c8d8c9a8f2e5c36688a5914a344a695cd2b0a9e154468d4d2b9ac2156c6954cd186c63342660cd7d1982351c1749348845318643448228971f119c22f80b4851b29642808d8e85030a041468dcb05020a346f380f1171d38ee27c93c8971f38ec961828d050230ac5c786d705020a346b98db70de629a271dcb8f051a0a043858ba90ce21b2c71d53c98a26290a879c6cb21e52e3e1468b8f050237b29e0ce83064d4ea6385855127514efe37286c921db170c87653a3961e009a997c50114c10a3607893a3265e0a346b693ad8a1a29829d1c28d1ba603c49d1870d265e0a349608b9f275a32dc9618c210ae31b5c2b853ad8cda1b3417486bb10b618d437a53a3851a36c29bdc38526eb00940ee532f851a2e3c6ec4c6b8cda31aa2b8c5b70cda15c23a0c7410b99444e07c8fd0851b03c41464fb58cda4dd2261c48109850a36140937b265e0a348898fb4a6f719b49bd5113a586444c6e0937d27171bcc5385113a58616dc31a93a32226305a997c28d1f6a4e2c6bf92c3147a2ffc28986d718d718d49ba45718c6a44c2146cfb505024eb495b93890d964cbc2b88bb519864dec1468a708ae314149c486cb0cda31ac3168570a65f4eb4a0a847b265d4eb664d86cb27164e2495b8b81051a28f2997c63525f53ed61408b8f1bda2e3c7da8dd8a5874b0c9974fb5a75a2e3c7da532b8912170c9af45d186ca4c3c2e84fb5a76e37f46e28dff1f6a18c499587f8a773122474753b78cf619b45d94fb59f6a29da997ce79060e17fc99786e927914eb65c78d84a21b0ba433d86cd0d762124316910ca26f18b489b87a68d571aac83853a58f2e1d529d1c47b25f51d063b08740a73b0d9424d52fb8a0a155440f42298cf61b3411492faa73716dc88942298452212441490a0a25f44bc37a538b8cf619b45bd53758dde44be89790a0948314342798a408e931d2437744c38dba03e42b784c2a6e74e7405a44c38986151299cc44d0b014cae3b090a0971f2e3c1408dcb26562e3c6e9473b83c61cec2ba532fa6ea0b02995cb8f24d24cac9978b9ea66b19148b6532f81e219b438586cd1b624cbc65a8d690a9e212a997c0f125821b3431892faa6572e7c1748cb6a60719b431783630a164d4287bc66d0c620a2c87b90a0a58700849db52c19b62153c6b652bba802375a95bc5550a9a358a5c7cb8f24d31cbc3da8157220f0cf419c8fcf84d225b2772c54d09f63b948834b8f971e0a045d2938901e235cc3678e3a971f0a045d28fcf0d9a4e246e1854d0ae119962938704845316dc351822924d2199232fc2e90d9a1c743c387a70cbe2e3a95ac28705d2348a7e7c281174a4ad495b854d27124aec5da85b7258220a47e752c193d203c45c08507034220742cb52bb8a9a0ba414386cd0c62393295bc6cd27122e5c52b81a105d203c46b185550d761f0c9f752b5943232b41408ba5198616dc0788c9b1f6a1fe43b08fce974b4dec33586710cda2e92942c0f11ac519962db86649c7732ec5348ba91c7636da89bd137214145ce72d9161813a02c423951378f0e20c2854c77910493cae621820499d30a1c8878ce9064d3b764a186a69cf70d8c99e4e3b8a9a0a32711c28b176138762dd86db0d121e8e0f285ee89871e8c2614ceb88ba4b0220dc3fb08351d9e1fd836520e24a143fc811f0ece33ac1704e038fa20e125d1c36526792dbe5b78ba29aa72fd451a80f91aa51236388937105c20084012848d03a536e636692fa9ad70d946aed0711a6b1aac2e94d1586ca4d4266ac4e509ce115c2c24a1da842335427d8a1c99bf507c66f84f51445344e3858671267133a63a387c698d71b3c2aa9298926702c4236484b85061c748a0878705e2206e73d82308537035c059829a901b122489f47cd8c760a2c75646a59036164232bc0d50382150e058847085a70a2c5a442818cae19fc14092b70a860b4c0788dd3270a2e7c6b68dd71b9e298431086d30d120a1428687cc8caf150c6d880f11a26150c1698d6d1bae11ec530863b0a1a207a2a1c54305020b4c07886571afe2ed49c291611bf5195e33f92b70cae4e946b18b971b8636ec282880c8caf19fc95b93850cae2e046c18a3d1af218ec142851325761a247574657a70a19fc95b837d0d4a195a406c6210da61a2414287cd9b72212c35146a58a0a)))) (q (q (ReplayFast.packedGroup 6 0xf444114873878a105c43954698b1e05c41a3546781ca39f2a32c3310e551f863fa87e0a8c7417c15590b4a8c30dfc34088928e871d0c0f3545fa19612f47f2545d8aae1aea475cfe711d63dc2a2dc6e912c5516685d85eb2161515e2a68559115d0ac615082b0834702fc0d192ad0095515601e803b28a71afc16254519ea617ac7b5544f88f21d22a26c4a10d91512e3739188a8930dfc44954438dc2510a934c08124d1265e3368996883b155c20e4e7381be39ca909c71124253b0e0128ec290d70f8c43541bf819606fa0cfc16f033d4d5636693549e0b1b34782544785260a4405a54458aa21a2a8d7d1af01e5510e29286fea88314a42d853fb8ab64fea707ce0f0de11e162a9847b092a1e142cd53b39cf20c1c11d833a9f0b018c03093b29eff018403384389efb13047be8f7f1f0950fe0819200a87b139ca0684e4a877040c1625439a1fa43d41e08f82a3eb10fc2a091f4a86f368c6e9856f1b81214603180650146029442893bca86b16fc1bc85e0a8671afc16146058c0a1b22a18c47b093150be3738610a1e7155c879542d80a601aa93dc09f24f5502ea058cc885df1ba4177542b85ba060c72d43ff841208c2144c41305120ffaa14c70f0e1631f29bfc54d26fd4a1e3729286a84f018c03282e0a767026405193b2a837019ca0d54258132029414a542381a60702a10c60f1a2614fa9e8cd1327a14a56395929502cd0876132821c92670274499541f830e042290bc2830409482e05792169d3b0b8c5a3440f902e3a72144d20b051208ac2074855813e2152a0ec189062d506e1a5802693ff14144ff426f84de0892909c02500420c5c90980b128333c54003541786ae1032a0ac2c50582063408454139fae20369ef880ca51b0ba49464d61813a3582a07c27303dd503622b83aca7f34fe45dd540b99020bcc61d52998d964a623e5c7cb057d502629d84e29eff0ee47bf540585ca0ba4626540381d644fa9ddc2f318f94ed633e8238a5834eec9da52b7a56e4b02a00c2c501cf039c36453f99bfa082464053f381d6009a9f8c4d1098e1b223dcc6cb0f714fbe5cf8b970ade2e329f6c44d08d94fae13a81eea7d31ac424953e58aae165a84dd0611ee207dc84d53e385e60b8c93644a5930212944bb53df8dd24a1a9edcf7327af42740fb9062a79b4f349ed93d6a79b343c6c285031bb144ce85a9099064a40b250ed13314394f2652b937d8ade2932004c0370011058e0b1872a85af0b8c16b53598aca38ca986c0e30d914b5e7ee82ab20a53b26764905303f63d8a934c56b182109764d88629133101ee70680b500f60972886c57d020a13aa850c6d50da6367a764c1f903fa3d4a422c3091089197e2b28c748a171f149ac41ad845206b428582810aca13b439881b50b62197c764850926f93b269e48281126e06d4233873121420cec76482daa143118c184892d171d142e140822909da06b4231865f24d2142c6c241ad81e208a485092d7035942865d28229035a4144850850d271229d42868a19221a44de2a78a56a143360c64d828705d218b485091371062081c3c8930d05b506b60d693cd04514f762808a38a79b13b414093cd1b0a118c28553cd8e5a47420d6c0f1035941465c0850d13d106b60d6822920a24e769ce8509276f1434513539d99ba4df628a8a3ca5af35fc2868a7094634b5c9be85090a2a28c29bed2d719ba143450f52d789e613f466e5277884a1caa0d6c22901e2414494d93cf177608a4078905125364f3c0d68dfc8a1729dc2858d0e9a271b9430641ad845203c4828929b035a4f3c6c2828109da15943da81dd02b6047c0128d13070e15b496d87250b6106b60d68280a3b349dc96b91d8a6934d24538850b09ea33829a4cd55146e13fc66c529ba5364b5c51384f114994b5e28584f519cd4a6e66e8d5b09fe28f293bcd59147613fc66d51d9944a13c4525505188c60a02689c6cd1b8a153c23d85450ee6344c6644e7b9c0e0b6a32fc71105021594398872b036a16c42178435279212b40b384830cbd38a6273886d09c136fe36a8da69b7b1b5c61c4d7d8ca64372452c6c10959197e392865f1149357604f809d063522962b281570b611d9e1a483ae845303c4114461d8c3a37ca114c76725862294114937d1afe37042a7847b1c51351e23d84791b1522963b382810aca1c44398872b04521a146a392c3050231ac60b854f08f630e433688a508c62f8a6a3d2c317fe31ae36b8c6a9a8b03e47f24d2b8dce18325d1c70b1afd1d9e5d282291a8e35743e28d7d1a561d9c6a28bb1174636f23b3cdbf0ece35326dfc6cd1a522e549ce8d129a574e24695910d172e1d9c5bb4d7d995a330c3b38c949abb4e246a393591ab9351e6df8e7b0a9e370c6be8d469cf741448ec82811cf6370a8ecd1d91a572ed49c48d2aa3b34e24140910d172e11ec45291d8a0a3331c6be8cc29b7f35fc6c18d7d8b6e18b43a04d5d9702326c6c18d2b85d21b3494d4cd186ba4142660c36519a11746344927684530a042b2871104522dbc9a48d7d0ba22ecc6df847b19821cc46ae4cc1a75e34ac66045d184524d242e88d7d84524f326aec6850e5508a611493cf276e0a049ee8d7d1b7e37e42318d0725ae0d8c6ae53dd9b0a0a046e2847b0a9e118c24a87f90ec2343c31b8ee0a79f08bc14041ad835a055c72d45d19b8a) (q (ReplayFast.packedGroup 6 0x50c051801b0c2e3c9c290848319aa041c36f83190586133c8b6420d8c2e237a0bec06f07ae05f2105c92511ad05f636f86170e09050e03780a7003e185c4da8b790756123411e41318d0644e2092c6771d610486038841e817b409c0888fde80df01bc30b80bd024204c409286e3014a02640308065053a3d5c38041258262048405380a50132007430b8295024a07740f7869922c904c6a1381310c2e3dda098c1210026028c0538099014a20440fd81310636019c032806302863ff482590490a82240448d82f311c9050e09080130146029c04c80a5102207ec0988f1100c60c6c0be803100ce018402b8143200a400c7c68fc7200210fc1e080b9097a096c3a2946c8287048405280a3063607f40fd8013014e02644088143053a4152098c0a501460c6c0328063209a41ac0a19006824b185c9eb41218c2e4404a1388df112d02f60328063017a0b8448640bd817a239c4d440bd803a029409881ef00de07ec4d08121041602f449b897f03fa019430b88cd0ce2082417280ff1d7603c48b2894b0aaa0492098c06f03f626841058617026226a4373863123022632105c031014e029405180130132019c030806500c62044788905d1f423ffc82d90471faa02e4014843d068a0834105908a8243247c4d0806f03fa07ec01880a50132019c030805700ca0074031831905be24340908295119a0824822908321023e9483f81ef078210f41a280b905ee0bd42f192708243029404c829d02410c6605280a3063104860308065049a1a044cf40bd932a268403781fb014a007430b812103de07b405e899e83eb12042a241258d0e1c3c78d89a8824322d4037803100ce018402b806500c641747d08fff20b6411c05c80290242049421e834504160834910406f83ea01bc43e861702621b8c47a89398e5a1c0247ac6170dc623d443d87270e0121ee33f887a91eb029c04c847090f71e241be8f7e83eb01bc43e8617017b536c8b2406f8c2e01bc05380a50146004c04c88110d32183a037c06f017a076c43e4131927226a205ec0a501320a5403cd427112d01be03780a50146019403190e880df21f4033806100ae01940318f51221207d443d88f51342247c9de8f11121a262c1798f471eba3cdc7bc8f651e82082c104820d017a10f41a2817301b601e40f1922107f61e040378130932b509c48641f590fa44247a4899d014a029c34e801d03ea3d0c4ca4f49814e029434c928e931701940318f5f13163d227a1c5e91e853d460308065277a01b4340824c8633509c18c487d90fa261a7a1c0a5003a07d4051806500c63d447a190e91eaa0b7c0a151ab828e069243ec87d13693dde05380a30b0a2de42c4487d8c2e3ddc43e4f8189520e1a43ec6df014e029443e91aa9eef1b7c052809900c2019400e861722021c04392829d049a07727abc7250499267e7ab898c9217232c4cf820912153d5e31889a893170b447bb4987930e187c312898a932b3e042f38f56930f261c3188994a9b7029c0528698a9b319fc2f054d78e1619bc2af86ba99572c1c2ac8db095872b0c2ac85531955535610c82da86630cc416e54d38e1619ac85254d185da156435d52a38ce64a8aa67d1a9067953369128802a6e7511c9b94213842651b2a65c4270196112423754c9836a16c2a63c0cb08620212a62c1910b61383e36b8e0ea98714142868a5ca7934f2453042c78dce0b1aa60cd1325c60e9432947a38db61e8aa5fd0631fd20aac85c54bd81c239f2a5dc2f329731c3c1719140a96f0b04162818d28023fc408443ff85ca0ffaa5ace3124c152ce10c82e08d431a1c35054b185d20c9aa57c1db052d52b62b38381095952ae9ef8026a723062c9c842b183ca0ac22e8c6230ba152a601880c104a2078a8dac6d50ade46d2a3bc56928ed529ea0c834b000d3f2e2408fcaa94b1b5c70a5233890648caa51c6c1058152861388224a93f112c1d8549d81aa16c2a4dc6cf0aba1aea6efcddf0c5218d431d8ddc9bbf37cc6f486251bbd37ce30f86311be5526631b8de89023204405a4fa383ee3e8a83dd07b022e04447f25497803e0e12a4ac02900e5524e06d80fca923036c0984fcd82da04440d14f4b8dda194a79ecf3d1e9604447e6548f84be1e62a46c4b50a2d522e1e890eaa9130d1421e8394a90f00a40254f3d822e044c79e5485813a02c42374a1f896a287aa41ce4305b552060c7810ca8ff008c1c2547da0b60aac85843ef81a20fba8a5c6810bc1031606883f108e603142358449087109b60c7914a839f073c13681eca83f0394a0f445188a20d4411e4a0d941a06840ce89c2941b28340cd8ac0a8f751ec65b8a1903362b42a3dd47b16220664530547b834206744e9547984d64914274544381be042a783c18d02192e76286855d21492dfe13d86a696f31cb4a2146658dc219924eec62d0ce61b3478386af0d5a4612206c453081917b62f689e10a0a27724f3cb7f173a141c4f345ed8a2614345bc42ff85fe17b2a3bd11109594f6617881df05814a4e17386ba8cc74a4c331517fa2fe4f6272ac4271ca951d61738e9aa7af010476493d6880300ec16e80e5004d04ce2f585e7219d0226044844b09c104b610b828080f30d1421e803700be05cc0969223026649fc9458401263a04a403c54738d060a5aa38c15b027951be2219162a8db10f41a28392a8d7) (ReplayFast.packedGroup 6 0x538e2808d44a9c30bac34554dfa7a6398aa6ec0f91f11536ea4e846ea99b370c0948b22a8e337dc6ff86891bf902f605e8f66a89f40cc7f581111ee944ae37284e69aa31f2c0834cdf85da01c42af912b0471335e37094170d9128ce6ad850d1499287650e8cdf19ae28cc27f8d50a7a74f4c2d8543f8b7a4d7aa0cc4e701be38a29ebc0f9056938763128e1ca78f0b0c162827303a14ea61348299013a39da9d1d01f1faa04447a9536d839e0b6c170827303120c6a98cc315212517662ec864ca59f14ac8d052bf85164272949c485090e44fa947c72f11151d1601b8744a44313e461f51f99a1e33cc27c8ce69d6b035c19e4aa982da06924c3c72f067124ae4c3892b02063ad253dcaa914fa0b8c53d4aa985d20b9455451bf85da0bac5a84b4585da0b9c5a2515991520eaa88ac02101e5217e04f885ea21b03ac876510b8e1e4a4a884c7312011440e221858f09620e4ca668516a1d30bcc645508b878a51a49568f369d4710fc7514f7984123de2841c70d0aa619cc712508181c64afa83fc44b09c541ee74793a29c4b0b9c712859aa0f3038409e506d81c205fc09e506b818e021282ac8a9075d33d62ca88628c6751ec0de902c8c4f5064364461d99ea47e430e86330c4e377230ed1f90c3a37a27abc6bd1ead18762e491f90c3938260128222929714147044745929611143a2504d80420772825c70309da126a824c2f30332383a803c4f3289d310e1b290748d671acc898476b9c5a040c01345f7833241b2100c5f7040236c21e6c6f502321ddc43142038c6a19ec14185cd0e8220c43c8877f2626045c10242018da21b546c686d7182e1b4c6dd82031b6e295c82486af0dda08041e694c114ae36dc8248db71b8219b40e685f312f625dc3b58ced0a4650fc013476b9b6e18d428a8740879b18d4689860f0d8e0e341d28dc119da481428a8049200e20bc3b583cc84031b444bb86d51b1a1b5c60b86d31b7625ec52b8db70c6a077c0f58c430d8e370490288310efe08040248ced0c06443488f4c439b6e18d40ef8c430dae305c3698dbb03d225ec36a8d8d12ee52aa621c003188541262e183a705de412430a80030c2e077c621cdc1240a310c10050498b860e9c30542038da636ec36a8d8d0da241240ef8a570406185c3218ced0a2a012437a88610f3a0802101c5bd14ae182c0ed83a5172e33b431f85150092370c14286f52632080a824c6d31b7616f436a8d8d0da2185468983a7074a33b46e1861712f625dc2ee913f0da636ec2de86d7182e1b546c6848b27be1c446368dc10cd6412437a885b03b61e7c5cb828507fd412627685091cc6358a2fbc5f71b61411685c908d05a2406a803c35d06c6358c28e8e62a00b0e948c045f78bee18ec6e145f79b863a247348dc10bee33b44bd8977200a09d488f50058da21b5c60b897b05820ecc16245f794ae145433586d31b761b5c60b86d51b1a1a1c36886f510c21d1c351827b076a40141628051123201ac2fb890aa00b0ed452b85fb00a23c2e0248f729de30cdc19c8ef105813b362ae8f0a8bef131c2fb4d59a0f2356428685131aa1114e03384531d993b962b78ee4a0071c9419b4d59a0f2364c83c85071ab129062b78da69477290452f8a3b09de292a520d003148228ca801c505222940068ca85869ffb1b041614fc984120e448424fc7815e07ba7d9c68308dd3d7601e8f5c9f4b132422b89749f47035c8ad498ba0f6262a7cfc48329593de633593c69eef0ba49aa4f658196020a7afc6bf05813b5e13b8ed69d830384a384ebd9f92051c7c44cf599ea3b0475e8d0a9ebb07246394f5588de3d542398f578d0631d276cc2651db107460e881ee87ab0d241ea4f5588de158c2394e8587823a1279dc0d71e753d4616e82248c13180c30486c88c0b18043024f4987b220827a3d36d161d3d0e22285eb07293cee13592ce9e6f02fc08b804a9e5f1a0c2d04f1b83a6089276cc23b053133560c88cd49d7707b4010810a9d630d0c2014e7182de09543cc4d6580ba096c9394cd5889e3b622c6c8a90b1931ce3e8802696f3063c08449d1813e028434d49c7848a1f621b5c36b09d517de2fb8e7087ab0f5485349c19382271c28289d094ff19ec33c8b7693cf14342898d64935332fc63c82f31861267e6158cbb05e631ca4cac4cd098a1b224c6cb5b166e0bcc5a3468f93f61a3c50c498ba05a3d3408a8fd08bdb17b44f349878dd213924bfd1fb1ed1252e1a08e848f5702e43d5488985d615644444925801a0e4a48fc2e103120b6a48dc91b123e3ccc0fc8f2e923f07ec0fe8f9e92373ecc7d18f3a92173b249ed490997fe31841798c9a9203319c60682f3195123fe64582eb05c62aaa47ac14f11d1239e17482eb14fd239633793a891af120c9af487d87a21782408c3050469107e23c84f30929083633f820c85ef445c8df910a8597019c030806500c601c47d48f8f07f604a4484420d8ace0e047bf417d86fe48ca0a1c90111fe0fec484406f8286509c04c9169014a0a6403780650c76242c7ad81fd20f9050e03781db220501be4da806f014e007c00d801d0c2e05f48ac823d0a4e0b2c3938143090612b41bf89868287006c30b814300de029c00f817d047a00748ac82cb1e4e1cbc14a417d8286185c36f820d02fa1c0414ac7271f0905f610680a7003e01bc0be83ab0dbe))) (q (ReplayFast.packedGroup 6 0x5c408c447d8b160ca401d8039002a11f440988ea90df0ca48c58fed065e45ea350c03f007a00ec7ea905b20c203dc23ec44308f9004e44e89b106521cc47fa803f007600e400a898b10de06d407985610e56004c4af863b294a216c43088290e8e1a841bf85db07e91a864af8669007e00f401c8955121e0d7474383f50d821b1c350919a921f265c4ad4013815602a400985a320d121be01d8039131603e42d1886e902706d407946218d12501a2bac0f10a69125e310890e88fb22542ba881324de20fc1c9847d092d24860cb8d58921f1b4c33586891d5d2386386944491b3483ca4948ab8cf252d2437c03f00763f8c7f284b11fcd0ca6194889c8f83518c7f243299156253401d80390652262c45589ab10de14d43e084ed25aa118c4709559238a1bcc42d87f511b123863e08329231600ec01e8039274602b415f918928961b4440086f3289e17ac4b548d992a624d42ad841e918b00fc01e803b247238ba437c0390652248496a803b1316148c4c081a10aaa13b43e08e170b2d1f064d589b0865326ac4d8886f06520a8c054809b0372055c0ca892101560c6c16e87c101f2258a437c0a90136070443792d4865302a404d81c125aa0ca4437c52310de3aa2194c0a9013607040ca88ab25aa26ac490803d0076236415f918928960bc436883290a1a140449f4329a38a216c43287f50f220ca475b87190e362314379841f12a523164a388c525ba076c4a248d9aab2238446e89f1238a216c3fa841f0ab6118c46c47c18f82243a455c0a9013622ac07881b891574b544d58921015a02a401d80391316462c28f852901e226040d08fd11156258425e858711d522ae01d898103423f4401c898b09da462c01e93a3015a49b4aaf82bf23120bc436891c512ea21944758791097a0ca417588aaaabf55648e288630ef6238445184bd23ad49b607c82ab11560bac93649aba34e26aa7f6c03f007a00ec7f6555d8dbe1c0aa3ecff5002a4d6407949ab8156026c14e8921015200f401d831b135623dc14588c89fdb51f47f6555b8a5e221aaacc6d50dae2382aabc2e505ce2a42873d47121cd5556059831c9cbf2c9c1768a948dff191c1bf852d0dfe1c943938e5e908f387442386a2aaa71afc360852d1c4155462ae841ea74f1c449d39288aa9f0e4484b554da61a128c8e6549999e2437287cc78707fd33e6a4c863521f218fc67c5499aa9a5264685554d8c6243e27ccc05900be3e62aa5d12320f14afe31d92beaa934d9c5dc4c5382da314a900c6e909ce480436282eeaa8f0a0c1458bb6aa1b1b343678d70a9571b54a86527780ba016402f8fa89ab30d0493842ef85de52aa51dcd59147549c601b844524e1108e2119276aa8b12c47f15043a4b2093281ec3571d1d0e6e1cd87d6a043410c81e85eb2041550e42b80b32a6955062519176aa7f1c3c6404211838e096410840fb82da03eaa8cc6470cc94f7627993dc9a67546457285591a65486e365921aaa7b190c8b2553b8966524a6eacdd51571548e2b78ce69817548c8ba4bfd806600d47ec4bf18c3a192486e49f9a1ca04cc83149f197e22ff44fc84f313e12ff627a850d18152fc64f78bf10a022ff2a9ccd850a0e37628c7d18f292554de02e825124e554d606b8472aa67156c1b2930f188546c6040868325b52dd65ba8d3d0cfa2e9a5bac67b0cf22dd21e5c4f123621f841e55531a2b21852a97c19b0a0e1e12a96c6cd0ce6442aa95c5211f3d54a633994e0aa4f141444a40c5a2920312a92c5bb0f45548ea06920090fb0f6443e5521aa421e3a39dc05b0a8210fc39d5521a48e524a6eacdd515a148be374922f1c59547e8a6951aa5431104950551d8906398aa4ed49d037216c243bc5f310ed546e241914f1cc554662ab855f1619545e6ff828b1991545605d80769bab0bcc5534d819baa141c6c055139bf619b46f55511984e19b46194cb39966299c3368a6e996719cc3358a6484bf097c12d9046939b27346598b0b0332296a52eca5d142e06744e7550f9576068456c550d8dae3032a85c6dd1875542636a8d8ca35705ac8d554078cee501a99dc67926753b5e06a8ed6a11700ac84543ff8ce20ffa7e5c5511f9552a602e94a890df061443741ad8b9206b2114c5c904513b6e0fb8edaa9931cc4a644f578ac63d5aa83c58b040148a611f91ca90cf035c4334289a4520a22a43c0b9290d39562248e54800b1154002546f896251baa82c15f20d541b60ab906ca407061c9014ec3803e3b0a8cdd19b0ca521ae0e5886aa54b1b3c95246a98e1a1aa2674c2e919d134563368d149b5b19f46d6419f8186067a6b5c6791ad5540e33b8daca3b328c48ec53998b7e4e62a80c3d1103146ae05d91aaa92705cca49549584565252a7fc1891d3153f60c580e102ba04f2138c2711c0d48e636082c484e709cc0f94a15869248e24e6c9cd0336068456549cd939a2852a5ac55706ca1414a5a4889833a2222a7dc6e10a421bfaa7cc281268f1a0c9a346db81f20f32158c6db056153de1ee90a6a9eb15a491954f38daa1414a78c55508e953be32288dea9db113404e8586a003061480054eb81be0422620c7311882389a9a8c55302524d42757ceaf0de14cee2ad933a9d9b1b3c76654e9874a1b9424184e0a9931594a644b7f8e322dfc19e54e78d064022a72c2ed0cee1a2a76bc44f1dad) (q (ReplayFast.packedGroup 6 0x4454620c1031881337e33e8cdea09f03bc01350358e16379a810c0df05893fe6a0094149fef0c3c05a4ff58c7637aa7f7c2eb2935332e4d5935e95af03840794ad399962b4c56b4fed83364f927ecc84505b53f5e28687489fa333f45f185711a113dee0788cdc9eb3060c8f981ba9e33120c2b08f189e770d74790c51d2a393c6628e94de9daf0bb49aa4ecd85ca4d5275bc0810ad6059a74ccd0f19f22f8c36b8e991d6e166467e8d0d15be19cc90d855319d93b0e39991389d6f3adc74cc0f11d313ade62b82e715bd3a6667c8e98936306d449b89b129913a666878e99276e337274ccced19ba3a64754c85b0fea225274cc6f10dae2f8a61ece4317a2390c8748c3c9c87315c1798be29c5f3fbc7bd81112069385e3668f209c2722a43df4e0d80e25372695d0790f6933ee8278548898704a42614cf589062612665c5530abe332a675c4a1191b03bc6464cc1833211fa569c55115a532364cc86c8955f027c55745f18bf617c4a5b4c738302043259dc65319f243722cfc59f187a0ba459d4c698d8e54c20d1c0290345003e007954c9883003c90042ef801e0bba60ac00f274d2e3e00791cc94a3003c9494a23801e3b5a4f8c00f29fd26c60078c4088a7003c229476b801e1daa4d5c00f2101266600790ec930b003c9df4981801e4432495c00f125525de007907a92e3003c91d496b801e31ca4b1c00f1e752586007937292bf003c709495b801e4a224abc00f29052556007947692a7003ca234089801e02224a6c00f28352036007880c928f003ca014945801e504a422c00f108924fe00792e0926b003c5c7407b801e01ea496c00f19d5243e00790ee808f003c02348ed801e23b247bc00f130923ce0078e4291cf003c76148e3801e3a6246ec00f18d123160078e0c8cbb003c32e482b801e20aa06ec00f01b922be007913e9157003c8a140b5801e02d2451c00f223d009e0078026913b003c888489b801e446241ac83b1069223e145888d85d606641964887a83e0b0a437c8e715760bb45a44813a9ce06b23ffc6831ccd0bf62ad836511561abc35882fd20e91e8e99d92608ba314342e846db8cf619b45b246138c264812350c6d72435184e87c88308ba34cec94b459f85ca0b8c5a445998e1a33b2252ccdb198233ea23ec19d14450ca610c856b01020ca41a6835718210ca600780e3004d039e3869134815305fc0ab81b881370dd48ee403d85b204fa01dc00f27e500560f48d2a8027039c084400f801e24b400991a70076004c00a803d0a5e556c19480130e5e222c252403d8652004c397888b29de00f44ab905e80774b5404d803b1139026e00991a711ed00ee07c8013065253bc4cc803d007647a201cc2e71d99005600a84ed0026221c2b68ea9130202a404d803b007222744c5850709f606ec078893e802b13b419480130e5e00548d087030d821afc23e81b501e6398c2ee83e322ad164e2dd85d088fb0ca4009872f08fa1ca42b0947c8aeb0d041b4425d8a021b6a07bc6ad0d6a1d22056c6b5243d02ae33f8300807f432c82f85eb21bd005e398927c80274b5444e80ad01ee004c4c0803f2442218c3bd84f9095e005c12e80ab0a6a238c01d8d448157152c4c08569015622ba12ed22110c61dec42c87ff09f215bc24091d7237253cc451856911b902b607b84af007e005c0098981015a02a401d889b11e613ec07c89710b0215bc7fb84a70a6903de4d8803f002e004c4c0889d12c623dc36b913d10b61fd407b856d1d52147c4a6952712ed03de289854b08e902ae0cd8596807f4624a2d89b1007600f4a2a8ff524723f5ca2580170026260427c80a90136266412e8ff910b61fd4736894d0ad2129c0dd8592802f00fc00989810152026c00b8617015648cc2cc40ab802e00fc00983e70152026c8ed80f6802f00fc00980ad013615d401d803d065200e44858ff5007e005c05581dd048e229c00980ad015248cc2c384a511d62272055c013007e05f40ed8981015602a404d803d00720a6448586170b3303c40dd83ed0b2700ec01c898b11362234447945709f246d22bac37b08e111f61948ff50156026c409403f802a03cc44e894d002626c423e857513021554289819511ee00fc70b8592807f15b4462803f007614d4a2f89628aeb004c4c085551362144c23e819519ea445a23ec01308fa03dc29a84ed130200fc01e889d0aea29444d888f7129a167c2cc868725c626640f283ed007e00f401d80391eb23f6408890208b3f185c309825c8b33445c430876510b615543fa803f007616643d189990dca323427545998d6e12522bac013130211f407b84ed0ada26c447b86d729e2253207bc03b007203da23ec013007600e48c486e90aea03de4c5889c8027004c19487311fea00f401c80f708fa1cac34082470b32242a23ec015182903de19487311fea02ac04d829901ee11f43954599a896192a009c01311ed11f619487310b520cf207bc03d0072005c48585db03b9004e01e803b0072004c291889d0b3203dc4b080f91faa3cfc0fd847c81ef14a429184ed076a00f401d8039222e03dc35080f91faa07ec79f459986521cc47fa80ab0136167c2cc8813867a3c6439546a189da445c2948523076a00ec07b80f908fb0fb47f440f790c61ddc42d87f50b1600fc01d893f0d4203dc23e8fe3055621ba07bc0f71fce) (ReplayFast.packedGroup 6 0x1c846658d57214a35342ad8d8291371cc444d437d9aee2b943858c0927ba1b5c28680ad0f2a01bc30b8d69214a156c51c837d286a536244dc1db1a6503a6074889b115d34ce0da833d182b3f3c713489b804a0d4c44d4a398c523502056d457015a1e541bf81d900de22747438c150026185c6f7851f288e13b46b48a39214a1c2c5724c159a6619fc60a4def9c4216fc8274ae58c5237ba51cc79506fe01bc0ec889d1d0e35a430b85bd271e388469984ed289102b6a2b8d690f2a004c6de80ad139e2bcc58e910d0a1a1c2c9c78ae5214902b60098dbd28ae35a451c92a51aee15742868b9d015a4712952d4571ad21e540098617271e4a94a2d8d56a54b2b940098dbd289128e6a2b8d690f2a004c30b8a6f14724f74385855d254a2924a2dcccf27ee09d488a81ec9ad31e54a2d81db1ad1516e9c781db16e502b6056885a9a7718d469d54578c6a37aaa2ac6e5074a5062a25c10d1e0e060419c4d6f8a3e53a2533c63514cd2ad631a8d6e95472a8c58e8a8f159a40e455a5449874642926e4c6351b91511631a8de2a21b18eca224d25a21a157c69253dd8c5229aa72ec55b137d355e9ee8d570a1a292268bc67f1cb931166228af10ab62b8a622c55d0abe345a572cae5188939069fb8e41199d51163148b189813004ca224c05802618d461349f3980a14044f949f7981214044fb54478daa1b5c60454458c5230ba91dcfdf022a3d9a622cd190abe2bca452c60f24961834a4588a4981f0b6c48f831a825b0b7416d8137025a02d2521c98b2475186e30d8a42967f311417482e3167d2fd66078bf4a86b16fc4a3541b9ae614345344b539af214345364a8995122d4c5634a8ba8362a2c1748ac8a8370bac1768b54946b306c2828bf693cf279c51a541385da2d1aa03c02301e5501637283a50a3e3a762419418977b2fbc2ad8bfe965330842828bfe964f501474e8b5a957f2afc17482e3164d2afe5de82e516512a5e54b85590abe2fa255ecabf0aba156c55e5403813e06ea9f9c2eb27e53af675e8118a7e70ba454953bf8ce2379a576c50d15d94e9e057821f274d4ede82680f2a74f0c2c16d4a97952e155c54e527da7062c2a802c70b163d2a668028be50abe2a62802c55d0ab62a5a667c6e520093056077927c8c4f16f437284830a3a547460a941906f20c541d4862696bb333c5ae866f16c9333e338867d199d2d8e2cc8cf315be53445b346db8db62d8c3388cf6a6e71a0c4294c158b7a1b94241851d2a3a0de460a535fa99a31fa94bc5bd1a51497e86583c11edd45de6db856f1b394436580855115c12d4e1768b529a4b154c6924c4998920b8c1748b4298932d5c1728c4898df2cd41768aa297370a046e88cb5183e2e6c17b8c6e95cb15742ad8ae49cf702bc1858e7a85ef082417b4c0f8a9e303a838c0df16f1387e1bb94d89b7f4c340794d778c5235da6b4c6290fd31fa492f4cbd8c7618a465e4d298702536267fc89d09592eae104908e8fd319ac33b8baa892729bc33889e487471c2c6fd4015a98635a42898a3880273fd430b801500260e8c2498cff06fe14a474384850fd221f6234916889273fd400a8013074601bc249872114a24f9a249cff50b7a1b9c0378617289250d4029939303d201ac90043a38ac23fd40be848319fe16f48864013a5aa00547fa861709261c849f3887d0746004c694839f22ed34a60f5916508c21a6243ec6170b7a01bc4a2929710f9124e31d8ff5002a1e5430b83a30b7a17849c7835d1b0636fc6a382c71c3e41c4249855b1a511e5631d863f1a190e8e3738617074a45948c084610f29004e2de86e7230218341d18012858f13cc28682c6a65f18a45d652e18a3e4794077921e8b83536435f86c30d8e4f1c06f8109015e06342e04015802a4b5631d86291be94ace133896ca4bf37bc3388bac9a03027c059847099ff18fc3768d010c5233fa163c63b1491004e3738e690326004c163487d8dce456443e52018b7a450a43ed1652512460200ac6171fea4a5c2de86ed00de48049c7887d0e4211c474480d122ca00541d2839f07ae22bc8a1925ea52f112c227916490fb48042de86e70c2e21f48b291812527113c944c1eb0d3148062de86e700de185c23594d907020ddc8a488af0a764f34900527d8c2e50d403785e10d8e1b0c35f8b8ea4db01bc30b88ed12be17822e0c5c103de3d7a930c70f18c1497e51d85bd0dce480291dd3c921b5488607788ae9cbb0e0472e94aca43f22bc2df8944a41f15bc6e74c0b8b7e302a900c4b9261947a608482c2a3b746f49864a8985d20bac54451cd8ab642928dcd2b107e931165aa82e51889447e8de93de94b315642cb4a3594b2141451a493f86e224fa59cc67928b929ee53d911f05ce0bb459c51b5975e0b9463c51a79ce60afa8d0c51f090648cc2c19236a33703fc160518b90423df28c4c0ff22f753ac162513983d2450a2e2c5c52271239609488e4a2872274745513f85d6535a189c18d29d50c461888313016944e62e1904ea26b1b1c2e183851cc5221e44382dca23f0bac53d51198d8e180c275511185d6066492f510d80a601ac74550f98a3a43be1c2951ca1db14546734a33946613cc2808a3ca1d343a46ca8513149943a627c932ea103112c8ac507b832202d20a0c0e1028141d618392b326493fd631a8ff49d9b1c3c766506981e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x232e1d1859f05ee31ac05686d70dde21943c882f927c61ea496a82f90dda06f48188e91205a0fb429c86510b7a235a3d4d31316850e8e17b859f0f5231ac05686d70dde218c3bb870b159a2d5c4f78cb5173a0e8c6448049254a32941f3c0f902350e8e2b0852902fa510c51c42f98332284a17bc2f927ba0bdc50c42f994ea0bde1d193dd05ed0116328899b076a0fcc1ee83e71ec6425c84a80451ab1065e17c819706550bde1d182f701e231ac36b859f052e2d2c46585bd12820a0c76989af11564a1c4c2494196fa1bcc5ca48cb852e02b43768c090ca2427414188cb175a251c4a0802503e13026291954921312d2e05680f10746167c14b8c6b0dda30245a586430a6e42646998c9985062e2a604d443213a3fa414180f917152d2e1d1859f052e31ac60482831696369a604c8cb17162eb44a380f903ca009401181f102163f525a5c0f9123b510c7ee43a385ee03c463580ad0dae1bbc43087650b3e0a5c6638e1d074624745a5828519162d3e02480531ec52d2e5a586f3169d248614b865116aa0a1484e491d8a464fcc84c828516a90e8e37683a3123a14dc93e491d8c86510c84e8fe9050a03e45a643a3994624745aa80f9128e0a141d18fdc8b3f076c63542f781e231ac05686d70dde21943c888610e8e1d943768c9903b60a5c17b866b0516387495f86a321321a1c346853b0a6a0f7489e83b507ce167c84b899b212a0a3e147892106590bde60482f6993303c463580ad0dae1bbc43087650dda076c14b8c991c3a4cbc2cf94d30a963e144a388ab004632fc37293f3167f0e9c29d8e288b3f0a0459f93f30a76307c2cf53f38c860764572532f8dda14d493ecd3321320a145a64c999932302493e41a79a2a069a635d32f27ba31ac6f54f0b8ca6014c78553dd8cd61f329c1c0f10a754cbe056932ea6a3216c4149204a65f32ec36b8fb4a5cb29ec96ad11515ae4dc260fc049183d4ad65a88b4903360124818902d234a3d32952c51d183f014c7b74a0d837a1bb429c8d33141a40b22fbc2eb0bed2fee8f881cf05b52cbe0fb909293df156494c46218dea218443287470f2227bc2aa8b2f183e188460d49ef93de2fea660c0ad0dae1bbc43287911bf62ed458f8cc114e103de2ae80f729352d5e338866b16ad3b5e2a9855115cd2e6e33594e085ef0a0438586d7015a2e6c17b894b0ce2124c76b8b42a4fb1c2c0568b57173619c44a5526d9a4a1a82837c0531cbb0eec7b947b99bb60e4467b45ef8aba3972154c6d70b761a243dc82a90bdd3b5e179906e995f19c4a684b0d8e162d345608ca11dae154c64e4a0d941a2be2509cacd03422c324e4c9c925ca284c657408981660222439c0b910e52036362880c981716f460551198d7e446217ec50505f9204e2b58812a39b1474a8d51c58daa542a8dfc0b929291ace35686b2a27b190c9fb4ccf8c86333a01ec1890079445e3239552a21b0d34aa04e1f8b7e387a7ccc05b1f314296365950c92af21144ab50498e1e4d42712c70f1c49256e388895a9ce30b8c824494b8aaa252a331c66b0cc50226053808890e700b4439480d8d8e2032359c7130d6534560618e7088034ef420046d98ab634522c9c6d90b253096a8886730cd630924e4cac7139206845844e21a8863fa2559ce2105da0b94559503985ce29e2710cb4105ce2a326f7cdef1c421404720c9bb05da275a71dd1bf158938865a682ed158109760cd825c9c230ba41718b409bdf0ba417589b70a022a0a623d3f315a20bb45ad4acb9b6a311c1738aca9b931b046344db585d60b8c5594d11962e0bac65d4be586b61b043084a2986c60d845f28a2901f234426bbc0ad14e22c7c61a8cc3209231f26b4ca3b21b9357ea50860e9aaf1f441c44d558f2a3a1a693c48301de261262fcbef0abe2a9a32dc32d064e349c34744918d9616dc75c84910cb52e7650b8c99173a2b3217bcc9917f635ec5be82f718bd351e6b3855915e134c66b9855d162d349e0cc8dd4997b357c6e9490fa84e243a655ccab0a9a154c5884bf38aa6486a580c54d0ab22c025e9c6a1183127be5f989ef17a64ad45964c6f95ea33045c04c499aaa03e451b4af394ce2c0c2a88ae294cf154c2af8d2691374e0c93e855f1a611e561b8904e858f52ac90d40e9874a1b9474e40ad9fea076c96a8ff501d20b1c44d82c70c7602b41408c7f05ca2ee2163c63b00261e547fa80ad0c2e31bc6248a671c822bcc163911710b61fd465e8a8f2aa22e2a65ec0ad05da2c8a624c0ad0c763fd43ca801318de185c6248015222a2bcc88b8ae510b61fd438d8d47092931269c785bd00de0dfc0ec889d1aae413a5ecd16b299d03a67fa81db015a2f640098ff50f2a01bc30b863b18921ed44a380eb12be03a465e82e9265d03a670f837301d2355e1cf934d06b52f6631d87a895432f641758aa09a7714a4699d44329c52ec658e82ed17612bce57982ed16f930261408c48980b2c241758cae851b38ec14640ad8c7602b2572cccf27ea4fda55acd7f18c2326c81c8b8094cf01bc1bf8a511d0d0df624288ae815b02b4078837c9473285ca718ca48747008c085437d86fa2ad46028a67074637242aa913d0c6a384423d8db48747299c286879508c651143858c050dae48648e68d3a853f091414f437d802636f43ca837d271e16f4056806f1ad20e8c0ec80eb24da) (q (ReplayFast.packedGroup 6 0x13b4365837f1cc6038c24280f11bde125c338921b0ad206642a9847f1b1515a645688ae892f1c2c5c18a831716154c5cd43278dae02b4378885b0e1613b436583271f3e4f8424b8b6118a23334174828129ae2b6224bc37f02fa53d42a586a105d60ba454343278e1602b45c28c6305d219c4140921b064e2be20a7c2f7008a144c28a850101ee1b5c38580ad029e158424b817d1915125e36b86cb169a327465286f110ba03c4560855329c9053e38580ad16a2053c338854b0ad238ec90d42f7808a145407b86d70e1602b436586f110b620a4078849705ee3c841ae89971fa22a244218b6f1a4a1aea17bc04501e21b5c05682f70de221943c8850101ee15c45c38afb033211fc6cc4497808a03c436b80ad05ee1bc442d85130a2a140407b86cb092e167c36d8b628b3f1c2c056884316de167c5448d2f17a5167e36b86f110b61c2c75c835d2466152c7bb86a105d62a1a24bc70b008a2e141468af91eee0c9e2a98d8685ef011428985150a0203dc36b80ad0d961bc442d882905ee03c45868f2106ba265c65d42f7990a327c42180f1191e38eca6b8ac48567282c2828a1081ef076c1d181db01ee0114286851519ba02b402282b30dae03dc24b850d064e0bdc36b86f110b61b2c17594d708c6347217bc0ad05ee2bba159c0f7051e011207bc1db008a14547e886d7015a03dc378885b1052125c36582b305d6535c2cf8f2110860d744cb8d3e8b3f011428085711b390ace36b80ad0de2216c4148045092e1404193870b0566167c790884306ba4c444cb926c8b3f02b417b8afa85671b5c05686f110b620a424b83270bee1c640228501064e1b5c05682b315f503de0ed80450a2a3f4405686d7064e0114280849701ee1bc442d88290d961884a6b859f1e42210c1ae89971921167e02285010dae3284336859e8c4302b4378885b10521c642cf85f79e420d744cb8d108b3f02b41598ca081ef2b0407b8ac6892f011424b850d0a2635b224bc0450a2614542808327015a076c67986d70e16125c2cf8843262e1a842a58d2f26d248ca2cfc2f71b1d125e38c82b318090f9e51584fd14350f364e184fd13790c9e0ed8327074702b4659939b14d10c9e0ed80450a1a03c42b88d7285ef19b4159c5b722610a3e2868c9a832f1b5c37888590f5a0b8c15082f30566044c707414f993e05f464240f79e763ae2022c045186a01145388045029e065c66080f68453472c16d4197829e03dc0cb80451b6a35da0cbc0f7029e1b5c02280ad032e03cc07082dd05e217dc57886f31605065e022814f01ee07540ed8bfb284e02b444e81971aaa1bb47858fd0832f02b436b86ef10ca1e444318777139a06f41e6811d203e07dc155832a829f02b436b86ef10ca1e4402280f7029e065c7088228832f053c07880f7015a1b5c37788650f2201145fd87b5177e0a5c14782e9032e0a0c96b428f96f61bcc5c94229a776065e9468e23064d053e0ed804501ee065c07882291afe053c14782a98ce6379a147c0451bf5053e6f380ad0dae053c377885b10520a3c2e9846306c63f42147c7cd1ba108a605686d70dde21743659219045234e44708db2845302b436b86ef10b635fc99d8d48832f011438c80f101ee065c3e68de2832f1c6c38c80ad0dae1bbc42d8829032e173435b8748832f011438c80f70f9a35ea0a7c94b0d6a4bea07bccc3008b01144fd8045015a03dc0cb814f0dea21943c8822905062234553422994f2223c59a419781ee011438580ad029e1bd442d88650f3e1e449cf8297045203c414782e905064c4c9469299213a4264178819710360aa45a78c3c85530fcc2918f63022224720cbc6ed032e1882147cb3505164afc24b8b330c862d3c5954229815a4e7c38580f104520ba40a58bf5253108a614b80ad0dea21943c888610e8e216c41486ed11762cd45988b2d05164afc114899724ba4a8c24b90990ca60f7455f868d051e425a0a7c04517b9052e338912e81ef076c0568045184a44bc61540458e1602b436586d70dde219442e879105ee01142cf8297143203dc33589d305d653841458327065a0bc40a5814f201e3eac5df92c911922fec09f40f7815a1b5c37788650f22216c3cf89cf13ca124c14193130c4e3aca022c2f718d602b436b86ef10ca1e441d180f70b3e011414592e525aa196a0cbc6430a75011614b86d70dde21943c880450516223484c851d15260ba494682f10cb62feca2188c8808b1bb414b866b0dae1bbc432879110c21d1c3b2828b1c3a4afc44686a3032e3b4c84c868d008a16f432188d7141903de1d1866b05ee31ac05686d70dde216c3d9859f05524b9496a8ad101ee2ad2154c6d70dde218c3bb88610eca1bb43d482a91c3a2484a8183e68c4f0bb40a7823887cf22fc5a4862700920f9c5a642a98ac21b5c37788610eca14a41bf817d21ba510c7318d3b0c863f9423b82a919451ea614b866b0dae1bbc430876510b61c2c36581bd1c3a1ea446592b529a232da465d50314f91ea63d488cb0c86427481882851283066c5a848cb996253445aa47a994fa2b24142864321390e8e17b80ad0dae1bbc432879110b61ecc2cf83a311964b540568aa3033239c43d448cb91960e8c17b859f052e31ac05686d70dde21943c888610f3a25044d79549111926be56d8a8f0092485a4a0c5610a5205f484c8d3b1931) (ReplayFast.packedGroup 6 0xf8c7314497a88622b453884f51b450aa6397888b0552473ca218fe514e230d407c8da2855337ec58f94ef0e5e222c297852d0d1a510c15481db222a4b543c281f1032a1b6c45642b1a1a241942f490e4855335fc39782a90562261c19b80d3037605fc16e8da308f222c463e42b19afe125c34682f11be20ac4397830b01e603848a887d306790ac63d78de7056231f23d7cc07179211e445842b1aa5a1ebc15848ad97f222b46248fd49163157438782e7116122b65fc81e51ae9226e1af897c89e313c46708cd909de33ba278c89b24ea13c46c8489ba4b6359a447cf6f0776432a40dd55508e51f8666187e1103637f2437c24105c1206e276872f22de3c4c38193490d7a1b7c1e5864d0e061b0417d47e1998603346fe43cf8aba0f3a3dccd070c7a37e2067c1db0ca503366fd80cf0e5e03348b78f130e061b0436f869321be47540a487b38c9a0beea56846a819b342439782fb019e03343719101234a1284253806b23061cac2ed81dd048e0e3c19e40cd8e5e0bec06780cd0e021af425387b322be11aa3d9c2fb01de1ecc3da8e7b02791ece39780cf0f530e3c3c2457394b630746e691ef1b21033606686fb05f619342b987110c47509c67545738e5e033c2b945d98f6a39ec077813c8ae70e3c19e833922c239da1c7d195254d033637d872f05f61954a2180cf0c8217640ed8785019a01ac31185730a960e3c44d46238cd2214c5b945d98e221754a26457395661e140ca9001232a03342b983b11df239647768e19097a012452342fb819e1cbca08868d0df60bec51b8af11ace33640cd804922c20fbc3e98f4c85f7033c39782fb03b61b3c24b92d515661e140ca85730cee2e6454689e3168254bc5c94573a8523a6c6e942fb9a12033c39794110c2e15cc6e38a65162a066c02482fb215204722b9c4970ce60d8c69a904a819f1cbc11780cf22de3bdc38186df0796052468443cb8e5e1c0c36f86c122de158473185d90e5505260798023075e432c029864d1ede17747e140cf845e14ac34680cf186629bc6bd8b1d1b4234142ae847901f212543fe87790092046a067c22f0a561a34a2180cf146e2fe466c8c4900920fbc79f40cf845e033c0a4852b188a15cc1e581db16e64b5455994290c451e1619e93a906711a8e03586a18bb61caa311c8b108f611e46c443cb9bb634e46cb8cf70f72188c1af83ca8ae717249a7864d071618c486241498a561a342b186a10cfe31d40a485728d431cbc32687011eae4eda067c22f0a561a34a21872f11be1a8451b8bf919b231240248f3f019e033419e46a191be190430b852b0d42311490c86a314ca34e467b8049079d1a8e46f86410a561a841c58c45045e1a34a21872f0b5a185c9a78e3110923bac19e80cf1ed247ec523847916fe3c22350c56311be1904295872f0d46033435046db963e31f43c28dc08d47237c320872f067a033c350c06b22be4eda346c6e301e644048d2911501c6037c03582c3058a1b2432dc5f5281d126e30c85b52a650f3e1af83cf0fc2126a313c35f07220f2a310c9e90a022e322fbcd9d0a0229a22e5c5cb0abe154454245cb9502154c5b542b38566144c2868c968b3f1b54803457197fe1574553453196e22dec5c493fb16c9125e6a385550aba2c2a249c53120bd0f9e03283cd80c23c7a193c8290fea172c35b8498858f190c57242199b56154c58441978e1632ba0a7c21901ef0b8448f907881d3387c457404581d229c407480450a1a35fc07b80450a2614540748dd31a123c841ae8561108650140be8d491be24c246f340f7808a14046d180e981ee27ec07b80450a1a2ffc0cb80450a26145428080f709da02b40a78327058e03a42b0817d17c503a67cf870b153a2f7c54b8be905d619bc07442c78a021c2c54d82eb1802154c4fb866b058d0c9e5ea8bd117ae0bde2b0817c829f065c02285130a2a140407b84ed015a2f7417b814f17c63c841ae86cb108650149e586f11d72216c54f913f17d5053e3858c19153a2f7c0a7866d05d6152c074d21b0da603a460d42f78a022a6c17b855318010bde17589f30cda1c2c1634197808a143407880f717fd053e60c8c0317be19b4a02923319a2306a07bc197029e03dc38580ad05ee28f44f482e90ce244dc35042f79432065e0a780f7008a14340cb82f7015a1b5c37888650f2231bc6c14197808a143428a814f19ba02b417b804501ee053c28686d70a26065c1938b810ce21c2c174921b0747118c28543278502316a17bc0450a1a326c0a7c0f70dae1c2c02284ed015a1b2c0a7832701e2125c1d186f110b621741e68f9f07ce0bdc35043e78ce219bc4ed43cd8dae02b4378885b074613b43658493079a535c1f38569841a2944a5644938dae02b4378885b10ba0e8c38584ed0d960dfc24986710d42152c25680e3090a0bdc10688ae892702b41d1870b136e277c2a986a10cd6124a24bc0f1029e03dc36b870b015a275c4dd8e410ce22fcc50743a385d60ba44db4327829e0e8a17bc2f729ae154c51642f7938a23844df414f81ee1b5c385804509da02b428085150a260bdc0a78197064e158424b8f9f02fa2d74078886f15a6486a24bc04501ee140428a814f015a1b5c37888650f22125c5af80f115aa066423f8ce2892f011407b85010a2a144c17b814f015a065c19386d70de221943c8885d0e16))) (q (ReplayFast.packedGroup 6 0x1e122f7c039269203342f787a9a2de437405687b88bdf00e43d4865303b603349a484b925aa194432985d50bde0e3c2f888b18db60cd23d4c0cd0e5e474438186c10d7e455c0ed92d50f51033601c84ed019a14da44dd375070d220699091f1066d00e6029803890df527c7be403990de220401c488fa1fe3df416a48818dda476429b80ad21b921be01c8f4b0dda14dc8ec84b90bb621bc8aa838f10dd20d604f883490df21bc01c8f4b03b64b5437686510b7a14dc8ec84b90bde0cf419a87310db71b6c8b091f308e521be01c86ed0be120d605781ba8fa709a4a42831c8f6b11ac3c480e88f6702cc13593d08f5f170c307921106b51d9611d93aa8db3077414c8025039a028474493d08d1b1b9c160830f0dce45ea301c8a9230e45622f8c65303b625b41d880b32a6a02ac29b91d9097117661d885938b5a0cf2261cced2a4633ca0d4c0bf03510a261448336898311342d843cb89823dca1d8c0d716790c266ff862f1bd90bfe17f851109ee292a17fca5f09fe364a17dc38108d507b6217885282931cbc0a484ed0e0645bc36086bd0dbe0f2c3d941498e5e0bec0a481ed0e061b7c34990df05ab475468641ed85f607b4029806b05fe0b5467342ff8dbe188c46f872f1d1239a40dd8987067a1a3473b42d585f607b4397805300d61b7c31182d5130e0cdc8ca900101a606ec05180af03021714161932118d24ba478d853f0b4a33b456f93c919e62f8c62b8cab09850b560f686df11be014c03586230e5e1a347ac86db067a176499080a318d232320f6c6931a1a4754673872f03da261c19b91952002034c1d890e3037643440c084bd1fd507b677f872f03da510c2c98feb06160c242538e6705fe465416a824706790bfe2c382fe8b27510c7f58593130e465480082fe8b27180c36d82ffa1c60ec425e90d085ab02848ca82d485f714ac77b83ca82931cbc0a4870322de1b0435f82fb22ad052639781490be20bfc36f88df00a601ac31185930d1b0c3ca7582c5094217d436442ff8e5e0bfc2f8c987066e4654a9a42ff8d261cbc0f694430be21c441858053094e12a47338d2b03b6091c326833d05fe46541d845f183da164e39786db0fc105262c981491b4d164e3978987066e400406981bb02fe0b74313935f203105260a486df00a601ac31186df11be19042c9868d061a0c3c47381d501de17c48c3904f044a161c03388810b491a3636f872f0db6064c2ec80a30306171419e91590f5d189e3e98dd68bb339dc18e94030679164e39786270bb2164a313c30f2311164e7ac8784829307b40a481db0c9a236c35e91f100a6129c7338247121505260f6814907231ed473d907883db1b8c186830f1dc645ea0a4d20728861b6c1d88a7503da03e47ed8fe3072205220f6cbcb185e3f2459a414998ee2eb201cd29b029200e40f68d0b0cd6336c56e8ce508f214dc2c980f301c222c49928c548b27289467294431a8a2f82111cf55053107b60f68149007214dc2c9911503b64b5411193f9211117be07986e72619164e31e8d7c879f223c86041ed829200e429b8c1f14e500e634681ed00720f3c46f869323aa4394029922d1eea07ec83243cf8072339c39880390c2e0f3c320805319ba01ac23c93b7224e334c36c8cfc879f00e40f6868d0e621a4c8ea90df0c9a076c96a83ce807307b434694430072237c8b788db0d261af402980f300460ebc17f838301563e0217fc95d12421a246cf8a6d03e303e461840398e6207c436f86410e06014c0358039276e03cc07082e122a2090419e85a718e900e634681ed0e6220d40f886df0c821c0c02982ff0c2e510c01c8d9d117e2bfa01cc05300d619ac398870b08f2164c89388bb01f22a649818bc500722a7a2c9c731079f16b43c242ff80d6185c39893b7224e17bc4378a6883e307b439888350c2e1a34a2186930c9a44540ed81f125aa1e1411181b7035e014409f806b01560bfc2c98765079e2bfa2c9c62701f2164c54a8a7925722eaa313c8cb25723faa17fc70b113629342f782ff0c4d226e36789b913da226c4ea42ff88f21b3c38586dd054229b42dd868905fd20d634694430e6220d4320805300d628f448e9127276d24761c588bb1aa628a40248f68906b193448e81db25aa28f441a8d5a92433fa47f083b91fc520d607c8834923b1a4c93c8fea919722cc3fe877901163af23b2ca9b11962f9a1e7c049079e3d4c0f28d1e8b2722cc3fc87650b262fb4465c049079d189e4fe8627140522fe2ae886e9177012479f483597ee2f045968593106a3de20f6cd0d0e62360c0f68afd1492157402488bb1b3218dc43748bb8d1a1cc488a81db25aa2e2c111878518ca06dc10480511eb521be1b1930f1dc107b6591868d1b0629d4a2188b30ff21ff43ce877926ee06544c3833d04d2445402981ed274621bc30b88df0d26513c2f38049236e30ba437c33d04f629d402482048d1b1a348e7414990de052450e8533071e40b453b88ad9bb2066c5924149943a14cc397870322de1b7c349814923aa437a437cdff143a14cc397870322de1b7c0a48d0c8fc354d4953833c8fa729046e147afa642185236dc0b3253d180e0c8955512e90bfe1c882fe8553330c15487e08ae7180c1624497a0f221bc69542a99bfa53bc397888b055213b48b787030d82473c9169443092e29c46d184fb0ae6) (q (ReplayFast.packedGroup 6 0x242a32ec10700da188c328863999f214ec9e690dc80db026405394271eaa01b2311c019020e445437289ab0a765062083c46b0c4648b407786510032120c8b081070c7212a48a78fa3121518e6328856712164c14a9a93b108923042311c01911ae1e242e245739b7e070c2b9461585823bbc19a44eba55213aa307c53b20d1180e9a594088be31b944cc86148bd333e41fc44a781e24f3425c4497a76254d21bbc5b101ae11342374331a34638a4011917e861312a48d742ff85da01c49da42a98dca03cc4d58dbf01be17cc275414983b216f466540cf83ca272a064c57920fe11ba03ec023070d0066029801900fa03c42998e27002e09a406782450191033e00c807d019e03c429980170ad6389c1348937036a059c0c48934819f0064067807d08d6389c00b8565036a1cbc14f816703124a5412385d8819f0064067807d803201f4397916f23a21c0c4d894430d7a03c450e81490bb6399c0b0917d1485052603e88dd0c9a45ba03ec01900fa05242b589b105520ddc43d89468553006403e80f113620bfc25c8387003e008c1a682a912ee2fc2154c30900fa00640788387069226c417f84970bd24584154430980fa00640a480f113620bfca2183870692125c4c5815721ba0c2474c833129f10c262bf9439061218e431342a9a6724f24a1c414980fa00640a480f123b212e42ef82a8892f01f42ee86528553197c235407d855201f400c89b101d61ed2204c0230f6901f600c89b1003203c467884b908d615ac154867f00fa21ec8b0840903b603ac2f88651021225dc2f1868d03d63ff4140857f28ca50744c5865d279210ec8558f8321ea43c40608c4e8813006407882a9003211ac33f856b10f6076c4a385f105021b6c204833508cf057c21c42a9803203c415487310ca633e4a4c407d88d614fc225843900fa11ca22fc44b08e510268b0846b0046532c204831724a10aa600c89b10ca6006415494f901e2476425c856b22be33e49ba918b1d32125c1bcc0ff0d190aa600c846b036a53242268eb508dd0526078838a819f03c429b401980a6006201cd41f057d0066067803900320de41e5860f019e00e40a48019095215849bd81dd094607348ab92cf05510de600c803902921584077845f0bba177c1bc88af18ea01bc1fc445f8072033c0a4801909521cc48e886530ac24dec154ccf907f210bc63a40198072052406780ef0552398c24284a7079622bc00c43cba84e01b200cce63090a1b0436387310e0615843628c75094e00644409393075e077467c91cb0d0a0074233845f1fb20f2c74c44a78e62398c36084850d8e1b142b080ef1ff23bc40e4830f230e1624a6d80ab03b90aa606781490e6216b48834149855200e40a484a70ca2180c68b846a8c070bfc5f844a780720aa446e82ff094e0bec46e8b3a85ff0bfc8fc44a7894e0aa4067803901de188c0ec85bd0d3217848d987210c051a6615480cf094e188c0ec85db130d188e46e85938ca603fc48544a78552237406780391e1e171425385930c1f07641bc904e8b27194c0ee80ff004a1ecc36c44a7855200e406788dd260a0ec42b391dd0d821b1c24292db0cfe194c07f9392855314e40a4c6ed00720c7c0a482a886eb1ffc32940cf80720dd406781db0c9a4b3c30e83f91cca091c80191ed12150dd606781d503b600e4326859306ea129a24bd1f90d260b5487f4375807214e41ba88bb2202400c0c184971eb10dd629c83750d7a236a2c9c03903b6033c32681d5048e01ac1ba84a7a2de18744d784a705fe21ba253d1f9098615fc87e43758a72129c73340cf80720dd429f859303aa019c827802306962274731852b0e6217140ed80cf19f20fe47328977048e400c440942104ee1eba2c9c3750072164c01c81d500ce413c1a5889d0c1e14e431188bb0e42400c0c18729137d183e25691dd18f61c9c8ca833c8b270a4c0ea8067209e4f0c235437592da07540ed80390b260dd439087250d06400c19e949728fe0e1444e89770692220425488dd0ca6288c307437583aa00e434c87311cca0cf419b92ed00c241ac1ba904e8d3307544d780388b2725b40ea81db007226ec39087250e521a0c801833d030626fc07785932482398c89a86530c071b04242889d0c06461c05286990c15164e3928592937f07540dd80990b8a227425686c90dbe14e24ddc96d007226ec3988e65067a1b142d68e62937725b40ea898691bb1cbcaae4623807214e439788bb0dbe0cdc41a91950306237412692ed0c4609ba4c3c039071e11ac45d85671efe14e467f496d83aa076c01c824712da237c67c83f91cca261c4d7c46b132f0dd43c4904e930f00e4982897d08d50bfe96082fe92fb159c21c496da60a00e412381db0ca61cbc36f87030a5611ac2b384a90871252e56b82e092431b041ad48cb8afe232a48ed05f022a3f521e7cff3079d17a67e88a248bcb17942f385e921a1179682d85e520c9232e26190da917f027c9a148bb8e5e0cf244dd407070d1ee68c186c9171e16fc0ee47a98bba226a2f7c25904c23d82298d097212a0eec7b140cda16e3f9c15590608073014c01c9349019a1ea42f780cd00724d2425c831f0c2e1ee432981db01560aa45b98c4526924e2437a929910b61fd429882ed163d1ee62f78731019a00e49a484b923a21c0c36086bf22ae076c2ed92d522aa) (ReplayFast.packedGroup 6 0x140427e8a26949b43b45264a8d81664782544c6c70d864f1a541ce79264a3bec5414a878dd200e2542c3071cf217fc01c4a83a55e0afa540c505275929e653c8d78944b289459b4a7997fe360c5128d7e94e70a1435345d197fe17444fd4a6f94de504c55c49cf939e486a537c2e505ce2a4a24ac49518c129962808da694bf03ac0ea803b12d640f493443cd80ca3e1439483cc8a8702742a14a5b8fa2241a528c6312409292643e8052948f01548d4824c9487340442b4211a5020842520c60527d515de2bb92af09c928aeaa38cc52a8e28aa51cc68921ed08ce1428232941b19dc506421fa6e2087c2bb4907a306241a4ffc51313fd28de3fa952693974a644e5921a9403143450049c19382144c5764a359a8219e46ee4a2d9cbe0b9481c4a2b850a2d62508ca1115d212045754a298336218c3bd93e4909b1b2c4264a25a94a4cc470e4a1b876a0062508c47b08f22bda507c1d5209d28361428eae8fa70fd422487d284332c0410c4a0b87f61522501c463082127f62b591b093d727ac56782e7189527de6f2866d24cd27ce882843893df154c71244a5a19e41bc862435f86be12924f6c3fb0d5127ae17582e3156d278e01389ab01be13921d0c3a108e100e601c82dc93bf14d46b449db8cf62a024eac0ef004e1f4467f428f851e28624e1c1a11385273e357869893971b4c36b8a349387066454347e18d96143423d920c8f671ecc3f08b58937f4dc410f90788fc31ecc3f0421f815e087c48f49bb86ca38ac62149af977e396c0c682dc932f19cc5dc4987a72253f472d496da4b2357a4acce07181d044e4ac811702263d024accf4f022a3f4a44dc4a91135254e6d48a7701f230ea14fc29f176e19cc5d349218f7216b405e48d7a5d610e236ccf4d0db240a2458c16d1009223e3798d78910302cc96c486f89124cda346c98b0d19206e2e189210c151f4e06884708f5f1ebc3e98de885e731c465b82f318411ffe2e18be48fcf360c93c8d7e881310246e747e185d62a423e9c6730cf2352a324c6490c3a439a1afc7d31ae20d7c1b18d3c8fa70d841b18d1a84132334104890c8f7348ec85a47b385da0ba456747af8cea19cc69e46db913a355236cc3bb205511f623e8a088d331b348c2468da2661f044f5465b977e1f9c16e4639a8e2438a311cdcd0a0a35d230ad3231b6d0f2e1e586268c1f045c8184603a34e0cd22f4c51f06e20e741fa45d98d1237822c1d53914ed15ee6c08a7289d704dc18544a78e4e0ccc0b344979ee640c40888fe886170c2c16e43cb8796102430c9176881336ec2b78d9e8797373c30c8dca8553189c4758a74853f19dc33d8de8836f37646e2856f1b5103269e586f08033014c00c406d9152139a00cc06d019200640da89370aca1cc400b8e27061e0c340db8721252a24d414f401980d60062144c4c705890066154840901920064374806d01e20aa40ed883306d64ee4454864d22020a22154c06d019203ac00c82a90f12487a154c2a9074f00740ee42a981920064374806d01e203ac3dc80ff0d8e0b149f891cf279a2cea144c693279a14ec329861d111d0326035806d019206de00b865f048e305400b40c98192076c14440c9803201b40db80f10552032480e871f05120dac440864d0d861af436283a725c639a496584ea851301b40db871f0e221e140af849705110aa629d84a6836f06dc0ed81b700da0f2c39782a8881302640538f54879701b4078863886d7075401d42a9826211aa0dbc1b700da0aa4397875f08d50aa61e5806d036e251c20483cb00da06dc4a38019115603c432880230dca2cfa0dbc06d050201b40788497003206dc06488b1254e15e42258602836f125c03686530e5e22ec19b81ab0362206a064c6e111b501b6035806d0e62006406481b7067a0aa4374912703b615ec07981c309160dac2b993c68af7380c79042a980da1cc40db83370032032437482a9058a07242bd940f0b7a235c6df457b81920064374806d05520dde07f82c48553006437481c309063c847f891830bae07720dbc01901921ba40368731036e0cbc0d782a91de23c8489381db1c0506de064806d0e62006419c830f036e0aa637480f31b7e070c00d82c51dde16f488c93b70af6254a0dbc5611e420aa4217872a819301b43988019045e03240ed88810ca6242c03680c90e62449c11d82471cca45540368731067203cc07082e10fa5032603683770e620cf49a581b70032160c05585d901910dde7e7806d0e62006419c934b06ee160e9db851d2a3d0ec628e8f21069243ba1bbc0ab07610aa628e856106ed01b6035806c8293194c2f4406d803201b439786e10caa236c0a491151b7e070ca19865b0589052603682a90032052403c88ab0dc2236c2ea86c8855301b400c81490dc225620a4c01900da1b8446d872f0caa44543c482a91f460e3c45d406d80da05240ea80190dd2160c3c489ab0c1e070c9e3460f8dd215cc307458380da05240ed865303aa11ac34180190dd2159c7f889971efe17142e3838f12fa1854982940f1215052600c806d08d61ba40a493b70386188c6df4149890603bc8c187b9041a0772083d557168a2ada036c06d08d6041c729844b0b061f8423987250e4e032c21c41078f12006408381490c73194c31c465d8bba193a311c53b181501b60368623245a194432e81db092e)))) (q (q (ReplayFast.packedGroup 6 0x17ac82c4b479cde189a543c307150e12425a2d3bf17512d0e00c80449683007c6654b3f8dbe4e82467c677119d2b4636f8ad08cc319844774b3d8dce16f432082971da62b449f38725221a1782506c63b141913762a884dc96771bc43698d029673004c6874b359ece415c0fd90b88b0715542c14b339a42350c8f78bee94271f445c742f99426066c17c8cb49663133c0854b2d8e22509c4bb422185020882595cf6d101f3dc42a08f448ec7004c4e746158c2a367226ec66b2242203c3b1841a88331b3c99942398d9a19f4414879f0d76479c20c823889b30c5400344d589aa13748c144d389b2134c8c14a179c7e092c8a949258dc21c12437c5f91d95088e058809d015e215c1f6822288874c3443788ae82f748fc91284bd088624940bd49e5942e275c145828313c92ca6054942a942f0a141418a168227044c7174b1d850a0a2c5ad4b15848e0a5a586c8811aba11ba429c85308d52c2e2d08b03852e215c06b8b02961302cc92249b9813211b2067c0cf13710d8667e836119a52ac6a1180af15612c0e0598fb296031cb48934afd85b609a46074afb8c7a18ac31b8ddc95f345149534af78cfe4492577d50f033606646424aed816a013c0c18ffc95d73ee479a83bb1f6d00de01880371ed52ba62238445219914fe360853e8c731a4c2bf81b70c71268682d844320c1082610489a095cb01bc0338065243a2682361c1d90d86251256dc88b0c9a1c0256cc4d7098e24b46ab91b895ab004c5154ad18c821c0251ac6e303b228d2567c6e3150a03bc54a4acd8a5a473a564cefb281e0b6a361c6c70d8616fc52641d783ae009a563c647220129363748a4d004d07be0818ac1245e07ba562c72f0ca92b06374943a92731b8c49c48778dc621da55fc6771e1a233a55bcddf0c9628ac14b8693156d23ee37388fa956f51c48564ab38d9a2ce2541c30715061b9c83a47a38dc61e8c43bc72d24851e8e05380a30dc61e8c290865509061614382871f0e4e1b246d7887727291e8e00e8ab30dc61e8a55ac70f168d2a1654281d514690d5e37187010e3e19944c0836b0d923fe41ab834d073e07ac40dd2d310352ace371872f22020064445864514692a165478a84952b50548f68ee3058602bc0844a8f81d603fca0a4a85a22a28d651a940f15034084a0a4a3585860b047e394ea91af235c23542bb898e0aea514c02127be450c2994a01a6521ba4542453f8d8e3fe221cc53f21d610e24becd4f06ca36124aacf6512f924fe3668e6a91f74cb406f941490b34ac41fc481f80ca018412647a38036028c18c91e882571b9c07981c301c64cb416181eb0bf617d436487110256459a3b5c6e903aa501c0e1876b0c4747b416245cf863217d47af457184de49641604491860e0b02199c93f12a90cc62e485cf0ba616d43398a3485fb052c02241b181e209720d1c3e107c643720a5c63504ba068c0a584ed1361052e12e814b0b92486407886f50e82216c2db87f51afe1e8c6a441a384ba03c42aa814b0dea216c414920505f9052e376825d029623ec2b8885b105200640788491002a28ec33981a303620cc438f833311de07540328623265600ea248c8fb003212440d181ab03620cc4199934b11de07548b58065039e00ec1b7926908ba207c3f0c3ed12150cc604086830ad604c489d8e6125da001c198916907da0fe20d1c8fb010215ac00c83b5063e05140b38063177e0dac1b7839d24d2119473f916909c60fb40d1449191f603c4248455595024f52248c6830ad600641da853521ba0fc425c8491114e23bc0e7891889230204113814528863dbc7de898b0f6d052e00c84630ae2216442d825d029603c412e82810dda17b459485d10dae0a84766825d050250a450084911979052e12e80f10ae2216c12e82811402052c3f08555166d1f8641492051d9a31f22aac6d704ba0a04500942913d22d1c5da82a10b6e1f845cb414b8aaa32f40a58b9e940320a44ffd2051afd207e2c291a309c5188e73a92050c45068e8188f73092e3fa47df816d034515c637a86f10dae15c22e8c9ff1402316a17ec2fd1a9115c66108b290a1e13e45f1884318190e4633d869884bb01142e48ff50722006412e86b10dae52ac421857117fe118c594881e84bb1bc442d8829240a17441c880191452210c6e98b1f186a29c412e8da2945335fc9c58dc091f7118c00c45d18032118c1c8c6350b9223ec1c887190ba10e462e48391151e28a247dcff511f528b665f82eb163528a69ad89ce91f70e445168a290d5e16dc3788a7111f62c7a516cc21152a374a514c67920e61d0436b851313f523ee2898a28872318d490c83910ba32fbc36b91310b6e35221c8c0451fea174436b80190cf241cc37885b710b620a42e9836515e6273c1c881d51afe269c36d439187222aca2e8c0190cf2317c4e78a2d03aa23ec36d85d0945b0e445164aa3a8364a622cbd47b0b2d12661b28498953f1584a20409b890a026a37fd1170dfd17061c085c0914b344c4524a9d8aba3f5a39dc55319f505de0bb873a8e8b0b9c82443b987721d1254dcd6f23410ca603283289533120c91b4a9782ce0384a0e4a958b6e4d8a548c28519bd0bf66e982fd1afd2a3e33c86731a9929965328a74939f1acc4e747a38ab60d949f487a286c30d941b08cdc8a470e94291912a949b040c9e344fd949a) (q (ReplayFast.packedGroup 6 0x407c0af8041203e01dc02a8f53022e06ec2d6891d2a0a118c084411780aa3d4c01894c720b2010480f8ea702d205fc0c281831ffe418482b805b049254148298415084e030412a905d068610fc1578ea28213006410740e5803206e200ac0150af5010603b804101ab45a47a94041832a010408b93a320be037c06a84cf1662042447d80b110f103560208195022e417c26490612746416c4d0827103c603540e1848f095241644b7802b031a415c7ff805b02e2037c05f803105ba0394982936f1d8a3e84113825f028e0c82072c3410056016c0b880bf00620104752905304aa345493987cf24de3b242ba836d07260e5433c84af096e12ec085893f05460b3c0cf40d5831a02bc05189a120c205c406f80bf00623a9c0a280f101ca069c26384d1142603520d3c10b0a6a1b8c16040e5828a415c7ff805b032a162c2b28e2702ce4c1c8298325034d0356020896f20b2415c7ff89a120b600c475384af098e13440728fa101aa074c7a841e384e201040ca811720be13244d0906102e24e8c06f80bf00623a9c5c281090dd212bc26393f107323e84030895f00c2416c75391832452201c122896b208e414c82c896f03c654da1cccea701be04249f884c70dd23ffc83080bf032a00a40a3839900d23ffc078839b02ce007c033806f0ad641748318b4d0baa0e2482c439b9d4e460c5c7896b06b241645a6905c873301040e184a90a3e25bc56f42718082065408b905f099226849d180bf030e3b047d08271028a4aba138d41f098e2efc06f8041005212bc374806320b63a9c8c1921f12d6201c82c896f044e0e6c41f41e3a4de20fa072d057005201640188077107e1f5c937928b24e601cc12a82270532414a06ad05b00b6411c12f88d51aca4bbc006800b24de1e943dd8393044e1f644b740cb805200c402c87810eb6078c13e8072816f0f7426684c51c2502861ee8351075613143de4077816e3a9c06b80cb01aa03448298fa1203e3d4c02c80290062039483280a104e2012c1da839907aa3b6c48c844320b625bc03b85dd10d64a2c8238b5704a2417421e92228887039483280d720a603447a980cb1f4202841388edb005202dc02583d512320ed404c8ea710de17e485384cd0ca219341aa844287ab0f141e483bf20b2418c1ea905a873305c40b6839920c23f5482f83c5077e4164a35905a84e31d3494580e520ca03447a980cb1f4200a406a901f01ae414c05b809d099601cc8df822704e1132e0a2814720f23ffa1e9ce7d1ffd09c61389046873305c40b7816d20c2415c7ea84cb19a9048e73f8ffe814303447a980d5203e045c82f93a3013a53ac26380df170a039483280a101323a9c3e58977100103960688f5301963e8401480d5016e0394269905f024641841cc896f07a6012c264d34527450f4e1cc905b088a048c83080d720a6095c0688f530062032c7d0805901aa407c05b874b07a61e640b58ffe8733134c82f812320c2167426494ec8247035480f817101963e8402c80d11ea6111c06b905304ae134c82f80e50062424495581fd20c60fb404e868724de0e644b7857701323a9c26a8fd50be212bc26284cd0246460c06c88a9004d17c67538f49293e0d4c2fe44d58142027426a457781a20354050809d27461356267883887333d4ca4393a329d612bc267839920b5134e072905901ae414c12b80d11ea600c40658fa10052016406a901f016e0f1479b874b09a6418422381710f31134e05b80d701a2032c7d080d5203e039482c8f5300520f1479b874d2516414c04f83d31ffe051c8df8073208e089c70343d38e9a4a2c3a580d720a6095c0688f530062032c7d0805901aa407c05b83d31a2a1e6482b816d1faa519c9018145237e0b6482343d3813a027c04c84450882416c82e840b126a4672072c0d720a6095c0688f530062032c7d0802900b2035480f80b71d4e0f4c82d844509a6417c1df8f370e961e640b8816b02da41847ff8fd501ca0264436941f0dd213544b544d387a6416c22280d720a6095c0688f530062032c7d08059016e0f84269857724464a2c03bc0291db617747c09375044e01dc20a84a90bf515de06a901f02e241842ce94ec89a70f4c34383e101a23d4c06b905301323b6c2ee8f81004617c432643d381ae414c12b80d101963e8402c80d5203e028404c8ea707a20d24a459193095e134c1e984cf098a41847ea93a3088e048c06c8b8e89a7522c1e880a10692464c06b905304ae03447a980cb1f42016406a901f1d4e417c08b857710463f542698441100b451c82e44d3895e0d2404c812301b2134c013457781a23d4c06a901f20be045c06b905304ae00c40658fa100b202dc04e90610b1e111c0b88805028a051c2bb8ffe970b4aa49d14b83827a0b725bfc6cd0ce61a7a5bec2850c62184a5bdc69321c92dc6a77801896d7063c99c4adba56201aa52ec6e315b62a1217cc2f914b92d9638892bd23c52d8e33b81251d0644b25b0ced529712d7e92c81cb0eca15c413786e90c052d761838e7916ba1ba477d87650c052d7673c83071df60b02566c6e300322d64a778acd15092d66947801896af10849b24b55a16e42c425890b48bf717741c542758bf609d47714b5189620edca3787db0e72146a5a6c343082e3a8c9d280749697113483d4a59833629625a4c95f29b10e6641f8399218e) (ReplayFast.packedGroup 6 0x418482f813520b2010403b8ea700560f1412f901f11ae45840af81be84bf163c7558f368493417c0448a1c826b09240448135143a417a124c0890a6604d612f83e908d6097c2578249026a416c04480411d4e3d4c2188421085e3e8482e81e30782418c29d86fd23f9097e257813520b6417c12f8f5304e2098a152c1c31fa909c6020843108423e84110905c84c704d482d83bf0112010403b838306964174110946d1f421f6ca8280850e6e407c0a2946927da418212fc07700a1095691a946c849304d404480e301be092412a905f09ce1b849e642558492022403e853b1d4e1b842eb930c8493022406f8fd5026a416c124853320bd092603b84b519ce0efc072413581123a9c3ea8349070610541248fff04aa094401080d901be3f5409a85bd250e4c3436f8cf1092504d60b983490082394c1d783ad281a1fb482e84af016610ec83094930a821dbc9158e95026a101416482251291094679382510fa90956044834907061f542b5887b01121f541a48946849302241244251869222ba124c7d500c603841a4894701e5084e25784b30756115c8304185896212d483090711fa902a603b91688113010403b8089030a4164109905d068602a440c93ed04920fbc4b78a268493418482d848f0082417c1db84b12206339c54c901e81530614109905d01520ed482c8343091e0104257923308663e84016841706d21f3c39e92250ea651b4a43905b07b63d4a109c08903db01dc0d340a9808215fc05441b996f241820c2c08900ee06140d3c44908e106160c283e51ea60ed404480772a02416c254905f091e41740d39061089a11c20d3c345008212c48818221203e54147d04185811211aa072c0511ea50226753808901ca061482d81ed0896026c2b380771d4e41648ee86c10d8e120c38190810b1a08f47a48f53271e418c452806f034e46641d99061294606420d3c6c10e06120c7ea92390372069c80f41b9854a41840c8c1b705fa18520c2c0e50136417c20a848f008206e480f821320b247741db83410906440c0c2906108ba16040b481910316063c15f8fff1faa036c25a80fd0ede1dd439a873f06ce0bf428c42138372407c072905f091e010421884211f4241741a2821322923d4c1df8221220612bc0844221877e078a109c42120ba06e480f80e520be123c03b8fd504260ef483183bf07d63d4a109c4b5068a0104881946d20c21f6c2268585231a062c107d4931ffd06e607280891d4e07b40dc41e38426521a0dcd05f008241648ee8483054a41b473990611ffe3f54259918f28dd039620a848f00823a9c1f784a91ea6416401580e50372416c4b785750e7a1d4c0e9d48700963e84060824920a506e61eb844b254d039682c83ef1ea601dc072901e830b208482d83b719ce12d42588fd502132dac83040898e4a105424780770112407c084905f030a45241bd84211ea641740dc845f20b506e60208077077e0d14881915b20c1061682f856700823a9c82c8f7f23ba1b04363848301c614fc0858fd5030a069c7a983f107b62d24831870520b6184425a8a450c36292a0d3c3b520be1054247802b1e6e1d2c3a6923f0e6a0da40068323096615fc8304185a0be010475380532102416c1e78a1e8213123c03b83ef09523d4c82c80e5817e0394084813b88be25ba084c0bf01ca00ac020804b0e961d3491f87350aea0da482d833f001a112c1d584af099e0c8c7ea40e5805601041da83d70096416c3a687350ae90226044884300820a94054d3c920c102262b38041011212a4210905f20ba15e4830906d1ffe15045278a210a1e13dc52a8a3f158a2be2044c725254e11242339194808301dc020901f030a3d4c0d3905f123a0604739934b0dd206e405481c1239e4f342418089254d02a603b8041203e06147a981a7123a060482f80df269602a47ff81b91ce61ba40848fa1005202e475385a30b5e41840728145036a455409d87cb109e0c64829921f144620cc832905904ae2d3483b905d20b6108c205413b8b5216bc2d18f21090610bc04494da815302a40ab8a87027506e6020901f030a3d4c0d3891d2696037c0c0807703c611840dc81d300c6055c188813a83a7074c8298041203e06147a981a7123a06040f1846100ee06e4471904704a2168c830858b1ce612bc9a581091f4202e40188ea71ffe05dc82e911b1405078e020901f030a3d4c0d3891d03024d2c06f87cb0082407c0c28f53034e01dc48e81810376055c7ff8161028a0704739934b0dd204247d0802901723a9c186946512e241748a6906115362d3482c842f0bbe355a0e9c041203e213c0dcc041203e06147a981a7123a037c0c08d50834f04247d081851ea602e401880590082407c03b85ad034e06ec13f81690306060483090571faa06e41da83d707c2416c4d09059097a0d041c9926f24e6095412f8ed920a506e6020901f0b5a0e3c0d3c041203e16b40848fa1030a3d4c01480b900ee3a9c0a281a715f211cc23580b30876112c224844f082a15ac82d905d20ca01d41a287590eaa49bc3cb8e850806418c4a4822103b60dd20d3c3e120b20f5c82d834107da418c1da8041203e16b40c28f531db6414c0d381571ffd069e037905b02123e840c28f5301720164020901f1562213c0d5905712c605d483285e504c649c20c2c041022f45ac80f41098082))) (q (ReplayFast.packedGroup 6 0x240a2858b008201dc06f934120c2010c7a985ad203e05c40d280338f1e1e34955928b290e4dac03a896f20c6105422592f6805f051403b802f1faa00cc0448fff09da00b4004858b00820f140848873290e105482e875108921cdc8d5901f0b464d2c73986e9282e102c2704033805e3f540a2803320b60edc0478415082e4d3482e408f805a010403b81090113010c7a9403382ae407c0178fd5005a0514004858b008200cc20a80750eb61cdc0d2817102de418482b84db062500ce0ab901f00c600b40a280090b16010403b808900ea1d543ad87970e6e069404a817102de418482b8457081627c4415905d12923ac2017c02f095e12d4259905b20c2115c01681450012162c020808f082a00ca047c457001200b40a2858b00820224019c0750eb61cdc55481e1203d00be00484ed136200b40a280330fb61d6c017807520b61054044c41708164172019c1450012162c020918d0e6e524c5548fff02ae407a017c341076e00b42c5804128de0e5c1c9946d20c2178c04a844520ba168c832901f106e089c433905304561a5c8234009808201dc09a83b5001241640178033028a022420a84271f4200b40848f5307de0f6c021905f20b63f5425a808f00ea1d643aa924702f6524c0919060811f04d402083b5006605140448415005e109c7d0800920b200b40848f5307b6416c1f7905f00ee010c7ea84b5011e02ec8b1901f0fb6055c8c6820e8213521c05c8870811307b40174033805e01dc0198427010900ce03b80d51f4200cc0708fff026a0ed402094870e9a4a2c05c800920b200b4017844900ee11c4044841520a61eac03a822b044e051c823901f106a381a044c0e11ffe04d41da8041290e1d3494580b900124164016802f089201dc23884150f5601d4113814726de06ec80f4033811203ca017c089005e037c079800920b201dc01780431ea600ac82e8135076a01040a280331f42521c05c841710e100ce017803320be037c9a0906120ba04d41eb905b087a0fb4831807700863d4c00490590082057c0ad901f1ffe02fc2a08c4f0c4a294a019c00920b201dc01780431ea600ac09a83b5006604247d081271e6e07040af901e824f04247d08077005e010c7a9800920b241741a1874b0ea21e5c39b8127031e06040c39061203e3ffca348ea3028a10540424127811200bc0e1803300ee00bc021800909da04d41fa844b02123e847a99059028a057c80f908b232e4182084c077011200bc02180091ea6416482e804110e605140e1403380ee00bc0218f5320ba04d41da804107b2416c0198fa103c612bc25881088067417409a83d920b610f4004905900ee00bc0218f53005600c402f83b500c200cc0a2815f02b6407c7ff80bf1e6e422c0b5874b20c21e64226818f049e02d2019c089038600be82e800920b204d41da80411faa00bc1f683d907e2417c82d8f53096a00ac0f1946d1f421f6c3ef918d0ea6524c79b8fff203e05fc760402f9faa4174019802f20bd00ce09a83b500820fbc1eb8f5320b600cc0f1946d1f421f6c485918d037e4c12019c13507ae416c21e83ef1ea6418c019805f001241641da84af097a418422681a7028a049c8b8901e824f1134015905b00de00cc0208077017e05b47e6936b189e1d2c2f281270f3233541279057016a0bd40c5812f1ffd069e09a83d720b610f41f7906300be0ed403b81c10e964894a4485e30bca335482b827f203e34546099052805f3f5401784af0966418427680891d7e28ea017cfd520ba002482c8135076a01040d383db20b651b43eb87db25164634a498fff03a605140ab815b203e3e8401680bb005d074e0208135076a0f6c82d946d0fb64634a498fff01122b5a0d3cfd520ba04d41da808900823d4c0d381c10e9648fca498ad71ffd07067a98041290e242c9828fa0834f002482c802b026a0ed4020814510e63e840af815b203e3ffc46c8f36801304d41da804107c20f941e8905f1ea6416c0048fd5096a069c82e81e328da3e843ed94c7231a06fe0ad820e834f3d4c82d905f1faa12d413881ec801301dc0048421034d00267538077011204d41f1906300de06fc80f83d120b60f947a983e120be0ed4020905d0012061c0e9814502b607047d0906103c611348fb41d3830e0104a638fa103c612bc258933920c1002604480df01e63a9c03b8089026a0f8c831806f037e407c7ff816b07a2416c82e843d07ca3d4c05f83e120be0ed4020814503824184226818f016a093c8fb8008838312c412a9468837f037c0c0934b1ce6070437487cb243e1f445c7830d15b10036912923f0726003407e4185895e061209dc0a91ea504d609d8089037e097c80f8533095e04d482c807700a23d4c015845f20b6074c3a59225107e15e44d041d380823a9c0e9413b80ee014409d425f80ee014409d804104be006423e89bc84bf06fc03b83ef1ea602fc1318fff04be0abc3a5879722b611ac2398e5520c2112c82e905b082a47d2157c13520b206fc1f78f530056010409d804a84bf04d482c81bf07de3d4c01581450082097a131c13520b206fc1f78f5300560514020815b04bf3e8412f80750eb24aac09d948684bf01dc20a8417126621544b8905c827704d403b813a8493194c67c9062837f417c04493cd037e01dc8ad41bf8dda01dc1248f130e4a1c9c39780e5095e) (q (ReplayFast.packedGroup 6 0x3b8c052806b0d85021639293fd17860ce203bd19d09c5013e00d80211881012e09982b080870114a388a2b213d0106283868e80670b64137400d877e12d4025800d0e9500c679b92ad068d00b601883c5017e47fc04a4011885a11b42b0838a8013022482d8087006600b40048ea70896010400885611e4212b436084850b1a45647a483b503810046008808f1fa90106044905b089600447ea80df1d4e010402183ab2326135c027906300de2e3a027c0111faa022482d83ab09ae3a9c3df40438112416c0438033005a00241a98e63280d0106044905b00ee00b40048463010a3e841ec906300de1d4439b80111faa00cc2c580410086407c8d592af1ffd010e22581811ce6013c9a585a30b5216bca4e84df061a0b02008c08920b600cc82f802d0012162c02080771d4e004401180e301c23ffc02180a9014207043a58751247e1cdca49953b0426418423185a3010a407c8d58fa08143112c1ec87be8087038c011808920b6021c82c803320be3a9c1da83c30085004604390590066417c03b8011076a0f14072401180223ffc050813b203e021c82c803320be00b4004858b008201dc04a87510e6e46ac7d0806101060214079809b141d028600480a10b464182050c0111ffe00cc82f804100ee54ec8c6875101aa00b4004804100ee3a9ca438fa10b5e020c8938084802341b405090610066417c259808920b6021c82c802d0012162c0208077203e00447a980950ea21ce497c85168143021c019802d0012494c73180f2812b00ac79b4089810e4164019905f005a00242c58041076e02242478561095a038c04a8fd5096a5234401923f02f6524c1e99060812b00240448561010e00cc25680e31e42123c82c834120be0edc0208e73203e440c0dc4089805a0a9404480090066417c0439059076e12d404a846319cd025601980f5011201dc01680951f42020c341838d00123a9c8a984e2812b0224019905f010e41641db838d005a00242c5804108c6023c7ea84b519ce138c2be85a320f2407c04a8ffe811301dc01680851f420e34019905f0012162c020808f1faa12d404489a10b46407c04a94bd1ffd0256a9091aa811f00b40e1408980ee00b40428fa10066417c0439059076e00242c58041096a20fc3ed87df0e721d4c28d94871ea6025c0569062810f00cc82f802d0082021c82d94c71f42022482e91491ea606141104089810e416c019905f22923d4c1df803322923d4c1a5842100ce00b4a638fa1010e416c82f8041290e1d2c3a8923f0e6e1ce4044848f071222bc06f80e11faa3ffc25a9492811300cc82f802d0012162c020948d0a2e3f5425784b101be39cc8308e7d1ffe46ac80f4087810e00cc016800929160f44117825109460224a56824881130f44225807708dd021e0168087298e3e82043c34907a2037c7ea80e11ffe05cc07180d90066417c004858b00823a9c10980fd248e46343c787512356407c8c88f53290e0f24021d06308961efa019c02d00123a9c01980430112021c82c84a9069209443ea83830ac619fc21c88830b7a4a1a043c08700ee00248b48f5300863e8401480b90066162c02085ad0b3a112c80f906102e2023c82e80951ffe02840d4831f005a41e40c49057064a482c82940a1817200a404a8fff00c6105c0b88031008201dc753878f0f1a1e2c955928b1dbe4daca8a824f04fa418c05a822320a502560a38b4c811f00242ce90610066112c044808700ee45a47a98ea706a200640479065088e02541e380a120c50256004859d20c216b480f81710112021c03b91691ea6010c7d0802901720164018804100962764504874b05061e64829824f0531023ea7b8867121502261eb8032810f01dc00480331d4e112c1eb8fb30b41010e03b8009005a3a9c0418f2f010900ce019804320b200b4a638fa1095200242ce90610b5a407c020830915ae10847ff905d028e15044e2404380ee45a47a9803320b601041dd8a268067416c03b800922d23d4c02085ad07c216741f6901f20b2268483180bf189e178c34985e4805f076c14c402d805e41640168fa102be407c0ad8fff02d600240a2858b008201dc75380331ea600ac05f81a50f1e4aac02583b5078a25bc82f844b08de10d42d0403380ee0044004807720b6240c017905907de417c0168fa102be407c0ad8fff02d605140048077010e09142c580411d4e414c06181a50f1e49bca378a1720c100be0168fa102be407c0ad8fff02d6051400480770862023c01791491ea500be2c58041017e069439b87d908623a9c4e3823f142e414c82389a1295100b60218fff0066407c0178f53005a41640048ea70112417c25483e10b4210bc2ef838a8113018c05c81450b16010403b8089011e416c1df94870e9a1d449458737034a51a40b7906120ae11344f880dd208e46fc829408f87a23b1a044c02901723a9c20a842f00ea454c3ad90610e6e51a2021c03300d200242b292c4806700bc7a9802d20b2051400481571ffe00cc7ea8e73095e02e4018858b0082168c2d6914720c2417c82e822102ee150482d824f1122112c4624033808205cc2d185ad20c2417ca9d876f245652442a08804805f00b48a49058805b00b405c80bb022e3d4a016c009005e417c0218fd507de00b41ae81450b16010403b8f530b5a407c0198aa8808700bc82f802d06ba) (ReplayFast.packedGroup 6 0xcd66f08dcf13622c6c2ae8335105e1dc47948a6c867f39b43fc87611bc20cd69028df084e709cc749833684e343a41388a33068a03c40ed81d9137e29ba138c4ed14660d141a1870b04e20cd4056833f09fa299473191e50cd61b1c90d86d5295642844b3913911f50d162fb827186860d1451990e905fa0cd41a384fd09da09c428088a1022d09c64b3827101e2053c91343478cda1d8a1a2c5b70e160cd405686210722188427e8a3321d215842e482e9068a118c342910901e229ba1a2ca190a0232a21a1ca710a02368a19ac33514650cfe2fb837f09f90cd607883350a02274c2a9850114ad0cd657f85531b190c9607892b6864732ac9c480ad27de50dc338929905da0c865888aff0ade2c1a188c5610ac60e22184cecf22810b4e686828505a5037613080dc85eb03840ab80f2859f239c50742b996e252ba158ca35159d0abe17587e511190aa617c828505350a9617190fa85370a6c4db89d7033a278214dc9c3128229f2144c4fb0d4909fe174867b0f3e23d4782427d8d9a1f8a138c5610f2a33fa137c6790ab60d94193426380261bc20dfc28b037d022633586250111097e30c92311286233a12ac01904a32b1c566424f8d8616f44a242498906460c4ea422ba71e4d32111c55b09310886316903a8243157c09041b985d206e2109c2a305f9083e2a7943083db0cd434641e38d2619220f0c3b50949074e94b85c080db122403641c18d8a37220dfc6750d4d048633e8120837319dc70541a98ab626ea096d4270259069e2978018834b141c62183650d5503ee16082c3039203ec200418f8dc64744547805301fe01ac0b9c289100d032e39680c390ee24e40958a5c81831b8c39691d10a4a221a021c66f1e4900f61b98892807316b457c400b8072030c00581cb00a600f40ed89be807b00649b68187034900e6061800b0396509c01e81c30072413a01ec053030e00f49968042807b030c00581cb00a6061ca13871100322b242f186e711ce0b0c827803d025615cc6df85bd0c0233e4914883321ca42747b98fbf1fd2431486784a52036095c0608059068205cc93840c38016072c0298187284e1c44164814501e203ac01d818f0072030c836815f05ba069c56482b9277240f445491d90a6e434c86590171f7a42647b78fe5087a05cc09780b90195069e0c394270e220064a29932d05de19448ec853721322fc486e81db15a900e60e58053030e1c4407d80392772010a01cc313007103ee3888ac9056e0af49dc888681870a8c0e58053284e1c4407d8ac90dce4ee44b582c323b214dc06182d9202e40b47b78fe50b16196207dd45305de03ea0c7c00b0396509c01d80f100a600649b681870e22010c99580fba3b214dc48c40438ca2242a005c053030e509c388801905b6247c17080f71d8241b407080f1001603ec0c7936d181e09dc0d288ab287e010a0d2c6531215063e0c394270e22487c2c940fba3b214dca75909913162792005c14505b6061c164801903b623bc3298cf90716423484e8f731f7e40c486291bf00520d7c3ac8e9f12160114923800b056e0a8c7f4849701f5061e00c829704762bf40c2cb0926a6035c42b88f326b905ee916810882ef1b8c029806b106505c67dc90c9006e40ac8669085212e42f421f81711d4105d63608487152905be85a90b1077e3d9a0b5cb2f1ecd051e2f289f88277026c01341358dca1b843274133999237640ce8b24824f00642b0852923ca31d2091c5211249045e0ea86da81074b6c04192e712a904260f280088203292c0cc8ca681fb0a6c90588f281eb1b8c38240e59fea1bd206ecf430bd61d0c3ee40db9152138206ccc3918621a2461a40d5a4c62bf2061c05319e24adc06a8ce70186343a06acf6f1dee43041e783c7293e20841a985fd21b9030e61f885b0fea107c66e40a99eea07dc84f40a18dc6076c56d80a101862a1429980a90e09030e0ed8adb0dc620cc02980c303aa0bbc06a8981037a15cc66e947b0db103560ea89ab15b6076c37188330ed62934882926908d502860ed80d5159e028433240d581861b8c11386450e0a1994276835711f6070c0f592b1058603540de857f05520bc46b692b708ca11742cb8311104a2ab43c892f5193503560de83b51ada15fc42b93150552326c1458f631f56408c44481a10f6d030e1e68f26815304ac1e68a5f08d502860ed8a5d0c9a1bf40ed8acf095e0ed452e872715b61b8c37681d51ada1a4c3f3911f21be03cc7c282ef135600ec2e38a8912560cfc45490d9031e434421e83930fb61ce428c8c9b034240cc8a28584812b0a2c31886731e0a1e6c3e181ff27b24bd2047d22d00110226344828b108d021e9cb8b990cee3742025c087199e4ac403586c3010e002415192b1095e018c032805700c2019c0378fbf1ee6423486b901b01720964025808f1fd243940b980db2541012e9588087199e0224004806500de423412c8f7300c23efc05c80632036019c86b80350cca12bc047804b15ca487426784db11324374870851302ed023e05380a5010e333c34e408980ce01bc03289931216304c90e4087a56212bc1da81c9010e178c1d282c7054600dc044806300ca0184033806f1f7e3dcc84690d7219e406c05c9489087a1f6c937918d02023fa415b90b902ea3592044c0870b7a072416392b100d62512043d2b1245a))))) (q (q (q (ReplayFast.packedGroup 6 0x118c396852f23a2159443e83b50b16051471f800102ae16c42608031031610341ac8cd71409000604680010126024402d805902ce3e647cd8f2d26963e1c2058115001a3e5a018c0010122017c02c8fc51f3a00c479c42bb834e01e213cd2cd16c9093692a8158847f26cc3978b7104aa09cc4cd810911f106162bf840921c1006e00d8023141e413209cc3670576188a072c0e51bee1b8c5ae94270e2204e413c81d515920b1416080df004e25ac882827f14ba1c9439383710e5a08fc170815b030a093211fd269047e0b6432b816686e303946fb813904f209fc37181d51592070c162427f809a2b3a13cc13901ca37dc0ee91cb235a4bfc83c86e3279e2a3a09cc0e51bee1b8ca13871103b2093c5648a8081cb09fc5368dbb01ca03c444740e584fe03945d7827906e221943c8928d05e20b7409c8a6d284e1c4435790a10406487c6f0437180261bd40788b5284ff004ca13871104fe0dc43788de1049e42821b8c8650f22039413c8b1b175e0a0c4468a6c84ff2d740728a8b00262c6c5d7867b139e154c6dd40e581ca2c6c5ae8a2d04f229b40cc827f10ca1e4487d8df484ff29b4009911d0dea367c0268b5281cb076c0788dbb1af22d4c75480e484f32d7465f420184fe0dc417e8279040219ec11385c925ba2c6c3738385188e32ac3b14385803203bc07f884328290dc633d822704fe09749ad8013139e311c5008a6e84ff03c413cc27f0296089c2e480ff239639e41b8867b044e09e496e88fb23690dc695b867b044e172417e80130dd209fc07f849104f20b942e886f50e82216c35b87f5092909fe17e822704f2311c37682fd04f20ba415987330026089c6568b27193635aca7c8c9484f3004c95b867b139d08060a2825d00260bb433d82270b92273c2a9855904f2006407f827f040244c213fd2b70a96097496e80130d5e1bc442d88290ba60d7491988fb1b9d09e6176867b04ba004c4e785590aa609e410086f084f3216c4328791158609b613f931282a3054440481f483c70c347fb413b83c6013428e813b1f3e01dca4292a92399078e09d804d0a3a3e7c790938102de1a048a9413b81323c84210804d02de02643419153008a04ea0b7c71109b104ee2b080f11e4214740268483239a4f4c06f92af0e3e3c4404c809b00ee0134241813b02860c54a0581e30dca460a04cc0f100ee013404c934b02de12a41a2827909c505be04c80f11e4206f204cc0f100ee013404c84a928fe0d140228b0d04da05bc74c426da90a2e0a0b7c3152816014c0b7409984da03c40268f2101310d161a4838484db01dc136902b076211aa136c07708d603c403b804d0a3a3c84816947f290a04f40298f4d077e396c74c40d781ae11ac34188d6834706f48188099826609744e4407780ee0f4428f81d501e201dc1b8804d0906515407794190f2a026444b8045034501de28f804d1e4248cca0287290e4e09b440f888b03b6283c1ce80770c9617a203bd169055a01da136c04d280a3c8428f884323520d1403c829312d209b21a2cf211086290a136c3a107e9068e37089b4828752cc0134099a84e0d14013404d95b6076c0a180db0dd2120c8c1851f14b60134081896b00de02641b891871ade04142c2916907c6068c2d188a10c1e3dca06dc51f0dd2120c79092330e46460c13680db120d09b628f8483009a35bc7478103020a461c2c2414381e2050a124d1050cc231ea0a1c14303b609243748483003209b452d8f21037a1874327947b206109b630e864f00a60fe20a1c143158250b4136868309063a3c374918319ea461c04c8f5507cd09b6241942d1d1e1ba48c181db21f203bc5c791871371050e24186e9285a3a3c7f885f504da159c8c180ef209e00645968319028509b6a168ff10bea00641368d2700c2019ca1383191822050a136d42d0906076c00c8e8f070a1a0c1f38d2681b701b413680da87133c84235437580d647ac028424986ea14843748adb0f4609221bac4ab0a424e5439391d086db122c560806b0c110da6037806100ca018c82288b91179050e037806700ca018c822814321ad0d9e9f88e2c854b0684152435f8c86012a1abc5b50c3e0e421a5c9f703b64e1a1a3d1c51b510d160e592fd23590cc663994810b61058e12581628447310c35b8222806b00d4a47425f8bba20ca03cc3310e5e23743838f13239e0d1400c8079245a191c12f834b1362045c1a38e6f105e1dc40bd8c0d154e27ec4598bfe869723748e7922d06620d2c0848c2086971cbc38380190c8e23748e7922d06620d1c397870311ba473c1a283310d823c4c737882f02f61dec3b8922d003230347368bff23be03c4a2189fb16662a9c27d8fec84bf1cbc38380190c8e0d1419888dd239e0d2c6158b3701b2097a1a5c8dd239e48b40848330868f04246154345a39e2374198817b18710cfe19b823b05b50cd62a584ad256d0cc646e83351af21cbc38380190c8e1c0c8e788dd00f20d144d8833f0c2e1b047318347022e3c5c1ae808b06960cc46118b1314c62e847068d3686630cc441887871a862c6c5d7828505fd0d2e6178d41163229ac7068bac868f1cbc78991cf28850d1646e8dcf0e5e0cfc46e8f13239e30c4a218a6d01f213ec7f2433f8e5e23747898d9e866b1cbc46e8f131b3e1cbc46e87070c2e0064323833f06690d0e1b28d350445) (q (ReplayFast.packedGroup 6 0x34b433e81d912f61c3c17290f31b621b6c28589a31b8504a65b8808e80cf04340578eba801f0d4403383d1084204a41a29399001d04a6210838282233b4418440c789ae182201ac72f018e0cf4149916900f2069c00088df2202236c3708035018e1cbc19e829328963a4c00486bd00f207ec76c8247048a3d3479a8f3f0d2617bc0b680bb1eea04441eb83e11ed60ee47b440c7a202237c397916b04e6031c485411190a65042063c72f11b601e401a916b048e1af445385a722fa440437088df04e6076c03c85a700120f2c0fd8f70806b01e40a08035018e0444094818304a504a601a872f0282241419b4111806a1cbc0a088db0d7a058a01ac0010e5e237c880815104e600240948f730282236c370944b1fd201e41138fbf005202e44858291065e42e40888179003238f40a98145035601cc4b08755087600d20a9d1950d360f5c0a3415187de01e20a0c72f067a0a4c8b488df22021cbc19e8e930012236c370944b0252125c0f289fa825304a4149872f11be440413988db0dc2512c5368497065e52fc76c833f172241145e341298e5e237c88082731215045612091ca82234ef444b4101926e06d4398801909d611a4230884512ae0cea07ec077136a03f408b81b681fb04a417385530e1a01dc0498a7701fa15fc6b0852922d241c479e81510b36366c6d2877d006503f609480931d0203f40ca8ded210637fa07ec12914ee01dc0498ffb033603f46ec8731153d03f653b819902520b9c2a9870d197204040fa91c116fe3312049c1db01e2024ca13820d119a22d44b9893b04120b2a049c0ef06fa024a06bc133037a28ac14b9024812703bc4af837f1d0e024c421851f23ca3fc4457839d0eae150c22492a90b0a138a049c95f115e024c1bf839f04560d6a049c37f1d0e18e2048c5bb0d121894331408d8f8611fa02fc6cf105901761728abe80b70bb41ab40598a9e2d8a02bc63106ca0c9c42481be801b14345034001934a003400080ad011900364d28001001a0c7c02280ad00b6015c41e884110ba1dcc13186f5131e1ac436982711336016449e912112f101662768001271e3e7c4978509129d015e000800d063e011402f805900ba26b4335898f0cce1abc131885b0f3e06e40ed88d0801b26b4000800d1c2a003404880930592015c4914093801a0244368892312220c1c07d4091800223e4a5289ac801b00344d6405780b6016402e8b5f1f4e402c0ad8140801b248c00680010296024a006c85b0f3e024442d8829012619cc41d8e05118e0034000801300ae016c02f805903aa39d42e6899b0b661b9c36480d1202a3eec0ad954a801b003412640d18dce4c3481e80268127216c3cf898f03b62344048c67700b20174119408da40a393c7024001847e248c000808d11a1000600082eb00b6016402e82830122024c11a871702a61da43e49312812302440004093860a1f1c9894001800222da046c001047e016c02f805912f222dc49182eb011a253c23d8092811b26cc04689830e5a000445b823f12460bac4bc805b00be016432a89650902024e39d80918332227a046c001116e08fc04682eb124502362ac89b3047e016c02f805912f2248c700819d0f061cec8e0808d08ee11ec2408547129e25942b686e1009a14844d784e480671b3493540318a520cca000c9b3047e00040198031050100ce018805900ba2c9c49188d100661f0c3cf81b9135900ce4c182831a46227a018c09300be01640188091135a076c72280f1124624444bc898f256e0b8c0198b7e806300c402c809300ba38d40488983124624444bc82e30a9a00cc0ed898f16fe26b2018c0910062024c02d80591f250246049809101a2016c02c805d013a02c409b8f8f1d6e23dc16e40d18126024407e805b00b201740688f8f1d6e0ca472d9357228a4a72068c09300b2017406882d91f4d0346a6a80d1013e02cc09640d18126024402b892d0e2203f42b594f900b21084224897101a2035c47789fd253a4bc488293570dbe1bdc29e891a81fb076c02b805f00b201749348fa91f320d7410b8137125a26b44d2892f131e19ac70285b70c5e3942049c081012326b402d805f130625e449e841d01e21fac941894e811b25e4019c7b12382016c02f805d0a92244449186b905ad000602d805f00ba000400693590066090c046815b20190236006872d02624d32019c72d001a04c4019934d24ed00ce006824126b100c695e92cd062d003602f805900ba1c440ac800d1c6e09e4723400d82b2484c388808124ae00cc1128007016631ea000c05f00b20174000815925be493a000c23f0002003407893590e5a017c02c805d0bbe0e2c1c38429086e263c7d488131c11003607893590cd20004029800d0062056c0468093052e0242049c09300922214141887e8127017c02c805d1e723cc4224924d08dd024602f80591f5a3ec479983bb08163eba046c05900ba166448a88c11252249c174828310221062018c5650002014c02d805900ba00c40b38f8f1e5a06cc2ff80fd1f1a07dc7c840319c7e0036000805326b21cb402d805f28e600342928031011a10ac80a408d8aca16b40b3403182ae056ca0f842300be01647ce8f391f623e2c08889e4801b51cc2c5814500be016421a800d02ae10947e280311f820f1479c400d80b601647cd8f951e5a3e441e282d28003) (ReplayFast.packedGroup 6 0x4a2430540118022007c00c8053079e00dc01c86d8806f004400f8053079e01ac01b8aeb00c210cc03480bb1eca03c4299824f02ad02ee029806b0022007c1e7803715d602ec219806903b6020445f8148817710cc23580698b56168440a8e96806f04e40a980c70022014c00f801900d60f3c0a985a1160614c40618069032a15940b380630b5616742c580eb01e2051405d8037022a048ca0f85370dc624e40c78acf282a089c0ea898101a209d44ae825715d205c40ac8f691e7e314c7b6415980020eec02488b11fc1048e008801f00a608bc0914153818603c409c8011003e014c1e7806b0a661ba40a981570032215c235878924d20dac224824882af1ba407f817282a71e2412740c382720064061947a829300640618011003e014c03589c90c6e078442b853100320aa43268789059e04aa061c0c3018f4b4c06340c3803e004402983cf0b5600640618122818f014c0358011003e0f3c2d085db03c224e48b280c68273004400f8053079e01ac04f80b3027222fc2d08fb308de004400f8053079e16ac0358af7276e21dc09141398166027c23980b3013e004400f8053079e01ac2d08fb308de004400f8053079e16ac035875f031e048e3298cf901d3431472e90ce8023006402980e9002216f4373806b27ce1f440ed84a31b7e251c2ee9427063250941b4401181d21b9c02980110032048c03580df1066128c36485cf12ed048e0748123003e1b9c0298cf90292054a091c6e700a605dc8b6806b0f46127c64640e981d2193409c817702462b3a09cc0e90c9a014c57d83f90022007c09c82bd02a71f448678f731f02056209cc00b01d219340298011003204e40c6931f121504e600880df01d2193457d8053003e433c7b987cb077e04140a98bf081d3014c00f85dd00d6004407480c7219e3dcc1df90dd02a6175c374813881d324e406f87b4814b1f44827883280fb006414b401b82660a6c10089c88023014c00c806b00221b9c99682c303d20c647ae80a5003601f412f85d7167e24e451440a583d21b9c029806b003e3d7400d807d04be093c8ec853724be437200dd20100350046029801f0032055c1618e2d057e1b8c32e8ee30392029404f80b3002203fc07480230076217c0a9898b14ee004c0b1c27121b9055e0ab81630ca1055e0ab81638dc6188a0acc3bf21b9055e00591ed058a1ba4029801f0032205c5468011081e242a0a9c4a90a6d0046029806b03b63ecc30e80110e56433c7b983bf21ba16ac29c40e981d211ba063c0130c5637da00fc0c7004a007c011835106a60d540ab800702a5055e063835506a6008c00f802506ea054e1778977293d054666585bd03b9031e0a8920911062084029806b018e006418c836d03d2009a0a8d20911062084029806b018e006418c836d265a135c5c740c79c5a031c160414189120e74948411d910225d206ac3151aba035207ac76505b502ae396852b247a398a033c0ab1b8a0474676814104a232b4033864502a603d46db852d02a1019e0558dc502820c7c0338b9703b636dc13f815182a2358a0a0c157182e050465680ab1b8a047467686450dbe054c6db81511ac614b43824157982e05ec6dd40ab81560474676897b02ae1b5c3699509182e36ec0098159172e08046db913d199e203432188590c0905660ab86d7182e004ca8486b1015636c408e8ced00ee358c95b92c682af055c6db86350de2216c41492051b81055e6e181db172e18ec33b90a28157541c6e180ab195a0a2c70a885b10ca1e7c3c8815703b62e5c6e094b10f4e0ffc178820705b631b20abc0ab1b8618ec656828b2a0e36dc3398e48815702ac0a08c168157055c6db811d19da25ec0ec86db1ac6370c0ed8b97050a18eca83826310c21e7410280030156093c285859f1b19055e6e1863b2a0e19cc89885b71b8104760ac83b5003232b46e2863f02ae1bd4431877714ae01240b18b07033204720b1c1631b6e0ed400c8cad02a24a120b1c1591b8a18fc0ab86f510c21e741da8a57009200640ed8cad242e2e5a0acc3b50032054c52b80491b6e286c6568dc302a2358c1458157076a014c7b78f630a56550a0a9c1db02a5055e52b85150a2213fc6e28db1045e36320a8cdc302a237143398a570a1a1f320a8d3891b860a2c339815102ae2c1a0a8cdc30c6237042db828b02a219cc2478159256e1cb44098c6d0c262e5c89385cd00063caa0accdc30c6237046dc81511b8216dc6e186310ce60b8c1748c6d172e1c4458085cd14ae36c44178507034216520abc2eb29361f0c4468a5682a7019c5cb41519b8634b43e2867300ad023633b819d29a20232033ccad044e0a5c6e180671b6219dc174828314ae068469187c31da23b3c81186bb064a06f2033c28300ce38f484e863d19d9019e52b822f00ce36ec2468b4f19d9019e6c68ed30bc6019c56786e30c8e4154aa78cec80cf363452b8c1701f204240338fdc82830a8c0a08dc516e204a40f28dba82830a8c0a58db703b62e5c0a881411b7618a46e18285263652920a0c1510546052c6db81d90dae00649c782c71b1a05046368bfb00110546151814b1b6e076c5cb801903be07946dd938f199e34b46c681511b6213e46d68dc282a3006436b82a3029636dc0f28dbb271e077c6678d8d03b225ec36d8d630a16370c23c84f30c761d220a0c1db172e))) (q (ReplayFast.packedGroup 6 0x1ac4365801101e203944218b1b18f246d4033936111ca37c2016c00d009a120c01688d301de2b6c4bb402d801a00b44218010805b0034016848300ce00442918d6f020615b403e804f0aa615440788ae680fb0b941768b2d01e22ae2027c00d005a004c0278067009a2dbc790835d04c61ac435686af0d96385c0738d3f07f6379a027c00d005a0bdc008402d801a0134016804f00fa01ea027c00d009a004c37a8513009e27a41008a68809f01f4016c0130dea098c3698094801b0304008826300261bd4027800d005a1ac435784630a1a506c0d48a2e809f0e94050809d00261bd42768681009e00f41f381d6801b0e9405080130dea13b44a8800d0d02013c01e81d6801b00b41d18013013a360c6b9895119360e9405086f509da013c05282e3001a1c444cc81d51995029614586730026098c35686cb1c99028604e82630d5e004c37a80a10182019c285854f19362e049ce8a3d271e080ca0d40a180261bd4050850d018d028606080a1018602946c140c7818202840618a75014b19dc05240c3813a004c37a80a105d20a3a060c2630da6004c5a986f4814b027413186ad0d5e004c37a801100a20e9442686872a7a0e44a0d40a18026414437a409d805a004c13186d30dea2d4c9ce809d09da26c402593b6813b0284a13809d1225028600986f5273a1cc404e800d1cf2085c9d981af1145027600982630da61bd45a9873109da1ac44d8939d00ce13b436580a10a1a360c6bf8af50cd61d1417388e50ada027468e40a194ea29c44e9866b0e8a0b9c472856d145e02768949326812b373c2898a6c80fb0d7c008407b9b9601a61008b9e805b004c2aa86f4801b00346304001800200b2032c001033d012e2de864300d21784390804b00de1b9c03d807d073e019203ec1eb0c864b4c8b2407b8c8616f4034804b0bc21c8403786e7280246041cf88ae80d31b9c958806b06e6012c03785bd00cb4c34457404b8c86012c032844f0b7a007a025c643009601949c7840b21ae181c321938f0b7a0f5c1ed83d122da452c8628e3f1f7e105c485893b26de258a032c04b0c864e3c2de86e70c1a459420583d707a245b48a592b31c7e17fc45c921d1765012e025913d00d1012e02585bd0c864a4ca17404b8c86012c03240698c864594032c3d702c5014658e9548806f0c8c2bf903e802301a401b801103be014430b801900ca193c0ed8d0f167621843ce82d303fd01963738069256201ac00880370c2e072449885f50d9222740328ce703be014400c807b05a607fc687877f0daa3c0a03dc03700ca014430b801103b633f46738d0f14621b547da8d0880cb0044498806900ca072456d80eb00a200dc177921f0bea193a032c6e900d2014401b806503b6013432792b10bea01ac6df406580d20044032807b039247b41ba815080f7004403280691c5a040c029806b243e03fa032c01900c60194a13831911fa245c461942505060252034c01900d21ba416083191582014401b8adb243e194a034c051006e23ec3284051806e0064371805103b6075403482c50582037c18c8375004e01ec995864c80f71b8c540806980a2075400881db0dc600dc00c92b100d601a4a138ac9014a17d417786c9113a01ec58080c10196289c189935904820b8417a836112fd01ee371807b0e060144034942703aa4ac40358037159217d4364889d05de14ca03dc05100d2509c0ea92b100d61b8c01b8ac90bea1b2444e801105de339c0ed8019233e1bf405088cb09de33ca034c051256201ac01b827503aa076c3718011003201a43928727233e1bf41f389d50c9a17d417780d10ae2232c2bf84c30b4a13c2034c051256201ac0ea86e3006e006403d80a3015e02740588ee30bea1b2444e8aed224601a41258f23025501a60088051256201ac03d86e300324d4c68681db19fa410c395854b02ca23fc034407b8dc6006403d930b058501ee371870300a24ac40358037056e037ca75822f009a0d9c26380f30bea0744098885480a301f4008807b19fa00dc30b80190546014416491cb03ba03fc16d81c500120bc432682d30bc641f484382590f2649fc98e8215240a20c43c8928d191501460088019018e01441418c8a80a301ec371837700f600449ba904d0032030c40b805100d62a341d386e3006e0adc0c688750012386c13b907d038e048c06e87ef22b1037684f82a3212e3d1c06e896b06824252091c64d006d031e0088b66818701ec371919a812b403c83e82d1212501ee00889310022006416982971da6093c01b8641146900e60758a94806f00e40088b39006d00e602980190022343401b863119fa076c14b82d3082601bc1278b3d146900de0088d0d00a600641fc80390dda00dc04a81db19fa002c33992dd11fe1d8c03d92bf122e2aec643855d059e320a03dc095260a4d4c11d8fbf027e4c7c80d9045029a2aaa030c019191500de0088019191600e437680370022343400c828b213a0254075800b1e3a2c249a9931f0f96099c03d403980c200e40088d0e8073014c1fc801100321b8c382893901e21c0404a853301d60a540ea89ab12ee00e45bd4061818600440308adc818700440a28d0f00c324e403040bb8ce61b3414582ae812b0a5c169909c80d3025464540618022006451381bd15de40c201cc01105a900de9c190dd01e24f3200fc6e7285e) (q (ReplayFast.packedGroup 6 0x3442e81570d96019c0ce809480f7062c2e4807b031608044f4818b05fa0034431877b04022d6c28992f28317055c17e800d10b6019c386818b04fa4d545dc418b83260bf403380c90a9e15442318b69031634620c9c0f10325067e36586bb0d5a1ad4385900517462a74538419d803603220c9c5c903ba072c07b419191c2019a0c7c4630191062e00688610e8e004c8878c9a812b02544708b6c82af2c9c623871105fa062c38c85c903ba07248e592dd235a03940ad88fb02ae0a5c028909920fa3eac1169050831703c4623405580d646a4391871f0e2245ac19d8055152d005e524801700d615941238c74830b0a8c0bd8df682f3006c005417785d20a7c425417382e600420bac6cd2a51048e38882a7024505c6231800a82cf076c6f68dff2a2e19cc3188edd0b9a16dc6fe412380ce006400d8d8503b637b42c188950ff21d84091414f89460e1a089c01905ea50aa04dd0c3217e15048094083a5621ee200dc8430036026c37f852d00f203c40a7846306f63c5c24294430226020c08a80f68227019c089816706421854313856f28f61b3433989ef18cd059e18a81bd02ce1a3c6ea8901033613ec81f4167837a059a089c315037a0bcc0898167a8f640da089d3c92562044a0a7c84308c615fa06bc6dd27ad026e00d846301360bf407888432956035c1468219032211d46e540d788c6210c2bf809b01e2006c1bd820d271e19fc2b481db0dd613b40ec904f113a25541ac8e1f06460fcc25f86c88137118c078809b00ce006c4218b0514ee024c0db8dd91b5213ec6d484810b220a2440e8c3718522a94a968bcc813703c4231801b1086026c33f80d705fa52ac13880ad0c2a05c437740d781361a0c33f86691086019c58281b714ee37b436680d702ce13b40a741678e1a1aec40e8dd923ae2c920a7c843013619fc6f686cd0afe06dc0a7837b160a1a0c33480670e1a159c2568477043e509c07b821b01ae1c243b98545023e0c2c496414f826606f4817409b8ace059c421871100360dec07b81cf0106009404d89bf042e48a406092d324961baa041c5671efe413c0a7808282cf024c00d884329560bf413880ad0dde059c30a817190c61dec1388dcb162e475c53441678ace0dec7bf87110036210c9c786eb03b648848828954824737fc5288dfc81af2c941768bba806f0bb45d4401b81e205d40918843003604fc567401b9086118c091817101e2035c0ba801b037a11948b4840702ce09c401b40d78afe035a0b3c0ef0afe13b41f684a102ee25dc0378167136905de2bf8ddf02ce2ada0bad38f06f6159c42181d307da05d4256417182461174232837b108603bc0b8820d16920fb42b4417183ba03fc00e81e30f964dbc301412388c611941bd856710861a0c7bf80f101de076c8b4817302e201fc0ea806b113a33fc4bb83ed0afe377c31c812321c24b7430a417383b614b4046827e82e306f4399937328f6101a0b6c0ff2659035e0db80d682cf0c8c82041658d8e0bba00ac00d10c21e7400986ed05660054145820481d300cc2f080e90b7e16f44414163912a019a0acd3cb02a252aa0a9c2fd0dda00cc5348cf91e150536371870081f72d7418386e701f505261b18032827f023429693b68273481457941238c96061206dc1e5025101fe0ed898903b6075403f802702461afc4cc834f002203cc06d8a948247075403f80270cd2048c5418b5f11ce291c035412383aa076c90c8acd0cd227dc3498ddf0c9600348728efd10b60c0417788290afe06148708b47011101fe0ed8acd03aa19a407180e101be03bc992921916be01fc523806b060227dc659801302460bbc745812b8c96277a091d1bd2866514c18785f50376125a06ecec52562242a065c9db15c1031e1518044816f024c008408da66a0042044cde70d1237aa030cddb0bb2377202bca7700660044029804928160c547b3403380ae2b7c00c8c8b018e02dc686806119fa00cc396808900a601ac395854b144e166405d4057802200640198089018e4d6402b8c3d062a014c1fe4061806601f406340578aca0372019c0110032322c065806119fa1b340198be3016e031c36f80891a1a0a2c339808d2976315c38880f119ba20cc02b8cd30ad6020406089fc81970c94019408d80c233f4686828b0d9a00cc18f859916ce0a5c17480cb01e24adc5b1406180660c7c2cc80f103b6343495b8cdd16ce0b4c36782e9024a2d8c721403399e60c7c05b80c70b322b7c0ce803319fa076c15c8d0d16ce0b4c04681bd1d1900ce0ce80610ab2166468690fb0f2200ca05bc0b71a050186175806081bb1c4471940b78bc600440bd8be28113343406e80190e4a1c84063801126da022436f81230c821c0c07381150d92303c16d80b3016d048e06380890dbe1c9438040898032322c0088be31a06022468440e7a84e17144c08115129502de0c981c1016e4b8a06ecd0d003203741458c8a81bb03743408019002230f467e86cd0d0619a40308cd318ae52e42ad8f7b15a5037600c82d3052e032e0088c3d2631032600c80110089031e0088b431a1d021e04385052429030e38685530d7503063e889f2814f176c86e40a58146029c2c340a1801a032204ec211210d0256386886880fb1cb4568404f80960042016c00d10b61b2c9c486ba801b004c37a827104c61b4c006802d009a) (ReplayFast.packedGroup 6 0x2b4050885d050200b201bd2b70d9600dc14092b7015a1c4c0cf404f9646375c0cb8bb8808b2ed436594e5163d00b69e586cb00422ebca728b1a804302145124015804207ba006c01d001a216c95b800300261b2c06481db00962d74a14801501d600b435d804f008a019a027c6ed0bda0b942e840458192012c349800d10b61fd437688950fce437c77f8951243e14d2016c1db2709005600180c90026012c5ae942903b60074006885b0fea4adc3658a6f0d76021c0b192148007004c05681db0006176c58a80512139000e0018013002a152c0ed804516e600b400981db003a2c9c1408c46802b152c0ed8045001a216c365856b27124e1462386ba8007004c0ed80c9008a003442d86ed003a1b2c001801500364adc3999009285229ec01bd3850d750056001801303b6007437680450e662dcc8048a7b26b600b2001c003002603c40ed801d256e0a04a148045001a216c3658b73164e1aea001c04501e2032400e80ad0dda11948b48ec300060fe400a83ed097100760c7801303b6019c009801d001a01a442d8bb516ee2ee441d83fb11e2013c5d7401d806e159400980450e6201ec351801c80f71cc45ec401d806e011405683f90cbe00740644069806e01a417282e900f6331c9618c7e80f70034430874716e602b45394069806e2dcc01680f10a1500de5b98067006e3b5c01680671dae00dc5b99389015a01a4365921b0dae36f45538a9117dd01a603d85cb243500de0338013015a1c6c5378c470192076401b8711284e2a0c0ac93710de2047c42d880b012a0b1c04e82ed00d22e0204ec06714222b9c5058b1e812b29e403482ed163e2c6c59180858d122832034c6f313d100de00980c9015a15840be81270a5209c4053402b83b6004a00ec1b508d20212009c013003a2c5c01580131752379c00e8067006e022c69f937500e20fec2088fba806f027401b80690056006c04a8152813b154c0334095801a217400990350d962d14345403780560074009803680d300ac00e801300d200de01b8b1680d302b40098069012a40d40098aa2812b00740098d3080d300ac0098b44805700ac034800d10b61fd40098d732836058a034c013005635cc0568c2b0dae506c37780bf10b500ae00e802b0026264408b80c8805702b401580131b962c5c534819b0a261bd4431877b0026372c064801b27ca34fa015c0ad0026372c6b98b1714d2141437a88630ef6296200ec0950026027400b8deb003a372c033802b002630ac03494a4803b004c04a809d002e0034078885b003a35cc05fc7f502c502760098ba91bd60a145d280ad002637ac078941b1d59025604a80c90036004c6f38cbb1bd6506c9ee4095808a00344308747002602b469f8cbb037e37aa034ca3710b500ae0788d72803b004c07889e680270bf4009800d10b620a490280690056121400e89a7141d00ae03481b1005619e4009800d10b620a490285cd0b6639d46f8807f8dce2b6c364402b80d203c403f862d012a052c006885b105200ac90280fb013a2b8ca968c58813b02540a5802b00fe18b4006885b105204e204ac07f0c5a0114006885b1052481401580690b921bb400e809904e201fc649809515c60bac53389dc812b03c4034407f80563532034c2fd00d2003442d87f51052004c111802b00d228bc006885b0fea14340b14069801a216c414801313fd00ae00e82fd0026032400d802b0dda1724034940706de006c231926908ca45a41ac802500d640f4177812a805700ac17e801326a20032015c2fd00d2032400e836b0056118c17e80fb001a2174064801b256e4e2458f8dfb02ea330a015c0c90036007417e8069001a216c1b58463256e50a40158acb04fa00b42e495128057019c95b86ed003a003442d8b5f00fe00ac01689c105ce1742034c00d10b620a40099205134d00ae3fa889501ee3174578952d1af50076015814b001a216c4148013240a01a400e802b0296003442d882900260a8c2e486ed01fe07748e58e6f0012073404e908d0c961b9c0b6919b061e025434394c129d501a65dc801d840200ac0a585c9019201a40ee830f061a00744514095801a21843a3822080d31cc419b80ff209a0afc9b78d50805701a4100818f00d208042c5802a80f71b5c59b406980f6055c2e486cb01922ad4034858b05fa003442d8ab316ee006c95b8ba50d7501a6064863517720144339802b00364144756402b805601a4078800d10c21d1c42d8635012a326c1378c94812b18d404a8d4d04de360a04ac095221e2dda04ac07b02ae09bc9308b8100a208e2034c63501e2055c034885b0dea1bc482886af0d5a02541c8406980d2055c3658297012a1aec0288ed0812b084c5de40698cf6265a015c06904ba055c064802b0036025453f800d10b61b2c0618066812b0324015801b0b92025433c80ca812b1b2c0ab825d001a217401580c900360644573402b819209740c5802b14fa02542318abc8057062c06381571526097400688650f2221843ce885b0f3e20a4009867b23ce4a3491893130506485c47486b30b9a08e411881ff005602fc03a85b904b61d740f3418b84ba0034432879110b6004c0c5826d04ba064c2ae8b80832701ec55a80c9001a216c0ab85c90d961aec2318b6e8317326c2ae8b5b012b003442d807b1d9a313203dc18b05fa080403d92b70e2e)))) (q (q (ReplayFast.packedGroup 6 0x28402680f1037a04cc74880988143013402d806f003204ea026c00f00b6120c0268f2103ea014c03580a0809b01bc007805b009a120c00c805301e201ac0d180a1826a201a04cc00f00de026409d873326e5004e95480bc801f016c007867f07023e7c00980a107de03a2050c00f00260e0402d94d900de0282009c05b00a61754007820d00de076c0ec806b02a2004a007c06f00b605c4007816e82e3016c1c4416f8bba07d423541438032016e28f804d0906515402d40779b72011202dc06f00ee006c0cb8093035a192c6ef80f10116050c02b802b00b6013a0a1c1ff1c95028e48f813d05c101be290804d0dc23a74051801b00de28549ca872707b253ea051c0a30a4201343708e9d090605bc1a481430605028e051816fa72a1c9c32a40a38a4201343708e9d0752120c0778079121e0c54a53898501463c44272822f0b0901bea9586ff0dc2148403c804d090603bc74e806f27321b220a1c0b1255250f2026c04d02861bfc0084143816e0136374804d09062b6c403410180e20a5c0a98e3919bd0166018805902024b0c0a982970215040601882810202016401880ad052e4db42ed8959013e04b68b4890a8217012c0d7403d807a00ea056c0890e2200c4140865f012a019c07880610a9e1b3c386819d025a1c7408580ac825b1c4401882810cbe0484056410b850e1e443c3810a82430ba404a405980b200c414040ed81da16c202cc10100b200dc04380670aa21c3405681ad0d9a00c40bb809480b304840438089015a1c4432f8095050e0ba4033870d035a1b340bc805900c104860338551011202b4388865f012a0a1c174870d035a1b345b1410ba7821e9a076c4c10b1100de3928031006d030616e82db023e019c10381b0815b00ac018c04503b606b40188067023e042c0b880f101820222018c10b002e214405680ed02860094018800a815b042c0b881db035a063c0ed816d00ce06b41708207008a16dc021883d10821fdc3b6820f015a154420d40438086021a085c067016a021c044806903b606b402285b703b606b40d38631034a03c403040c1810e01840c781e6816b509c38886830ad602049a380eb01e20dac060810b08ba11940968121016a238c13488ee824304dc48f88f71d6d042e00880192a864db40f187330dc21be40858a1d00a62be40f640ff82562dea053c02b0cee0222050c1d319f216f40cb406f881605ba007c06f06fe075c30b800e80df06b43188cf9014201bc0ea87948143006c05383e506ba1f6404e80ff01e2028207fc617024201c43f8878705fe09ec07f891a83af02240eb8631035907fe043804f00e200aa007c4a9001d078e6ae888108e5075e1bf82fa838f037c61786311845037e312861f184d003e8a4806b03ea01bc96781a7001e3dbc0f190cb08960d24a4583032326120c0ff898b01be2612007d14900d607d403792cf034e071c0eb8f6b08960d24a4583032326120c0ff898b09b6037c4f1800f161e019c7b68bbf101d07fe24185a30b5e3c6458789e283eb4b3c0d391491ee612a486e80330c1e433c2d185af2916004478c41ef80d215bc03d41e788f61372019c3bf0065078e1e0803283c30f1401941d7877a00ca024c0490065074e315803283a318dc01941cd876e00ca0e3c3c90065071627f8032837f13dc01941bb8a0600ca0dcc62f006505960b2892a827f04fc00841b78cf20d0a0b2c6c502c9039e2de80e6829f0d340a741b5889621e2049c6ff012506ce0088126836315444f64057836606d40d8801b0032015a0dac179036106ce027855f010d06c6027855d00c102ee05d81a6835f04ac9ff4185911a069a001c003030905de0018176835b000c6f641238006048a0b3c00302cd06ae00188ac816f000c05b40578006015a07ec00301f9024e0018092834f000c53b419f80060d1a0cec003069504ce0018132832f000c6fb419380062d420c8c0031be5063e001897c8317000c55b417d800627aa0bac0030f6505b600187ae82c7000c14f41598006254a083c003020d055e001953e82a7000c515414b8006545a09cc00316e904ae0019470824f000ca0540cb80064fe2064c003275d031e00188b48187000c4da40bf80063312056c0031a35029e0018d4a8143000c590409d80062eda04ac003199102260018dfe810f000c6a740858006320203dc0031b5101a60018dd880c3000c6c2405180062432027c003164901160018dfc806f000c0d6938d1bd900b60018c3a8057000c5dd40218112018200ec4631d85004e00d86511a5100361418bda8007004c010800300960322001c00d01e20084006801d002632ac001802b019200b436990a1133a4b82016c00d0192006c01b400380422d7400140218026076c00680f1001a032400d802127960074016935b006f50a40568b7314de486a016c01303b226fa010c021001a032400993f3003a02b413880c928c2190c191857f21c10086078800d80260034010801d0dda03249f98643015a277a010c00d003a4adc056802d2852008401587e9006d0086016800d003a004c0ed93cb008a2ed40108bb8808b50a49e592b7015a011463e82e5270a486a022d3cb256e19c401089cb05ca31fa01bd1b5139500b600981db001a007495b80ad0502028442d885d006e1c540168045176100b61408715015a028442d86cb009e) (q (ReplayFast.packedGroup 6 0x24958816a805b14bc029892080570a149b3401b83b60a0200bc0190036014c0088019002e4db448540178006005c38886fb284e0064008802b006200b436485c501ce2b5c2d091728063000c0158641002e1c4437d86fd003200449b6942701e2260436480430e56045460782db016609dc0e0899525d100ae00180170dfa509c388802b01e200c402186a10c99010e0ae8565235a26ac29940318006005c37d87110d921754326402b802e00ac326402d8d8e12846df402b80061bec37e87110bb6175480486c9093a36fa00bc019002226bc01680170006053ca1387110c9a455c36f85c504bd005e001802d030e0064008936d0012014ca138711002e262c48c802b03ee3da40e68f6b089627940ea864d0dbe17cc6659158805b014c00c801126da076c2ee8297002e262c4f2891900573d8c0f090948037004406a80f4802f000c00c8011022603c405581bc801712ac0018727247a12b473191dd22ba000c98a8727001e01e438187070dbe1b8c04b922d01de06f4a21898b0012033c0de85431a0204f418d8e5b0d1e3c02001c01b03b6000c00d8093016e005c0a982970016010c98c401b800603c4015801b005a005c04c804f002e05f40b681ad0d9a015c0ab871d0f22069c00b819902960cb2016c017012900ae00d802b002e06b4366804f00e6021a00dc02d006200ac00b8003003606b404a8089037233a2018c02d0006006c0188043802e06ca018c2f1045100b601681ad0006006c0e8402d805a000c00d8652805b005c04c8003003600440938315217100760128452802f000c00780190036024c0d6801701f603c40ab801d06f204e40cb85b50322041c02b8698803b005c001801901260074242802d1bbe192c07f402d8b8601fa00ec017000603c407d8019141e019c031805101fa031a00bc0030032024c0d6801b002e377c0b68197003a1d3c022812b2a4a00b200ec8270c3e39d200bc019002e016400e80030036024c0d680c902da00c4021802b00ae1b3417686910e120c143b48155023e4cfc11b404380b2013a018c019003a005c02c804f0006006400d802b00e2021a00bc0030032006c00b8045003a024c0788057035a1b34064816d020e1a7c8e0800f00f6019c001800f03de3f2c043401d8006006400d809302da005c0d686cd034e007407880c900ae000c007807b009e06ac034808509f651d200ec06703aa000c00781ef0062015ca13889d012606b402285b7003603bc3ca904f01ee26641cf835b040e0fdc02188410ee64de403d40178006003c39880190a52158419880c302b2045c00180f1009e006400d8087011600ac0388f88800700740448017003202840158061050a000c3128631032e06b49c78087034e013401693f3033e01ec0ac8f2909ea1fe43f987fd060a1eb43bc811b03f60bfc15a804f05420164042404d80960062001c0610d9e005c01580a1003a0064044804d034e000c03d88cf10921fd4459804f00b2016a001c04d00c21b3c00b802b01420224257800300ea0152026c01d003201740958643009a4fcc0ac8e2080bb005c0d6802b0142007400c805d00b2013c176807680bb005c0d6808900560a1402f404d8112005c0158285003a013402e81ad239639e402fc0850c26011202ec01d0032012c095404d803a006400b804d2762017402581d916ba13a410e80cb211d017600b8089003a0184367802b0142472c73c805b82ae0152026c01d00c21b3c044801700560a140508ed1009a472c73c805580ba0212026c01d0112005c015828502160062012c0af2391005e0308017010e02240ed81ad0c6206dc23d8066802f005c3678060802f00740918085002e013c02b8019033a118c034910b103a069c2c18a58802f1a0c00e80190112005c02a8131010201341b5802500ce0dbc93483f706b20114034858301224dfc0cb8b4100f5013603184a7103d00dea6280ec803b0224030801d009e025400e8057033a0bac01b809900b60a5c0a9811105e20b7408f801d00ae01ec03781a6806f06740ab8fef0f860a2c0c2401d833a022400e809500c2021c367855b006e00ac090804501920494178804d01820212026c095006e00ac09080450192017c3c3828707fd00de04a8099010a055c171855b0d9e029c932401d806e02240268011014604ac349816702a60a5c0c58ee70039028e008938f035a059c0228b7d005500de01b8084803b19fc00e4037806e02b2026c0a3009a0212051c0a30129029e31881db0359028e1648315024e0674050816702a60a5c5b040a180c2153c033407582ae000c03d405b8132016a039c08b020100a685a9089014200a44c5902d283e405c1688c7103423132014cf6f1dea3bcc0ca81bd284605140bf8181202e3f94168812f02be31c43c08fbd0eb600a405c807500e6155c33e822d1d350286050898b2602508a050d41f05bd02769078d9e8133076c0188057035a02540278089019202ea037d1111165000e001804d80b2002a001c04d00b62d74001802c80b701bc36780c9014e016a037c00f00c1016e0a9805702ea1aec3e1804f030a0252026c711009a16f494380a30bfe333c005404d80ae003c0d690a502c60114064804d02ea1a4402d876114a10136007804c80b7027442580be809b44549b893a720f1003e02d806f001e06b40e8814300de) (ReplayFast.packedGroup 6 0x74536402980062d645b8802583ca0272003c0af016600342c280068037006c4fd801d80062d64006927b015e027c0098315002e45a429389af1315004e00292b10025006e05780b3001a161400f8007800a42dc8f88269013e45a484d40058006003417880050e5e2d645b88339066e0654069800b000e0fdc228801d00ce006c00f802504d604a48dd8028804b000c006800516b22dc439782f106720654005800707ee0cdc069801d00ce006c014801f08a2009409440299b3e27d47728c1a804b46ec22a869a803f419c610401b800600340028b590e5e0bc419c833701a6001c00e80670016512c5b88273019a036c04e40078006001400c80790e5e0bc419c800d000e20d400d852d222a0fb40ee8003006a0012003c0670006001400c807907da000c00f800516b2003400380250e5e0bc419b826b04ca002ca258b7104e6051c04e80cd0b4a30b200fc003000a2d645b881b500f1001e00180050e5e0bc419c833701a60a6417880070006001439782f1066e0ce412381611ccd006e00180050e5e0bc419b833901a600ba005c2550005001600182f1001a0014371801105820b0c005808d03d219142968527029a070ca7580eb052a00ec4cc80b1073e007a005c003000a0bc437182c30582000c0058011001a2b3c007888b0a4e040c082872701e607247718f85016616140b2400b80060044371804b2a321bfc01c81c2800b4ac400180050d1e002c178806b003601240ed86470dfe0a5c1b4890b245a1b7c56885bd0e4a072401e8dbe8037002c0ed8005052e26340158f628017006c078800b000a1a3c0248053001a0bcc6ea81bd03363d3200dc00d000a0bcc005801b120206fc029868f0a6601247b7401b800a002c00d8003000a267c005800f1212052400682f30376014c03581d11ee63dbc7b486fd0716226c09887a880370124347400b800a0034179800b0036240400789090082000c00286451352023c0f2820b245a149c0068029052e51e401f839d06d618ca014c003000a19144d4922d0a4e008448c401b8016006c00184af0c8a48b4002808f001a0bcc34784fb13520bc4010802928f2246429689091cda1ff45e78bdd18721e4415240298052246405483dd0bd645e4a284029801a3b141f680288043000c32291a507be45a44e8803e8037000c002800b0c8a05ec4d4400b800600143328901001a0bcc178800b003603c43479443121213d473687f30ffa1eb43bc8021005a2f740d09031179e0bd4822402d800a00b44cf402181f23f6c7f48119023606840fd8c4d059a035a00dc003000a199400682f31baa00c4019801b004100ce0028901133e0034318868f288606f417c9112806300146ea899f001a0bcc00d8021005b18c461c4021801a06f4818401b83361a3a005c005039e0372002c00305e2003438882dd05b6509c00b80e1039e072c0138005135e14b407982f502b6057409b801b01ea045494a86f90dfa22a44b591050ffe002c0e383ef27b5002e01094be800b000c17882db03960b740708017284e0014476864712be4f1438340058006005ca1382f105ba038416d81cb004e073c388800d01ea002c39380050c8a1bdc349896b19fe00b400481e50556373c01887e70cb601b43e084ef1b3d00c600480a9055a3faa016c00305e20b6c0e78009000a005c322869301ea00b406c80a8805b0bc416d800b000a1c9c08a800d0189001600182f10016001416d80f5039e0b74164892522da043c349802d297e2ff4485909d21ca435c8b5844100ca40c2016c00305e20b74492810f22da0b6c07a81cf038e008600481f911910016001872705b6072c0ee800d002e509c16e80e1004e073c103811f0e220fdc73f92f1220a253400283510282011c36f86f7066a043c3e980b500ce00b401080cd0bca0272010cc250042037c55086a8805b0b7408782db001a073c103811f297e309401086a9028e2a82005c2f105b6072c08a942705ba0384013900900160574a03402197f230748e18c06801b000c396802105e200342978e3d0c8e1c0c35e802d05ba0b6ca1380e103961b6c013811526b2501a016c003001a38f430b8031091a48b43238021005a26a44cf800903ca00cc4c68bdd18724cf49184033800600c40168021001a12344d4922d001207941058e3d0c8e267c2da822f12021cb429787030d7a185c8938117121211e40d48bee801b000c010802d006208bc396801700a62404035868f038a01247b7852b121200344cf81d102923dcc7b487a9224e17ea006c003004200c401680170d1e012402981db00fa0a5c4c6922d13523d8c084828500190086010802d8576000a010c003006208bc396802d01aa47c478383151aba220400b91690a5e123471e87031002191c3608b291316118c00480a907c6398c019856500ce261c56b94070822026c51787e706ca0082019c0030e5a00da016c003006208bc396802d235201ac0218b0b00061c0c36f8f67216a00cc0f090b10ece42ba021c003006200b48d4806b045e1cb42c5852f091a38f4323935316123c7458a8297021a045c9ac872b010642d4a038311047a162485790b1032642da018c0030e5a47442978010805b000c117803103b6010ca21802d010500c600180310e5a3ba48938a49000605ac004808f24921234557404393ca424a018c1dd0392))) (q (ReplayFast.packedGroup 5 0x60c3c283ed00690006001801b0e5e2f640358013002e00642938f070002001c9248009001a007442780670afe007c4758a6c803b000c3978bd90a5a22ec48582f50c8e1bec170811523b6399c0b080f28037006400392490026005c6ae80d522d21f8200cc003000e004c00080790d2a357418d91690306262c53640138032004c000800514da006ca218fde8037004c000801903e2367a00cc007002607cc0048017000619945ac800510ae025c0b540138006005c0028645000e49240098008802f00640038857002e014c003800502d6492400440018002005c0298019000e178c0f98009000a00b485d85e721721934a57816a8003000c00385e303e60024002800116b2199400e91c71cae006a00ec0030002149c5ac86e1000e050400e869506320c6c18a9175031246b44ad401d8006178c000802b0cca001c0f98009000a006e1ec94588003000c2f18007000a0074014807900021a6c440845b08b22d52000c003005201e400e80070bc607cc0048005001a006c2288025023a115c2c39171217642d485987fb02d2409c13085e7088242bc00090b907be3d9a012c0030bc60074014801b08a201e40038005004a043c34a9011216642dc2a08066804b0074014801b000e178c0f98009000a00bc2f38025216a3f7c25990b6804b000c00381f3001209842288079001a220418d87fb02d206240c180670136007c86d90e121aa40bc1ef84410002203a00fc025003d00be7f590e30966437a00dc00300f2001c2f181f30012001400694590d2a047400d4029800e178c0f98031005200ba018c5e30d2500762f1802b003900b62f192d08057001c968401d800e178c0f98005001a0074a7680a5005600b45a590ba805b00242f3802d005f0fb40a3402d800a00347d283dd217100ae00180070bc607cc0048005001a01e408e90bb28b2179c1ec90b8803b001c2f181f30012003400e80291b2a00ac01685e7005e0f64870402f8b1e0f6486e402da1be163c871402b800601e40038005005a42ec0159032805b000c03c80070bc607cc00485e707b2001c00290b9206200ae0c1831a8053178c0da401d800e178c0f98009000a00340a391bb1b2a51641f68003001201e401f858f0636060c81585eb2065006e004803f237612ccaa24007800e019a00bc019002e0c52009d0b903be07e459a91a92125001e00180af001a001c014801d00362dc493d801326fa298200dc01d000e006c006817b013900760148007003a000c002800d16b249ec8138a1914c229d42c7828b216a424c29395428053000c04f800d0036001c8f8800900520c548b4801704d207944858645013a) (q (ReplayFast.packedGroup 4 0x240e4804b03ba0f9c0f592b100d61b8c00689991eba009c068839f103500360018001002219140058009039207ac958806b000e003401180e101d6038c0de86091482003c8e9896d151a205c0338f15053a2cac00981fd28f6408a009c0030002002c0068011037a191490e89cd2061003e00180010016003400881bd0c8a4544a3d9031204607f47a640098006001c00086e31501001e001800100160044a8c86650c8a00240038a6d14ea28645348a3914e100260018001002219943229519001a002c6eb8dd31b9632dc95d90f6800f003c00380090a0e360a007c003000200443328645002a001c445852701e6002c00682950e3e1b8c00290b5001e47b4072802112320a5ca3c836b115200fa007c003000200442938005216a1b8c332864523da0b140c6800b102e4c7c8b489188013000c00080110cca1914a8c8007001600140048c9b1ae635e414581a11cde1e8419540098006000400886650c8a0054003852701e6546400586e3000a003428390b523da0b140c68009197e32ec010849b1232325498f80b5052d002600180010022149c00290b50516068484c884f2059001e00180010022003c07881730dfe04fc56740018006004c00b8007249200045b886451aba035409640018006001c00980170032006c3978001063a) (ReplayFast.packedGroup 1 0x6001c00082b100064ac400380010016004437180050c8a002416190b91ece53ac0fe9353212500260018001002219140a687250016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41858 : (runProg 6 (evenMask 217) (s41858,get4 s41858 0) p41858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h82 h84 h90 h94 h104 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u90 (R u82 (R u74 Z1322 74) 82) 90)
  have u92 := (R u90 (R u82 (R u74 Z1328 74) 82) 90)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s41858 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,Z7323,(R u1 Z4 1)⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),(R Z4819 u76 76),(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨Z1893,(R Z5473 u109 109),Z1893,Z1893⟩,⟨Z2652,Z5890,Z2652,Z2652⟩⟩,⟨⟨Z293,(R Z3992 u76 76),Z7636,Z293⟩,⟨(R u20 Z1189 20),Z4926,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u57 Z2095 57),(R (R Z5586 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2816 126),Z6281,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z519,(R Z4392 u109 109),Z7852,Z519⟩,⟨(R Z1577 u63 63),(R Z5030 u109 109),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2252,Z5700,Z2252,Z2252⟩,⟨(R (R Z3119 u92 92) u122 122),Z6572,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4670 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,(R (R Z5276 u63 63) u127 127),Z1755,Z1755⟩,⟨(R Z2449 u109 109),(R Z5786 u120 120),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3446,Z6868,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,Z7421,(R u65 Z31 65)⟩,⟨(R Z1073 u117 117),(R (R Z4841 u76 76) u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z1951 104),(R (R Z5493 u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2671,Z6004,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4048 u63 63) u76 76) u127 127),Z7705,(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),Z4961,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u74 Z2166 74),Z5619,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z2899 u40 40) u64 64),Z6404,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z602,(R (R Z4466 u63 63) u127 127),Z602,Z602⟩,⟨Z1608,(R Z5054 u120 120),Z1608,Z1608⟩,⟨Z2271,(R (R Z5724 u63 63) u127 127),Z2271,Z2271⟩,⟨(R u126 Z3197 126),Z6664,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z777,(R Z4716 u117 117),Z777,Z777⟩,⟨Z1796,Z5298,Z1796,Z1796⟩,⟨(R u104 Z2488 104),(R (R Z5811 u117 117) u120 120),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3519,(R (R Z6961 u28 28) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3808,Z7486,Z141⟩,⟨(R u82 Z1109 82),(R Z4869 u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u7 Z1993 7),Z5511,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2694,Z6072,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z340 7),Z4207,(R (R Z7744 u28 28) u92 92),(R u7 Z340 7)⟩,⟨(R (R Z1389 u89 89) u92 92),Z4982,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2210,(R Z5648 u117 117),Z2210,Z2210⟩,⟨(R u121 Z2956 121),Z6464,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4560 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u1 Z1663 1),(R Z5231 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2310,(R Z5744 u120 120),Z2310,Z2310⟩,⟨Z3323,Z6755,Z3323,Z3323⟩⟩,⟨⟨(R Z809 u76 76),(R Z4741 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1828,Z5421,Z1828,Z1828⟩,⟨(R u121 Z2542 121),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,Z7010,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3862,(R (R Z7594 u28 28) u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2061 104),(R (R Z5550 u63 63) u127 127),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2738,Z6208,Z2738,Z2738⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4334,(R (R Z7766 u28 28) u92 92),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1498 u89 89) u94 94),Z5006,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2236,(R Z5676 u117 117),Z2236,Z2236⟩,⟨(R u121 Z3047 121),Z6520,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u74 Z691 74),Z4614,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1724,Z5251,Z1724,Z1724⟩,⟨(R u126 Z2386 126),(R Z5766 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,Z6828,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z919 20),(R Z4777 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u104 Z1855 104),Z5452,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2607 u122 122),(R (R Z5856 u63 63) u127 127),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3653,(R (R Z7249 u28 28) u92 92),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,Z7330,(R u1 Z14 1)⟩,⟨Z1032,(R Z4826 u76 76),Z1032,Z1032⟩,⟨Z1898,(R Z5478 u120 120),Z1898,Z1898⟩,⟨Z2659,Z5950,Z2659,Z2659⟩⟩,⟨⟨Z297,(R Z4010 u76 76),(R (R Z7648 u28 28) u92 92),Z297⟩,⟨(R u20 Z1199 20),Z4931,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2123 121),(R Z5595 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2826,Z6300,Z2826,Z2826⟩⟩,⟨⟨(R Z541 u76 76),(R Z4408 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1581,Z5036,Z1581,Z1581⟩,⟨Z2256,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2256,Z2256⟩,⟨Z3124,Z6592,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z745 71),(R Z4680 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1763 u66 66),(R Z5281 u117 117),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5792 u109 109) u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3458,(R (R Z6907 u28 28) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R (R Z7445 u28 28) u92 92),(R u1 Z36 1)⟩,⟨Z1078,(R Z4849 u76 76),Z1078,Z1078⟩,⟨Z1956,Z5497,Z1956,Z1956⟩,⟨(R u20 Z2675 20),Z6024,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z327 71),Z4069,Z7719,(R u71 Z327 71)⟩,⟨Z1355,Z4966,Z1355,Z1355⟩,⟨(R u74 Z2177 74),(R (R Z5624 u63 63) u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z2935 57),Z6416,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z609,Z4475,Z609,Z609⟩,⟨(R (R Z1629 u28 28) u64 64),Z5209,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2279,(R (R Z5729 u109 109) u120 120),Z2279,Z2279⟩,⟨(R u126 Z3207 126),Z6708,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z783,(R Z4724 u120 120),Z783,Z783⟩,⟨Z1808,(R (R Z5302 u63 63) u127 127),Z1808,Z1808⟩,⟨(R u104 Z2495 104),(R (R Z5816 u63 63) u127 127),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3531,Z6976,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3827,Z7569,(R u20 Z161 20)⟩,⟨Z1118,(R (R Z4873 u76 76) u120 120),Z1118,Z1118⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5518 u120 120),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R Z2713 u120 120),Z6092,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4240 u117 117),(R (R Z7748 u28 28) u92 92),(R u71 Z363 71)⟩,⟨Z1447,Z4986,Z1447,Z1447⟩,⟨Z2220,(R (R Z5652 u63 63) u127 127),Z2220,Z2220⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u122 122),Z6484,(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩⟩,⟨⟨Z655,(R Z4576 u117 117),Z655,Z655⟩,⟨(R u65 Z1689 65),Z5235,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2320,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2320,Z2320⟩,⟨Z3337,Z6772,Z3337,Z3337⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4745 u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1838,(R Z5427 u117 117),Z1838,Z1838⟩,⟨Z2560,(R Z5840 u120 120),Z2560,Z2560⟩,⟨Z3618,(R (R Z7178 u28 28) u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z247,Z3868,Z7601,Z247⟩,⟨(R u71 Z1163 71),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2074 104),(R Z5561 u109 109),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2772,Z6228,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z431 65),Z4348,Z7799,(R u65 Z431 65)⟩,⟨(R u62 Z1515 62),Z5012,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2240,(R Z5680 u109 109),Z2240,Z2240⟩,⟨(R u121 Z3060 121),(R (R Z6536 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z705,(R Z4624 u109 109),Z705,Z705⟩,⟨Z1734,Z5258,Z1734,Z1734⟩,⟨(R u126 Z2393 126),(R Z5771 u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3388,(R (R Z6840 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z958,(R (R (R Z4783 u63 63) u76 76) u127 127),Z958,Z958⟩,⟨Z1859,Z5457,Z1859,Z1859⟩,⟨Z2623,(R Z5860 u120 120),Z2623,Z2623⟩,⟨Z3670,(R (R Z7255 u28 28) u92 92),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R (R Z7353 u28 28) u92 92),(R u1 Z18 1)⟩,⟨Z1046,(R Z4831 u76 76),Z1046,Z1046⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5483 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2663,Z5972,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4020 u76 76) u109 109),Z7663,(R u7 Z308 7)⟩,⟨Z1210,Z4935,Z1210,Z1210⟩,⟨Z2141,Z5602,Z2141,Z2141⟩,⟨(R Z2850 u63 63),(R (R Z6312 u28 28) u92 92),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z551,(R (R Z4419 u63 63) u127 127),Z551,Z551⟩,⟨Z1590,(R (R Z5041 u63 63) u127 127),Z1590,Z1590⟩,⟨Z2260,Z5708,Z2260,Z2260⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6616,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4692 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R Z5287 u109 109),Z1773,Z1773⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z5798 u117 117),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3472,Z6921,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R (R Z7451 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u18 18),(R Z4859 u76 76),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u104 Z1963 104),(R (R Z5502 u63 63) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u20 Z2679 20),Z6044,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4092 u109 109),(R (R Z7734 u28 28) u92 92),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),Z4973,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2194,Z5633,Z2194,Z2194⟩,⟨(R u57 Z2940 57),Z6436,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z621,(R (R Z4512 u63 63) u127 127),Z621,Z621⟩,⟨Z1642,Z5216,Z1642,Z1642⟩,⟨Z2289,(R Z5734 u117 117),Z2289,Z2289⟩,⟨(R u126 Z3306 126),Z6719,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z798,(R (R Z4730 u63 63) u127 127),Z798,Z798⟩,⟨Z1816,(R (R Z5307 u117 117) u120 120),Z1816,Z1816⟩,⟨Z2503,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2503,Z2503⟩,⟨Z3589,Z6986,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3833,Z7577,(R (R Z190 u66 66) u84 84)⟩,⟨(R u7 Z1132 7),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z5525,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6176,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4251 u63 63) u127 127),(R (R Z7753 u28 28) u92 92),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1461,(R (R Z4990 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2225,Z5661,Z2225,Z2225⟩,⟨Z3018,(R (R Z6495 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z675 u10 10),(R (R Z4588 u63 63) u127 127),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u65 Z1698 65),Z5240,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2356 62),Z5754,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3355,Z6806,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z853 65),(R Z4749 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1845 104),Z5431,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2585 u18 18),(R (R Z5847 u117 117) u120 120),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3633,(R (R Z7192 u28 28) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z267,Z3876,Z7605,Z267⟩,⟨(R u71 Z1171 71),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u104 Z2080 104) u120 120),(R (R Z5571 u63 63) u127 127),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u62 Z2781 62),Z6245,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4360 u120 120),Z7812,(R u90 (R u74 Z485 74) 90)⟩,⟨Z1553,(R Z5017 u117 117),Z1553,Z1553⟩,⟨Z2244,Z5691,Z2244,Z2244⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6548 u28 28) u92 92),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4642 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,(R Z5264 u117 117),Z1740,Z1740⟩,⟨Z2405,Z5777,Z2405,Z2405⟩,⟨Z3425,(R (R Z6845 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R Z967 u84 84),(R Z4804 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1863 104),Z5464,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2640,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2640,Z2640⟩,⟨Z3679,Z7262,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3757,(R (R Z7359 u28 28) u92 92),(R u65 Z27 65)⟩,⟨Z1054,(R (R (R Z4837 u63 63) u76 76) u127 127),Z1054,Z1054⟩,⟨Z1942,Z5488,Z1942,Z1942⟩,⟨Z2667,(R (R Z5989 u28 28) u92 92),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4036 u76 76) u117 117),(R (R Z7693 u28 28) u92 92),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4956,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2161 u10 10),(R Z5614 u120 120),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6328,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4434,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R Z1603 u127 127),(R Z5048 u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2266,(R Z5714 u120 120),Z2266,Z2266⟩,⟨(R u62 Z3192 62),Z6640,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z770,(R (R Z4706 u63 63) u127 127),Z770,Z770⟩,⟨Z1790,(R Z5294 u117 117),Z1790,Z1790⟩,⟨Z2481,(R Z5804 u120 120),Z2481,Z2481⟩,⟨Z3505,Z6926,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,Z7464,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1102 u18 18),(R (R Z4865 u76 76) u120 120),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1975,(R (R (R Z5507 u63 63) u120 120) u127 127),Z1975,Z1975⟩,⟨Z2683,Z6059,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4120 u63 63) u127 127),(R (R Z7739 u28 28) u92 92),(R u7 Z335 7)⟩,⟨Z1385,(R (R Z4978 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2202,Z5641,Z2202,Z2202⟩,⟨(R u57 Z2947 57),Z6452,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z631,(R Z4540 u117 117),Z631,Z631⟩,⟨(R (R Z1655 u92 92) u94 94),Z5222,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R Z2293 u76 76),(R Z5739 u117 117),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3319,Z6725,Z3319,Z3319⟩⟩,⟨⟨(R Z805 u76 76),(R Z4736 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1821,(R (R (R Z5311 u63 63) u120 120) u127 127),Z1821,Z1821⟩,⟨(R u57 Z2516 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3609,(R (R Z6994 u28 28) u92 92),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,(R (R Z7589 u28 28) u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4883 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z5538 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2729,(R (R Z6193 u28 28) u92 92),Z2729,Z2729⟩⟩,⟨⟨Z387,Z4326,(R (R Z7758 u28 28) u92 92),Z387⟩,⟨Z1487,Z4995,Z1487,Z1487⟩,⟨Z2232,(R Z5668 u117 117),Z2232,Z2232⟩,⟨(R u57 Z3032 57),Z6504,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z680,Z4604,Z680,Z680⟩,⟨(R u65 Z1704 65),Z5245,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2364 62),Z5759,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,Z6816,Z3375,Z3375⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z4772 u76 76),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u104 Z1850 104),Z5438,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2598,(R (R Z5852 u63 63) u127 127),Z2598,Z2598⟩,⟨Z3645,Z7225,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z271,Z3881,Z7630,Z271⟩,⟨Z1177,Z4922,Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R (R Z5580 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2789 62),Z6260,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z503,(R (R Z4367 u63 63) u127 127),Z7830,Z503⟩,⟨Z1559,Z5022,Z1559,Z1559⟩,⟨Z2248,(R Z5695 u120 120),Z2248,Z2248⟩,⟨Z3103,(R (R Z6557 u28 28) u92 92),Z3103,Z3103⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z5270,Z1746,Z1746⟩,⟨(R Z2427 u63 63),(R (R Z5782 u63 63) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3439,Z6850,Z3439,Z3439⟩⟩,⟨⟨(R u20 Z977 20),(R Z4811 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1873,(R Z5469 u117 117),Z1873,Z1873⟩,⟨Z2645,(R (R Z5869 u117 117) u120 120),Z2645,Z2645⟩,⟨Z3712,(R (R Z7297 u28 28) u92 92),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,Z7325,(R u1 Z5 1)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z4821 u76 76),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1894,Z5474,Z1894,Z1894⟩,⟨Z2655,Z5902,Z2655,Z2655⟩⟩,⟨⟨(R Z294 u66 66),(R Z3996 u76 76),Z7637,(R Z294 u66 66)⟩,⟨(R u20 Z1193 20),Z4928,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2112 121),Z5588,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2818 126),Z6284,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z535,Z4400,Z535,Z535⟩,⟨(R Z1578 u63 63),(R (R Z5032 u109 109) u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2253,(R (R Z5701 u63 63) u127 127),Z2253,Z2253⟩,⟨(R (R Z3120 u92 92) u122 122),Z6576,(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4671 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1760 u66 66),(R Z5277 u109 109),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R (R Z5787 u63 63) u120 120) u127 127),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3451,Z6878,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R (R Z7434 u28 28) u92 92),(R u65 Z32 65)⟩,⟨(R Z1074 u117 117),(R Z4842 u76 76),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 Z1952 104),Z5494,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2672,Z6008,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z324 71),Z4062,Z7708,(R u71 Z324 71)⟩,⟨Z1341,(R Z4963 u120 120),Z1341,Z1341⟩,⟨(R u74 Z2171 74),Z5620,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z2900 u64 64),Z6408,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z603,(R (R Z4467 u63 63) u127 127),Z603,Z603⟩,⟨Z1609,(R (R (R Z5055 u63 63) u120 120) u127 127),Z1609,Z1609⟩,⟨Z2273,(R Z5725 u109 109),Z2273,Z2273⟩,⟨(R u126 Z3198 126),Z6672,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z779,(R (R (R Z4718 u63 63) u117 117) u127 127),Z779,Z779⟩,⟨Z1797,(R Z5299 u117 117),Z1797,Z1797⟩,⟨(R u104 Z2489 104),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3522,Z6969,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3823,Z7488,(R u20 Z157 20)⟩,⟨Z1112,(R Z4870 u76 76),Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R Z5513 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2695,Z6076,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z342 7),Z4208,(R (R Z7745 u28 28) u92 92),(R u7 Z342 7)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z4983 u109 109),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2212,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2212,Z2212⟩,⟨(R u121 Z2958 121),Z6468,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z651 u109 109),Z4564,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1666 1),(R Z5232 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2316,(R (R Z5746 u63 63) u127 127),Z2316,Z2316⟩,⟨Z3326,Z6766,Z3326,Z3326⟩⟩,⟨⟨(R Z810 u76 76),(R Z4742 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1832,(R Z5423 u109 109),Z1832,Z1832⟩,⟨(R u121 Z2547 121),(R (R (R (R Z5836 u63 63) u109 109) u120 120) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7012,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3863,(R (R Z7595 u28 28) u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z4889 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2067 104),Z5552,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2740,Z6212,Z2740,Z2740⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4338 u109 109),(R (R Z7767 u28 28) u92 92),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u62 Z1504 62),(R Z5008 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2237,(R Z5677 u120 120),Z2237,Z2237⟩,⟨(R u121 Z3048 121),Z6524,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z693,(R (R Z4618 u63 63) u127 127),Z693,Z693⟩,⟨Z1726,Z5252,Z1726,Z1726⟩,⟨(R u126 Z2388 126),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,(R (R Z6829 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z4780 u76 76) u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z1856 104),(R (R Z5453 u63 63) u127 127),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2613,(R (R Z5857 u117 117) u120 120),Z2613,Z2613⟩,⟨Z3658,(R (R Z7250 u28 28) u92 92),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R (R Z7333 u28 28) u92 92),(R u1 Z15 1)⟩,⟨Z1038,(R Z4828 u76 76),Z1038,Z1038⟩,⟨(R Z1919 u109 109),Z5479,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2660,Z5956,Z2660,Z2660⟩⟩,⟨⟨(R Z298 u66 66),(R Z4012 u76 76),(R (R Z7649 u28 28) u92 92),(R Z298 u66 66)⟩,⟨(R u20 Z1200 20),Z4932,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2125 121),(R (R Z5597 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2828,Z6304,Z2828,Z2828⟩⟩,⟨⟨(R Z543 u76 76),(R Z4412 u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1582,(R Z5038 u117 117),Z1582,Z1582⟩,⟨Z2257,(R Z5705 u120 120),Z2257,Z2257⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6596,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4684 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u66 66),(R Z5282 u120 120),(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨Z2454,(R (R Z5793 u109 109) u120 120),Z2454,Z2454⟩,⟨Z3469,Z6911,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,(R (R Z7446 u28 28) u92 92),(R u1 Z39 1)⟩,⟨Z1079,(R Z4850 u76 76),Z1079,Z1079⟩,⟨Z1960,(R (R Z5498 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u20 Z2676 20),Z6028,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z328 71),Z4086,Z7727,(R u71 Z328 71)⟩,⟨Z1358,Z4967,Z1358,Z1358⟩,⟨(R u74 Z2180 74),(R Z5625 u109 109),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u57 Z2936 57),Z6420,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z615,(R Z4500 u117 117),Z615,Z615⟩,⟨(R (R Z1631 u28 28) u64 64),Z5210,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2280,(R Z5730 u109 109),Z2280,Z2280⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6712,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z787,(R (R (R Z4726 u63 63) u120 120) u127 127),Z787,Z787⟩,⟨Z1813,(R Z5303 u117 117),Z1813,Z1813⟩,⟨(R u104 Z2497 104),(R Z5817 u109 109),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3534,(R (R Z6982 u28 28) u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z163,Z3828,Z7572,Z163⟩,⟨(R u82 Z1121 82),(R Z4874 u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5519,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6095,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4244 u120 120),(R (R Z7750 u28 28) u92 92),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1450,(R Z4987 u117 117),Z1450,Z1450⟩,⟨Z2222,(R Z5655 u109 109),Z2222,Z2222⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6488,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z656,Z4584,Z656,Z656⟩,⟨(R u65 Z1692 65),Z5237,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2348,(R Z5750 u120 120),Z2348,Z2348⟩,⟨Z3351,Z6775,Z3351,Z3351⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4746 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1839 u40 40),(R Z5428 u120 120),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2581,(R (R Z5842 u63 63) u127 127),Z2581,Z2581⟩,⟨Z3619,Z7179,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z259,Z3873,Z7602,Z259⟩,⟨(R u71 Z1165 71),(R (R Z4895 u76 76) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u104 Z2077 104) u120 120),(R (R Z5562 u109 109) u117 117),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u62 Z2774 62),Z6232,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4350,Z7800,(R u90 (R u74 Z472 74) 90)⟩,⟨(R u62 Z1516 62),(R Z5013 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2241,(R (R Z5683 u109 109) u117 117),Z2241,Z2241⟩,⟨(R Z3069 u127 127),(R (R Z6539 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4630 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1735,(R Z5260 u109 109),Z1735,Z1735⟩,⟨(R u126 Z2394 126),Z5772,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3390,(R (R Z6841 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z961,(R Z4800 u76 76),Z961,Z961⟩,⟨Z1860,Z5458,Z1860,Z1860⟩,⟨Z2632,(R (R (R Z5861 u63 63) u120 120) u127 127),Z2632,Z2632⟩,⟨Z3671,(R (R Z7256 u28 28) u92 92),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3753,(R (R Z7354 u28 28) u92 92),(R u65 Z24 65)⟩,⟨Z1047,(R Z4832 u76 76),Z1047,Z1047⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5484 u109 109) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2664,Z5980,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z310 7),(R Z4024 u76 76),(R (R Z7688 u28 28) u92 92),(R u7 Z310 7)⟩,⟨Z1222,(R (R Z4936 u63 63) u127 127),Z1222,Z1222⟩,⟨Z2157,(R Z5604 u117 117),Z2157,Z2157⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6316,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z553,(R (R Z4420 u63 63) u127 127),Z553,Z553⟩,⟨Z1591,Z5042,Z1591,Z1591⟩,⟨Z2261,(R Z5709 u109 109),Z2261,Z2261⟩,⟨(R u62 Z3181 62),Z6620,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z754,(R Z4696 u117 117),Z754,Z754⟩,⟨Z1787,(R (R Z5288 u109 109) u117 117),Z1787,Z1787⟩,⟨(R Z2477 u64 64),Z5800,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3500,(R (R Z6922 u28 28) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R (R Z7452 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1099 u18 18),(R Z4861 u76 76),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u104 Z1965 104),(R (R Z5503 u117 117) u120 120),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2680,Z6052,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z332 71),(R Z4108 u117 117),(R (R Z7735 u28 28) u92 92),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R Z4975 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2196,(R Z5634 u117 117),Z2196,Z2196⟩,⟨(R u57 Z2942 57),Z6440,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z623,Z4516,Z623,Z623⟩,⟨Z1652,Z5217,Z1652,Z1652⟩,⟨(R Z2290 u76 76),(R Z5735 u120 120),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6720,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z799,(R (R Z4731 u63 63) u127 127),Z799,Z799⟩,⟨Z1817,(R Z5308 u117 117),Z1817,Z1817⟩,⟨Z2507,(R (R Z5824 u109 109) u117 117),Z2507,Z2507⟩,⟨Z3591,Z6990,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z3835,(R (R Z7578 u28 28) u92 92),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R (R Z4880 u76 76) u109 109) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z5529 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6184,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4252 u63 63) u127 127),(R (R Z7755 u28 28) u92 92),(R u71 Z368 71)⟩,⟨Z1469,Z4991,Z1469,Z1469⟩,⟨Z2226,(R (R Z5662 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u57 Z3020 57),(R (R Z6496 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z676,(R Z4590 u109 109),Z676,Z676⟩,⟨(R u65 Z1700 65),Z5241,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2358 62),Z5755,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3359,(R (R Z6808 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1846,Z5433,Z1846,Z1846⟩,⟨(R Z2586 u18 18),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3641,Z7193,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z268,Z3877,Z7608,Z268⟩,⟨(R u71 Z1172 71),(R (R Z4901 u76 76) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u104 Z2081 104) u120 120),(R (R Z5576 u63 63) u127 127),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u62 Z2783 62),Z6248,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R (R u74 (R Z488 u66 66) 74) u76 76),Z4362,Z7813,(R (R u74 (R Z488 u66 66) 74) u76 76)⟩,⟨Z1554,(R Z5018 u120 120),Z1554,Z1554⟩,⟨Z2245,(R (R Z5692 u63 63) u127 127),Z2245,Z2245⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6553 u28 28) u92 92),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4644 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,(R Z5265 u120 120),Z1741,Z1741⟩,⟨Z2412,(R (R Z5778 u63 63) u127 127),Z2412,Z2412⟩,⟨Z3427,(R (R Z6846 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R Z968 u84 84),(R Z4807 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1864,Z5466,Z1864,Z1864⟩,⟨Z2642,(R Z5866 u120 120),Z2642,Z2642⟩,⟨Z3707,Z7268,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R (R Z7360 u28 28) u92 92),(R u65 Z28 65)⟩,⟨Z1060,(R Z4838 u76 76),Z1060,Z1060⟩,⟨(R Z1945 u40 40),Z5489,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2668,(R (R Z5992 u28 28) u92 92),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z319 71),(R Z4042 u76 76),(R (R Z7694 u28 28) u92 92),(R u71 Z319 71)⟩,⟨(R Z1232 u120 120),Z4957,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2162 u10 10),(R (R Z5616 u63 63) u127 127),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6336,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R Z4440 u109 109),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R Z1604 u127 127),(R (R Z5050 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2267,Z5715,Z2267,Z2267⟩,⟨(R u62 Z3193 62),Z6644,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z771,(R (R Z4707 u63 63) u127 127),Z771,Z771⟩,⟨Z1791,(R Z5295 u120 120),Z1791,Z1791⟩,⟨(R u104 Z2482 104),Z5805,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3509,Z6928,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,Z7471,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1103 82),(R Z4866 u76 76),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1977,(R (R Z5508 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u20 Z2684 20),Z6060,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z336 7),Z4195,(R (R Z7740 u28 28) u92 92),(R u7 Z336 7)⟩,⟨Z1386,Z4979,Z1386,Z1386⟩,⟨Z2206,(R (R Z5642 u63 63) u127 127),Z2206,Z2206⟩,⟨(R u57 Z2948 57),(R (R Z6453 u28 28) u92 92),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z646,Z4548,Z646,Z646⟩,⟨(R Z1656 u94 94),Z5223,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2294 u76 76),(R Z5740 u120 120),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3320,Z6729,Z3320,Z3320⟩⟩,⟨⟨(R Z806 u76 76),(R Z4738 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1822,(R (R Z5312 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u57 Z2518 57),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R (R Z6995 u28 28) u92 92),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,(R (R Z7590 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z4885 u76 76) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z5544,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2731,(R (R Z6196 u28 28) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z398 1),Z4328,(R (R Z7763 u28 28) u92 92),(R u1 Z398 1)⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z4999 u120 120),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2233,Z5670,Z2233,Z2233⟩,⟨(R u57 Z3033 57),Z6508,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4606 u117 117),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1706,(R (R Z5246 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u62 Z2365 62),(R (R Z5760 u63 63) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3376,(R (R Z6819 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z4773 u76 76),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u104 Z1851 104),(R Z5440 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u82 Z2599 82),(R Z5853 u117 117),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3647,(R (R Z7228 u28 28) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z287,Z3966,Z7631,Z287⟩,⟨Z1182,Z4923,Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R (R Z5581 u117 117) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2790 62),Z6264,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z514,(R (R Z4368 u63 63) u127 127),Z7831,Z514⟩,⟨Z1564,Z5023,Z1564,Z1564⟩,⟨Z2249,Z5696,Z2249,Z2249⟩,⟨Z3105,(R (R Z6560 u28 28) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R Z5273 u117 117),Z1749,Z1749⟩,⟨Z2432,(R (R Z5783 u117 117) u120 120),Z2432,Z2432⟩,⟨Z3441,Z6852,Z3441,Z3441⟩⟩,⟨⟨(R u20 Z980 20),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1879,(R Z5470 u120 120),Z1879,Z1879⟩,⟨Z2646,(R (R (R (R Z5870 u63 63) u117 117) u120 120) u127 127),Z2646,Z2646⟩,⟨Z3713,Z7304,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,Z7326,(R u1 Z6 1)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R Z4822 u76 76) u117 117),(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨Z1895,Z5475,Z1895,Z1895⟩,⟨Z2657,Z5906,Z2657,Z2657⟩⟩,⟨⟨(R Z295 u66 66),(R Z3999 u76 76),(R (R Z7645 u28 28) u92 92),(R Z295 u66 66)⟩,⟨(R u20 Z1195 20),(R Z4929 u109 109),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2117 121),Z5591,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6288,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z538,Z4402,Z538,Z538⟩,⟨(R Z1579 u63 63),(R Z5034 u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2254,(R (R Z5702 u117 117) u120 120),Z2254,Z2254⟩,⟨(R (R Z3121 u92 92) u122 122),Z6580,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4672 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1761 u66 66),Z5278,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5788 u63 63) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3454,Z6879,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3764,Z7441,(R u65 Z33 65)⟩,⟨(R Z1075 u117 117),(R Z4847 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 Z1953 104),(R Z5495 u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u20 Z2673 20),Z6016,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z325 71),Z4064,Z7714,(R u71 Z325 71)⟩,⟨Z1352,Z4964,Z1352,Z1352⟩,⟨Z2173,(R Z5622 u120 120),Z2173,Z2173⟩,⟨(R (R Z2902 u40 40) u64 64),(R (R Z6411 u28 28) u92 92),(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨Z605,(R (R Z4468 u63 63) u127 127),Z605,Z605⟩,⟨Z1614,(R (R Z5056 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2274,(R Z5726 u109 109),Z2274,Z2274⟩,⟨(R u126 Z3201 126),Z6692,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z780,(R (R (R Z4719 u63 63) u117 117) u127 127),Z780,Z780⟩,⟨Z1799,(R Z5300 u120 120),Z1799,Z1799⟩,⟨(R u104 Z2491 104),(R Z5814 u120 120),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3524,Z6971,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3824,Z7567,(R u20 Z158 20)⟩,⟨(R u82 Z1114 82),(R Z4871 u76 76),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u7 Z1996 7),Z5516,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2700,Z6079,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z361 71),Z4214,(R (R Z7746 u28 28) u92 92),(R u71 Z361 71)⟩,⟨(R (R Z1391 u89 89) u92 92),Z4984,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2217,(R Z5650 u120 120),Z2217,Z2217⟩,⟨(R u121 Z2959 121),Z6472,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z652,Z4566,Z652,Z652⟩,⟨(R u1 Z1672 1),Z5233,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2318,(R (R Z5747 u117 117) u120 120),Z2318,Z2318⟩,⟨Z3328,(R (R Z6769 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z811,(R (R Z4743 u76 76) u109 109),Z811,Z811⟩,⟨Z1833,Z5425,Z1833,Z1833⟩,⟨(R u121 Z2548 121),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7023,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3864,(R (R Z7596 u28 28) u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z4890 u76 76) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2069 104),(R Z5556 u120 120),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2741,Z6220,Z2741,Z2741⟩⟩,⟨⟨(R u65 Z424 65),(R Z4340 u109 109),(R (R Z7768 u28 28) u92 92),(R u65 Z424 65)⟩,⟨(R u62 Z1509 62),(R Z5009 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2238,Z5678,Z2238,Z2238⟩,⟨(R u121 Z3058 121),Z6528,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u74 Z696 74),(R (R Z4619 u63 63) u127 127),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1729,(R Z5254 u117 117),Z1729,Z1729⟩,⟨(R u126 Z2390 126),Z5768,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3385,Z6830,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4781 u76 76) u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1857 104),Z5454,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2619,(R Z5858 u117 117),Z2619,Z2619⟩,⟨Z3661,(R (R Z7253 u28 28) u92 92),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,Z7337,(R u1 Z16 1)⟩,⟨Z1041,(R Z4829 u76 76),Z1041,Z1041⟩,⟨(R Z1920 u117 117),(R (R Z5480 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2661,Z5964,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z302 7),(R Z4014 u76 76),(R (R Z7650 u28 28) u92 92),(R u7 Z302 7)⟩,⟨(R u20 Z1201 20),(R Z4933 u117 117),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z2131 u109 109),Z5598,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2829,Z6305,Z2829,Z2829⟩⟩,⟨⟨(R Z544 u76 76),Z4416,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1584,(R Z5039 u120 120),Z1584,Z1584⟩,⟨Z2258,(R (R (R Z5706 u63 63) u120 120) u127 127),Z2258,Z2258⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6600,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z748 71),Z4688,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R (R Z5284 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2458,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2458,Z2458⟩,⟨Z3470,Z6919,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R (R Z7449 u28 28) u92 92),(R u1 Z42 1)⟩,⟨Z1084,(R (R Z4851 u76 76) u109 109),Z1084,Z1084⟩,⟨(R u104 Z1961 104),(R Z5499 u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2677,Z6036,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z329 71),Z4088,Z7732,(R u71 Z329 71)⟩,⟨Z1359,Z4969,Z1359,Z1359⟩,⟨(R Z2183 u122 122),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2938 57),Z6424,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z618,(R (R Z4510 u63 63) u127 127),Z618,Z618⟩,⟨(R (R Z1632 u28 28) u64 64),Z5212,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2282,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2282,Z2282⟩,⟨(R u126 Z3302 126),Z6715,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z788,(R (R (R Z4727 u63 63) u120 120) u127 127),Z788,Z788⟩,⟨Z1814,(R Z5304 u120 120),Z1814,Z1814⟩,⟨(R u104 Z2498 104),(R (R Z5820 u109 109) u120 120),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3572,Z6984,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z3829,Z7575,(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R (R (R Z4875 u63 63) u76 76) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5520 u63 63) u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6100,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4248,(R (R Z7751 u28 28) u92 92),(R u71 Z365 71)⟩,⟨Z1458,(R Z4988 u120 120),Z1458,Z1458⟩,⟨Z2223,Z5656,Z2223,Z2223⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6492,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z661,(R (R Z4586 u63 63) u127 127),Z661,Z661⟩,⟨(R u65 Z1694 65),Z5238,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2351 62),(R (R (R Z5751 u63 63) u120 120) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3352,(R (R Z6783 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z4747 u76 76) u117 117),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1842,Z5429,Z1842,Z1842⟩,⟨(R Z2582 u18 18),(R Z5843 u117 117),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3620,Z7184,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z261,Z3874,Z7603,Z261⟩,⟨(R u71 Z1167 71),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2078 104),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u62 Z2777 62),Z6236,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u74 Z473 74),Z4352,Z7801,(R u74 Z473 74)⟩,⟨(R u62 Z1520 62),Z5014,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2242,(R (R (R Z5686 u63 63) u109 109) u127 127),Z2242,Z2242⟩,⟨Z3071,(R (R Z6541 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z710 7),(R Z4632 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1736,Z5261,Z1736,Z1736⟩,⟨Z2401,(R (R Z5773 u63 63) u127 127),Z2401,Z2401⟩,⟨Z3422,(R (R Z6842 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R Z964 u84 84),(R Z4802 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1861 104),Z5459,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2634,(R (R Z5862 u63 63) u127 127),Z2634,Z2634⟩,⟨Z3675,Z7258,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R (R Z7356 u28 28) u92 92),(R u65 Z25 65)⟩,⟨Z1049,(R (R Z4834 u76 76) u117 117),Z1049,Z1049⟩,⟨Z1924,(R (R Z5485 u109 109) u120 120),Z1924,Z1924⟩,⟨Z2665,Z5984,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z315 7),(R Z4026 u76 76),(R (R Z7689 u28 28) u92 92),(R u7 Z315 7)⟩,⟨(R Z1229 u84 84),Z4952,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2159 u10 10),(R (R Z5607 u63 63) u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6320,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z555,Z4423,Z555,Z555⟩,⟨(R Z1601 u127 127),(R Z5043 u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2262,Z5710,Z2262,Z2262⟩,⟨(R u62 Z3183 62),Z6628,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z758,(R Z4700 u120 120),Z758,Z758⟩,⟨Z1788,(R (R Z5289 u109 109) u120 120),Z1788,Z1788⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R Z5801 u63 63) u127 127),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3501,Z6924,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,Z7457,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1100,(R Z4862 u76 76),Z1100,Z1100⟩,⟨(R u104 Z1966 104),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u20 Z2681 20),Z6055,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z333 71),Z4116,(R (R Z7737 u28 28) u92 92),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),(R Z4976 u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2198,(R Z5635 u120 120),Z2198,Z2198⟩,⟨(R u57 Z2943 57),Z6444,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z625,(R Z4522 u109 109),Z625,Z625⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5219 u120 120),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2291 u76 76),(R (R Z5737 u63 63) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3317,(R (R Z6721 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z800,(R (R Z4732 u63 63) u127 127),Z800,Z800⟩,⟨Z1818,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1818,Z1818⟩,⟨(R u57 Z2509 57),(R (R Z5825 u109 109) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,(R (R Z6992 u28 28) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3839,Z7579,(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z4881 u76 76) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z5530,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2722,Z6188,Z2722,Z2722⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4313,(R (R Z7756 u28 28) u92 92),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1470,Z4993,Z1470,Z1470⟩,⟨Z2228,Z5663,Z2228,Z2228⟩,⟨(R u57 Z3021 57),Z6497,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z677 u10 10),Z4598,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u65 Z1701 65),Z5242,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2360 62),(R Z5757 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3372,Z6809,Z3372,Z3372⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z4769 u76 76),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1847,Z5434,Z1847,Z1847⟩,⟨(R u82 Z2590 82),(R Z5850 u120 120),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3642,(R (R Z7217 u28 28) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z269,Z3878,Z7615,Z269⟩,⟨(R u71 Z1174 71),(R (R (R (R Z4902 u63 63) u76 76) u120 120) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z5577 u117 117),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u62 Z2786 62),Z6252,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z493,Z4364,Z7827,Z493⟩,⟨Z1555,(R (R Z5020 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2246,Z5693,Z2246,Z2246⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6555 u28 28) u92 92),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z5266,Z1743,Z1743⟩,⟨Z2423,(R Z5779 u117 117),Z2423,Z2423⟩,⟨Z3430,(R (R Z6847 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z969,(R Z4808 u76 76),Z969,Z969⟩,⟨Z1868,Z5467,Z1868,Z1868⟩,⟨Z2643,(R (R (R Z5867 u63 63) u120 120) u127 127),Z2643,Z2643⟩,⟨Z3708,Z7275,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,Z7367,(R u65 Z29 65)⟩,⟨Z1070,(R Z4839 u76 76),Z1070,Z1070⟩,⟨(R Z1948 u40 40),(R Z5490 u117 117),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2669,Z5996,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R Z7695 u28 28) u92 92),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4959,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2163,(R Z5617 u109 109),Z2163,Z2163⟩,⟨(R (R Z2877 u117 117) u127 127),Z6340,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4452,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R Z1605 u127 127),(R (R Z5051 u117 117) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2269,(R (R Z5716 u63 63) u127 127),Z2269,Z2269⟩,⟨(R (R u62 Z3194 62) u64 64),Z6652,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z774,(R (R Z4708 u63 63) u127 127),Z774,Z774⟩,⟨Z1793,Z5296,Z1793,Z1793⟩,⟨(R u104 Z2485 104),(R (R Z5806 u63 63) u127 127),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3512,Z6940,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,Z7472,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R (R (R Z4867 u63 63) u76 76) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z5509,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u20 Z2685 20),(R (R Z6064 u28 28) u92 92),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u7 Z337 7),Z4200,(R (R Z7741 u28 28) u92 92),(R u7 Z337 7)⟩,⟨Z1387,Z4980,Z1387,Z1387⟩,⟨Z2207,(R Z5644 u120 120),Z2207,Z2207⟩,⟨(R u121 Z2954 121),(R (R Z6456 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4551 u63 63) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1658 u92 92) u94 94),(R Z5227 u109 109),(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩,⟨Z2299,Z5741,Z2299,Z2299⟩,⟨Z3321,Z6748,Z3321,Z3321⟩⟩,⟨⟨(R Z807 u76 76),(R Z4739 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1826,Z5418,Z1826,Z1826⟩,⟨(R u121 Z2535 121),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,(R (R Z6997 u28 28) u92 92),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,(R (R Z7591 u28 28) u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z4886 u76 76) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2057 104),(R Z5547 u117 117),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2732,Z6200,Z2732,Z2732⟩⟩,⟨⟨(R u1 Z405 1),Z4330,(R (R Z7764 u28 28) u92 92),(R u1 Z405 1)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5000,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2234,(R (R Z5671 u63 63) u127 127),Z2234,Z2234⟩,⟨(R u57 Z3034 57),Z6509,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u74 Z685 74),(R Z4608 u117 117),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1712,Z5247,Z1712,Z1712⟩,⟨(R u62 Z2367 62),(R Z5761 u109 109),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3378,Z6820,Z3378,Z3378⟩⟩,⟨⟨(R (R u82 (R Z913 u66 66) 82) u84 84),(R Z4774 u76 76),(R (R u82 (R Z913 u66 66) 82) u84 84),(R (R u82 (R Z913 u66 66) 82) u84 84)⟩,⟨Z1852,(R (R Z5442 u63 63) u127 127),Z1852,Z1852⟩,⟨(R u82 Z2602 82),(R Z5854 u120 120),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3649,(R (R Z7238 u28 28) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z288,(R Z3976 u76 76),(R (R Z7633 u28 28) u92 92),Z288⟩,⟨(R u20 Z1183 20),Z4924,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2091 57),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z2792 62),Z6268,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z515,Z4376,Z7849,Z515⟩,⟨Z1565,(R Z5026 u120 120),Z1565,Z1565⟩,⟨Z2250,(R (R Z5697 u63 63) u127 127),Z2250,Z2250⟩,⟨Z3114,(R (R Z6564 u28 28) u92 92),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z725 7),(R Z4660 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,(R Z5274 u120 120),Z1750,Z1750⟩,⟨Z2434,(R Z5784 u117 117),Z2434,Z2434⟩,⟨Z3443,Z6859,Z3443,Z3443⟩⟩,⟨⟨(R u20 Z989 20),(R Z4815 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1885,Z5471,Z1885,Z1885⟩,⟨Z2647,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2647,Z2647⟩,⟨Z3715,Z7320,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3732,Z7329,(R u1 Z7 1)⟩,⟨Z1023,(R (R (R Z4825 u63 63) u76 76) u127 127),Z1023,Z1023⟩,⟨Z1897,(R Z5477 u117 117),Z1897,Z1897⟩,⟨Z2658,Z5930,Z2658,Z2658⟩⟩,⟨⟨(R Z296 u66 66),(R Z4008 u76 76),(R (R Z7646 u28 28) u92 92),(R Z296 u66 66)⟩,⟨Z1197,Z4930,Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z5593,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2825,Z6292,Z2825,Z2825⟩⟩,⟨⟨(R Z540 u76 76),(R Z4406 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1580,(R (R (R Z5035 u63 63) u109 109) u127 127),Z1580,Z1580⟩,⟨Z2255,(R Z5703 u117 117),Z2255,Z2255⟩,⟨(R (R Z3123 u92 92) u122 122),Z6588,(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z742 71),Z4676,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u66 66),Z5279,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R Z2452 u127 127),(R Z5789 u109 109),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3456,Z6901,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3775,(R (R Z7444 u28 28) u92 92),(R (R u65 Z34 65) u66 66)⟩,⟨Z1076,(R (R (R Z4848 u63 63) u76 76) u127 127),Z1076,Z1076⟩,⟨(R u104 Z1954 104),(R Z5496 u120 120),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2674,Z6020,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z326 71),Z4068,Z7715,(R u71 Z326 71)⟩,⟨Z1353,(R (R Z4965 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u74 Z2175 74),Z5623,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R (R Z2904 u40 40) u64 64),(R (R Z6412 u28 28) u92 92),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨Z606,Z4471,Z606,Z606⟩,⟨(R (R Z1628 u28 28) u64 64),Z5208,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2276,(R (R Z5728 u109 109) u117 117),Z2276,Z2276⟩,⟨(R u126 Z3202 126),Z6700,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z782,(R (R (R Z4720 u63 63) u117 117) u127 127),Z782,Z782⟩,⟨Z1805,Z5301,Z1805,Z1805⟩,⟨Z2493,(R (R (R Z5815 u63 63) u120 120) u127 127),Z2493,Z2493⟩,⟨Z3528,(R (R Z6972 u28 28) u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z159,Z3826,(R (R Z7568 u28 28) u92 92),Z159⟩,⟨(R u82 Z1115 82),(R (R Z4872 u76 76) u117 117),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u7 Z1997 7),(R Z5517 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2706,Z6080,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z362 71),(R Z4239 u117 117),(R (R Z7747 u28 28) u92 92),(R u71 Z362 71)⟩,⟨(R Z1393 u89 89),Z4985,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2219,(R (R (R Z5651 u63 63) u120 120) u127 127),Z2219,Z2219⟩,⟨(R u121 Z2961 121),Z6480,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z654,Z4570,Z654,Z654⟩,⟨(R u1 Z1674 1),(R (R Z5234 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2319,(R Z5748 u117 117),Z2319,Z2319⟩,⟨Z3335,Z6770,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z823 1),(R Z4744 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,Z5426,Z1834,Z1834⟩,⟨(R Z2556 u117 117),(R Z5839 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3617,Z7175,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,Z7598,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z4891 u76 76) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2071 104),(R (R Z5558 u63 63) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2744,Z6224,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z428 65),Z4344,Z7796,(R u65 Z428 65)⟩,⟨(R u62 Z1510 62),(R (R Z5011 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2239,(R (R Z5679 u63 63) u127 127),Z2239,Z2239⟩,⟨(R u121 Z3059 121),Z6532,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4620 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1733,(R (R Z5257 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u126 Z2391 126),(R Z5770 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3386,(R (R Z6839 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨Z943,(R Z4782 u76 76),Z943,Z943⟩,⟨Z1858,Z5455,Z1858,Z1858⟩,⟨Z2620,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2620,Z2620⟩,⟨Z3663,(R (R Z7254 u28 28) u92 92),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R (R Z7343 u28 28) u92 92),(R u1 Z17 1)⟩,⟨Z1044,(R (R Z4830 u76 76) u109 109),Z1044,Z1044⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5482 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2662,Z5968,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4018 u76 76) u109 109),(R (R Z7651 u28 28) u92 92),(R u7 Z306 7)⟩,⟨Z1202,(R Z4934 u120 120),Z1202,Z1202⟩,⟨Z2136,Z5601,Z2136,Z2136⟩,⟨Z2837,Z6308,Z2837,Z2837⟩⟩,⟨⟨Z545,(R (R Z4418 u63 63) u127 127),Z545,Z545⟩,⟨Z1585,Z5040,Z1585,Z1585⟩,⟨Z2259,(R (R Z5707 u63 63) u127 127),Z2259,Z2259⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6604,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4691 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1770,(R Z5285 u109 109),Z1770,Z1770⟩,⟨Z2461,Z5796,Z2461,Z2461⟩,⟨Z3471,Z6920,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3782,(R (R Z7450 u28 28) u92 92),Z88⟩,⟨Z1086,(R (R (R Z4858 u63 63) u76 76) u127 127),Z1086,Z1086⟩,⟨(R u104 Z1962 104),(R Z5500 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2678,Z6040,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z330 71),(R Z4090 u109 109),(R (R Z7733 u28 28) u92 92),(R u71 Z330 71)⟩,⟨Z1360,(R Z4971 u109 109),Z1360,Z1360⟩,⟨Z2189,Z5632,Z2189,Z2189⟩,⟨(R u57 Z2939 57),Z6428,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z620,(R (R Z4511 u63 63) u127 127),Z620,Z620⟩,⟨Z1640,Z5215,Z1640,Z1640⟩,⟨Z2285,Z5732,Z2285,Z2285⟩,⟨(R u126 Z3303 126),Z6718,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z794,(R (R (R Z4728 u63 63) u120 120) u127 127),Z794,Z794⟩,⟨Z1815,(R (R Z5306 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u104 Z2500 104),(R Z5821 u109 109),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3574,Z6985,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3830,Z7576,(R (R Z189 u66 66) u76 76)⟩,⟨Z1129,(R (R Z4876 u76 76) u109 109),Z1129,Z1129⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5524 u109 109),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z2716 u84 84),Z6172,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4249 u63 63) u127 127),(R (R Z7752 u28 28) u92 92),(R u71 Z366 71)⟩,⟨Z1459,Z4989,Z1459,Z1459⟩,⟨Z2224,(R Z5659 u117 117),Z2224,Z2224⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6493 u28 28) u92 92),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z667,(R (R Z4587 u63 63) u127 127),Z667,Z667⟩,⟨(R u65 Z1695 65),(R Z5239 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2354 62),(R (R Z5752 u63 63) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3353,Z6784,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4748 u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1844 u40 40),(R (R Z5430 u63 63) u127 127),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2584 u18 18),(R (R Z5846 u63 63) u127 127),(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3632,Z7185,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z265,Z3875,Z7604,Z265⟩,⟨(R u71 Z1169 71),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z5569 u120 120),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u62 Z2780 62),Z6244,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4356 u117 117),Z7804,(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1521 u26 26),Z5015,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2243,(R Z5689 u117 117),Z2243,Z2243⟩,⟨(R Z3092 u64 64),(R (R Z6544 u28 28) u92 92),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4636 u109 109) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,Z5262,Z1739,Z1739⟩,⟨Z2402,(R Z5776 u120 120),Z2402,Z2402⟩,⟨Z3424,(R (R Z6844 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R Z966 u84 84),(R Z4803 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1862 104),(R (R Z5463 u63 63) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2635,(R (R Z5863 u117 117) u120 120),Z2635,Z2635⟩,⟨Z3677,Z7261,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R (R Z7358 u28 28) u92 92),(R u65 Z26 65)⟩,⟨Z1051,(R (R Z4835 u76 76) u120 120),Z1051,Z1051⟩,⟨Z1931,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1931,Z1931⟩,⟨Z2666,Z5988,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z317 7),(R Z4032 u76 76),(R (R Z7690 u28 28) u92 92),(R u7 Z317 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4955,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2160 u10 10),Z5610,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6324,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z564,Z4424,Z564,Z564⟩,⟨(R Z1602 u127 127),(R (R Z5046 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2264,(R Z5713 u117 117),Z2264,Z2264⟩,⟨(R u62 Z3191 62),Z6632,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z764,Z4704,Z764,Z764⟩,⟨Z1789,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1789,Z1789⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z5803 u117 117),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3503,Z6925,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,Z7458,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1101 u18 18),(R (R Z4864 u76 76) u117 117),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1969,(R Z5506 u120 120),Z1969,Z1969⟩,⟨(R u20 Z2682 20),Z6056,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z334,(R (R Z4119 u63 63) u127 127),(R (R Z7738 u28 28) u92 92),Z334⟩,⟨Z1384,Z4977,Z1384,Z1384⟩,⟨Z2200,(R (R Z5637 u63 63) u127 127),Z2200,Z2200⟩,⟨(R u57 Z2945 57),Z6448,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z628,Z4528,Z628,Z628⟩,⟨(R (R Z1654 u92 92) u94 94),(R (R Z5221 u63 63) u127 127),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R Z2292 u76 76),Z5738,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3318,Z6722,Z3318,Z3318⟩⟩,⟨⟨Z804,(R Z4734 u76 76),Z804,Z804⟩,⟨Z1820,(R Z5310 u120 120),Z1820,Z1820⟩,⟨(R u57 Z2512 57),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3603,(R (R Z6993 u28 28) u92 92),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z194,Z3854,(R (R Z7588 u28 28) u92 92),Z194⟩,⟨(R u7 Z1139 7),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R (R Z5531 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2723,Z6192,Z2723,Z2723⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4316,(R (R Z7757 u28 28) u92 92),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1472,(R Z4994 u109 109),Z1472,Z1472⟩,⟨Z2230,Z5665,Z2230,Z2230⟩,⟨(R u57 Z3022 57),Z6500,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 Z679 74),Z4602,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u65 Z1703 65),(R Z5244 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2362 62),(R Z5758 u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3373,Z6811,Z3373,Z3373⟩⟩,⟨⟨(R u82 Z897 82),(R Z4771 u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u104 Z1849 104),Z5436,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u82 Z2596 82),(R (R (R Z5851 u63 63) u120 120) u127 127),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3644,Z7218,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z270,Z3879,Z7627,Z270⟩,⟨(R u71 Z1175 71),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z5578 u120 120),Z2083,Z2083⟩,⟨(R u62 Z2787 62),(R (R Z6256 u28 28) u92 92),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z499,(R (R Z4366 u63 63) u127 127),Z7828,Z499⟩,⟨Z1556,(R Z5021 u109 109),Z1556,Z1556⟩,⟨Z2247,(R Z5694 u117 117),Z2247,Z2247⟩,⟨Z3102,(R (R Z6556 u28 28) u92 92),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R (R Z5267 u63 63) u127 127),Z1744,Z1744⟩,⟨(R Z2425 u63 63),(R Z5780 u120 120),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3437,Z6849,Z3437,Z3437⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z4810 u76 76) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1871,Z5468,Z1871,Z1871⟩,⟨Z2644,(R (R Z5868 u63 63) u127 127),Z2644,Z2644⟩,⟨Z3710,Z7287,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R (R Z7413 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),(R Z4840 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1950 u40 40),(R Z5491 u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u20 Z2670 20),Z6000,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4047 u63 63) u76 76) u127 127),(R (R Z7696 u28 28) u92 92),(R u71 Z321 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z4960,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2164,Z5618,Z2164,Z2164⟩,⟨Z2885,Z6348,Z2885,Z2885⟩⟩,⟨⟨Z599,Z4464,Z599,Z599⟩,⟨Z1606,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1606,Z1606⟩,⟨Z2270,Z5720,Z2270,Z2270⟩,⟨(R u126 Z3195 126),Z6660,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z775,(R (R Z4712 u117 117) u120 120),Z775,Z775⟩,⟨Z1794,(R (R Z5297 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2487,(R (R Z5810 u63 63) u127 127),Z2487,Z2487⟩,⟨Z3515,Z6960,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,Z7483,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z1108 82),(R (R Z4868 u76 76) u109 109),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u7 Z1992 7),Z5510,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u20 Z2686 20),Z6068,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z339 7),Z4204,(R (R Z7742 u28 28) u92 92),(R u7 Z339 7)⟩,⟨(R (R Z1388 u89 89) u92 92),Z4981,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2208,(R (R Z5646 u63 63) u127 127),Z2208,Z2208⟩,⟨(R u121 Z2955 121),Z6460,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z649 u109 109),Z4554,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1659,Z5230,Z1659,Z1659⟩,⟨Z2308,(R (R Z5742 u63 63) u127 127),Z2308,Z2308⟩,⟨Z3322,(R (R Z6754 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z808,(R Z4740 u76 76),Z808,Z808⟩,⟨Z1827,Z5419,Z1827,Z1827⟩,⟨(R u121 Z2541 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R (R Z6999 u28 28) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,(R (R Z7593 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z4887 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2058 104),(R Z5548 u120 120),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2735,Z6204,Z2735,Z2735⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4332,(R (R Z7765 u28 28) u92 92),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1497 u94 94),(R (R Z5001 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2235,Z5673,Z2235,Z2235⟩,⟨(R u121 Z3046 121),Z6512,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z689 74),(R Z4610 u120 120),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1723,Z5249,Z1723,Z1723⟩,⟨(R u62 Z2368 62),(R (R Z5764 u109 109) u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3380,Z6822,Z3380,Z3380⟩⟩,⟨⟨Z917,(R (R Z4776 u76 76) u109 109),Z917,Z917⟩,⟨Z1854,Z5447,Z1854,Z1854⟩,⟨(R u82 Z2605 82),Z5855,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3651,(R (R Z7248 u28 28) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z289,(R Z3983 u76 76),Z7634,Z289⟩,⟨(R u20 Z1187 20),Z4925,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2093 57),(R (R (R Z5585 u63 63) u120 120) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z2815 126),Z6272,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z518,Z4380,Z7851,Z518⟩,⟨Z1574,(R (R Z5028 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2251,(R Z5699 u120 120),Z2251,Z2251⟩,⟨(R Z3118 u122 122),(R (R Z6568 u28 28) u92 92),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z733 71),Z4668,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1752,Z5275,Z1752,Z1752⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3445,Z6865,Z3445,Z3445⟩⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R Z4816 u76 76),(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z1888,(R (R Z5472 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2649,(R (R (R Z5872 u63 63) u120 120) u127 127),Z2649,Z2649⟩,⟨Z3716,(R (R Z7322 u28 28) u92 92),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41858 ok41858)
