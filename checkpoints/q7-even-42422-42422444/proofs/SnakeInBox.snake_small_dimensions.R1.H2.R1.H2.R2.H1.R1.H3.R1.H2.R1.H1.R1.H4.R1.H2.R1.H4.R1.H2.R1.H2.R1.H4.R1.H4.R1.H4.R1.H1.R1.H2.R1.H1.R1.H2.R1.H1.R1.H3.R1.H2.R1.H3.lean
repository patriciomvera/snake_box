import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s19490 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008900880973873196) (lf 155653) (lf 155653)) (node (lf 3959840787) (lf 9371981933915436531796) (lf 3959840787) (lf 3959840787)) (node (lf 13208400242012120989734) (lf 882786895388688404) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 589835)) (node (node (lf 9961593105863934033926) (lf 1116991671688183860) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 97926090784102505085681668) (lf 1130517864806744072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 202317723713616) (lf 139650057355316)) (node (node (lf 12013838499) (lf 1080989262411497526) (lf 12013838499) (lf 12013838499)) (node (lf 1062963875027697804) (lf 1130514568285077542) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 210015244632158) (lf 139652204838996)) (node (node (lf 97318121808009) (lf 1053958868151468104) (lf 97318121808009) (lf 97318121808009)) (node (lf 123709622509781) (lf 6494001586253917896712) (lf 123709622509781) (lf 123709622509781)) (lf 3547567) (lf 7822338307344378200092))) (node (node (node (lf 2483101701) (lf 963864884297777196) (lf 2483101701) (lf 2483101701)) (node (lf 7986405399) (lf 9372026971011221946454) (lf 7986405399) (lf 7986405399)) (node (lf 16712081637) (lf 909834881834975254) (lf 16712081637) (lf 16712081637)) (lf 131951865233436)) (node (node (lf 1220629) (lf 1035933474257109046) (lf 1220629) (lf 1220629)) (node (lf 56630687883331) (lf 137998641610772) (lf 56630687883331) (lf 56630687883331)) (lf 2056437) (lf 12482838586)) (node (node (lf 99517145063587) (lf 8855392020763685584954) (lf 99517145063587) (lf 99517145063587)) (node (lf 62128917192781) (lf 1130534361642156102) (lf 62128917192781) (lf 62128917192781)) (lf 3195149) (lf 125359358771296)) (node (node (lf 1053944578930204834) (lf 1117015860944044104) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 794709) (lf 882780300064096264) (lf 794709) (lf 794709)) (lf 3342673) (lf 1035913683048022044))) (node (node (node (lf 188423) (lf 954862082686631988) (lf 188423) (lf 188423)) (node (lf 172627285393434) (lf 1144042956669141082) (lf 172627285393434) (lf 172627285393434)) (node (lf 9224444023324234498250) (lf 7231871364596804927524) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 128654135607336)) (node (node (lf 1252047976952643590) (lf 1117004865827602486) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 44535120437257) (lf 138002668584982) (lf 44535120437257) (lf 44535120437257)) (lf 2007253) (lf 125357211287616)) (node (node (lf 8412526040113556504708) (lf 918839883140268096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295916691) (lf 666607513789169672) (lf 14295916691) (lf 14295916691)) (lf 3277083) (lf 139654620758136)) (node (node (lf 130304007577741) (lf 8412724216084984234060) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101264080) (lf 7453151215494289850380) (lf 15101264080) (lf 15101264080)) (lf 3359083) (lf 7822230227550390878248))) (node (node (node (lf 221195) (lf 954862083089530932) (lf 221195) (lf 221195)) (node (lf 5033746499) (lf 9150666050922397696102) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929895) (lf 7969930282029413957674) (lf 62129856929895) (lf 62129856929895)) (lf 136350985551916)) (node (node (lf 1286284) (lf 1144031961552699446) (lf 1286284) (lf 1286284)) (node (lf 44535388921925) (lf 138000520839200) (lf 44535388921925) (lf 44535388921925)) (lf 17114783975) (lf 17046683720)) (node (node (lf 26940786663461) (lf 1144019866924826688) (lf 26940786663461) (lf 26940786663461)) (node (lf 103367511432038389123694614) (lf 738665108095631368) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3178801) (lf 1008892084880850972)) (node (node (lf 62126769446957) (lf 1035944469373599828) (lf 62126769446957) (lf 62126769446957)) (node (lf 1876069) (lf 891789696731185164) (lf 1876069) (lf 1876069)) (lf 3375481) (lf 954855486019764264)))) (node (node (node (node (lf 548883) (lf 837764094731173932) (lf 548883) (lf 548883)) (node (lf 12550824099) (lf 9150666041026793046100) (lf 12550824099) (lf 12550824099)) (node (lf 16040911047) (lf 882786895388737556) (lf 16040911047) (lf 16040911047)) (lf 94568469331996)) (node (node (lf 2214731785) (lf 8634085131775761973300) (lf 2214731785) (lf 2214731785)) (node (lf 125908377182403) (lf 1103463281961631756) (lf 125908377182403) (lf 125908377182403)) (lf 16175194349) (lf 13690830902)) (node (node (lf 15235080355) (lf 1144040757645852726) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 1130511270018580522) (lf 5436465223) (lf 5436465223)) (lf 3219847) (lf 126458199326806)) (node (node (lf 792726454291169416) (lf 1008923970718318664) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123159866687700) (lf 7674593206973476683784) (lf 123159866687700) (lf 123159866687700)) (lf 3162439) (lf 8486421093999130017820))) (node (node (node (lf 4630618117) (lf 1026915279752085548) (lf 4630618117) (lf 4630618117)) (node (lf 4362526761) (lf 1080987063388209242) (lf 4362526761) (lf 4362526761)) (node (lf 136355549855972) (lf 114355518177302) (lf 136355549855972) (lf 136355549855972)) (lf 98967321215016)) (node (node (lf 99516339626131) (lf 123151745351734) (lf 99516339626131) (lf 99516339626131)) (node (lf 14362927298) (lf 1130514567077117972) (lf 14362927298) (lf 14362927298)) (lf 2023651) (lf 12482986042)) (node (node (lf 99517413531813) (lf 1035930175722438714) (lf 99517413531813) (lf 99517413531813)) (node (lf 101553901283135817486237712) (lf 138004682096734) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3211535) (lf 136354475212896)) (node (node (lf 26941055131661) (lf 8265096220299510841420) (lf 26941055131661) (lf 26941055131661)) (node (lf 696349) (lf 7674755336560062316552) (lf 696349) (lf 696349)) (lf 3318163) (lf 1144000075715526684))) (node (node (node (lf 40134926016521) (lf 837768492777685044) (lf 40134926016521) (lf 40134926016521)) (node (lf 137451504287914) (lf 9150612004428334268512) (lf 137451504287914) (lf 137451504287914)) (node (lf 16175177963) (lf 7231916400593078714404) (lf 16175177963) (lf 16175177963)) (lf 98967589650476)) (node (node (lf 50031738724379) (lf 1008922871206674486) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663051) (lf 137999715434522) (lf 1663051) (lf 1663051)) (lf 8121147495) (lf 136352327729216)) (node (node (lf 56628540203047) (lf 8412670166292385923136) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311307530437) (lf 74768938352648) (lf 119311307530437) (lf 119311307530437)) (lf 3244321) (lf 774704901438930972)) (node (node (lf 1062946280693907596) (lf 9150593979034708475980) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6913040483) (lf 76967961608204) (lf 6913040483) (lf 6913040483)) (lf 3285391) (lf 918826688061030440))) (node (node (node (lf 42334217805837) (lf 8855392017465150701620) (lf 42334217805837) (lf 42334217805837)) (node (lf 15235326147) (lf 9372063014101892137072) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574823) (lf 936845485825196080) (lf 69826572574823) (lf 69826572574823)) (lf 105565196386356)) (node (node (lf 1297071879269613584) (lf 128649974726710) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 44535388872717) (lf 16845094944) (lf 44535388872717) (lf 44535388872717)) (lf 206716307161176) (lf 123158993305676)) (node (node (lf 26940786663433) (lf 9371954901322555981888) (lf 26940786663433) (lf 26940786663433)) (node (lf 135254360342726) (lf 936823494652723208) (lf 135254360342726) (lf 135254360342726)) (lf 3424565) (lf 1080949679992520732)) (node (node (lf 106114751766697) (lf 1144030862041104468) (lf 106114751766697) (lf 106114751766697)) (node (lf 1603336999258325028) (lf 7231862344203410636812) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473785) (lf 1080956277062582312)))) (node (node (node (node (lf 1335429) (lf 954857684640268332) (lf 1335429) (lf 1335429)) (node (lf 1387137825643986964) (lf 1035945568885227606) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 131407143297191) (lf 7674737328758622568468) (lf 131407143297191) (lf 131407143297191)) (lf 10469572636)) (node (node (lf 5436088337) (lf 864793387331960886) (lf 5436088337) (lf 5436088337)) (node (lf 125908377182341) (lf 137998104789004) (lf 125908377182341) (lf 125908377182341)) (lf 16175177937) (lf 15033172022)) (node (node (lf 55528357404707) (lf 1144050653250650166) (lf 55528357404707) (lf 55528357404707)) (node (lf 7449731147) (lf 1130534359763107882) (lf 7449731147) (lf 7449731147)) (lf 3326211) (lf 139652339056726)) (node (node (lf 58827831894059) (lf 125351037190216) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376087627) (lf 7231916385199915925512) (lf 6376087627) (lf 6376087627)) (lf 3408201) (lf 9371864809538799108124))) (node (node (node (lf 13221568645) (lf 1144008871808548908) (lf 13221568645) (lf 13221568645)) (node (lf 8120705077) (lf 1053967664244621402) (lf 8120705077) (lf 8120705077)) (node (lf 136355549839528) (lf 114354578259994) (lf 136355549839528) (lf 136355549839528)) (lf 11274879016)) (node (node (lf 117110136348821) (lf 136347495497782) (lf 117110136348821) (lf 117110136348821)) (node (lf 126458200121538) (lf 16844587030) (lf 126458200121538) (lf 126458200121538)) (lf 2056403) (lf 131953878499386)) (node (node (lf 125905424130181) (lf 8855446063959214129210) (lf 125905424130181) (lf 125905424130181)) (node (lf 16107839692) (lf 630578716770140168) (lf 16107839692) (lf 16107839692)) (lf 3195157) (lf 131956697071716)) (node (node (lf 1351106279510409228) (lf 8265105227498765598796) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 69825498701911) (lf 666609712409772044) (lf 69825498701911) (lf 69825498701911)) (lf 3424613) (lf 9371954881531346681884))) (node (node (node (lf 9740205152083120300038) (lf 98962086887476) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 2089147) (lf 9371981940512506298464) (lf 2089147) (lf 2089147)) (node (lf 16175177957) (lf 7969930278730879074340) (lf 16175177957) (lf 16175177957)) (lf 116559775957036)) (node (node (lf 1286173) (lf 1117009263874179126) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 138001863180314) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8523800663) (lf 14362001480)) (node (node (lf 88859811120685952352403462) (lf 9150539929242110165056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1098997070630109332) (lf 792708304429301768) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3162407) (lf 9371720694350722990108)) (node (node (lf 3288719399) (lf 9150621000632472748108) (lf 3288719399) (lf 3288719399)) (node (lf 15772459235) (lf 936825693675896844) (lf 15772459235) (lf 15772459235)) (lf 3457393) (lf 1026913080728535080))) (node (node (node (lf 112711552835717) (lf 8412679166894570913844) (lf 112711552835717) (lf 112711552835717)) (node (lf 8338874188302428700867) (lf 137997836353544) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140203773485287) (lf 7969930296323065118788) (lf 140203773485287) (lf 140203773485287)) (lf 117659824472116)) (node (node (lf 1297089473536073744) (lf 1026943867054456886) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 112713566560397) (lf 1130500274499485732) (lf 112713566560397) (lf 112713566560397)) (lf 2056427) (lf 117661971955796)) (node (node (lf 2751766537) (lf 954875276826345544) (lf 2751766537) (lf 2751766537)) (node (lf 66526426882133) (lf 7231862342004387381256) (lf 66526426882133) (lf 66526426882133)) (lf 3227961) (lf 9371783744745506291740)) (node (node (lf 131953275011240) (lf 8855446078252865290324) (lf 131953275011240) (lf 131953275011240)) (node (lf 15906676901) (lf 7231889365801174908940) (lf 15906676901) (lf 15906676901)) (lf 3359103) (lf 810742496966901804)))) (node (node (node (node (lf 1597603) (lf 8265096202707324796972) (lf 1597603) (lf 1597603)) (node (lf 1098977826827436180) (lf 8486511197877514797142) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15504023721) (lf 93461307146262) (lf 15504023721) (lf 15504023721)) (lf 10469720092)) (node (node (lf 1812127763) (lf 963875879145439286) (lf 1812127763) (lf 1812127763)) (node (lf 1026937276495052932) (lf 1130512367516958732) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 974947) (lf 16107044918)) (node (node (lf 55528894308389) (lf 102260621770810) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712209) (lf 1130534361507938372) (lf 1712209) (lf 1712209)) (lf 3260681) (lf 15704342618)) (node (node (lf 129205167022243) (lf 136347495645256) (lf 129205167022243) (lf 129205167022243)) (node (lf 794715) (lf 7305793433487435923464) (lf 794715) (lf 794715)) (lf 3195211) (lf 9150539909450900865052))) (node (node (node (lf 11074183301) (lf 9371981911925203976236) (lf 11074183301) (lf 11074183301)) (node (lf 11511308769138041061416) (lf 1053968763756265562) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1630361895557480490) (lf 891820483057057824) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 11275026472)) (node (node (lf 954862087519248530) (lf 1008918473160097846) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 48933703852103) (lf 138000520839190) (lf 48933703852103) (lf 48933703852103)) (lf 1728691) (lf 116561118134336)) (node (node (lf 6641602578041397330052) (lf 9372062984415078187066) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107619411) (lf 7305541231908302716936) (lf 6107619411) (lf 6107619411)) (lf 3277079) (lf 139653412798566)) (node (node (lf 95119232770189) (lf 1053954470105006156) (lf 95119232770189) (lf 95119232770189)) (node (lf 12913288357932668993614) (lf 6272559594774731063308) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3359079) (lf 9372062967922403770396))) (node (node (node (lf 11275411588) (lf 7822338320538517733428) (lf 11275411588) (lf 11275411588)) (node (lf 1581232) (lf 9150666047623862812768) (lf 1581232) (lf 1581232)) (node (lf 15906676909) (lf 7305793449980110340134) (lf 15906676909) (lf 15906676909)) (lf 125355869110316)) (node (node (lf 15944730714125) (lf 1026938369496236086) (lf 15944730714125) (lf 15944730714125)) (node (lf 15705145547) (lf 16845094938) (lf 15705145547) (lf 15705145547)) (lf 7986667575) (lf 15435874376)) (node (node (lf 126455112851618) (lf 1008911876090445888) (lf 126455112851618) (lf 126455112851618)) (node (lf 1761367) (lf 74768938385416) (lf 1761367) (lf 1761367)) (lf 3195179) (lf 864776894657511452)) (node (node (lf 7449468967) (lf 963886874530332756) (lf 7449468967) (lf 7449468967)) (node (lf 15504007363) (lf 891789696731136012) (lf 15504007363) (lf 15504007363)) (lf 3391859) (lf 92365017120808))) (node (node (node (lf 112161729912964) (lf 1026919677798596660) (lf 112161729912964) (lf 112161729912964)) (node (lf 55530505183301) (lf 1130500272620437512) (lf 55530505183301) (lf 55530505183301)) (node (lf 139654084813030) (lf 7969930299621600002122) (lf 139654084813030) (lf 139654084813030)) (lf 126455917625396)) (node (node (lf 2885984291) (lf 1117015860944044086) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323533) (lf 137999715909668) (lf 130306155323533) (lf 130306155323533)) (lf 2089087) (lf 126458065109076)) (node (node (lf 11342766245) (lf 963886874261880904) (lf 11342766245) (lf 11342766245)) (node (lf 53332287332425) (lf 7969732104954111623176) (lf 53332287332425) (lf 53332287332425)) (lf 3440955) (lf 8265006121918684200988)) (node (node (lf 1466419) (lf 9150611997831264501844) (lf 1466419) (lf 1466419)) (node (lf 61029808136231) (lf 81365605466132) (lf 61029808136231) (lf 61029808136231)) (lf 3473791) (lf 94562832269356))))) (node (node (node (node (node (lf 286725) (lf 1026915279751790636) (lf 286725) (lf 286725)) (node (lf 12550840499) (lf 8855491114249139077204) (lf 12550840499) (lf 12550840499)) (node (lf 16040911075) (lf 891794094777647124) (lf 16040911075) (lf 16040911075)) (lf 94564040146951)) (node (node (lf 1140957193) (lf 1144013269855060020) (lf 1140957193) (lf 1140957193)) (node (lf 97926681115943859833552900) (lf 1130522262853320712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 202317723713584) (lf 12482723894)) (node (node (lf 15235063971) (lf 1144039658134208566) (lf 15235063971) (lf 15235063971)) (node (lf 1062962225558880396) (lf 137999850127398) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140204511772910) (lf 14362034262)) (node (node (lf 11879653541) (lf 1080980466318344264) (lf 11879653541) (lf 11879653541)) (node (lf 136903762043093) (lf 7231871349203642138632) (lf 136903762043093) (lf 136903762043093)) (lf 3178821) (lf 7896125283639350624284))) (node (node (node (lf 4630585349) (lf 8265105209906579554348) (lf 4630585349) (lf 4630585349)) (node (lf 4362526773) (lf 1026943867054456922) (lf 4362526773) (lf 4362526773)) (node (lf 16175112361) (lf 936856480001851414) (lf 16175112361) (lf 16175112361)) (lf 136349911810076)) (node (node (lf 46732801187861) (lf 1080969471201902646) (lf 46732801187861) (lf 46732801187861)) (node (lf 98530627489893313900199942) (lf 137998641659924) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2007251) (lf 112162668904506)) (node (node (lf 125905424130211) (lf 9150539925943575281722) (lf 125905424130211) (lf 125905424130211)) (node (lf 62128917192777) (lf 138002266046538) (lf 62128917192777) (lf 62128917192777)) (lf 3244301) (lf 126458870415456)) (node (node (lf 128655344099490) (lf 1144037459110920264) (lf 128655344099490) (lf 128655344099490)) (node (lf 794701) (lf 7674737322161552801800) (lf 794701) (lf 794701)) (lf 3424599) (lf 1053928081825939484))) (node (node (node (lf 319495) (lf 98962086740020) (lf 319495) (lf 319495)) (node (lf 172627285327898) (lf 1144046255204073562) (lf 172627285327898) (lf 172627285327898)) (node (lf 9224444023324234498218) (lf 7674593222366639472676) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 131952670539816)) (node (node (lf 1252047979033059334) (lf 1144026463994478646) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 48933166948361) (lf 16845094934) (lf 48933166948361) (lf 48933166948361)) (lf 2007221) (lf 126456722931776)) (node (node (lf 8412526040113757855876) (lf 8265060184905422045248) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14430134467) (lf 7453151213295266594824) (lf 14430134467) (lf 14430134467)) (lf 3326235) (lf 756690502929416220)) (node (node (lf 130303739076749) (lf 8486511192379956658252) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843416) (lf 7674512144379207122956) (lf 1843416) (lf 1843416)) (lf 3391851) (lf 810740297943646248))) (node (node (node (lf 352267) (lf 8265096207105371308084) (lf 352267) (lf 352267)) (node (lf 13356277955) (lf 9372063008604333998182) (lf 13356277955) (lf 13356277955)) (node (lf 69826572574827) (lf 7305793455477668479024) (lf 69826572574827) (lf 69826572574827)) (lf 139649520484396)) (node (node (lf 10537304204) (lf 123151745499190) (lf 10537304204) (lf 10537304204)) (node (lf 44535388921869) (lf 138001997414432) (lf 44535388921869) (lf 44535388921869)) (lf 17114783959) (lf 116561923440716)) (node (node (lf 2751782949) (lf 8412724209487914467392) (lf 2751782949) (lf 2751782949)) (node (lf 119311441748167) (lf 747672307484590088) (lf 119311441748167) (lf 119311441748167)) (lf 3244337) (lf 1026906483658768412)) (node (node (lf 62126769446953) (lf 1053958868151517268) (lf 62126769446953) (lf 62126769446953)) (node (lf 195719848542276) (lf 936825693675978764) (lf 195719848542276) (lf 195719848542276)) (lf 3408249) (lf 8265096200508301541416)))) (node (node (node (node (lf 548899) (lf 9371783753541599313964) (lf 548899) (lf 548899)) (node (lf 12550824083) (lf 9372026969911710318676) (lf 12550824083) (lf 12550824083)) (node (lf 16040911015) (lf 891794094777696276) (lf 16040911015) (lf 16040911015)) (lf 98966515908636)) (node (node (lf 3288473609) (lf 8855446060660679245876) (lf 3288473609) (lf 3288473609)) (node (lf 125908377247941) (lf 1130484879725854732) (lf 125908377247941) (lf 125908377247941)) (lf 132507192107217) (lf 14227767350)) (node (node (lf 12013887651) (lf 1080992560946430006) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 1130512369530224682) (lf 6376005711) (lf 6376005711)) (lf 3252619) (lf 128657222615126)) (node (node (lf 32438747504683) (lf 1117010363385823304) (lf 32438747504683) (lf 32438747504683)) (node (lf 136354006221012) (lf 747672311242735624) (lf 136354006221012) (lf 136354006221012)) (lf 3227975) (lf 8633995046589074866204))) (node (node (node (lf 9463472261) (lf 1035922479141044268) (lf 9463472261) (lf 9463472261)) (node (lf 8120705079) (lf 1117015860944044122) (lf 8120705079) (lf 8120705079)) (node (lf 131956832239784) (lf 90162369658906) (lf 131956832239784) (lf 131956832239784)) (lf 11274731560)) (node (node (lf 117110136283283) (lf 126450682888246) (lf 117110136283283) (lf 117110136283283)) (node (lf 15436669122) (lf 137998642167828) (lf 15436669122) (lf 15436669122)) (lf 2023635) (lf 123157785346106)) (node (node (lf 125905692598437) (lf 1053944574500356154) (lf 125905692598437) (lf 125905692598437)) (node (lf 101553901350691461298454544) (lf 5460866824533992112136) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3244303) (lf 139653010145376)) (node (node (lf 24741897609229) (lf 8412670172889455689804) (lf 24741897609229) (lf 24741897609229)) (node (lf 630813) (lf 7969930263337716285448) (lf 630813) (lf 630813)) (lf 3514795) (lf 8634085118581622439964))) (node (node (node (lf 9740061023700435124228) (lf 864790090541957172) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1581243) (lf 9371972933313251541088) (lf 1581243) (lf 1581243)) (node (lf 15906726117) (lf 7305703376888051138596) (lf 15906726117) (lf 15906726117)) (lf 11543167020)) (node (node (lf 50031738707987) (lf 1026937269984591926) (lf 50031738707987) (lf 50031738707987)) (node (lf 58829979623499) (lf 137999849668634) (lf 58829979623499) (lf 58829979623499)) (lf 8121147479) (lf 139650862661696)) (node (node (lf 88858040197222780681601030) (lf 8486457142587358347328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311307530389) (lf 738665108095549448) (lf 119311307530389) (lf 119311307530389)) (lf 3293473) (lf 7895981168451274506268)) (node (node (lf 1062944631225090188) (lf 9371954907919625748556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7181475939) (lf 738667307118805004) (lf 7181475939) (lf 7181475939)) (lf 3375473) (lf 954855485616865320))) (node (node (node (lf 80999653353768227677749252) (lf 9150539922645040398388) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 13624729795) (lf 1130480481410842632) (lf 13624729795) (lf 13624729795)) (node (lf 69826438324327) (lf 7674737355146901635140) (lf 69826438324327) (lf 69826438324327)) (lf 12080185396)) (node (node (lf 1297089471455658000) (lf 131948912263222) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 114912724082885) (lf 138004682096672) (lf 114912724082885) (lf 114912724082885)) (lf 16712130777) (lf 128656551526476)) (node (node (lf 2751782921) (lf 8634103152771341254720) (lf 2751782921) (lf 2751782921)) (node (lf 1777753) (lf 6125057697579801018376) (lf 1777753) (lf 1777753)) (lf 3473717) (lf 837755298638151708)) (node (node (lf 132503030833321) (lf 8412724220483030745172) (lf 132503030833321) (lf 132503030833321)) (node (lf 195719848296484) (lf 7231871351402665394188) (lf 195719848296484) (lf 195719848296484)) (lf 3187075) (lf 1144006672785293352)))) (node (node (node (node (lf 1597573) (lf 94564040376364) (lf 1597573) (lf 1597573)) (node (lf 99517816152213) (lf 1053959967663145046) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076870067985174806694) (lf 891794096388620308) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 112160655638556)) (node (node (lf 5436219409) (lf 1144016568389681206) (lf 5436219409) (lf 5436219409)) (node (lf 1026937276964839618) (lf 1130493675819008012) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16175177905) (lf 15301640246)) (node (node (lf 55528894275619) (lf 7822284280641524072506) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989319) (lf 1130512369932877872) (lf 6375989319) (lf 6375989319)) (lf 3482023) (lf 15033172058)) (node (node (lf 90067113590792198824411146) (lf 126450683035720) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107521051) (lf 7305703361494888349704) (lf 6107521051) (lf 6107521051)) (lf 3424585) (lf 954848888949997596))) (node (node (node (lf 10000375941) (lf 8486511174787770613804) (lf 10000375941) (lf 10000375941)) (node (lf 8120606761) (lf 1080989262411497562) (lf 8120606761) (lf 8120606761)) (node (lf 61030076604459) (lf 747687700647411738) (lf 61030076604459) (lf 61030076604459)) (lf 112161460944936)) (node (node (lf 117110136283269) (lf 139646433034294) (lf 117110136283269) (lf 117110136283269)) (node (lf 44535120453701) (lf 137999715434518) (lf 44535120453701) (lf 44535120453701)) (lf 2056371) (lf 136351925076026)) (node (node (lf 99517413499013) (lf 9371954898024021098554) (lf 99517413499013) (lf 99517413499013)) (node (lf 16107962577) (lf 6051162634893771505672) (lf 16107962577) (lf 16107962577)) (lf 3227925) (lf 136354743648356)) (node (node (lf 97318390292645) (lf 1008918473160212556) (lf 97318390292645) (lf 97318390292645)) (node (lf 69825364451415) (lf 666609712812425228) (lf 69825364451415) (lf 69825364451415)) (lf 3457381) (lf 9150620974244193681436))) (node (node (node (lf 11275411588) (lf 1008905279020531764) (lf 11275411588) (lf 11275411588)) (node (lf 17047224506) (lf 8855491120846208843872) (lf 17047224506) (lf 17047224506)) (node (lf 16175177933) (lf 7231916401692590342182) (lf 16175177933) (lf 16175177933)) (lf 117659287601196)) (node (node (lf 18143888236565) (lf 1144030862041055286) (lf 18143888236565) (lf 18143888236565)) (node (lf 129206375243971) (lf 138001997414426) (lf 129206375243971) (lf 129206375243971)) (lf 8523800631) (lf 737352)) (node (node (lf 127004935774371) (lf 9371900858127027437632) (lf 127004935774371) (lf 127004935774371)) (node (lf 9002984002601856041108) (lf 882780298318888968) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227943) (lf 7527082315773431414812)) (node (node (lf 7449485359) (lf 9150639015030982262860) (lf 7449485359) (lf 7449485359)) (node (lf 15369789635) (lf 76972122357772) (lf 15369789635) (lf 15369789635)) (lf 3482023) (lf 1035920280117493800))) (node (node (node (lf 112711552966797) (lf 8855401024664405458996) (lf 112711552966797) (lf 112711552966797)) (node (lf 1613893) (lf 1130493675550572552) (lf 1613893) (lf 1613893)) (node (lf 1144046262788374758) (lf 936856480941473860) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 12080332852)) (node (node (lf 10625756967207516209168) (lf 1035951066443415606) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 130305886871693) (lf 1130511269615927332) (lf 130305886871693) (lf 130305886871693)) (lf 2056379) (lf 14227816532)) (node (node (lf 3288670217) (lf 112156226453576) (lf 3288670217) (lf 3288670217)) (node (lf 53332287348809) (lf 7305649318299359805448) (lf 53332287348809) (lf 53332287348809)) (lf 3277113) (lf 7527136358968959959068)) (node (node (lf 131954281685164) (lf 9150593983432754987092) (lf 131954281685164) (lf 131954281685164)) (node (lf 15369543845) (lf 7674611223571009454092) (lf 15369543845) (lf 15369543845)) (lf 3383707) (lf 8264952087519248678956)))) (node (node (node (node (lf 106663500726404) (lf 8855392013067104190508) (lf 106663500726404) (lf 106663500726404)) (node (lf 134152566636692) (lf 8855446079352376918102) (lf 134152566636692) (lf 134152566636692)) (node (lf 16712081639) (lf 90162369658902) (lf 16712081639) (lf 16712081639)) (lf 123155772080156)) (node (node (lf 5570256915) (lf 105559156588598) (lf 5570256915) (lf 5570256915)) (node (lf 1026937276964839556) (lf 1130514566540247052) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 811091) (lf 16643981366)) (node (node (lf 55528894341157) (lf 9150503897146556252218) (lf 55528894341157) (lf 55528894341157)) (node (lf 62127843434569) (lf 1130514570432561222) (lf 62127843434569) (lf 62127843434569)) (lf 3293449) (lf 16107044954)) (node (node (lf 102266125508770) (lf 139646433181768) (lf 102266125508770) (lf 102266125508770)) (node (lf 745557) (lf 7453367386077380771848) (lf 745557) (lf 745557)) (lf 3260747) (lf 963856088204754972))) (node (node (node (lf 13221666949) (lf 9371999926323713490988) (lf 13221666949) (lf 13221666949)) (node (lf 1405189058732654632) (lf 1080990361923141722) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 131407546245323) (lf 936856480001851424) (lf 131407546245323) (lf 131407546245323)) (lf 123156577386536)) (node (node (lf 954862087049461892) (lf 1026932871938015286) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 44535120453641) (lf 138001863180310) (lf 44535120453641) (lf 44535120453641)) (lf 9224480056518695862450) (lf 117660629778496)) (node (node (lf 8412526040113757855906) (lf 954868679756546112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5839151123) (lf 7453115184498247565320) (lf 5839151123) (lf 5839151123)) (lf 3293463) (lf 136355146301546)) (node (node (lf 130303739125925) (lf 1080976068271882316) (lf 130303739125925) (lf 130303739125925)) (node (lf 1843297) (lf 6493920523659648335884) (lf 1843297) (lf 1843297)) (lf 3408231) (lf 774711498508697640))) (node (node (node (lf 1376393) (lf 918833286070501428) (lf 1376393) (lf 1376393)) (node (lf 1597507) (lf 9372026976508780085344) (lf 1597507) (lf 1597507)) (node (lf 15906480301) (lf 7674728331454972461094) (lf 15906480301) (lf 15906480301)) (lf 126455380754476)) (node (node (lf 18143888187405) (lf 1035945568885194806) (lf 18143888187405) (lf 18143888187405)) (node (lf 128656552321218) (lf 138004682096666) (lf 128656552321218) (lf 128656552321218)) (lf 17114800375) (lf 15704342600)) (node (node (lf 15436415143) (lf 1035933474257322048) (lf 15436415143) (lf 15436415143)) (node (lf 52232775720983) (lf 738665108095582216) (lf 52232775720983) (lf 52232775720983)) (lf 3375405) (lf 918820090991263772)) (node (node (lf 1450033) (lf 8265105231896812109908) (lf 1450033) (lf 1450033)) (node (lf 15504007331) (lf 738667307118886924) (lf 15504007331) (lf 15504007331)) (lf 3424627) (lf 1035920280117641256))) (node (node (node (lf 112161730035853) (lf 1035926877187555380) (lf 112161730035853) (lf 112161730035853)) (node (lf 55531042054213) (lf 1130511267736879112) (lf 55531042054213) (lf 55531042054213)) (node (lf 139654017663206) (lf 972891875030270032) (lf 139654017663206) (lf 139654017663206)) (lf 128654940913716)) (node (node (lf 2886000675) (lf 1144037459110920246) (lf 2886000675) (lf 2886000675)) (node (lf 130305886822541) (lf 1130534359360454692) (lf 130305886822541) (lf 130305886822541)) (lf 1720444884563640414) (lf 128657088397396)) (node (node (lf 97318121824393) (lf 116554273030216) (lf 97318121824393) (lf 97318121824393)) (node (lf 66526963769429) (lf 738665111987978248) (lf 66526963769429) (lf 66526963769429)) (lf 3473723) (lf 918820090991411228)) (node (node (lf 3691421747) (lf 9371972926716181774420) (lf 3691421747) (lf 3691421747)) (node (lf 13208400242012121219142) (lf 909808493555531796) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506559) (lf 954857684640120876))))) (node (node (node (node (node (lf 548869) (lf 1035922479140749356) (lf 548869) (lf 548869)) (node (lf 12148170915) (lf 9150639019429028773972) (lf 12148170915) (lf 12148170915)) (node (lf 15504007367) (lf 81370168901652) (lf 15504007367) (lf 15504007367)) (lf 139646433181703)) (node (node (lf 2214731789) (lf 8412724202890844700724) (lf 2214731789) (lf 2214731789)) (node (lf 117111747289283) (lf 137997836861448) (lf 117111747289283) (lf 117111747289283)) (lf 1657386792661942320) (lf 12885426230)) (node (node (lf 11476983971) (lf 1053968763756265526) (lf 11476983971) (lf 11476983971)) (node (lf 1062963875027648652) (lf 1130534359494672422) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3162371) (lf 123159664394326)) (node (node (lf 11342749833) (lf 1117009263874179144) (lf 11342749833) (lf 11342749833)) (node (lf 136904298930391) (lf 7305658325498614562824) (lf 136904298930391) (lf 136904298930391)) (lf 3293509) (lf 8265060165114212745244))) (node (node (node (lf 1409392645) (lf 8486466138791496826924) (lf 1409392645) (lf 1409392645)) (node (lf 3691421737) (lf 1035951066443415642) (lf 3691421737) (lf 3691421737)) (node (lf 16711983273) (lf 936857579513495574) (lf 16711983273) (lf 16711983273)) (lf 139648446742556)) (node (node (lf 10182981046450943836164) (lf 116553870278710) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 98531217785703672605851654) (lf 1130494775867523092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007219) (lf 116560715481146)) (node (node (lf 99517413499043) (lf 9371900854828492554298) (lf 99517413499043) (lf 99517413499043)) (node (lf 62128917192721) (lf 1130534361910591562) (lf 62128917192721) (lf 62128917192721)) (lf 3260685) (lf 128657893703776)) (node (node (lf 1417261) (lf 1117018059967332424) (lf 1417261) (lf 1417261)) (node (lf 794653) (lf 7969885227341442498568) (lf 794653) (lf 794653)) (lf 3490135) (lf 1080949679992815644))) (node (node (node (lf 581639) (lf 1008905279020384308) (lf 581639) (lf 581639)) (node (lf 1414162721943142426) (lf 8486529217773582450784) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224435015574619766954) (lf 747687704405524516) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 136350717116456)) (node (node (lf 32437539397651) (lf 963886874261880886) (lf 32437539397651) (lf 32437539397651)) (node (lf 48933703852041) (lf 138004682096662) (lf 48933703852041) (lf 48933703852041)) (lf 2023543) (lf 128655746220096)) (node (node (lf 56628003282983) (lf 954868680159297600) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430134419) (lf 666607517949919240) (lf 14430134419) (lf 14430134419)) (lf 3178785) (lf 756690505345335324)) (node (node (lf 792728653582860428) (lf 8634085144969901506636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1843408) (lf 666609716973174796) (lf 1843408) (lf 1843408)) (lf 3441003) (lf 8264952085320225423400))) (node (node (node (lf 614411) (lf 8412670159695316156468) (lf 614411) (lf 614411)) (node (lf 13624713411) (lf 9150666053121420951658) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929871) (lf 7674728336952530599984) (lf 62129856929871) (lf 62129856929871)) (lf 12080037940)) (node (node (lf 10537304204) (lf 125351037190198) (lf 10537304204) (lf 10537304204)) (node (lf 42336231399437) (lf 138002265882656) (lf 42336231399437) (lf 42336231399437)) (lf 16577781975) (lf 117661435084876)) (node (node (lf 22542605918217) (lf 8486511185782886891584) (lf 22542605918217) (lf 22542605918217)) (node (lf 135804250415303) (lf 882780298318970888) (lf 135804250415303) (lf 135804250415303)) (lf 3309873) (lf 1035913683047727132)) (node (node (lf 91880723694654925561987088) (lf 1080980466318393428) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 195719848542244) (lf 6125057699778824273932) (lf 195719848542244) (lf 195719848542244)) (lf 3424633) (lf 1008898681950912552)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822284272944942678060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 1008923970718351446) (lf 1482805) (lf 1482805)) (node (lf 16577781959) (lf 936830091722489876) (lf 16577781959) (lf 16577781959)) (lf 10469425180)) (node (node (lf 5435957257) (lf 9150593965840568942644) (lf 5435957257) (lf 5435957257)) (node (lf 117111747289221) (lf 137998104707084) (lf 117111747289221) (lf 117111747289221)) (lf 16175194289) (lf 14362001462)) (node (node (lf 15235113123) (lf 1144042956669141046) (lf 15235113123) (lf 15235113123)) (node (lf 5302214727) (lf 1130514568553513002) (lf 5302214727) (lf 5302214727)) (lf 3285391) (lf 131955757547606)) (node (node (lf 58827026571307) (lf 1144031961552699464) (lf 58827026571307) (lf 58827026571307)) (node (lf 136354476007638) (lf 8781397851398063046664) (lf 136354476007638) (lf 136354476007638)) (lf 3260743) (lf 8855355975473992138780))) (node (node (node (lf 10000343173) (lf 1053936877918961708) (lf 10000343173) (lf 10000343173)) (node (lf 8120623145) (lf 1144037459110920282) (lf 8120623145) (lf 8120623145)) (node (lf 136354878750888) (lf 107756703186970) (lf 136354878750888) (lf 136354878750888)) (lf 102265856147496)) (node (node (lf 99516339626117) (lf 128649974579254) (lf 99516339626117) (lf 99516339626117)) (node (lf 126458200121538) (lf 1130534358286712852) (lf 126458200121538) (lf 126458200121538)) (lf 2023603) (lf 125356808634426)) (node (node (lf 99517145063557) (lf 1080966172667232314) (lf 99517145063557) (lf 99517145063557)) (node (lf 132506252353741) (lf 630578716099051528) (lf 132506252353741) (lf 132506252353741)) (lf 3260687) (lf 126459138850916)) (node (node (lf 1351106279510458404) (lf 9150539935839179931724) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53332690034775) (lf 936823495592640520) (lf 53332690034775) (lf 53332690034775)) (lf 3375461) (lf 8855446047466539712540))) (node (node (node (lf 9740205138888510980100) (lf 8265006135112823734324) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 17114341563) (lf 8634112177562782056544) (lf 17114341563) (lf 17114341563)) (node (lf 15906726093) (lf 7674737337554715590692) (lf 15906726093) (lf 15906726093)) (lf 105564659515436)) (node (node (lf 10404224881745549475850) (lf 1035944469373550646) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 99739700883462732043010058) (lf 138000118136858) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121147447) (lf 13690830920)) (node (node (lf 88859811084653856798556166) (lf 8634031095177303195712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311307415701) (lf 747672307484508168) (lf 119311307415701) (lf 119311307415701)) (lf 3260709) (lf 774704903854850076)) (node (node (lf 1062946280693858444) (lf 8855464088253328293964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7181492323) (lf 882782497342144524) (lf 7181492323) (lf 7181492323)) (lf 3408241) (lf 92365016973352))) (node (node (node (lf 81000833945388945089052676) (lf 963869282344288308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 14161600707) (lf 137997836271624) (lf 14161600707) (lf 14161600707)) (node (lf 69826438324271) (lf 7969885260326791331908) (lf 69826438324271) (lf 69826438324271)) (lf 112162266251316)) (node (node (lf 1297089473536073756) (lf 136347495645238) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 130306155323595) (lf 1130494776941264932) (lf 130306155323595) (lf 130306155323595)) (lf 136905708437720) (lf 131955086458956)) (node (node (lf 3288670245) (lf 9371972915721065496640) (lf 3288670245) (lf 3288670245)) (node (lf 53332287348821) (lf 6272631650169745866760) (lf 53332287348821) (lf 53332287348821)) (lf 3522869) (lf 8855274910680699322396)) (node (node (lf 132504104607917) (lf 8486511196778003169364) (lf 132504104607917) (lf 132504104607917)) (node (lf 15369789605) (lf 7674593209172499939340) (lf 15369789605) (lf 15369789605)) (lf 3219847) (lf 8486529186987256873000)))) (node (node (node (node (lf 1335443) (lf 9150503889449974857772) (lf 1335443) (lf 1335443)) (node (lf 134152566751396) (lf 1080981565830021206) (lf 134152566751396) (lf 134152566751396)) (node (lf 16175128805) (lf 7674755343157132083220) (lf 16175128805) (lf 16175128805)) (lf 116558702215196)) (node (node (lf 1543675923) (lf 918839882200645686) (lf 1543675923) (lf 1543675923)) (node (lf 954875284410613892) (lf 1130494775330652172) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507057660081) (lf 15435874358)) (node (node (lf 29140078370853) (lf 8265006138411358617658) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731143) (lf 1130514568956166192) (lf 7449731143) (lf 7449731143)) (lf 3178761) (lf 15301640282)) (node (node (lf 90068884532267570048622602) (lf 128649974726728) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 52232909905947) (lf 7674638242969750470664) (lf 52232909905947) (lf 52232909905947)) (lf 3490121) (lf 8265096193911231774748))) (node (node (node (lf 11074117765) (lf 8855446056262632734764) (lf 11074117765) (lf 11074117765)) (node (lf 8120705065) (lf 1117018059967332442) (lf 8120705065) (lf 8120705065)) (node (lf 1630363545429098570) (lf 90166262005786) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 116559507521576)) (node (node (lf 810733704834072708) (lf 954875276826345526) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 48933166964805) (lf 137999849668630) (lf 48933166964805) (lf 48933166964805)) (lf 1859795) (lf 139650460008506)) (node (node (lf 125906229502117) (lf 9150611983537613340730) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728595) (lf 6124949611188743929864) (lf 1728595) (lf 1728595)) (lf 3162391) (lf 139653278580836)) (node (node (lf 97318390292621) (lf 1026932871938129996) (lf 97318390292621) (lf 97318390292621)) (node (lf 69825364451407) (lf 6051198665889813790732) (lf 69825364451407) (lf 69825364451407)) (lf 3506533) (lf 8855491083462813499420))) (node (node (node (lf 1122436) (lf 1035926877187407924) (lf 1122436) (lf 1122436)) (node (lf 1581121) (lf 9150639026026098540640) (lf 1581121) (lf 1581121)) (node (lf 16175177901) (lf 7305703377987562766374) (lf 16175177901) (lf 16175177901)) (lf 11543461932)) (node (node (lf 18143888236557) (lf 117653784674358) (lf 18143888236557) (lf 18143888236557)) (node (lf 13691871426) (lf 138002265882650) (lf 13691871426) (lf 13691871426)) (lf 7986798679) (lf 15033172040)) (node (node (lf 11275657378) (lf 963875879414054976) (lf 11275657378) (lf 11275657378)) (node (lf 1098995421161226388) (lf 891787497707847688) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260711) (lf 7822230220953321111580)) (node (node (lf 3154468903) (lf 9150666036628746534988) (lf 3154468903) (lf 3154468903)) (node (lf 15369789603) (lf 738667307118837772) (lf 15369789603) (lf 15369789603)) (lf 3506545) (lf 864783492264230952))) (node (node (node (lf 94568470126724) (lf 9371909858729212428340) (lf 94568470126724) (lf 94568470126724)) (node (lf 55530236715075) (lf 1130494775062216712) (lf 55530236715075) (lf 55530236715075)) (node (lf 131957436268774) (lf 7969930297422576746566) (lf 131957436268774) (lf 131957436268774)) (lf 123157382692916)) (node (node (lf 1335331) (lf 1053965465221333046) (lf 1335331) (lf 1335331)) (node (lf 130306155323589) (lf 1130512369127571492) (lf 130306155323589) (lf 130306155323589)) (lf 2056429) (lf 123159530176596)) (node (node (lf 97318121824421) (lf 1008918473160097864) (lf 97318121824421) (lf 97318121824421)) (node (lf 66526963769431) (lf 7453223270889304653832) (lf 66526963769431) (lf 66526963769431)) (lf 3359035) (lf 7822284264148849655836)) (node (node (lf 131954281685160) (lf 9371954912317672259668) (lf 131954281685160) (lf 131954281685160)) (node (lf 9003074083391570215076) (lf 7674728317161321299980) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408255) (lf 837764092583657516)))) (node (node (node (node (lf 1089541) (lf 9150539918246993887276) (lf 1089541) (lf 1089541)) (node (lf 3691405351) (lf 9150593984532266614870) (lf 3691405351) (lf 3691405351)) (node (lf 16175128745) (lf 90166262005782) (lf 16175128745) (lf 16175128745)) (lf 125354795368476)) (node (node (lf 12013707411) (lf 1008911876090232886) (lf 12013707411) (lf 12013707411)) (node (lf 1630279) (lf 137998105296908) (lf 1630279) (lf 1630279)) (lf 811059) (lf 17046683702)) (node (node (lf 55528894275589) (lf 954865381624414266) (lf 55528894275589) (lf 55528894275589)) (node (lf 53331750395977) (lf 1130517868967493702) (lf 53331750395977) (lf 53331750395977)) (lf 3326217) (lf 16643981402)) (node (node (lf 128654404575394) (lf 1026943867054456904) (lf 128654404575394) (lf 128654404575394)) (node (lf 745549) (lf 7674728314962298044424) (lf 745549) (lf 745549)) (lf 3342667) (lf 1008892084881145884))) (node (node (node (lf 13221798021) (lf 9150666019036560490540) (lf 13221798021) (lf 13221798021)) (node (lf 32439015923739) (lf 1080992560946430042) (lf 32439015923739) (lf 32439015923739)) (node (lf 130307900334251) (lf 936857579513495584) (lf 130307900334251) (lf 130307900334251)) (lf 125355600674856)) (node (node (lf 954862087519248516) (lf 1035940071326974006) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 48933166964745) (lf 138001997414422) (lf 48933166964745) (lf 48933166964745)) (lf 2040053) (lf 12885639232)) (node (node (lf 8412490009117514285188) (lf 105559156654144) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430150867) (lf 7674476113383164837896) (lf 14430150867) (lf 14430150867)) (lf 3162395) (lf 139653681234026)) (node (node (lf 97318390243469) (lf 1117004865827717196) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510338129) (lf 7231790286609372577804) (lf 6510338129) (lf 6510338129)) (lf 3424615) (lf 8486276985408123666472))) (node (node (node (lf 11275411588) (lf 8265060178308352278580) (lf 11275411588) (lf 11275411588)) (node (lf 4765294659) (lf 9150639028225121796196) (lf 4765294659) (lf 4765294659)) (node (lf 8855504637150434525356) (lf 7674737338654227218470) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 128654404042796)) (node (node (lf 2214830093) (lf 1080981565829988406) (lf 2214830093) (lf 2214830093)) (node (lf 15705137346) (lf 137999849668640) (lf 15705137346) (lf 15705137346)) (lf 16712130791) (lf 16107044936)) (node (node (lf 15436406946) (lf 1080969471202115648) (lf 15436406946) (lf 15436406946)) (node (lf 52232641372183) (lf 747672307484540936) (lf 52232641372183) (lf 52232641372183)) (lf 3391789) (lf 954848888547098652)) (node (node (lf 35737416605737) (lf 1008922871206723668) (lf 35737416605737) (lf 35737416605737)) (node (lf 15772442819) (lf 747674506507845644) (lf 15772442819) (lf 15772442819)) (lf 3539315) (lf 1053934678895558696))) (node (node (node (lf 918828892453707908) (lf 1053941275965472820) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 55530236715013) (lf 1130512367248523272) (lf 55530236715013) (lf 55530236715013)) (node (lf 1974385) (lf 8781623070961850581072) (lf 1974385) (lf 1974385)) (lf 131953475846196)) (node (node (lf 11208532131) (lf 1035953265466703926) (lf 11208532131) (lf 11208532131)) (node (lf 1062963875027697860) (lf 1130496976098770982) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 210015244697710) (lf 131955623329876)) (node (node (lf 11879653543) (lf 1008922871206674504) (lf 11879653543) (lf 11879653543)) (node (lf 66526426865737) (lf 8781388844198808289288) (lf 66526426865737) (lf 66526426865737)) (lf 3522875) (lf 85767947354140)) (node (node (lf 3959857203) (lf 8634112170965712289876) (lf 3959857203) (lf 3959857203)) (node (lf 13208400242012121219110) (lf 81370168868884) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539327) (lf 963864884029079596))))) (node (node (node (node (node (lf 286739) (lf 1144008871808253996) (lf 286739) (lf 286739)) (node (lf 12148170899) (lf 9371999948313946046548) (lf 12148170899) (lf 12148170899)) (node (lf 16577847527) (lf 738671705165398036) (lf 16577847527) (lf 16577847527)) (lf 92369446043676)) (node (node (lf 5435957261) (lf 8486511179185817124916) (lf 5435957261) (lf 5435957261)) (node (lf 125907840311491) (lf 1130534357481406472) (lf 125907840311491) (lf 125907840311491)) (lf 202317723467824) (lf 589878)) (node (node (lf 12013854883) (lf 1080990361923141686) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 1130500274902138922) (lf 5436465227) (lf 5436465227)) (lf 3187075) (lf 125358687682646)) (node (node (lf 11879653513) (lf 117653784674376) (lf 11879653513) (lf 11879653513)) (node (lf 136904298930389) (lf 7453232278088559411208) (lf 136904298930389) (lf 136904298930389)) (lf 3342661) (lf 8412634117704157593628))) (node (node (node (lf 2483134469) (lf 1008900880974168108) (lf 2483134469) (lf 2483134469)) (node (lf 8120623157) (lf 1053965465221333082) (lf 8120623157) (lf 8120623157)) (node (lf 16712081577) (lf 936859778536783894) (lf 16712081577) (lf 16712081577)) (lf 94569274638376)) (node (node (lf 10182981059645553156100) (lf 6040387638) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 127008023044291) (lf 1130496974890811412) (lf 127008023044291) (lf 127008023044291)) (lf 2056439) (lf 117660227125306)) (node (node (lf 125906229436579) (lf 1008908577555562554) (lf 125906229436579) (lf 125906229436579)) (node (lf 101553310987325458780586000) (lf 1130534362313244752) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162383) (lf 131956428636256)) (node (node (lf 26941055131685) (lf 954875277229064268) (lf 26941055131685) (lf 26941055131685)) (node (lf 696397) (lf 891787499318853640) (lf 696397) (lf 696397)) (lf 3277151) (lf 1116978477548650524))) (node (node (node (lf 1122313) (lf 1026919677798301748) (lf 1122313) (lf 1122313)) (node (lf 12550824107) (lf 8855464099248444571744) (lf 12550824107) (lf 12550824107)) (node (lf 9224444022773874507946) (lf 765702102915039268) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 139649252048936)) (node (node (lf 50029725442067) (lf 116554273030198) (lf 50029725442067) (lf 50029725442067)) (node (lf 12101460473106039095364) (lf 16844587034) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 8523817079) (lf 131954281152576)) (node (node (lf 56628540153895) (lf 8265096213702441074752) (lf 56628540153895) (lf 56628540153895)) (node (lf 1744981) (lf 74768535699464) (lf 1744981) (lf 1744981)) (lf 3211553) (lf 8264898035527627112476)) (node (node (lf 1062946280693907620) (lf 8855446073854818779212) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101264080) (lf 8781316788803793485836) (lf 15101264080) (lf 15101264080)) (lf 3457387) (lf 92363809013800))) (node (node (node (lf 1155085) (lf 8486457135990288580660) (lf 1155085) (lf 1155085)) (node (lf 14161584323) (lf 9372063010803357253738) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929839) (lf 7674737344151785357360) (lf 62129856929839) (lf 62129856929839)) (lf 102266661453876)) (node (node (lf 53330676293661) (lf 126450683035702) (lf 53330676293661) (lf 53330676293661)) (node (lf 5167996941) (lf 138002668584992) (lf 5167996941) (lf 5167996941)) (lf 2039929) (lf 13690945612)) (node (node (lf 3288670247) (lf 8855446067257749012544) (lf 3288670247) (lf 3288670247)) (node (lf 1108004270019068102) (lf 891787497707929608) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3391797) (lf 1053928081825644572)) (node (node (lf 91882494649641645491159056) (lf 1117009263874228308) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1603336999258325028) (lf 6272631652368769122316) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3449251) (lf 1053934678895706152)))) (node (node (node (node (lf 1204357) (lf 8265006130714777223212) (lf 1204357) (lf 1204357)) (node (lf 3557187621) (lf 1026938369496268886) (lf 3557187621) (lf 3557187621)) (node (lf 15503777959) (lf 7453376399873705295892) (lf 15503777959) (lf 15503777959)) (lf 105563585773596)) (node (node (lf 3288604689) (lf 9371954894725486215220) (lf 3288604689) (lf 3288604689)) (node (lf 125907840311429) (lf 137998104739852) (lf 125907840311429) (lf 125907840311429)) (lf 132507191877809) (lf 737334)) (node (node (lf 1351717) (lf 1144046255204073526) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 138000118562858) (lf 6375989323) (lf 6375989323)) (lf 3318163) (lf 136353804124246)) (node (node (lf 58827831877675) (lf 123151745499208) (lf 58827831877675) (lf 58827831877675)) (node (lf 136354476007636) (lf 8781415865796572561416) (lf 136354476007636) (lf 136354476007636)) (lf 3293511) (lf 9150503880653881835548))) (node (node (node (lf 11074084997) (lf 1080958476085837868) (lf 11074084997) (lf 11074084997)) (node (lf 4362510377) (lf 1035953265466703962) (lf 4362510377) (lf 4362510377)) (node (lf 136355549855912) (lf 108856349032474) (lf 136355549855912) (lf 136355549855912)) (lf 105564391079976)) (node (node (lf 117108525670533) (lf 131948912115766) (lf 117108525670533) (lf 117108525670533)) (node (lf 15436792007) (lf 16844537878) (lf 15436792007) (lf 15436792007)) (lf 2056419) (lf 128655343566906)) (node (node (lf 125906229469349) (lf 1144016568389943354) (lf 125906229469349) (lf 125906229469349)) (node (lf 131956429430988) (lf 630578716367486984) (lf 131956429430988) (lf 131956429430988)) (lf 3293455) (lf 128658162139236)) (node (node (lf 1351106279510458380) (lf 963882476483821644) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 69825498701915) (lf 666609712141336588) (lf 69825498701915) (lf 69825498701915)) (lf 3391845) (lf 9150593952646429409308))) (node (node (node (lf 79791760605864921497911300) (lf 954862082686779444) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2089153) (lf 8855473106447699329120) (lf 2089153) (lf 2089153)) (node (lf 15906726061) (lf 7969885242734605287460) (lf 15906726061) (lf 15906726061)) (lf 11543314476)) (node (node (lf 10404368996933625331722) (lf 1080980466318344246) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 99740291233317385855918090) (lf 138000520839194) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 8523800679) (lf 14227767368)) (node (node (lf 88859811120682653817520134) (lf 8855392024062220468288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1098997070630109380) (lf 765686706262425608) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3326245) (lf 8855211860285916020764)) (node (node (lf 3288719403) (lf 9150611993433217990732) (lf 3288719403) (lf 3288719403)) (node (lf 15504023779) (lf 909804095509020684) (lf 15504023779) (lf 15504023779)) (lf 3441009) (lf 1008898681950617640))) (node (node (node (lf 81000834017446539126980612) (lf 8265105214304626065460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15235342531) (lf 137997836304392) (lf 15235342531) (lf 15235342531)) (node (lf 140203907735787) (lf 891820484667686980) (lf 140203907735787) (lf 140203907735787)) (lf 116560312827956)) (node (node (lf 10625756967207516209168) (lf 139646433181750) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 114912724082829) (lf 1130496975964553252) (lf 114912724082829) (lf 114912724082829)) (lf 2089211) (lf 136353133035596)) (node (node (lf 26940786647049) (lf 9371999937318829768768) (lf 26940786647049) (lf 26940786647049)) (node (lf 48934106603593) (lf 6493992579054663139336) (lf 48934106603593) (lf 48934106603593)) (lf 3178809) (lf 9150422815860589019164)) (node (node (lf 132504104607913) (lf 8634085149367948017748) (lf 132504104607913) (lf 132504104607913)) (node (lf 15906676933) (lf 747674510265991180) (lf 15906676933) (lf 15906676933)) (lf 3416479) (lf 810742494550982700)))) (node (node (node (node (lf 1597587) (lf 954857685043019820) (lf 1597587) (lf 1597587)) (node (lf 134152566751380) (lf 1144031961552732246) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711999717) (lf 90162369609750) (lf 16711999717) (lf 16711999717)) (lf 117658213859356)) (node (node (lf 1812111379) (lf 954868679756480566) (lf 1812111379) (lf 1812111379)) (node (lf 1026932878448541828) (lf 1130496974353940492) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16174948529) (lf 15704342582)) (node (node (lf 55528357437477) (lf 954865381221662778) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 1130534360165761072) (lf 7449862223) (lf 7449862223)) (lf 3227913) (lf 15435874394)) (node (node (lf 129205167038635) (lf 131948912263240) (lf 129205167038635) (lf 129205167038635)) (node (lf 52232909840411) (lf 792708307516522504) (lf 52232909840411) (lf 52232909840411)) (lf 3162443) (lf 8855392004271011168284))) (node (node (node (lf 13221601413) (lf 9150611975841031946284) (lf 13221601413) (lf 13221601413)) (node (lf 1405158271735988264) (lf 1144039658134208602) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1630363545429098538) (lf 747687700647411744) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 117659019165736)) (node (node (lf 954848892909928580) (lf 112156226453558) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 40136939708425) (lf 138000118136854) (lf 40136939708425) (lf 40136939708425)) (lf 1859763) (lf 12885491776)) (node (node (lf 125906229436549) (lf 9371999934020294885434) (lf 125906229436549) (lf 125906229436549)) (node (lf 5839167571) (lf 7231754255613330292744) (lf 5839167571) (lf 5839167571)) (lf 3227927) (lf 136354877866086)) (node (node (lf 130304007577771) (lf 1035940071327088716) (lf 130304007577771) (lf 130304007577771)) (node (lf 69825364418639) (lf 6124985642184786214924) (lf 69825364418639) (lf 69825364418639)) (lf 3539301) (lf 9150638988642703196188))) (node (node (node (lf 11275411588) (lf 1116991671688036404) (lf 11275411588) (lf 11275411588)) (node (lf 4362477601) (lf 9371999954911015813216) (lf 4362477601) (lf 4362477601)) (node (lf 15906676941) (lf 7674638259462424887334) (lf 15906676941) (lf 15906676941)) (lf 123156845821996)) (node (node (lf 2214830107) (lf 1008923970718318646) (lf 2214830107) (lf 2214830107)) (node (lf 128656552321218) (lf 138002668584986) (lf 128656552321218) (lf 128656552321218)) (lf 7986798647) (lf 15301640264)) (node (node (lf 126455112851618) (lf 8265105220901695832128) (lf 126455112851618) (lf 126455112851618)) (node (lf 1098997070629994644) (lf 936823494652641288) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3309863) (lf 810733700873879580)) (node (node (lf 7449468971) (lf 9372062994310682837068) (lf 7449468971) (lf 7449468971)) (node (lf 15772475619) (lf 882782497342177292) (lf 15772475619) (lf 15772475619)) (lf 3359091) (lf 864783493472190504))) (node (node (node (lf 112160656171140) (lf 1008905279020679220) (lf 112160656171140) (lf 112160656171140)) (node (lf 46734412161093) (lf 1130496974085505032) (lf 46734412161093) (lf 46734412161093)) (node (lf 139654084813034) (lf 936857580453101638) (lf 139654084813034) (lf 139654084813034)) (lf 125356405981236)) (node (node (lf 2617548835) (lf 1080987063388209206) (lf 2617548835) (lf 2617548835)) (node (lf 114912724033677) (lf 1130514568150859812) (lf 114912724033677) (lf 114912724033677)) (lf 16779215084) (lf 125358553464916)) (node (node (lf 92919941079177) (lf 1117004865827602504) (lf 92919941079177) (lf 92919941079177)) (node (lf 66526426882121) (lf 7674584199774221926408) (lf 66526426882121) (lf 66526426882121)) (lf 3391803) (lf 864776896402423836)) (node (node (lf 1080969475564863656) (lf 8855464092651374805076) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1892455) (lf 7674737324360576057356) (lf 1892455) (lf 1892455)) (lf 3441023) (lf 864785690750533676)))) (node (node (node (node (lf 872488965) (lf 9371900847131911159852) (lf 872488965) (lf 872488965)) (node (lf 3691307031) (lf 9371981935014948159574) (lf 3691307031) (lf 3691307031)) (node (lf 16711999657) (lf 891820483057057814) (lf 16711999657) (lf 16711999657)) (lf 126454307012636)) (node (node (lf 14161191059) (lf 1026926274868150326) (lf 14161191059) (lf 14161191059)) (node (lf 56630687899719) (lf 1130534357749841932) (lf 56630687899719) (lf 56630687899719)) (lf 1666396739890462770) (lf 105565599039546)) (node (node (lf 88255274414891845003001860) (lf 8265096210403906191418) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62127843418185) (lf 138001997611078) (lf 62127843418185) (lf 62127843418185)) (lf 3178765) (lf 17046683738)) (node (node (lf 128655344107691) (lf 1035951066443415624) (lf 128655344107691) (lf 128655344107691)) (node (lf 745501) (lf 7969876220142187741192) (lf 745501) (lf 745501)) (lf 3244369) (lf 1026906483659063324))) (node (node (node (lf 73735) (lf 9372062976718496792620) (lf 73735) (lf 73735)) (node (lf 172627285393450) (lf 1117021358502264922) (lf 172627285393450) (lf 172627285393450)) (node (lf 131407411765419) (lf 6494001601647080685604) (lf 131407411765419) (lf 131407411765419)) (lf 126455112319016)) (node (node (lf 1252030384766599174) (lf 1080976068271767606) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 48933703852101) (lf 138002265882646) (lf 48933703852101) (lf 48933703852101)) (lf 2007269) (lf 123158187999296)) (node (node (lf 8412526037914533249156) (lf 7822338327135587500096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14295916739) (lf 666607513386516488) (lf 14295916739) (lf 14295916739)) (lf 3195163) (lf 136355548954736)) (node (node (lf 130304007577765) (lf 1144026463994593356) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332689952801) (lf 7305577262904345001996) (lf 53332689952801) (lf 53332689952801)) (lf 3457383) (lf 810740295527727144))) (node (node (node (lf 106507) (lf 7896161325630509187124) (lf 106507) (lf 106507)) (node (lf 5033730115) (lf 9150639029324633423974) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 7969876238833885413418) (lf 1957999) (lf 1957999)) (lf 131952938975276)) (node (node (lf 1286292) (lf 1117010363385823286) (lf 1286292) (lf 1286292)) (node (lf 1679437) (lf 138000118136864) (lf 1679437) (lf 1679437)) (lf 16712130775) (lf 16643981384)) (node (node (lf 1384489) (lf 1116998268757950528) (lf 1384489) (lf 1384489)) (node (lf 103367511432038939215151174) (lf 765686706262458376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522861) (lf 85767947206684)) (node (node (lf 62125695672361) (lf 1026937269984641108) (lf 62125695672361) (lf 62125695672361)) (node (lf 15772442787) (lf 882782497342226444) (lf 15772442787) (lf 15772442787)) (lf 3252619) (lf 1144006672785145896))) (node (node (node (lf 385041) (lf 1080962874132348980) (lf 385041) (lf 385041)) (node (lf 55531042086981) (lf 1130514566271811592) (lf 55531042086981) (lf 55531042086981)) (lf 62129856716849) (lf 136351522422836)) (node (node (lf 11476967587) (lf 1053967664244621366) (lf 11476967587) (lf 11476967587)) (node (lf 936861435992506508) (lf 1130512369261789222) (lf 936861435992506508) (lf 936861435992506508)) (lf 210015244697694) (lf 136353669906516)) (node (node (lf 11342766217) (lf 1026937269984591944) (lf 11342766217) (lf 11342766217)) (node (lf 66526963769417) (lf 6272640657369000624136) (lf 66526963769417) (lf 66526963769417)) (lf 3350935) (lf 1008892084880998428)) (node (node (lf 3959873587) (lf 8855473099850629562452) (lf 3959873587) (lf 3959873587)) (node (lf 13208400238163494748198) (lf 738671705165348884) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 589831) (lf 94564040228908))))))
set_option maxRecDepth 524288 in
private def p19490 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b2453780cd03530c5c2e841818482090c10081ff03162b54537802b151e06ac0d48ac903022b3a015c02b00a92b5601f8063155e2b645638089017e14d429c85eb0b921454296808106260c3c1858b1515a933c60ff824099df2b342198ad499db00bc02c4c99993229ba675c1db02853386279825295470c4c1878ce095432a8c5508a8b01a62a3a550c0db01aa2a82551caa3158e03645484ce9817e026404a8aa0962b2c5466c4b0b89e22c346568b0a99cf177c2a94ce58a92145e2ef851699c713c453f8cad14f9337e0308aca95ff337c02084f309e213bc060825304aa03c4581835d075a0ec457f8a41195a10cc5804ce1960232b457f4cdf81322b2a2bac5f30ae9337610f869699b313c465682d915320bbc58e45218bda1482663cc8b0b590e5624f83950b5920b601a80748aa3089c474450f8a4e17ac28f45078aa2155c283850f0a2a163c4164cb98a560202416c82d009d32762ef858a991f03d40d14b2789e2336241dc0991076155258ac01f00952c4e2788311062a2c546568b12964b02645664b218096000405f4b19805e3272579c02d00a52ab62ef8536953f190c2318646926f14dc2ef852a9077329c05f45658a1e1592416c005054920860308063159920262f585348fd7010440445d180820084044804b010220b428a45418b9215020c6caf314e60adc57a414389e613bc12c8252819b13d427984f1019a050c0dc818d038e088608281a2831b06e406684f309e213bc0ed818d04a607a40f6815516522b1456d801905ba2c941cb87cd0fd21fac110850b8ba213f20c6c14315f606340af817110162a1a0dcc14315f62c140b18b0503722c5c41080cd031a06d458881d500c6010c5948ac5199a0204295850b0aa6087c6684821819a06340dc8b1715d613cc2778089150e00ac12981e900ad06e658280cd034a2b6c03088210372023c5754821999a2ca20dcc1d1008613cc27788208287063406681a509e613bc0dc81bd16222c5c03181cf16522b145758ccd0082023c0a18b0502ce2086663859b84aa094a0a1c18d019a06e45888063037a2c5c0e78b29199a2b140208aeb011e020429385070ac2069407e814303ca14260af815482872bac0c680cd037a050a17bc5eb0aa1063654f80cd03922bac042805f09ea0bdc58881cb031a2ca45628adb01aa0104666850901020754582817502a9063654f80cd15d62b6c06a82f7162213d40e580fd160a07540218019010a017c27882dd16522b145928ccd01320e5c0c645898bda14fa17bca9f019a0724575808500be069427984f10366068c57d8019004e2b6c06a806b0a3e141c29e82dd16522b145928099072e033a0e4c4f509e613c40e481cd04bf03fc0d141918bd616220c6c0cf010214fc2f68528819b064466d8b1100c62bac5948ac515b633345568099019a02140448091153e2a1c593802b00f20b7c17782f7164a2c641cb825f019e0b342a085c90b35033604c804100c613cc27884ef0a1202040c5818d126e0334495853d075e141c2a280ea8a1302640208508901700ac02b480981320204284c5270a5214ac28385090a16151429f853701d6033c1d680c08e9714e42e485548c0702fc02585318a6a17ac28a423d8a8e17b4298419183221d2c11e41918c06336c58884f10962129c5948ac515b602640c88b25195a2c841b4835d10410e562f985d6847b202432c84ef09e220ec1e584f31016336c5888b29158a2b6c4038397072a08f41108435191e32e42e24cdb89e613c40cf4cd985de0b6266bc4f309de094a66ac50f0aad1d2e27884b1094e2ca456d8aeb07660ebc1cb8aad164a32b416c83690e96208c07082ef0789170e2f785c299a7155c040850f0a5d050e12b8b16827704ec008814299a303ec0a54cc783ca02042b0882d8bd6149a404ccc709e613bc12984f509e212bc250819f16522b1456d8b11008202640c88b2505ba09941fa850d830609620c8cadb15d62ab4666806109e613c41cb882d101206443a680cf01c2037c29f8541006601e4284850d05be14a42cd82cd0102097c0488b1905ee2c9a556c0d101a603545568a9f199f00cc03a4ccd89e20c4c1878b21195a2c92663ccc7150e33343134cc7998e015a666c17102d62bec5828ccb81fa05522f8c5f109f9332607e81568ba317e424185138a261742663c4f5095e1284017803107e9323626384fd191a13a217ec31905f913b60978caa821313041c184ec820f041c08484ba998b130427b4cc38646121a660c4c909d1159e2f78566997f135414f835e997b040400d4cbb897a13b22edc5db093d32e62f385da8ad3179c2b44583891213da282c281001a160c2f58504996f13ec2f8c4810be217cc2e54cb5897e0d3a659c00f002e0a52658c24901fe0672657c26b05a932b613582dc9957130c10a424989e60922654c4ef09ed329e2e48538994b080c10a41018202040c25d4ca3897a136c2764ca1886210ac26e84ec993f060402b4c9d830a015a64dc4db09c210a264cca7f072e2a12175c26505d5128e13182aa85d70bac16a434586860d1425c84a3042a325e09b8127003532562f185af8bde16ba649c4b10946324622d84f6991f0f2c24f4c8d8bc2322e2f985f099130cfc1a0801a990f07fc11f4c85820a0572641c373063a31fa640c31f0646272263fc29f058d) (ReplayFast.packedGroup 6 0x32c29a80cd03ae020429585df0a6e162c29485ed0ab213c41cb80c7195a2b9455f80d301aa2aa454d8181199e069402340c7872e031c06484ef09e62b8c55e8b1b0b52035466c83ad07660c641e28932832b13c40ca8ad5163e0c44100419589de13c423b825f091e2c7c1858b1c81f32ba465680d301aa2c8c5558a9d0866333c0d2819481972c2c1cb8b0e818b035c1218821007e14d42a580c515b62b342f281d70101031606284f109e6032c49584ef125e152c29a814301ae090c410803f105a03340408463142e24b441d8099092e246415d8ac08197152c29a80d70486208401f80cd019602040eb853901322ada065c0cb01f202642ab40cb8a9614d406385390c050316062854b0a6a035c1218821007e032c50b8081105b0a7425384ef09e212c41b4882d0199285e0a180d70486208429385290bd617b42a2853f019e02645588ac301d60eec1df8ac1092e0cca065c0c50a9614d406b8243104200fc06580f9010214e606b8243007e13c406681d7156e2c3c1ae83970b522c3429c82dd0b92096c132858d05460adc58440f98a56177c29b85270bd6151427784f301f2166e2cd80e88aaf152c06b84f115860e5c55f82dd0aae099455d40c58192031441dc535019a0a7406b8243094e13bc27884b106d2180c416c1d7156e2c3c1ae8a1308da285a301c14301ae03442a58243104200fc04085270a5617ac2ef85150a6e03e406a81930b520d7454e818115f217460b885d0832700fc546818116222aca07cc03f15d22ac41ae80c0808f035c12188210326065407c8afb15f210cc02345e58a9614d406b84f10b3e0b742ab826515a1176656f80d3154d16a601f80c08b3f035c121858f818633bc56d42d188660b422abc52b0bbe162c29385eb0a2a096c00c803f00460adc02782a502be2bc22a5c535062a033229acad901ad14be28b859e84bf13bc2788aa2840332b4591418d8a4e02020b2c25f159d035e0c6803f09e213cc5578ab51586018410085e501ae2adc0d1801901fe2acc0b2852f158a076429a83b50116020c4168ab88a6b0fdc1fc82ab157914be0c68aaf158613c427980d7156e068c00c82dd157e0e5c55a80ff156605940cf85e50402018401f84ef08f611dc1fb8535076a074455c848f03d62ac456083c5077e1f921daccd30299035e0c68ac30bca2ad41008aaf00c200fc27784f103aa035c562847b08ee0fdc1da814d0aae16a429780810a6b022c0468ab9091e2b021dac16904be2ae206bc18d156a075456185e5155e018401f83b5157e0e5c2198ab10112020429485ed0a7e1664168800901ae033a1dac201007e13c465682dd157a096c13283f915760adc152858f0b52155c0b5814c840313c427980f501f6068c55b418d831a080427784f102d6335c1da81d103aa07645708adf15d6336c0f68476876b2b1c10f83b48a3717bc2ec849e876b00fc41d860284032b740c6c03f09de13c42798089162a08045658cdf160606340a1825304be2c141da81e90a362bf40d181b50a46006454a80e115da0b7406a817116020e5c3a2451b99be075c04085270a5617ac2ef85450a6e2bfa1dac18d09e213cc0cf8afd03ae1fac06880d301aa2a946678a9484bf13bc278854a8403087c0448b130402146c5678ac90a462b340ea816b000d08065898089007e018404c83b5040214d429c80d50bd6172428a852d0aaa2c1c549825e960f00fc0b2802100952a4e0448b071526148c0b58a9703aa001a583c16b160d2c5e27784f108f6106c23b4b1589de13cc2cd4b11804205c4025451b811200fc27784f102ca03dc003851b03b216a456d855716212c4e044816903a2001a588c14f07ee11ea12fc4ef09e2097c07d81d50102054458983f708f62c5a583c089007e13bc2788007009607440ea81d90006008412f814f036a0fdc23d8b10862313bc278830d06222c7c5948aa3882211ea0c6c4f11545011e01f804709e22bdc65682dd15ea096c132835d031a0a8a578c3f702ad2b6627784f1081611ea301c4f109e633440a58c8f15bd001e01f851b0b52155c0a580070006180a28dc03f0a3614ec5904ad5862e3332556c49703e120b60da8a8c8bcb13c41878313157e32b455e4577891a11ca12fc4f109e62bc412f8b068a4703fc29141b589e213cc0da819e8a97123423b450f8a1e0202291c4f109e606cc0d044a199ca03a21dbc5170a450ed604c80be848713c42798220842b17bc2bb4201807e022407480bf034f2ab42a4418b881e0aba0c0c1bd105905ee2478476818713c434b817b0186057c557821f19962b2a0bdc4a10966085406184f1044a19ea0bbc5e70bc9030e27880c30c8103b62d285ab0bf5030e0618ceb159d030e06184ef09e213cc12981e90cb9030e06184f109e61aba061c4ef09e21cf40d28cdb159a062c4108201030215f42c085fd02ee069c0d58acf151e2b1c557804101da16a42ab8cd1159605ec53780890042174402585150bd614d456c83b7018503b65638aaf008213bc279853b0a9633a4061803300ea0344120859b01d9090626883b109fd05de0d28cdb159a062c410820115922abc2788ad9158e23a402083b3076a030c29c85c90a5a15540408cd101122b2c0bb8a6e8403069466d8acd1042062c557821f09de13cc5638ad9155e094c2788acb04b207bc0ba817b08ee)) (q (ReplayFast.packedGroup 6 0x7b412c45d1897e13da2e4c06500c610e22cac0b1043505de0bb85c488730f2c21c42a581620d42074c44f09ed01ae074859500d506461528191009d171e1eb84408b83064402645bf83062ab2075c06b0b2a03aa1efc13b027a081410b40d787be035a2dec26f04da12ea24fc49f047d16e619e834e8b2f07042cb45b3892613da1dbc01f05820ba402683b700d9111622684448b63087c05f45ab891a07c22d3c49509ed169605b80bd013a32aa2d1c45309ed1656290854681eb007c06a80f48a5f098c15443278a5e0c9a07cc59501f1168629485548b3f087c2934491892213da2cec1010279166e25e84f6893f157c24f4599820205022cbc2f900f116562aa8529046d164e10f858f81f21d2c293458b9012149a134c26904ce12ea271c4e30a05161e1ce80ce80df0fc427b405f80be01ba1dac0430769160601680548a0f01142834047808e3262027c03f009d012e01f804a809b00fc0264051807e01420a5c0430295033e03080ce854b0114152406b80be01aa151c0450545053e021814e829b010c0a640c180820302166c065059901b602f806c8aff179c2ed457d8bce16f22bbc5e70b4515ce2f385928ae3179c2d8455d8bde15722b6c5df0ae114ce2ef8532831b17ac0c6455f8b0215f22acc5810ad9155e2c0855e8aa716ac2d2454b8b5616522a2c5d30b8d14fe2e985be8a7b174c2d945118be6144229cc5f30b8114de2f985b88a6b15fc2d0452d8afe161a295c5c90b4d14a62e48572893f177424f45118bae127a006c511001903d6044803f01e903e602180f88a4f026405fc041017d042626f81088433130c10c444389e2110a281c4ef0a050d462608350888b13c422243f5897e0fd21abc4c106ad0d4e2608352869f13041a7435589820d52223c4f1088d11062788440842f130c10b421b8986086a02ec2c900b9148e0238ce28a3f130c652450f84d60aa2284c047150d12860238a84891f011c541446d808e2a02233c04714fd0c460238a7c8603011c53d42d1808e29e2165c04714ed097e0238a748487011c53941b9808e29c20dac04714d5059622b84f681eb128402540d787ba006a061c44d09ed020622d81c6800f05a4045800680bb020466d80f50022019429181b5034a0174023824314d90206278808101ae030c47480c7030e13c447481519016031e0238a6d043e29d2061c081018613c4063839719ba2c0a06bc081018613c407080d7030e054418087a282a313c406383971606054412f40d7808e326416840818102061c040880b03b6035c0b2858e81af02040c380e101ae13bc279808104a613c41658433037211dc0f683010ed6063c3a6430195e62a82165c31115bd054657480d51539035e27a82cb018e0e5c5748b0302a22a7410f80d701aa0c043ad4081808e29b453a821f01010ca62bf859c86232bf454b80d50e8a058c58c8aee85a3011c53880c309e2038453580d50f45090e0238a6f14e232645398a6b0132009c06a808500d6033c28f85eb0a7902060238a7514ee07542198081150d05461688b0e81f7005c007829881eb13c427981a2805f00bc64f408180ca010c02384f109e6035c5408243060e020429585df0aa60c440a880f501f6068c53b431189de13c41fb857685bf03f409e42d188662ca2167c52d0101097e10f876680df143c0374243808e29c40488a80840300c402ec18700b9069e01f8081007e149c2f585150a12012a0cac47f065106460c8851483270fec28d85ba82f7069c07840f983aa334206bc4ef09e205ea068c5ed0b31032e0b5803f0102149c2f58515009e000c1da40c5810224dc0604049810214ac28b804e808f13bc27880470116020c0468049159e2a3c56b8b2702f6167a024c047011a020c045808901ae090c2788ae115be2a445738b2715ca14d4575843315d20e5c4ca804902fa1f9a023c0d709e203140238ad3195a097c2cf4047808e035c121882109de13cc29a80cb019a075c56f8ab7164a0344067853f0bda151c2cd40d181ae090c0658535018a03340eb8adf02862c2c0ca8047104200fc27784f301a2176406a8a97030200cc6678aef00ee00840b882df009614542f58597059e119c236825303da290a065c53501ae050c0628195008e090c410803f09e2020429485ed0a7e166406680cb019e002404c8abd156e32b410040cb81ae090c410803f010214a42f68599008e050c27880cb01f232b40c98009013208061688abe832713c407c8cad0286032c06b8243104200fc040852b0bbe14dc29485ed0b32011c0c98ab115ca0b4406083590401064e2788cad01a2035c1218821007e020429585df0a6e14a42f685990a4e17ac28a8047028603540c985a906b208041688a9b0302174457b420184b60aa207cc0d1018a050c06b824310422b8c55e80d5153206042e88af48197034406b824310422b7c55b80d5152e06042e88aee818f2b0c1cb8abe808f03140a180d70486208401f84ef09e6032c0ca8535019a075c04085270bd6151402380c70b362ba2063c04701ae090c06280cb0a6a03340eb8143032a20842788397018e32b457287eb157d031e06280d70486208457187eb1579011e06b82431042050c0628195007e032c29a80cd03ae020429485ed0ab213c406880c9008e03e458f40478192034406b82431042050c0628195007e) (q (ReplayFast.packedGroup 6 0x26c64d88cd119f526c64d88cd1139526c638989b11a0e0a2c2798a2b138b0fbc2cd49b1938a341c2e88cd11a16118c1ce8a2b1a0a26c41d984d1067213ec2fb88b903f615fc1e684171385342e1ce89c69a130e743744d07844e1a424e2ca2719a22712682c33d07060d3a681c46909013406471839d117113f623184d109f909a64f1826899a312fc66849e387420e644f14269999a27ba104c4f3003608241344cff8646133c23483b1196d27161ce89c499a3115c5534a35874a3342515ca2b073a0e644e44a2b94560e8c4de449d893a08424afca3507322922476c8ed12bd1ebe67f8a2b073e1eba67fc399074a1e9a67ec85d19f70e64443c3a30dcd217642e839d10ed21ee443839910f5223e4418399111d06760ce824890f321e41cc888499f30e6434849cb93960e641d189be99ef08c411386849397272c1ce8a2c928733d44a1839d12b133d61cc83a3128133ce64a84e88eef1ddc1cc87788ad315a42b8821119d20fa2677c4e5097533a613980a106a93396672878f07461eba672c3ab074a27223b9c77312860eac3bc477387460e943b94ce3807a00e41aa48c7918e0e644644cdf902e0e6440c4795916a0e7446347938f260e641cf87948f2727741d28792927f0e7449f4cdd873a26b266cc9e7073227ca42cc861073a216266bc4530b35334e22a8aa68ba311442e8479d87521e72668c3990f4533361cd83a1144d1e761cd83a10f3932661cd8c98995f11ac26784fa994b089c4004c9f844e1ffa64cc3a710b5323e1d0839b1455321e1d389bc98770e6c1d383a1136530e61cd83a114592a3e0348a8e985f08ac4064bef874e1e3a5ecc3a10ec12f4e1e6846b07f5213e1bf884e97a30cb41e24ba9865a0f025b4c4db0a052d9e01a807c96cb12f4553478583f608423c0c78516ca1e041d1879496cb0e941d589a88f0b0e9c1d083a90f091e663cc83ab13592d065438210967f0c641e042d784d60b5a539c46b14e523b611188ec966313742094b2989ca104a54bc4c11951262e4c58a96815f0a3405745c58b8a15c4550413f802604fa592c22711352c8e1a1801a964314e42e54845908a213258fc22b10852c7603980e08ba313cc2e845fb8bf613ea58dc31909012c562348c8c908b08ac4224b138b9a1202588c32309012c3e267846909f5058641d848302c20ff24feca0308d227f2527c46308d6293a4ffc46308d627fa586c3af07622762585c0a30c4928661d98a189403118450043fb853e0fea584c2a908252c162318c8c8a8b15142fc84fc9607089c4784a5594aa089c47a4b018d760a7c361498b82ee33021b6c37906f60db44c54aff86f20db43684afd8cfe2bee334822b0cc92b661bc837b10ad03ae04280ea959b133c5664507811a141a003c1d1000d025e04b8ad8876f021c1db4af9852e0d3a001c3f900052bde0ed825895eb0e1c65d4af1822e20ea21fc21f02950b5616a844282eb05d4665414d887e11d2001c0030299052e07b816302952bb626a84cb09a2298a575c61507360e9c37346158de60e7c30a4ae981fe04f2134c4bb04d22b9e1ed801a83571a7434082270e8101ae03f80d50356009c0354ae588120aaa571c0890095110622683dd05a61102570c03700e92b7e018805495bb0acc5d64ac781ee2b1a56dc35d01812b6601280d901492b5e25a835495ab0e3c1c6833d06a92b4e5b28b6905662d9a568c2b316ad2b3e0c78c86959b11a41fd4acb88d229ca0b4c08b02d207440c680c50a2a00040254ac988aa13da563c16107692b1602e846695872ea41728b3c958330e415d8c3a957f14442f04abd87920f8a55dcabb185e03645f04abb81b6034c5ec45ef867a17ba55cc4c709f506460c88b411656035459f419183222cc406c8b588323036c0698b2e8017046c1f540038016000c0c84ab7897a32a255ac459026a1d9e3b38caa9567115c2f2458d830e016a283c5190b1a0aec151800500990ed60e883b4829b141c0a64ab181ee07640a64aaf820e0552556c4c319212aae1c083c29553132c26688dc954f13cc27b4aa589c2140a551c27b15430f2c1f14a9d898e13a254dc0e101be00cc03c42f188c60f2c17884349533081c0558218952f11841e68434952b116427b4a938ae2173a548ca9117a20b845e64a9185c60b946114a8f97a6087c5f74a8d871232ea1c2c3850e992a1e29e856a950b0e042f54a83980e03545da4a8187960f9253fc01f009529f620184ba94f715142bd4a79805e096253bc57f0bed043622884f68217042c08684ba94eb02640624a73899e13f2538c1b301fe066a537c381054b0cf41524a6d87960fa2535c483142f144c2f445c18b820a8a16ac447089a0b52006c329001924de6568caf089a110a499c09501322ec2062c0410189014e00880529257070403c48e980e6039241dc3c907c902f629b85ac817302f400780b8905b118c27e4821889213da3f5c26b05551f9e1a7876b895632ea178c3e30ae2171214dc10f19550a4e149801305350a5601b82f104ca0a523b3c4b707e91d3626f8cba8e9704d410c460389e213da2f9c203042d17be14583548bdb04bc10d45eb867a0d422adc5390ab5179e14583f48bcb130c27b40e9898603a22efc1ef04b1059625f8164815f02bc1aa45dd87aa0f4c00d45db816208622ecc4ef0185175e21d84f68ba7) (ReplayFast.packedGroup 6 0x89c33b485d853626c44ef484587422522280c29b036226c44af429b83620a6c101885d0a022954444450190ba0a6c0fc84b90a0221141b58351069e0284139888d12d2195a422c88d108a220442e8ca50236089c47d84c709fd223642e829b040619d2422c8451102217468348458536080c42e8881049a2112440c1b110ba1ca2280c50110ba220411387f31191220642e829b0406218a42ec85d111a2ae4476485d853607e425c88ed1102223442e88f906d60dfc1a8834f014209cc327896982362d0453648f9849a34641cc8a0d098e25a242ec88d10ba23b2446c29b04063502440c8ed0536080c1cc82308aa30e6438e429b91020a6c2a88d06910315440d887289003139425d84fd87b22b9a14dc5510cea220c2a8872505361544431429b911a13f42a8880109e60a6c4ed8cab021e287431d8a810b5a322c53988f91101287611686909103130c4f6888111c5276e50e8d1d13b50a6e44684fd098e0a6a27ec55109fa220c33a4957850a0d5227ec55109fa083a446c5510362255c44649f5807a0a5c4e4c0190279255e44185008aa30e64476855106fe1b4a2a8c9f511da15444fa8957049a23b44e48a0d906223bc266896893eb34ac33949c9898e327c4b4c11b09fd255e4768d2b0461250e67a867e91db0e640d8871c91c70484096801a90fb1f5c11587cc85370a6c27f45018a0221f2445c453060922061a183d919dd21f60d88cd8846321f41188b1e90fb2c94425487791da220242ec2271aa52136115894c8b8b17146a6482384561ae23f9c39b11c513f612684fc89ff13a464a8a8089fb13f427f87f31a420e6c11588e28fe713fc280c1b1191d13fe37a84fd874206c456c868b09f708ac37f41b1936221f40d88720886b0e6c51141b190fa1c940d8887d021210d2242ca29073627c221ac4850e2506c643e8d05036209341e5887d09e6335c696872b0e2613ec21a87f289f721f4382887d036213cc66b824d0e561c4c26883b309fa046c27d84630e4d13f643e8d2d0ce912161cd86f4841f30e44fa41b190fa34b442e887d1a5a09441e584f319ae13f4242872b109a06c441184d106720ecc27f85f50b5e146c1078a8083631c9c08d81e108c606c4280886f87661c12426c7f310de222c1d981e1104f118c4e48482900300540ce44fd901e25a44ac8957109a259c08d84d107663572242c877104e28a451684fd0236078423181b0886b208c41a8943100106c61e585f50bf216bc2ae85c30a2629b40d884351a6612124a1c4d106720ecc53b44fd941a28a427e8a2c9033209c1cd881890bb250c42e82231a012c3628885ad1501293e05880de93e7293c4f98a5a9427118c2a2487d90fa04246ac487d9362355c1cc871910fa353c1cc8b0d0e0613cc5098cd719f5284e1d8839916221ffc475811b1ab6284a588c3991622046c32a4b1187620f2c1cc8b110bee284c38d4b1183f62c4419a8568961b21f46a783a109e6269c4638cdf161a335c269811b1aba2682588c1fb09b215fa447c3a1140d21f66a184f3111e34b4436887d19ae344243ec39910fa21fc50984630bf2144c5888850911f350c4478d431aa929de0fd8a769abf152c2da4a7794ee27726aec46309f713ec6adccc7150135661cc83a10de5355e1cc87149427090450984630a0134ce0338273059234ca50ac3af076228526a7cd431a9d355610183a10732220c4f44d538742231a40bc3990742205a6a8c3af07621c0a6a7c3990e3d15162a28d4c9a1b3434111822f0c5535361e584369a9701e40704d43849a350a4d0c3a11341277e1d089de9a930e841cc897a9a8f045c3144d439a8635141cc8d3a9a8b0e6435e4d439a7e35061cc86729a7f344c1054d3d9526121a69bc3a11a79277e1cc89de93c30e644f04d3386320bfa105cd2d1a6e082c6994d3d87322182546c4db151934ee111868e9a73051c1fe4d3790a60672462c223118934d622e84f69a67037c07080330175349e69386ce9a5334a436a4d31845623da697c22d0d090bf616482fc942f285c2434d2d840634ae658851e9a530dbc3824d2786e61bc2431c863073621da692c3b1161d33461cc83a113d130ee0f0848290a7004400a885294a314dc2e549f388c229424d8c9b119a2269a4e4c5cb191614024d4c9c91351277623184d309f527261d083a3135926a64f983a71391269e61d89a907460e644d349a993520e744ee4ad98732251255fc37b11f30df436a486b89920f3455f8cc090af23e41bc88b08f9f089c3e748538176037a427c84f10ae22341bc886a909f214c56c884e90a7214c1be88629a4723241be88a89a430e6c4ac4d1f8e521b7c1bc86fe95fb33d457e49a1873227921b6c9a106da0dd437f49a19a3e28744d04d1f93b627cc68ec37712f928761b8837d131126864d0836f1439346e19983049a33089c3254d17898e133426489089a2b0f342308436936326c4689c203110702c410b486d90da220c1d68874936333444d88cfc90db0ec41d7886c9a230e8c1cc885a86eb0dd41bf86d09a1f1b541bb87049a1b1a14112862e9a171334265889899eb33d412a8cf704461a6a67accf70d9126c64d88d0b049a334467a822307460e6445b430385ba0c0a684cd090d21342e66889b1049a3404684c2230d7d34166848712821b12fc0864ab9844e1a5a4e5c4631571)))) (q (q (ReplayFast.packedGroup 6 0x1ca425e829a8a8f13bc2f245218b12130c14dcca90b0e1c84682844d08b61484355829b0c360e7c38945219a0a116c32b844d0e4a063c29087ef04e6161c3908aa10b5a15d411f81ff0d211486682845b0cae1134392836b100619d42a387290a42043c28f8cab0d221aac0fc84cd031e13a42f18215047d151e682845b0cae113439285470e4e161c390841f0c76045c0ef8a810b6e155c34881ad0d56093411486be90070dac682845b0cae161c390811b0a421ca420f863b044a1a423f7c5870e421fbc3948d0508b6195c22687250daa1234290810f023619d46558691097213341a782eb0de914862c387211a0a113439284ff099a1a42246c48d06fa14823f7c4e11975183e5bb82bd1899151e2a3841d0c75151e20d85468b4f081465545899a0e19d22c3c419082e18ec2a3ca1d0e5114ce145834e8a430d3c37a448d86fa0dd419e86f4862b05c40b98d3d07d50bae551837d19e50b9e542838104c300ec1a7414d891a05320b7c469099e32da079c60f0c4608ac3064003862a000a06ec27907c5034606880d901a62f7a068cbd701b630b2053cbbf181603546014097812e211c08a8802812f046408b87ee812b00840b74025804a0d341e14025810a2b7c06e80d1068e0eec12a8095004a03cc2a48533012e2d1a012c3470776095404280d1004a019c07280dd01e6152428b85330096029c119862301df0e1c1e140d1878a2a14297806701ca03742d380d118260bac5fc8c0e81a3095404280dd07762b7c54285a701de151c0688521168a0bac1898b4304c20e5c17382cc8a43095404280dd07762a142d380ef0a8e14842c4806701ca007c03682eb0b0e2ff45fc8bfa8b0f02642c341578816055a5fcc3970c31169e297806701ca300c6028bf906ba185a17ac10b033505be0b7804a814b13dc17a85a70661025604a80db004a0294078417b82f602fa687cb4100153406227859a90db21b433a4cfb820a0552675c02b0311337622a81c6998f13c4226859a918b118c4628a8095270c7c13c848115260f8a2d0c5a1047132ce13d837d110733cc1f5479d8a7e17e23c9cc8b15950c365658cc71075065623184c7105a17e428988828093024c0ca403f807e0122151c30d04c20a8a221c46f0885179e05e83fe82c30f242fa85f70bf216bc2be851302c1001e10f80068b831e743c945a988ae179a283c2c100460132004c5070576329c2d480090002170264fc06114e9321e01d8cb3016d25060948caa915304a428f4139884604e211ec23d12820e9c4a248579152215a61cc291187102ee01d80ba95db0d0c1384a1f95da287a49fc1a3039524e609b8c9e901734bc31741ad831e06b211ec39b127d029611e80a48ba30a2419f8354827304e4070441599d60b421bdc0ff03410a56132801a827304e420a837b052a00d409a8938882b114425f80b109ee12c4259835507e608621bdc5d10272202c20a8127026a114425f84f709e20684165838f091e347c64386fb031e1aac1bd86a4882b04e414ac451097e13dc2598caa82730a5409c8cdd097e114427b84af07ea00dc2f38d008273337425f845109ee202c01a84f10ba6096409c801901fa0b74562429588a233ec20a8cdd097e13dc25783f5052a202c12c815b158924e649c83c499f7337401a8cfb1a03174c03c4cfb806a01cc429813899ef02c467ac35519bf12e410b48a99a460dfc4544cdd8ba2094a49cc32d00f120fe49c883e99a30d7453a4cbf89661792633c48f0bc931965ca8c65056e319a458c451097e12cc27b48a9914a22a41bd88b0993f325c64a8c9e994b098c64a437586ea343a107ccd1041d24e6533818f1271327e0548216993302a400d4c95840a081c00d4c39851230e2643c9d91a3d2d465c9835d16a131fe367837b0da905a60218168987302c454c8219040a006a468c339076632fa42bc85711a1308e68b84e8983f19cc1d9867096a70c7c63f486f9aa221bc3894aff95fe349a592c71f163f0eb438846c98d922c4e34d82290c892c4611582350c552c366868628813b027404f84ba9113131c4444379863a0de2581c4bf0c05287e2648a1e86f309dc1bc8c7095f7113c3014af787361952573ca810b5a322c41649978736265a56cc5f50b5e2a8253bc68b044619ba4ecc65106fa193a37dc6fb06fa1b6a378c9d907361b3c1bb86f093b327641be8371130d27664ec837712f50cd619a851a94ab169c1e2420b8496082a524cc2316a60aec60f4a418d3608943224a0d898e133448749e799ee2bea105c20b09ce34fc57e420b84160f0c0d8476b8ed60d424edc71d073a1bba4a1c4ad1975082e0d8820b1a7e0e1c4a149b184c60ab24bbc2270ce525a61cd83a7116d257e4718caa92a308ac475494988c629ac54e48fb929e08ac467450184fe140242ccc9910b123e634782230d7923b619c851087f711841fd48c58b5e2c4a42fc8c510bd237e38e888d87361bfa444c4d109a6237a442ca410736281a441caf7090521e61e5811b03f62c3242ec85d0736337242ecc8713cd13ee38e839b12a213ec468450184f625da0d8c29b136214040d88a4910f20a6c4d885010362292442e8883053614044d8843513d521e6101885d96062212280c85d0406140414d89b11101217614d89b107322394280829b13622174113887890bb220c42e48818d26) (q (ReplayFast.packedGroup 6 0x2e7202cc05906520b0c15f8ba2865331ac1628b9880b301646364327870e0f0218bc319090d0c4e6af8c82861f1154662430b859e06c2184c4690be105862348161161d0b9622d8cc4859f116c55342b187921fba151c4dd19750a3626085a284df134419b835f0aa617ea02cc05918e9073e1f28a87039d079e0f38a6108d629920f3c46308d2297a0ebca6314d2118453341d387922c3c3ce8acc83a32bfc69486f4839f07f410841b387de10aa0d4c9431955069e2268aa68013112c004418d83fe146a0bdc11b0b5e159c24e83e482f308a433441698816056a0abcb9d05c62e6a0a9ca91184100a634382290d6d009e00f802700522dc20a7c5bd055100560088015016d053630f86f9014619e20a2cad913b9042e2318d4c820b063c68a409f813e2c8a07ec43714f608fa067c5dd026a0122065c03300ed03162de82ac818300640cd400f802a003c09e40bf8642120205ac4f1104102561468354812713343474091874e25ea047c3a90ef9022e00b8013016902261d68a2080db28441d88a2480cb28a450a8a4280c712fc54a4061853e100202ccb4705822e92028c3d707a210a2027c2731459013619e8532809311641fa404583d20962021c1330166086201fc44d08b606c2018cc8f19b10016185808705c60e5c06785430a820ca429282cd000a01b2017c59b086100261e883f4800710242518ae508ea10a4137844b07e900065e28001165601845e1803100062efc0228bb706162c6402a8bb500260aac1fb8049158e013a000c00100c22f0c0188003177e01145db82c1177a128c297840906b22f145e38baf0112076464f8bb0800301845e1800106162f12000c061178600c40048bb300022cac5d78bc5077e24cc5d88045176e087c2cf817b0a76095c66a8bbb005e2ed407b8163029d00060248bb300c22f0c0188003177e01145db8001178e10242518bbd007e07540e88bb9177605345e2850705ca0efc193403f80c22f0c0188009008a032c5db400180c22f0c0188003177e01145db804303b232e428b8507009a2ef4000826305520d640628bae806302445d9400987ee00245958003177e00c4155400987ee000c5df8045176e002415587eb04c62f045de8065004605ac01f4009808a2edc0a4814500a20162001cbaf012601845e18bb301220c245d88c9f008a2edc0e88bbb00c22f0c5d98309012200245958045176e00bc5da8163043e000a030c06116562ecc0228bb715162a240458bbb03a2023c031408b830e125c0f88c910661018e5e280890092018a044c313012a2efa031c045176e010c1678ca7175e24cc02285b1176d01860228bb7175e2ec40308ca70b3d01865e28bb30112018c5df8095176201840228bb7008614645838bb501160b3a04ac317061e2f1c04a8bc0811701145db81d503a2022a031cbb100c22ecc0448bc5175e24cc0228bb706260d7456d816919a2329c5dd81d50a322ee45838063176902561358ae481172ee45dd8063836616fa028c53100a1014e08581a2808b018c404808b177e014c04a8411178e01145d7409582ba0064155408b975e24cc56d8bc480c714540318b2b02fe014a031c05302fa05e45dd8bb50116025202cc1a7175d014e02d8bb3175e2cac02c808900a62f1c0ab80fd176a00840258515101202fc49980c080a7014c02cc15f00b2057c02d40599656055407e8058808b057c5d98bb100c205fc595804500c604140c64063978a0c5c5d88061165602240228cd102a62efa022c1d30089014e0aa8cfb02b603f45dc8bb500c6075c08280531655069e2938bb0831b03f45da415380c2327c0d38359004614bc5de4105976606a45e2405382a6014a05fc40b06b200641588bbf01270d745e2405982e22ed2022c17d1775000e5d98091008a0fdc1fc8bc700062f045e2835d176201842c78a75177207440a68bba808b03dc0a78555194e24cc05f403180260152001c03100062f12018c091008a0c1c032858d177600c465c8c9d05462f141ae8bae800701941598bbd04022eec0188bb301220c24022818d000500c60e781d103a62ee45db8bc7020a05fc0ab400397660efc03282b3177a08045dd803101220c24022856100b22c640af817f00062ed45db8bc701ee095c0e883b503ce0b3c1fb829f08fa11e429584f90771013e2c68bba8007158c0018b2a809301845d8400383a6024c0af82bb00062edc23f830902f22ed4010804f0a3a14d402483a30655158e0e9847f02be024c0bf8185176e2ed41fc8ab119ce158c0f382571765101e2038a7c968f2d1c5cf82bb18e12d1e15982b717552afe68f8c7f157e0dfc37a448d86fe12325a2c039016d26d61cf89b481d7035401383bf01d50d8e1b283630975240e115890296172c2c38042e5968a30541728bc2968b0ba41708bc096172c2c3404ad7867a33ba541ca8317fd2aee5ed8c2b01b2301a053cabb014d28d622a859a928f0a2c56b85a88eeb251c1d28774945b33cc5504a278f520e9451647778eee25661d2839f12b11eae51a87ab073e289a0cbc51f0be600e40cb4b4380560392592c39b0ce52876209842c8f83210411687c090df08cc33a47cb84661f2a177c2ef0661211e1be866a872b0e541f1480382ba06220ccc86f164a1caa0cbc197033204f23f7c4d71a71161e55784128a43045c540429b8a42) (ReplayFast.packedGroup 6 0x118c61d47498ff60ea43a4434189720d0419f895e8f1725f43d1839d0f1525f61cf83ab1371258e115860d074a1a42490c4cb099a1a32464c721074a187237bc97d0ded206e501881b159e2482422c0b10ac60d5409b89ba8f6b096451281e90026352a3b6c76d0d311e1e4c18079837a01e23b6c22d0c851da61cf871a8e9f1da43da874f159e1db2386c787075626d21b8c3710e1911d623a84e28ee708ac4228962899313244f0406d80da0ebc50c47618ec21dca45cc69d04561b2a45ac8b511720e9c4644a25942204b409085da916b0e8c1d088b494430d0c1b34a1f89720d9a508ccab043602b464a45db992a176c10b49f78d7e1e7e1d086b88ec308ac3b083a50f3d25b64b6822b13db1a2c1d4860c92db139c07983a90d711d763ac83a9112d1046208822b12da23241d2875c801f32ac10b800f168917ee10285fa8ec31d6c1d1876090ef07fc43b49e18996133446d49dd84561b0a228c39d0746289209cc4bf08a232a409c4765919a0ea43b249bb824e32223d2c69904561b1a3c6c9bb0f1a0e743d249bb87560e7c4dd49c786fe1c9a4d9c289040a25fa4d5c699044e19f24b8c4c112e12696317822b0c55266e1d5839f116d1f2631582270c511d0e3a183ab0f91266664a899792fe085a3cfc3ab11711e1e3cf839d0f0d259e6988966932b0ea43b4496d87522f62481c90312d9264e11586c0932327dc1d08a4690330df437b4817902e20624c7c09d016d260e01a803901c904c625f84571951006e1a0801a82470e844c1401b8262048c00d43d587a60f544bf498d873e0eac4db4989891e04324c3c019002604f24c2c33d06d1260664484ba92ff02cc4bf492787360e84493426184c20d424bfc0ab003525f61d4839b0f3d25ee1c583c292d70e8c1d089aa90af25ac416896c813f17cc1018cab024204b445484c309e6027c1eb8d2c813f027c677484f909e089c42b477d898e0f0c12c836b03b613a418bc5e90a260c5c1e2477b8686200237ac6f50ef61df24bcc46f06a116e61c085b892eb352436a4943857e0ebc1d98988911302c44444545831e1512408c6df0da720444a18a4f0da5245e04786e0911322241a846d38d9e0e6c369456789e2159a074c4f101d1155e48b86b6861f0c3c26085568a7316b429c8d4c92e30cf44004943928618423bdc39d0ef51dfe4b8877f07321df24b8c3a50da9023e0478943873e1b4a047c08f0c2124f649e83ab074a25d249ec77f07461dea29ac3550a6a0d0419f8133024a006a01bc037125524ee318866b05c30894343415782ae2b0c17082e9167524ce17d80e2811f093c047491983820962047c6b7011e245e33582230d0d244623a8b68914f0e1c651408f949e023a452c03d07bd22260588cde85f32154048c3c505f20382047c091049a023a2fdc0150431023e367808f0bf6024425e8889034f0b3c0d3820a91130e6c1d3897290ef063c07e485586620f122d8c45b1951127e1128854812316c4048849f09de335a409c4b7040a0e5e0cd8396902319ac11386868f3313bc292477589de155224fc0910b621dd448b897f12f622943f78811093e35244be449f83fe0e14663897913020ce424f4775932e02442d888770eea1e641cd8813114e07fc4448cc7132922261e5818f047e03f42bc84610ae2264c540841f022e1f6224fc4d90796063c24f48778b6202443f7c4ef0f5b12f4648408f8736023a0d6c1ad150116c612785fb130a16c449d45fb873626642fd893c8397116c03981ca8f330e6c4c841ad835a16da3bccaa508be2c6c1e2477587362462238c3d708e2111a048c09112e60e6c4b846f587560e7c4b94091873a0242378c4c1016914064c28501134917ee11588a68bbb0a141a745db815a32622dfc6b70dbe16c6115868682af055c59b458f87e2166a1fdc2b718b50a061e683fa84bb09741404567889a179229ac5350431158e05885350bb5119605884650bb515865c5816316f5155e05a81b08aab114c2f2452f82e614ba2a9c2b71879150e0c785c48a8302c41aa453b88c230ea29ac4b906a90d5e05883568a630cdc26a83c904f60e521f1c3c9053e0f8c05e8acc8a5f059c5c4452b82ce2dba293c2a30855149622a85e48a3b1184240451788e22a92232c4b906a10c6e232831b09011456552825281b3145454140d381a6036406a8c0c81a700040698be28a2b2aec06d80d317a906b62ab81ac8a0f141c1d089e08a0f28941cd89ec8803132c20041539522054c5e782e9184d12961bb870c894704a410d449d93e6294a1b8c3710df910de21b878d074a271a1d6c3af075a26320bbccc102ee345223fc79907522fba051c621014619f20f3c3750dbd075e0f381d688df12e419f834111c6176a06ec3c901b90c1e29984b50b510b8e23785028107020c53f405f85c60c1c02f44438dfe188c051867e886f0e8c1d587ac88231dd41d483a10ef107160be82210389039e39386c701ce1882029c4ad094a12cc25c80528803133426388e087eb222426c891087cb0c8c18f89b28617069c18543d1844a05e21e0c4c115ad0ee62788d00876b07b466e43978892110a1aec4e706b90b9e19e82e686bf1374584435d898e287a195c6f111bd0ca65888b128587098c1368354857f261c4cd83b1131d08c61188876856b00e465e405980b22d1c15e82b9056a))) (q (ReplayFast.packedGroup 6 0x1b4c18782eb0d15071e22a81eb038d0f6e45587f90a7622ba1eac8dd11b614ec3fe439392821a3434a81f9066e21aa1c8c22b06e3342c0e584e90bc616bc68589e7001a0dc444b889911420cdc1e6851b03f232ac087812f1076227a1b8c5af13ba0f3435c86bb066e063434f851f021e04bc41d89928503266c3ad839d0ebd087623785408397072c26484e90bc616bc273821d0b7e279c2ca8cf7039a0a04087827307d6264a140c21d0396132427485e90a7e178c2d7846f016207341aa827313622d0c140869715422364187829f06220a3445d839d11c90a0647e8aa1120907360978280838f071c0e68c8519d508760e5877909ce16fc26484e90bc217a429f822b13ba1b1435d83cd053e0ffc10e851106721af2079c4e701e5033e1cf8672809316a41ea894680872a640678049096e010a187c90111fa23fc13088d884db0ab4136834e812b12e404a42f189e60c3a166c4cb07e905862678160850330e44224247865a222a029c24700a509d666d82f484c313541404221927228420e5c00d13cd07161cf885a834702c413087b482ff00ec2d24081894602cc45481e9010205fa065c6b906fa1ada006c00d0252147c0068045019505fe0f484a302521654059837100ee0712065c00d019605fc038409b89ca12dc04d8c9480e3116c09484a3128208140d185a500e224fa0d1c1a303950206094808104420dc20bfc00d0196116c4a084b31989032e0bf800d0832032c1498941096e12e44b68a25054e0b64138417f82fe032c273838b059905fe06584e707160cac00684190526250425b84b9094610744088129080213a44b685e9144a02b4289817f06e2076c3d288b9090e252418f86ea82ff10740e2840f02fe09c41778058819700344a084a30252165405980cb04ea081c25684b309720d3c1788a1e8197003425180b30252165420e80cb06e2076c28a845f09ce20444f089210f4a29ac27440cb8252032c0e24371825201540c4431b896e12b423b8412859b0f0c45a822b0f3e0a6a13ec27b04f21b8a13ac3810ec1082627084ef0411003620c800c84c311bc4ab8a24801b1074006424587561b9210ac3770d7504461ed8996801b00342738245141a0984088837109d2178c10a8d2d04fa0e844bd8274822309840068245141a139c272809f1022044427485e3042a09f41d4874f144a0a9c1a1836884fb206c46742619a5a09840068245141a0b3427485e3042a09f405887690e9d09f61a08217043612cc10385e504fa238a130c341001a091450684e7013e204413089c709d2178c10a827507460e943a780b119ee16545128273021e255c44189cc859b139c252881084eb20d452988f7159e24c2122c24f001a09d447d839b048909d6208800d059a094413a42cd898624ca13ec95708b909d6554827509d209142f1839f042a1d3a13ac4a5011d09164a8895c841313f44c04145840617cc055897082230df437e409b854e104a006c1450ee6082469684e7102225ec1c8800d0efa2c144dd8696801b10041c8873d09d217a428985e30b86085418d8735145a13fc1e5827304f209f413a810f19ee32ac0fc851b013600343a8839f10610036088800c81371dc41cf892e801b17240c78439048a0e4c166809b0c0a00321c8c3770e221a9c34686530e0e1c2c0ff818f08c60f2c07e42098ee6139c408814506ea0e341048391160a09a21c8c391091a17ae4478a56891b100427485e30b5e2a8c380439193f60e84525420986820d440588208828b051427388110ee6098404f8391091a1df42f588d3073623ba2f5c4cd09d2178c2d782150b8617ac4428aa3124a207c0ff818f087209141c989e88bd727ec1cd8a36891b17ac54e85e30b5e1234349869715461a2a246c5eb153a178c37d848d12991bee54e85e11916131c11588568bd7240c34e84cd09d2178c246822b12dd123610a85af154621321c8c37d13b2206437d868b0d4a1c040c784cd142509862728381067a2a14173834f01560d9c153826085e3130c652880084c332944af414589ca139c0a2838f140617040a2ca4f0ee6139c408814504131eac5828a2707320e7c3d84145867a1394261836b06fe12342f582610d22195c39287210e5609cc055836708c60bc40a285c5054e0e440c782090d511dce1278772924f249c352477384a21dca4f1c4b912ae0252414ca25050a33da3b9ca19011e27843b9882912fb1a3c48fc39b0d1520a626684e90bc6247c1cd86a90e320bac4be8828929b08ac38c839b12991dce26187730ef224ce058846f19520d54499845c8ef31a3c1cf860c8ec71d8c1cf88e48ee728643b9808f13c2133427485e90a261de24f0c3770d1a08ac35d4773811e139c4f0838d13c61dca48ec8cb074223c23b9c7f3102e133427485e30b5e08543b9826915462b3c48e49e393c625e605889789433093c20849ef92fe238c10d441193de13bc261841112da0be427b441189c2139c1c78411140728941538a2093df0cf426189ef01620d5451284ef050a34d24f7caab13c50256102897f012a32524f1c9630eed27861bf829a937708ac36249b9845608f24bec215159d247e26684e90bc60854426cc2f0d4a2b3c426491d8456244a463c817118e33340c78926918f25f40c7891d0732247a3f9c8c707421fca4dac9df13d525f64f189ee8f47) (q (ReplayFast.packedGroup 6 0x1a1a24ac42107160cac4c443d3865a125427b82d9158908de01c810109760ad41e9813c81f305ac07c82370a5214640418bf105822fca0ecc3f30a7d07560ea81d9171d02162b7856d1012152404285148c5f167c12c42bd857a2e2415c8b84857b0af41628c5c8c0b314c15b8c548b8712cc2cfc4930bc9162e2598a3487f7281413b89d287eb12341fa40f181e20fea29fc9c905310c1618282d8887f12b425b802d131d007600e84e70716123421f812f0bda169401d876708ae0f0c3c040938bd214fc049443f803a10fc246451b846e03e42b78b4f0b162d7a07ac51b043e306c60b80f51795150661b8c3301ea2f9228dc23701f214a45f38519010512362738429001a10c217bc6df0e7e1c3c37f873709aa0cdc14f83cd08c2064a00ec01d08721bfa0a7c40d029d007600e848d003a0bdc28d842a82e705cc0b8816b187d146e00e843f87aa0f3a1dbc17102d630dc5f28c43188230cc06a83b6875b2dd45be843316d900865b98b7705662dc200fc1870a36007c010854085ef0bdc20183ac87f70fec5c44403849e11da1d6c21b0b4a004c65584b7095a12cc25c801d09862abc1af42bf92860afc1d689a285ef096400e82f7087e07c420184dd037e04cc65f84c3042e02dc58b809c887f07c40df843f197e085a21fc133037e137466584c3016e10fc2878405158a027221fcb31095e17921fdcb8305662e1217bc01d085604d41e7418782d603c607882c105763162078c3fb18b901fe5f682c117d5012e59b8b3d05662ce2019cb9105662e4a00ec59f04aa0eec0af820d04b2060c0c3817d0436169400e803301e208ec2b7852905ee1464571804b010601fc5ed8bc9087e2f72078c5c30a9203c22f8c45d0bc9023611d85290a32012c041808d17ee0adc5fa453b85820adc612451b847614a428c8ae30106146a078c23b0ade202428a853b010b021407845c98a1a086a2e1c56d047516e601d803d0435167e1c4850d035115060118be88a772cb459a859f165d146e5f182bb17c114565a48b630b3e2d62288c45d00ea0bfa27fc46d06020acc18844e196320154059821a859b1c3c3a082cd0997118c2f842ed899609640c18a99195612e425b820513de09c417682d889970fbc22e84c9869a032e14280ca894b1ca41b9870e86830d041a78351050a02ac04a895e891b2bcc676821a81130cbc02c40658112019223ac4b704e1044625b83d9022111be1e6846110ed11561d4839b0c3111460c7881c88730ea41cd87a680cb286c52d83b300c9022650a808900c90e5613d8337072910d61f989b319551046040804308610fd63db83a91409010e55a834d00850f5655a813502ff05fc10d43cf83e209621c9c9e5073e1e5a049c6f501260f541e783f507262f4c1cf879087eb26bc1cf878287b711444db839913850f561ce83ab0f521e6c5e987a0879f26343c44393937e25cc5e989b6872319b4148c39d0ce5071614883ab0389024e2658093073e0e743c1437d86fa1d5c1cd875486fb0ea41cf886086e31d1c1cf87e4865325a43ca430f89ce04e2175c9b513be10d2148c753073a1d5a021c13500861d2c2e88291192908561438c948197025410b404f809e032c10a868b06fa1a1a10ac0cb009e0dac3bc888913cd032e11582150196013a10ac22b04290b9e17383ab073e1b9a173c619073a184a067c0cf0c1508561738aab04290b9e173804e842b013c10a86b685cf1afc1bf86b680e3278c10b404f809e01c4588868480e3013c0384221879e0f020f5c38f06cd072e67b8289044101c62738329045a18ba027c04f0d2e013c0e5807103d60b9c1c9837113ce0034097839105d617a4187851307aa1d221c8c39100921d721eac7650d1614ec4ca439388460dc21c8c75907562252173c04f13ce072c1b881eb00e227b42dc82e7051232544a04371809e279c00681eb00e2072c17585e30b5e25b42dc827315421d8a187c381009a0a020f5c04f00e2258c44e83a50eb107363fd839b0ffd01c6027830f00e2072c4f381eb14de0034345839b039a024c27441cd84160dc42f185e90bc2170c2898c8b08ea0e4c0e68b05100e041448443718fee228c4508177112101c618781cb13ce07ac537800d009e11d461185e1191622a41b883a700e20e421c9c90714e6243a1c8c8bf117a2b2c4614371919e233456588d2861f013c0e589e703d60c3c537868b074e0e6c45b877504a50c3e4f3820b0986334c3cc825283d7013c0f587f285d7330434a41eb949e279a0e6c7f50f46224a027c9bb03d608ac0e5804f039907ae027896c8147028c37e41cd95561dda027c22b099a07ac27485e11916178c02784bf13ce00340e682eb061e0dc44a98a7312950dc61cd895b14e62582187c30f05f232a2187c5c303620c3c1b883a1101e2594082891486e30e844b3430f901a253c4a5810512250bae0e6812f08b21d9c110828704790876191851c83d7108c027c993099a13a42f1804f0b5e2a8c3694177831e05da027c82313ce08ac26681cb132607ac0798959009e16e20f5c04f0439072e0e586971376072e1b8839113ce003426484e90bd214fc28981eb0396108c1ea83db0f4a098434a41cb93ce00341c881cb07261a2a0f5c9e7001a132427485e90a7e178c2d783910396139c1c581eb0da61a2c55183a711762ea448e41eb8992) (ReplayFast.packedGroup 6 0x117420e801f0436003c0028cab002226cc1a681a909661794059820513320a1422e8263096e12b425c8025004f122450e4011803e32ac25985e500ee01fc0c4849308060044002801f001e086c0598cab040a266403f807703120204049850f09661794249807509720d3c1c3836b04b6147c0d084b7095a0d1c106841308520f84024850f04aa140c01380850f15009e01386f48127020403f8077003e06240078cab096617942498005043602cc25c8205133212dc138851108320aba042c35d012613a2040c077003e01fc0c48011001e32ac25985e5092612e41a78387000a0c6417682af001a093c39f82cd0f6e0e7c51f407f84b2007c65584b30bca124c008800f003e32ac25c834f070e10c402482e680ef007c65584b9096612b4012806982fa0962012c4c3155d007e01285df003d012e021821f0c461bbc330806900fd010e0a9878f123620544de818f0192306200fc005004a003c0088043007a007c0408ba913e9007e1a6801f1162085a021c011004a003c2618043069e12c424883c6808700940088005001e33d410980ab09860e1c28a8ccb00ee0d2c1c3804b048e021420a810d046e10b420680f100861d0c046c21f0083292429d8040810b332c03b8085130e0434180846d00ba0acc2914085848e0b6c6658ac50926331203bc3d304b100960078085007a0204002800f0022021401e808d01320d0403b845d0bca06d401281b8813300f404684c3194102361a682170966325426485e505121172042c00f000a02141a784ab197612c42f283f108620d0422e4085801e00440028085025e0f3a042c3870a1a10c2025c18104b100460088cab096618bc025407d8b36124c12c404b801e00446558205043602cc00289990966012c4d982850be1012e0088cab0972003c1a7800f002232ac102821b0166001428f81a109660954261820d071a139c27b83330096109403a83bf02fa117417f850f049e1dfc01181990a91012e0088cab001e081410d80b3000a147c4cc838d098612cc27b833309ce096c0d0834704aa0834042845d00fa0f8420b82af02b224f4013c0f100460084025816301ee009c08f854d0a9e14a42968239043e29245ab82e9050502160088cab001e086c0598005098612cc27b8333009202142878510810b0044007838d009210ac28f8cab040a086c0598005133212e425b84c3096613dc19984e7034212b412a820d04e2161c179847702d2023c07880230042058c042404195a22d52008c01100820e34043806b891e18ba008c041084e0104002800f002232ec21084ab094e12b44c38cd7042e02cc57c40118082106c0028421130e0ab40208005084201ac007801f09d6130c04c808f057e1284008842101190266210801f09d6130c27f809900230044080834b07bd0266210801f011b04f40598cf4804703c40c3802280d7125c12c4053825e10a2020c50d001e014c093813700d6014c020800f055e0ccc09b812707e20fb412c818113323224182827080a710ac020c053001e003402082a306823392043c09903cd020e20a814e80a70104151800f00a600f42188081824e01ae144899880a7003c02082a3011a02cc2188127191232d2021c0f102ce061c5c98c6505662e42020c38d083e00141e7401f807a0d341ef4005801e02040418053000a007c0d4842e803f010c2154005801e020c65584b300a602040028063037e007a002c00f0106014c04081ef08b2007c0028258803f06a42184005810632ac102800f0102055402980050a1e093c18d4005801e020c0f78cab04360d34059845b00ee0814040815500a60cbc0d2801f000a18c200fc0831956003c0f7808104360e34273834d036e02cc22d8077040a0554029832f034a0954106801f0082017e31d83990c7101060b183b717122cd45bf8b4d16ba2e1c5b18027010e0104035805e803f09541048641003e10241d680f50a81007e00f802084130694002c3b7000907be65582050a3e24fc655821b016612dc2598053010201dc2d487ad0861020e0418135001e02040bfc5d30855020e007808302fe174c099812513320994644834f037f0e1c208417f8106003c09281331332099412c81ed030204940998c8906aa06fc0928133026a020426180ab0426082468d832f19420b241c6859b0a460c0423682b3057e128207cc31d06461bb2041c08304b102661ba84a4811b337c1a94083801e07b40df8135010210c40928155158a166a007c4c3001e13c404c8083195610fc10d408394f20262011c23b0a52146407c808d0106008a04cc2590132003c0f781e90a3617ec0bf8cab0a3e086c25b85a500260aa42b0824f092915860f7841f0716204402c85670661146e0c18098892b066c23c82d4877f107c40143798a1e1024223408581e2007c11d804b15a6152428d8085077e087c5ab40eb99022754504837914b1026600784c3016a1252002c5610132058c5ba8b4b16b62d84599800516ed02665b58b63166a2d740758b88800b026406a80048a932e8456e8ba68047008c10f8bcc8a7f181c1d48634892b096400780e903e110760f7841d100500ee01d898e803b2de462882bb189d003e007801d04b2170c6554053876a014c655400f803a003c2ef8cec801f003c10b84b30c5e0072007c01d0bbe084c2e98495001d145631886df045a))))) (q (q (q (ReplayFast.packedGroup 6 0x360018005070a0034017803b04b1010e1538428807707c40c1800d800600ec0068005070a2aac1ea8430807709640f8800d84b207a4001804b0436333c65581db096e12b42618043131e00ec009800d15662152006c003000a147c65581f9070a10a4127800d05ba01ec17f831910220fd402989ed0dee025411f85790af615c42898aa3090e0e4a04ac83f031e134c265883c80f7001400183850852003423f405392460ea43b7404b95560012021c56710a9000e001800f896632ac00284a709e212c40078cad06d100be09480a4801f119c20a817500b9000e001800502121702001c5c1000600142aa800f005e10bc1538111012a0f02017c00f00061554002833d09860d04264836515aa02ac021802f056a084c2de4043854e029a007c0030aaa003c2178555000a010c21885ef04260882021c0490861003e0018555001e014c017c0490851003e00183410992001419e80a7022209c4169800d0f5d000e001800502121e02001c781005e003c0c18005067a026404f87eb005e003c0f4807b03b618bc19784c30a3e32ac2568081085205f400182f5069e00241b5824f127a032c34d873b03ae010c025821f1719032e61185e90a2610dc243832307ca0e7c30d409f8f020264017800f0c5e00140c18429043632ac21a80b3096e002464a82d915d90266007802f0c5e026400282a7014e027c27281e9065e130c0c18419080a000c6558293102212e417a838f157e0b5400682d701d631f46388c6118f210cc1fd40a782220f04103820513dd0266007802f013200142728183195612e40f54099801e00bc0c1800f000a04441e08207040a27bc00984e5143e130c017862f04360d34576817d010a093c2eb831a801f1e04317842f0c5e029c002862f001e084c1108430801f003c655402f8f0218bc0028099019617b4214821b025a085c0178c948197026431780cb040a084c0c4815d0c5e0264065800f81663254256800f0009032e05580b3000a13b44b88428813318bc04c8217040e086c053842d0ba2325a053c217040e086c0028431005e325a04cc09904260814317800512fe10bc25b84ad067a0a9c1b3834d08622bb400482d8814b04d42184099815602cc002862f12e210ba049c2ab06d1021627284fd082502062dc8ca480ff181c1cf863880ef13c465684a709620da203ac2a5157e123a028c34d190d00060538191056e0344000805101aa3002035c2c10576318a028cc09056e302a017c4ad001f0a9c4c24005800a003c53c821a800b003c00280ad00a9003e002800f01bd009621283ce801f0014012800f005e01440358389015a01d412c8077037a060c0f8407781c2001203ac259195612cc2cd80e10b2e0f12035c4c919ed0146002805104b2086c3c380e480a30014056802f04b2014403c80e080a3096465584b30b3624ac070402f805e003e00781a91976129c2c7800f03520a8c012850d0855009e05880ca801f003c0028051004e0fcc1438a10804f00941e1808700a2123c218834107861794226802680a30094002800f00820fbc1e1808718cd010621889790525003e002835700820f1c1b6848f001e2acc0078005156a0d5c02083c706da00940288515025e13b420c80090a3e07e436d86a10db20bdc36e81770c9d0146002804106ae0f1c1b68025049e0f1c0344041878600141ab836d091e00941978ab3001f0f0c002800f06ae0cac24785e5089a0094013c48d0061003e1e18025065e130c00283570656123c27b84310a1a00942148431000a28941ec80190a3e204402c850f0812103c0c481e90336003a012c025005e10840138005004a00bc2dc841b00820a4c14c825919ae0064132815d1589010605885950992085c213858b13e900be0028a4f071500960138005004a32ec21084a7095a335c10b80b1052500960138005027200bc0588465004a0d42017c0050272009c1958293091e1552013c02f004e0104002838b01620b0c1544027805e130c05a8005004e106c67b83890bbe09640ad83d30789009e002838b0272068c058856306aa14d425584b1096a260c2f282df004d010620d82ae805f001467b83c303a201aa012c4b1067e00f4146829680231b7436683210da9003e223845c800b003c27084c3000a02d400840218b7209944cc40118022001400784c3004216e40178041004a2a64655851f043608144d98341052a10a40288259102210a4278819b08e202941e3808700d3008c0cc8c7a80a3113c0f485c708160622020c34d0b9100be010800f004a086c1a681a8804703e4393831f0dd100860088005001e00840288025001210a46558205043602cc4cc84ad0972147c27885e5089e01a40cd837904e210ec20940218022057c00284f1001e095410684e7083e331c0128cab0a3e086c0d484b9096e08140598387065e26641df83b90b3605f4495819b055e24f4138804101e210ec011821f004207542d0814a804b1434008c005098602d400880050436003c0128431086a0022012c00f043602cc6558205096e12b425c851f09e2130c0d48025069a00241dc859b08562664017850f081209d4223402f896e12e4138843b1661004600284c3016a00441e7401f8c9e1a1c3668a8f0c21004600284f1089e04d40174005801e001400f8cab043612cc10280b30bca266400882851366) (ReplayFast.packedGroup 6 0x4b40908c8909e625042f9819d0156035c25d812f016a326a011c9d707561ee2000c001000d008603b850080030084040842708fe00040108081084e2aac672402190aa1e0442a80010102019a004c08514b9000600485c10042000c0048001016600b4212842719460b64157832f011e0d3402a80950046010c01a894101123252021cd450d7d00d612b81f318c900b60408ce48043128c00084ef0986003c00ac425084e34d2007c08113b5002601a8081114e276a000c0c3002a00240018213040a081c00080b7005a204c02140098002002454680d280130054251881310a9000600a820509de000c2618009084e05740008213016613dc227805503e60622000c0030012328c1c38015040a05741b58425011e109c19782af0946066c10d810f025a2d9c0c28023000209cc0108297001e117c034848101ce030431040698b9a173c2d7857307d6021c16340018002020c3064009802a081403482130012029c0e38428814f01a400a82050012204c214406981020054251881310aa28aa00ac21700d200544a080a7010221746518855071101a610b80b3015613bc26180691946136c1a580d7097503562248cc480d3020403440d381022172068c3e914da0f2452f40cb873a1c72060c0d31861002600480c1190d030e22785468023008c00840c1851225fa054c4970829029e17184a9072d029628e82fd1315027e1e483fc8103001c001804f098602742ec8a4f0101027600180f3073e1af4115868e81372684242404b889a012a04cc657074a182204acad315820b042a940878e0e0a7c3964085926a063c41b4075851e0852003c4c3000e02d403a8cd31a590106042891a800f01d4003808709e6010417c859a808301d428f812f008210a2040c9b906510106003807504062504105800700ea344c20f88df012a100400380750406147c08784ed144a344c20f800309860cac1c585bf0132110402083310101026622f8c8d0e0232cc39a4095800e130c03a84f30406147c2f98a25025a02a43bd4087800e01d41018d13144a25040d880870882269a043c087084e107c23c4087800e01d41018d13071e25040d8851f025e289427980030986061441084f308521024203830b04ce021a042c8c1102a2b3c4e9403b810a0e8424e89f3007617aa049ca0508a2248a042c08513fe27f2046cacd0f3a2b2a044c4b908e900260978008804f0f740608026810f02242df4085941628045034083811a03c2040c1850306020c02c407780ee27e413b827b139d01de13c827b1359001e00383c300ea080c2f9851f025a001c03b8387016e25041248cb109e6130c275809d087a166a03bc07509e6000c26180810b4601da040c0750406250400383c509860cc4696807b89e2030a03cc623073e1c7203bc0b5009e01a631183ab0ddd001e0038941040601d2033c10919c9001e0038d2d00e9001e07485c10de2001a025c4f11989007e34483a30d21001e0258121025a26641ee8c8909e2000c261806700ea080c2f984bb000a3224667833303e601dc26e819902ba11e4157844109d6007c0348023057a2eb4614800718d101de043838d1022177403440758006094a033c00300960484097812d04a6080c2788145098632244cc83dd0976137c21440538c360e8c309404b8006147c129404383e6200a01dc469149900d622a8614805f133c184402785a61112007c3dd088d00364e883ab0f65001658c80048007003453c8002801b000c002c5810435000e0028259000612cc655817500ee2b12001c003001a096426184f714aa0be2006c003000a00342598217195602c4007802f084204d4013402f800a000c00684b3042e02c40078cab006a25040178ccb02fe12bc1538b17165100d60028003001a12cc10b80b1001e32ac25384b1004e109c4c3841b01260012013c00d096632ac12c8183079d003e1c78074801b000c002800d0a4a003c0e5813508b22ad41a28cab1422098c256859b03d5003e0018005004e0034017800f068610ac15384df06d100be50881250266176a013c00d0862003e0018005144a04a44a081e900320d0c2ca84ad001d003600680031566072c4d3400d801a0962007c3bf031207ac2078428801b167c006817500060014261800f042e02a40568183027a040c218874d06c610ac2d58084801f003400782050426060c09e8333114a00d402582ff004e18c402186cd0daa055c0918011062a1b5a013c00f03060ccc10988a5040a04f401a82ff02ea12dc013829d021e076c00284310e9a0dac017803b0b22152c2d785d507d61c846618990809700340ba84b70406060c013898714e22b9449b40438d9e1b3413f86d68077008c163402f84fa25ac4f582771381009e218842b0b562cc2007c003016233dc2dc802700f2038a006c4c30b66000c65584ad0972086c056800509860034557842b0b56026a006c003195600142ca851f14220034102819b096e076c20f803b06660204135824f08f2111c4ba804300ce003c4d08323090e17342ae88c7035e205a007c04b005e003a025c04b05d6231c40b820f04d206bc2ad810a8097291c13d89f080870bfc4d3403b995612b400284b906d100be17588c7041e09a423185c4801f291c24e8931106a150c529400d895a12e402181ea8007003c00684c30006168c0028aab15d5)) (q (ReplayFast.packedGroup 6 0x8c08d80bf0062107c02185068077000c053803b017e00c201dc0ab0046000c05389a70b8202a40d28cc70b36107c13481b1118e13bc21384250076043417540bf844e1fca055c003014e02ac1198030815702a40d2815f0156269c2e08cc70b3606c409f88c719da0b2a055c003014e02a408a89a70b8206940558031198e166c0d888c7033e2bba055c003015502c64d380a90b8211342298457007e09a404d82eb124e077c08b81ac8127118c04989ca8153205c2e08b1d134d027e4fb809f04461fca04fc0a70002008c11487f280bb134c2a240178d1a18dc00b822900061aea02bc2030491006633e82230d8d005e31b82250ce1004e009801900ae027c02e8155002e2b1420a401789e2004c00b8019195a0a5405484fe80bb00640aa801300ae12bc25384f104be02c428480bf158a0174656852308260fe40638694817f004c02b8414816313bc2788476813f027c00a4047964e011a04fc01300ae13bc27888110836027c45688b3115611ac58b8508813f13cc00980570032056412f84ef013e1f6c1298003093d027e27784f1028e1f743ef846b08f6033200ac8110052000c33580150da20e140848974802b005420f8687044a18c200ac6dd00521a1c0fd8225002a027c36c86310daa10941c3808f0dae1b3c37083c9066e02c204fc6870db2089412a809f122e1094318409f844a027c31884250dad027e1e484d9044a07ec1d88d2508d21e4c07b80b102de17dc2d685cb066e0c84192857d157a20ec241809f023604740a480d6802b051465186dd0d0e08940fd83590bfe1b6437086010c6211a409284250bea17e436b85af0a260f2407b8abd107602fc05882a10226047419b8014828b32ec2558ca30dba1a1c11281450db21b843188425069e1b5c139810a828b1b3c0a283c3133d051636e868703f6089465183370dc202c41e48145084a0e6c3ec414587862672014c0290aad02c6269857f0bee2b2a014c001016200a43e340b1800202c411486308163000401487d480e302c4038401d803a183c16282b916e5050e33281790c5105060b48b68827f06c41bd40ff81fe05040008ae8827b1b240008afc827304e432681e303ba197a09cc1df03ba1b1a09ac3b304dd022e04582ac8267028c5858469029904be000842a82470ec4091412d87020132076c0ed161d04a668183bd161d029627485e90a260292092c6d10dba349436c412389a232bc3ce8bd280370214183801b0a6504862348cb6823f18e4339822f0d79044608881730a562daa088c16d02c605c45c040eb81d6189c08c86488117022c161404388c2010a086c11b008502361e4808c821703e455e410384f20c4c06e41018aa21ca207cc7930b5903d607a821c81ef0ec40e940f594a20982079c323118903c630483a90ca103ae08d8d4681d30e9430c40ab8466029a011c02307320e6c3f1409d8c6a0e6c31c4089874a18ea041c5af02f633a4005404b8006009e013825903d20252013c09d1536009c07480ab0786012c1b589ab01122c14127808281d3177c04a40e792ee1a3a055c0270096093c04189ab01122c14369837f0b11009e0138bd1004e0f0c1b5825903b6093c4d58083062e2a72053cd3710c5009e053824b13560274055824f010603a401380c38142037a013c027098e030c64684e9162a117c2f182d501ce0f5c43d40e990a6066a055c0ab014f177c05340ab849e020c4d580c3098e2a742f08c8b105a0222053c0a7074202aa073c22702f6073206bc25d03ca15942c240d3803204fa068c779044e0df204ec09d0ef2089c06740c389ce213a055c0ab044e1f02006c371074a0032060c8470cdd02de31c80b3873a18ca043c001135500b61e4802c810b0cfc2ee407780ee166200fc087003e021c0198084810f00cc0438081009e09641e181db06d602cc34c824f0106252434b40b3809e0f0c1b5825903b61334113867d0cd619b4274831f142d02b60f48142810f0c3c04340ab8f962102053c86f0f9e1f1204ac7c9045a08cc3324093877a1202044cab90cf5021e0198281044e0712042c22719f9020e27381aa8103112c581406d8896180a032c06d08d20192019c003006501de00084c30b3901ae36480699622202a033c001032d010e29c8a808083000c01ac0010d9200ce01982351a5d00ce00089a4805b135c0a385e715e1008e3f083a10fc9008600081591992169a00ac33b0a09003e09a8caa801b0e643a240098d1e08a435e40018002107c00780091052000c04084fa8013020403c4007800e020c3424007801a095c04a4001800200242618007084e01ec488400d98ca01ac0194009800e00243ba8000801310a40988001800e0944003800109de00240948941040a00140ae81890bca0704070400989de008c26180150012020400689a88013130c0008ca900460204016812f08ba037c058800909c6122c1e2400986f6043c149832b00420e2c62f8093001203442d68575074e0102016c0810002165442e4023800e00042618ca9089e037c0568d4b000100365278001800e00042f9851f024204b41018941033a0034011824909e6130c26d898f087a13da011c20309e6130c0558c8901ae12ec26d8006801b020423f8081005a130c00082030a3e04844a0819d025e043c05a878d0e1a008c186800c805b130c00082030a3e) (q (ReplayFast.packedGroup 6 0x4dc1f6898080ff010403f80a8816700040a0405b8082016c14d8089025d02a665180408113010426184ef0b062da200bc3850002005c0448c49056e312c0c5811100d1026e62b816b001902261c2800100d205ac04489870552332c30240898002049c20b8159055e181200bc38505a200045b78b970b1e261c1548b51002d01fe1c1802280e3133c063405980b201fc3554059811201c404d802f0d521abc02f839b0d4a0e1c05986ad00b2046c05481050d6102a605486b5167e2312059c5330962059202cc05900bd0226044807081531aa4054807f0d56229c02f409b8002000c04d800c81530e6c352409b8d3e08a43414089998e017a042ca810a420034000811b005d01fe1cc86a880e301c4351405f8d66017c3414071873a1aa202fc227045a00bc02ec0010019016e3488425001a016c06b802e80b71a4411284250019016602e8059097a017c2d8800d0232016c1c283e1041a116c1dc859b095e090c21580d308ee332c1af405f80ba116c02f80ad0b35017e25e82cf0fde094a02ec05d00be0e14329405f80be2bdc328405f870e107c32d864b03f6017c2d68abd04e61f9a02fc4d5079223b432a405980b2109c02ec00d044a192a02cc4bd07c20834014841b070a109c006809b002e033c11281ed0d2a016c14f811101a60ab41888ac88053016401480031275016640884270029010e000802e806b0444006c00d0c8e027401a88a700bd003604e8035097a01a402c863d001a2bec021805d0c860c3431f82a3070e18ec1d18cc70c65017600684f101aa0272006c09d006a042431b80590c7a190402e862d00e2106c00680a90c7d01c602c806909f22c3401a864100ba18b40388b65097a11740d3807e80e3016431e83cb006a18ac25e82cf00e218cc3218a9f152618c202ec0590c7a0f2c04e803500d22c3408486370c56134c02e862700e2190c41685f5031a0ce431c4071883628d406781ed02a2072202ec62b09f200d402c863d00ba024c54f841b0c7d01a604e806900e202da034c53f000601a43228607010a01641d2863b070e149a042c607021a022201ac64500b200d431e405981d618e405980590262191a02cc05f022e18dc035864309a20474319863100b604941c3828b010a105c15586390c7e01641d983190241049608b8635082e18dc318836f00d6190c31f829f08d204d431c411d822e18dc035864309a218c418f811d0242105c31f411d876618e208bc05f1556027208ac4e701d5044e001802e815302dc1e484d507ee0d6425e8453065a0c9c3188635053e0e5455382af015218b42f281fd005d043630383ab0a7e18cc082c38717510036178800c806b139c01a403d807a0762076c6d701bb0b8431884230029033e6648c85076903061e484690bea17dc2fc85af0afa144c55e8acd05661202054c05b0621021e1a78022809b08440fd869a8097021c3b64035809600d2017c04d0cee0e44098802e814f00d4040c391009a19dc22b8ab7005d0136054802f809a02c4013c0a7021200bc18c80a7004e19f43358323064e19d2017c681004e19f4040802f0ced02060268629004e19f434080810cf2307c0b040818102350433a408189ba0302026c04d0102107c33c4081809a029c0848681099e19ac013867d010219d4191886d02410206026866b014e009c33e8681070e020433b841f0cf2033c25584df069e19c413983e2819f0134060caf5014d0206053804d070e19ac013867d0d0200bc00d831f0cd9013633580a70cfe030433b808107221064026812d01b9020633f80270cfa030433b8cfd0102033a06ec6790ce2009c33e86810ce6307c07688d0804f009c42c80270cda19ac340806b0cee041406086790cfe133c1e480dd021216b43388537053e109c1ff8665028e18a2082c6770182106c33f402f882e00bc33c40a9818202a433f40fd819a03ba060c4e7018103be2738034815319ac25e80fd0cf2107c05386290152041433685b10c92077c07786750646121c2e685af0a42331c33d40fd89b602a407e866d04f2037465d85b506d6152c1d18b530cea0e1433840fd897a03f4089864881fb02a40868cc70cea069433d80fd0cce0e940d8860a821b02a41c28671156e113433d82610b7616bc551810c82270a442d8866c815319f40548427020a19b2086c8a70cdd041605380b10746229c33a40bd856202f455e40c187c2033401a40ab825602c2040c4bf08ae013405585e90a260204301867b08c604c43404081963a192461d866902621a0404081950cf50136335836b06ee0304026867080d701ac0018423084202c2035c423084201aa075c035000602c204bc0970f7e1eec08d87d0808703ac02140fd820a2c8410e40d78452000c35f40cd80962202063c323024102fe01a804b0d3502c604a8a410cfd00d601a8afc805700ac070401980321a62055c4e9099a1992054c67d004f19940138afd07a2109c3144027804e109c013841b0cf2199431481470836056c02d825f19ad009e33f8095004e108c33b40a7964a19ba04fc4930b35026e686814281270f3423588768087196433b81150c79008e011809e807f024c479403b831e118c11f80fd0abe12642fe882c806307f408d8a81031e16b42ba823e804702a40d285c1134e000c053803b089a114c22b803f016209a4463809b05d6) (ReplayFast.packedGroup 6 0xba027c0310016013c1c386f307521862027c0e90e250126000800500d100f6160802880730aec014402d84f600a2013c4c3097e12f407e8030800f001c53b402181f60a4c05d88e8801b00340274015883e0022006c00d003e04c4006c007019900260068005802a00bc0018005001208b41148051000e094c28f8203021e008401880490d96105c26986c115ce1b1403382488043014400382530a3e13cc261806f000a057c215400580a2000c004822d0062014426180090452009c360841b0d86001c3658029028e0014010825f005a042435c827b007202d4362402d8d862c0401685250c9900e623580bc804f00241168421006100561198014801300241dd806109f200e402e805b004d00e60af80eb00c6147c2f9803900c2000c035859b07e200f402b406b89f23382031c00300c213e4129406180c201460af809500a10186003869c801333e4004405d82be03aa028c02f002b01440af8d0d049e005402d83bb044a1a1c011822508421a4c02d869d08361a54084868d0246040c34b868909e2335a00ac05b044a005434e869900ba105c349811901e61a5c1d18cc70d11017600a805b044a1a6434e869500e20ebc347405b82be343411280090d22002c1128387123d0146112869a80131a3c11281130011010e00384f90086014427c804309de01f2028c427023d013638f8043146610943f48007009a21fa021c0431a761c7c00380808087016c38f8007008600bc112868e80871c7c003804310961f5c44d81fb00c1010e347871f000e1bcc02181fb03fe0142021c04307421c4c04e8385083e0172030c043128a107c4ad853112aa0e14011405d8e0614c438b405b80ba016a02fc3870015017638f84ef00ba1c4c172888680bb229c38f405b80b61c6c38f865500be1af40f0805d114e1c4a02fc04300160e1c1c187130e0601740ef8639083e1c5c08180f50dce331c38c405d80860c8c08d871f090e17342d7808510761c6428b871680b71c7c003802e80a30934424404d844a23aa021c71f011e001c06e8850808308cc11387cc807b06ec07f40318202276c021873b008200bc03c8b1d0cc200f40188732807b00f40b284af0e3a16a4446403d8082016c01e80a113b6116c4748443009a1304553805e809b010401781fd00b6276c649803d00861cec02887330796043c31184430ad21c742bc80c919e202fa01ec10f008200bc01e805d0b6e1564026403d80c2017c279805b00820b9437f8439007a23a2030c041005e043c021873b00a21ccc1e581ce80bb014439980430e76043c53686ef04f21b7a02dc041005e198402880430e761ccc087805b009a15ac29e808480b7010402886610e66010c39d802f014200c42218a850e1e1a6c26c887906721c72018c20b00620162028c0430e7601ac39f804100a2198402d805901621a6c20c846f0e6d016e25f83f1154d014602080aa8087032c377844d09e2331446f4041800604f201ec2e5163a02e201ac2fb01c100761138042801f0bbc1e2400b800600bc020800f0842002c2138693044a18f2007c00f0016014400e84250e6100760288034801f014434c400b80a2002c34c8cbb094e28d43a682a31362109c01e800b07c2083465d84a7097a04ec04b815b001e044431884910039003e65d84a7013d002e112800b084e0032005c1fb00160f24139800f00b62d041f3405b80a20894321811b008a197a028c00b008209cc02e810b0e9a016c212870700a2016c212805d07661c52028c05b00a21d34212870680a3002c02e8b0f0bee15f42bb806308d211f465d84c5002a018414f80511599018e1e1806307c20174005807f00e9018e02e804104e6002c3a6806280ff03b467f869080eb1d3400586d111ae01c41d788d480c7042c07688d919fe23c202dc06300b60102031c47d0a4d017665183c30e561d3465182a308fa01044d883c3002a002c1918711053e0dcc1998c7480b732ec25389c480a3087c24d8360808332ec255834f002d002e65d84ab0786021c08982a30082002c213805b0016108421382730226003c151805102260a8c112869480b7201411287bc80a31f4c02887ec80170a8c00581b3078632ec2538cc50045002e02082730786044c00782a319461d34212805b00160e64517400b80ba002c1cc882a80bb16b4645805d02362094120883880bb16dc2ac85ad191608440fd88db0482242202dc8f3148a20cc028c1fb0236343a020c0451976129c03182a3085632ec2538a34807b080412c4035844a190a007c00f002f0f0c011400f81421daa003c0070002000c04481f50002003c579805d0069003e10d80078082001c00188a7011200040878b1900d200a400781f7027200f400b400f8082001c00188a709de2ab411e800100d208a41944007800200340008089000607d400180010112014402d8041000e105c047832300060174002808909de003c2978139155a0cba007c04100b6001c20b808f06460174002808900020ccc007405d81660102028c64300931a6411486c6800f022400080070855003e04d8b94800f001c0e58022800f000c000815b0152022426184ef000e001402e806f000204440fb8ab5043601d40284007800600040ad80a90112003c0fb807f07120abc05b821900922bcc1a6832f0222001c31840b78082136c26184ef024e)))) (q (q (ReplayFast.packedGroup 5 0x197c4138662800b311c61a8c45000a307201ac00d000e017c00b84b109de003c1aa85810069001e006805f002e001c2cd8a97001e2b7c01ac0450941001e0068043001a005400584eb09ea0d341a481b315be016c00380e5006a00da02dc00d001613d41a683ef09d60d2401081c301c5001e0038802808b011458f872a808b0ecc1d7870480471aec35f86c701ee1b02000c001004500a602580510051006e1cc800e802f04240064007802e0622000c00d00360004017805f084a109c003841f00b6011437b805d005a0fac2db89ed0ab21e1202ec6fd0df20c34380404580360004017805f084a011437b811b01e1013e39686590e5e1cd404986928037037c000805f0172006c048804e80b70024061805b001a107c00380011616053426785df04b204cc05181db0a15016e02f800c80530b1c0144057856600a202ac2b70051014614f8028809f00fc54d4005800a164a026c4270019012e1918028808f13540c94043884e0022020c4ef002e0572018c007001b0034018403f808a002201dc4250011001e1278ca3000e003a019c69304461b02003c39b070e001c35c4027804e0312012c02700f5007e013830a803b009c17a4017804e041a006c115003a108c01d8023006600ec00b801d022a00940068419184617a42f085131916007c33d822711ea243448581291209007e0198051004a003400f801d022a1064145803b002e115c0258c230bc2322c2f485131a2e029401f87388077005c00e801f08ae00940068115006600ec20c828b1a2e00bc4d582270d2e029434a403b803e007422b803301a2006e01384f701c2003c06f83c50b02011a00bc01d003e04541b5801b002d007e00f801c804b009c036801d803a03ba010c02719c601da00ec0030199004e1cd800f801e015c35e400f801e004c1d18712802700740058387001e0e9c379400f80761b9c00785df0011003e00e804f004e00ac009825901c20be400784f702fa2b12009c025079e331c005838700061eb422d80730042004c181403b8046009c027803b06161b9a01dc01d00160e0c02780290dce331c02d8009083e109c02a87ad007613e4021804d1446283c51880f5145d00ee38f8715007623ac4968a3d1476024c417403b80521c7c001804100ba0184473882b147224a40fd803a80c30304587405d803a002c1c1819880ab013c25884ef015e1c7c23980550942019428440418082210a02dc421004b2c740124057809234ec12a80a6808321fc3f8867b109207fc01d401d8062015c347801d000a010400187c280af00140188231000221f2027c049009e23e4053404f809e01240734051844e) (q (ReplayFast.packedGroup 4 0x1402f809880070034213800d0022001420f805f003a0034005801700be00140038273000600bc14584eb13620d241b5801f09de008400a861d0c3e185c30d811b00a2012c6264015801a002c003828b000600bc00b89b1069a017c01287210e0e1cb4025805100290096006800b000e0d2414584ef00420d3408d80d8803f005c46480830b22007c01287110e7200a4395402582360e941868722803f046c30f830d0c49007631083a50e4d0046006800b000a005c003841f13620d3402f85df0022014c00a83db00a2091200acc1117ee036c61e4007800e163412c4007801a017c0048427066600340048425001e005400584eb0006017c00b801d049a00bc02c81fd000e117c281401d801a003c00a80050006017c00b808b008a0072002c0090056003400584eb084a0054001805f002e00bc002824d00b207f4281845f001e001e1cc87230e0a014419c87210792011a002c00f001a002c2758427006a0054003805f002e011400284b9004e0ccc00ec01d17422eb402b8ba6803b007401e803918dd0076639805518ed0016006805f002e01142138015000e001400f832f00222eb46398055055e31da002c00d00be000c00b8045005e00d400a8259001a016400584eb084a109c0ed81e902fa060c00e8a9b004a013c002811b0cba) (ReplayFast.packedGroup 3 0x34024802f0022088c4be838700363422008c0010022004c35c4011801a00040248009083e1b0c00c80170d7601440088ca300161b2c00acc75184a0d6c0b74011800200340248009083e1b0c00b86bb00a21a1426b802f002a00441e481fb070e13ac01186cb055e309410f83ff18ba16ec19a8040802b00ec0064011800200ca005c017136209b2003c0010d72002c111886910ce001c432400b919e2334465800780a20232002c3850019000e000800d0d7201241c2885e800300240008003000a001c570800d0006002c48c859a800700fc001400b815a0022001c00d00be000c004804d0665000e0048003001a))) (q (ReplayFast.packedGroup 2 0x7e00b88d9044621c200cc0170032237200ec8e1044621d200cc22310e50006000802f0096006a000c0010031006e0008d08802f000435d400d883e003200ac425001900461c3800c80170034004842700020034024802f0012006420f801104461a544be80170d1a014400d8ca30016005434e401b8002) (q (ReplayFast.packedGroup 1 0xc009800680030024026800100160f0c19940018092013418c83c70001000e00b801f005a000a00bc0170e12006400f8abd01f20072003c0070e01) (ReplayFast.packedGroup 0 0x4024800f005e0e6400d40018012013400a8001001a001400880310092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19490 : (runProg 6 (evenMask 217) (s19490,get4 s19490 0) p19490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h91 h94 h95 h100 h109 h116 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u80 := (R u95 (R u79 (R u71 Z739 71) 79) 95)
  have u77 := (R u95 (R u79 (R u71 Z745 71) 79) 95)
  have u75 := (R u95 (R u79 (R u71 Z748 71) 79) 95)
  have u111 := (R u95 (R u79 (R u71 Z751 71) 79) 95)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s19490 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5215 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 Z1254 57),Z5782,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2638 u52 52),(R Z7060 u77 77),(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R (R (R Z4003 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5395 u109 109),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1734,Z6012,Z1734,Z1734⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4798 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5496 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1974 u110 110),Z6428,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨Z1008,(R Z5668 u100 100),Z1008,Z1008⟩,⟨Z2269,Z6807,Z2269,Z2269⟩,Z3620,Z5002⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5277 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z1351 28),Z5815,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u116 Z2703 116),(R Z7266 u75 75),(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z440,(R Z5438 u91 91),Z440,Z440⟩,⟨Z1779,(R Z6108 u77 77),Z1779,Z1779⟩,(R u121 Z2950 121),(R (R (R Z4814 u12 12) u76 76) u100 100)⟩,⟨⟨Z892,Z5548,Z892,Z892⟩,⟨Z2044,Z6652,Z2044,Z2044⟩,Z3373,(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R Z1074 u69 69),(R Z5691 u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6860 u111 111),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3696,(R Z5031 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5317 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5834 u109 109),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2766,Z7493,Z2766,Z2766⟩,(R (R Z4764 u12 12) u76 76)⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5462 u91 91),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1831,(R Z6216 u75 75),Z1831,Z1831⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨Z915,(R Z5600 u109 109),Z915,Z915⟩,⟨(R u121 Z2119 121),(R Z6733 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3446,(R (R Z4903 u12 12) u76 76)⟩,⟨⟨Z1118,Z5732,Z1118,Z1118⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z6895,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3801,Z5078⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5374 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z1672 1),Z5866,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2826,Z7678,Z2826,Z2826⟩,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110),(R Z5480 u91 91),(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110),(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110)⟩,⟨Z1925,(R Z6308 u80 80),Z1925,Z1925⟩,(R u121 Z3055 121),(R (R (R Z4848 u12 12) u76 76) u100 100)⟩,⟨⟨Z971,(R Z5631 u109 109),Z971,Z971⟩,⟨Z2215,(R Z6779 u80 80),Z2215,Z2215⟩,Z3545,(R Z4959 u91 91)⟩,⟨⟨Z1197,(R Z5763 u109 109),Z1197,Z1197⟩,⟨Z2560,(R Z6939 u80 80),Z2560,Z2560⟩,Z3858,(R Z5149 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5227 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1279 121),Z5786,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u116 Z2645 116),(R Z7074 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u7 Z339 7),Z5399,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1746,Z6030,Z1746,Z1746⟩,(R u116 Z2905 116),(R (R (R Z4802 u12 12) u76 76) u91 91)⟩,⟨⟨(R u65 Z853 65),(R Z5502 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),Z6464,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3320,(R (R Z4871 u12 12) u76 76)⟩,⟨⟨(R Z1017 u92 92),(R Z5673 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6813,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3642,Z5007⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5286 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z1399 28),(R Z5820 u109 109),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R (R Z7284 u75 75) u111 111),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R (R Z4752 u12 12) u76 76)⟩,⟨⟨Z472,(R (R Z5447 u91 91) u100 100),Z472,Z472⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6148,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u121 Z2955 121),(R (R (R Z4818 u12 12) u76 76) u109 109)⟩,⟨⟨Z901,(R Z5561 u109 109),Z901,Z901⟩,⟨Z2053,(R Z6708 u111 111),Z2053,Z2053⟩,Z3384,(R (R Z4887 u12 12) u76 76)⟩,⟨⟨Z1079,Z5710,Z1079,Z1079⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6869,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3756,(R Z5035 u109 109)⟩⟩,⟨⟨⟨Z160,(R Z5332 u109 109),Z160,Z160⟩,⟨(R (R Z1498 u77 77) u94 94),Z5841,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u126 Z2800 126),Z7514,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨Z609,(R Z5466 u91 91),Z609,Z609⟩,⟨Z1871,(R Z6240 u77 77),Z1871,Z1871⟩,(R u57 Z3020 57),(R (R Z4836 u12 12) u76 76)⟩,⟨⟨Z935,Z5611,Z935,Z935⟩,⟨Z2164,(R (R Z6749 u75 75) u80 80),Z2164,Z2164⟩,Z3471,(R Z4922 u91 91)⟩,⟨⟨(R Z1126 u94 94),Z5736,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2509 57),(R (R Z6902 u75 75) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823,(R Z5091 u91 91)⟩⟩,⟨⟨⟨Z267,Z5379,Z267,Z267⟩,⟨(R u65 Z1695 65),Z5872,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2830,(R Z7724 u111 111),Z2830,Z2830⟩,(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R Z5484 u91 91) u109 109),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1937,(R (R Z6340 u80 80) u111 111),Z1937,Z1937⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨Z976,Z5637,Z976,Z976⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z6788 u80 80),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,Z3566,(R Z4963 u91 91)⟩,⟨⟨Z1219,(R Z5767 u109 109),Z1219,Z1219⟩,⟨(R (R Z2585 u54 54) u58 58),Z6951,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3862,(R Z5169 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5248 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5791 u109 109),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2658,Z7153,Z2658,Z2658⟩,(R (R (R Z4739 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z343 7),(R Z5418 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1758,(R Z6044 u80 80),Z1758,Z1758⟩,(R u116 Z2916 116),(R (R (R Z4806 u12 12) u76 76) u91 91)⟩,⟨⟨Z871,(R Z5508 u91 91),Z871,Z871⟩,⟨(R u7 Z1993 7),Z6492,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3327,(R (R Z4875 u12 12) u76 76)⟩,⟨⟨Z1038,(R (R Z5681 u100 100) u109 109),Z1038,Z1038⟩,⟨(R u46 Z2297 46),Z6831,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3653,Z5011⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5291 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z1407 28),(R Z5824 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u116 (R Z2718 u100 100) 116),(R (R Z7302 u77 77) u80 80),(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,(R (R (R Z4756 u12 12) u76 76) u100 100)⟩,⟨⟨Z485,(R (R Z5452 u91 91) u100 100),Z485,Z485⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z6176 u75 75) u80 80),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u121 Z2959 121),(R (R Z4823 u12 12) u76 76)⟩,⟨⟨Z906,Z5569,Z906,Z906⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z6716 u80 80),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3413,(R (R Z4891 u12 12) u76 76)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5718,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2407,(R Z6885 u77 77),Z2407,Z2407⟩,Z3778,Z5041⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5355 u100 100) u109 109),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u95 (R u79 Z1595 79) 95),Z5846,(R u95 (R u79 Z1595 79) 95),(R u95 (R u79 Z1595 79) 95)⟩,⟨(R u126 Z2809 126),Z7557,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z652,(R Z5471 u91 91),Z652,Z652⟩,⟨Z1897,(R Z6264 u77 77),Z1897,Z1897⟩,(R u57 Z3030 57),(R (R (R Z4840 u12 12) u76 76) u100 100)⟩,⟨⟨Z943,Z5615,Z943,Z943⟩,⟨(R Z2185 u110 110),(R Z6753 u75 75),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3498,Z4936⟩,⟨⟨(R u7 Z1135 7),Z5745,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2538 121),(R Z6912 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3829,(R Z5096 u91 91)⟩⟩,⟨⟨⟨Z292,Z5384,Z292,Z292⟩,⟨Z1706,(R Z5972 u80 80),Z1706,Z1706⟩,⟨Z2862,Z7808,Z2862,Z2862⟩,(R (R Z4790 u12 12) u76 76)⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z5488 u91 91),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1957,Z6360,Z1957,Z1957⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨(R u28 Z984 28),(R Z5653 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2245,Z6798,Z2245,Z2245⟩,Z3583,Z4978⟩,⟨⟨(R (R Z1231 u72 72) u87 87),Z5771,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R u116 Z2599 116),Z6974,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3880,(R Z5200 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5270,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1339 u94 94),Z5797,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u116 Z2696 116),(R (R Z7176 u75 75) u77 77),(R u116 Z2696 116),(R u116 Z2696 116)⟩,(R (R (R Z4743 u12 12) u76 76) u109 109)⟩,⟨⟨(R u1 Z398 1),(R Z5434 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1762 u100 100),Z6076,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z2939 57),(R (R (R Z4810 u12 12) u76 76) u91 91)⟩,⟨⟨Z879,(R (R Z5524 u100 100) u109 109),Z879,Z879⟩,⟨Z2030,Z6628,Z2030,Z2030⟩,Z3355,(R (R (R Z4879 u12 12) u76 76) u109 109)⟩,⟨⟨Z1067,(R (R Z5685 u100 100) u109 109),Z1067,Z1067⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6856,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3663,Z5019⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5306,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1416 28),(R Z5828 u109 109),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7461 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R (R Z4760 u12 12) u76 76) u109 109)⟩,⟨⟨(R Z489 u76 76),(R Z5457 u91 91),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1823,(R Z6192 u75 75),Z1823,Z1823⟩,(R u121 Z2963 121),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨Z911,Z5586,Z911,Z911⟩,⟨(R u57 Z2095 57),Z6724,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3427,(R (R Z4897 u12 12) u76 76)⟩,⟨⟨Z1108,(R Z5728 u109 109),Z1108,Z1108⟩,⟨(R Z2426 u15 15),Z6889,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3784,Z5056⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z5363,(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5850,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2816 126),Z7605,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z657,(R Z5475 u91 91),Z657,Z657⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R Z6284 u77 77) u111 111),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,(R u57 Z3034 57),(R (R (R Z4844 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R Z5625 u109 109),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z2189,(R (R Z6764 u77 77) u80 80),Z2189,Z2189⟩,Z3519,(R Z4953 u91 91)⟩,⟨⟨(R u7 Z1148 7),(R Z5753 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2547 121),(R Z6925 u77 77),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835,(R (R Z5130 u100 100) u109 109)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5391 u109 109),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1724,Z5988,Z1724,Z1724⟩,⟨(R (R Z2876 u87 87) u103 103),Z7833,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5492 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1966,(R Z6392 u111 111),Z1966,Z1966⟩,Z3211,(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R u116 Z1000 116),(R Z5663 u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2253,Z6802,Z2253,Z2253⟩,Z3593,Z4984⟩,⟨⟨Z1235,Z5777,Z1235,Z1235⟩,⟨Z2632,(R (R Z7037 u75 75) u77 77),Z2632,Z2632⟩,Z3884,(R (R Z5210 u91 91) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5216 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 Z1268 121),Z5783,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u116 Z2640 116),(R Z7061 u77 77),(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4221 u109 109)⟩,⟨⟨(R u7 Z335 7),(R Z5396 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1737,Z6016,Z1737,Z1737⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z4799 u12 12) u76 76) u91 91)⟩,⟨⟨(R u65 Z847 65),(R Z5498 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1975 u110 110),(R Z6440 u111 111),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R Z3258 u111 111) u128 128),(R (R (R Z4868 u12 12) u76 76) u109 109)⟩,⟨⟨(R u116 Z1009 116),(R Z5669 u100 100),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2271,Z6810,Z2271,Z2271⟩,Z3632,Z5003⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5278,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z1395 28),(R Z5817 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u116 Z2705 116),(R Z7267 u75 75),(R u116 Z2705 116),(R u116 Z2705 116)⟩,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z459,(R Z5440 u91 91),Z459,Z459⟩,⟨Z1787,(R Z6112 u80 80),Z1787,Z1787⟩,(R u121 Z2952 121),(R (R Z4815 u12 12) u76 76)⟩,⟨⟨Z894,Z5549,Z894,Z894⟩,⟨Z2047,(R Z6664 u111 111),Z2047,Z2047⟩,Z3375,(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5692 u100 100),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6864,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3719,(R Z5032 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5319 u91 91) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5836 u109 109),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2767,Z7496,Z2767,Z2767⟩,(R (R Z4765 u12 12) u76 76)⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z5463 u91 91),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1833,(R (R Z6224 u75 75) u111 111),Z1833,Z1833⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z916,Z5601,Z916,Z916⟩,⟨(R u121 Z2123 121),Z6742,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3449,(R Z4906 u91 91)⟩,⟨⟨Z1121,Z5733,Z1121,Z1121⟩,⟨(R (R (R (R Z2503 u80 80) u110 110) u111 111) u128 128),Z6896,(R (R (R (R Z2503 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2503 u80 80) u110 110) u111 111) u128 128)⟩,Z3803,(R Z5080 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5375,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z1689 65),Z5868,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2827,Z7705,Z2827,Z2827⟩,(R (R Z4783 u12 12) u76 76)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R (R Z5481 u91 91) u109 109),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1928,(R Z6324 u80 80),Z1928,Z1928⟩,(R u121 Z3056 121),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R u28 Z972 28),Z5632,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2217,(R Z6780 u80 80),Z2217,Z2217⟩,Z3547,(R Z4960 u91 91)⟩,⟨⟨Z1200,(R Z5764 u109 109),Z1200,Z1200⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6941 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3859,Z5150⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5234,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1280 121),Z5787,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u116 Z2646 116),(R Z7075 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R u7 Z340 7),Z5400,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1755,Z6032,Z1755,Z1755⟩,Z2907,(R (R (R Z4803 u12 12) u76 76) u91 91)⟩,⟨⟨(R u65 Z854 65),(R Z5503 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),Z6468,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3322,(R (R Z4872 u12 12) u76 76)⟩,⟨⟨Z1025,(R Z5678 u100 100),Z1025,Z1025⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6815 u111 111),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3645,Z5008⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5287 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z1401 28),(R Z5821 u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u116 (R Z2715 u100 100) 116),(R (R Z7293 u77 77) u80 80),(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,(R (R (R Z4753 u12 12) u76 76) u91 91)⟩,⟨⟨Z476,(R (R Z5449 u91 91) u100 100),Z476,Z476⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z6160 u111 111),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u121 Z2956 121),(R (R Z4819 u12 12) u76 76)⟩,⟨⟨Z903,(R Z5562 u109 109),Z903,Z903⟩,⟨Z2055,Z6713,Z2055,Z2055⟩,Z3385,(R (R Z4888 u12 12) u76 76)⟩,⟨⟨Z1082,Z5711,Z1082,Z1082⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6874,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3763,Z5038⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5344 u109 109),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u95 (R u79 Z1582 79) 95),Z5842,(R u95 (R u79 Z1582 79) 95),(R u95 (R u79 Z1582 79) 95)⟩,⟨(R u126 Z2803 126),Z7515,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R (R Z4769 u12 12) u76 76) u91 91)⟩,⟨⟨Z618,(R Z5467 u91 91),Z618,Z618⟩,⟨Z1879,(R Z6244 u77 77),Z1879,Z1879⟩,(R u57 Z3021 57),(R (R Z4837 u12 12) u76 76)⟩,⟨⟨Z938,Z5612,Z938,Z938⟩,⟨Z2166,(R Z6750 u75 75),Z2166,Z2166⟩,Z3473,Z4928⟩,⟨⟨(R Z1127 u94 94),Z5737,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2512 57),(R Z6903 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3826,(R Z5092 u91 91)⟩⟩,⟨⟨⟨Z268,Z5380,Z268,Z268⟩,⟨(R u65 Z1698 65),Z5956,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2836,Z7798,Z2836,Z2836⟩,(R (R (R Z4787 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R Z5485 u91 91) u109 109),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1951,(R Z6348 u80 80),Z1951,Z1951⟩,(R u116 Z3105 116),(R (R Z4855 u12 12) u76 76)⟩,⟨⟨(R u28 Z978 28),Z5639,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2242,Z6793,Z2242,Z2242⟩,Z3568,(R Z4971 u109 109)⟩,⟨⟨Z1221,Z5768,Z1221,Z1221⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6963,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3866,(R Z5171 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5250 u100 100) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1322,(R Z5792 u109 109),Z1322,Z1322⟩,⟨Z2665,(R Z7155 u111 111),Z2665,Z2665⟩,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u7 Z344 7),(R Z5430 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1759 u100 100),Z6048,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u116 Z2917 116),(R (R (R Z4807 u12 12) u76 76) u91 91)⟩,⟨⟨Z873,Z5511,Z873,Z873⟩,⟨(R u7 Z1995 7),Z6508,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3335,(R (R (R Z4876 u12 12) u76 76) u109 109)⟩,⟨⟨Z1044,(R (R Z5682 u100 100) u109 109),Z1044,Z1044⟩,⟨(R u46 Z2304 46),Z6832,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3654,(R Z5013 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5293,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z1409 28),(R Z5825 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2735,(R Z7307 u77 77),Z2735,Z2735⟩,(R (R Z4757 u12 12) u76 76)⟩,⟨⟨Z486,(R (R Z5453 u91 91) u100 100),Z486,Z486⟩,⟨Z1819,(R Z6180 u75 75),Z1819,Z1819⟩,(R u121 Z2960 121),(R (R Z4824 u12 12) u76 76)⟩,⟨⟨Z907,Z5571,Z907,Z907⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6717,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3415,(R (R Z4892 u12 12) u76 76)⟩,⟨⟨Z1103,(R Z5725 u109 109),Z1103,Z1103⟩,⟨Z2413,(R Z6886 u80 80),Z2413,Z2413⟩,Z3780,Z5049⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R Z5356 u100 100),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R u95 (R (R Z1601 u87 87) u91 91) 95),Z5847,(R u95 (R (R Z1601 u87 87) u91 91) 95),(R u95 (R (R Z1601 u87 87) u91 91) 95)⟩,⟨(R u126 Z2812 126),Z7580,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z653,(R Z5472 u91 91),Z653,Z653⟩,⟨Z1903,(R Z6268 u77 77),Z1903,Z1903⟩,(R u57 Z3031 57),(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109)⟩,⟨⟨Z947,Z5616,Z947,Z947⟩,⟨Z2186,(R Z6756 u75 75),Z2186,Z2186⟩,Z3501,Z4941⟩,⟨⟨(R u7 Z1139 7),Z5748,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2541 121),(R (R Z6914 u75 75) u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830,(R Z5097 u91 91)⟩⟩,⟨⟨⟨Z293,Z5387,Z293,Z293⟩,⟨Z1712,Z5976,Z1712,Z1712⟩,⟨(R Z2873 u87 87),(R Z7809 u111 111),(R Z2873 u87 87),(R Z2873 u87 87)⟩,(R (R (R Z4791 u12 12) u76 76) u109 109)⟩,⟨⟨(R Z784 u12 12),(R Z5489 u91 91),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1960,Z6372,Z1960,Z1960⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R Z4860 u12 12) u76 76) u109 109)⟩,⟨⟨(R u28 Z987 28),(R (R Z5655 u100 100) u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2247,Z6799,Z2247,Z2247⟩,Z3585,Z4980⟩,⟨⟨(R (R Z1232 u72 72) u87 87),Z5772,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u116 Z2602 116),Z6977,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3881,Z5201⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5274,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5799,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u116 Z2697 116),(R (R Z7188 u75 75) u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u1 Z405 1),(R (R Z5435 u91 91) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1764 u100 100),Z6080,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z2945 57),(R (R (R Z4811 u12 12) u76 76) u91 91)⟩,⟨⟨Z882,Z5540,Z882,Z882⟩,⟨Z2036,Z6632,Z2036,Z2036⟩,Z3357,(R (R (R Z4880 u12 12) u76 76) u109 109)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5686 u100 100) u109 109),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6857,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3666,(R Z5021 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5309,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5829 u109 109),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2748,(R Z7463 u80 80),Z2748,Z2748⟩,(R (R Z4761 u12 12) u76 76)⟩,⟨⟨(R Z490 u76 76),(R Z5458 u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1825,(R Z6204 u75 75),Z1825,Z1825⟩,(R u121 Z2964 121),(R (R Z4829 u12 12) u76 76)⟩,⟨⟨Z912,(R Z5588 u100 100),Z912,Z912⟩,⟨(R u57 Z2099 57),Z6725,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3428,(R (R Z4899 u12 12) u76 76)⟩,⟨⟨Z1109,(R Z5729 u109 109),Z1109,Z1109⟩,⟨Z2454,Z6890,Z2454,Z2454⟩,Z3786,(R Z5058 u91 91)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R Z5365 u109 109),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1659,Z5851,Z1659,Z1659⟩,⟨(R u126 Z2818 126),Z7607,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4779 u12 12) u76 76)⟩,⟨⟨Z663,(R Z5476 u91 91),Z663,Z663⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z6292 u77 77),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,(R u121 Z3045 121),(R (R (R Z4845 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),(R Z5627 u109 109),(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨Z2196,(R Z6765 u77 77),Z2196,Z2196⟩,Z3527,(R Z4955 u91 91)⟩,⟨⟨Z1182,Z5754,Z1182,Z1182⟩,⟨(R u121 Z2548 121),(R Z6932 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3837,(R Z5133 u100 100)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5392 u109 109),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1726,Z6000,Z1726,Z1726⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z7843 u111 111),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R (R Z4795 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5493 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1969,Z6400,Z1969,Z1969⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨Z1002,(R (R Z5664 u100 100) u109 109),Z1002,Z1002⟩,⟨Z2254,(R Z6803 u111 111),Z2254,Z2254⟩,Z3594,(R Z4991 u100 100)⟩,⟨⟨(R u57 Z1239 57),Z5778,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2634 u52 52),(R Z7047 u75 75),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3885,(R Z5212 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5217 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1270 121),Z5784,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u116 Z2642 116),(R (R Z7065 u77 77) u111 111),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4645 u109 109)⟩,⟨⟨(R u7 Z336 7),Z5397,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1743,(R Z6020 u111 111),Z1743,Z1743⟩,(R (R Z2902 u54 54) u64 64),(R (R (R Z4800 u12 12) u76 76) u91 91)⟩,⟨⟨(R u65 Z849 65),(R Z5499 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1976 u110 110),Z6448,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3317,(R (R Z4869 u12 12) u76 76)⟩,⟨⟨(R u116 Z1012 116),(R Z5670 u100 100),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2274,Z6811,Z2274,Z2274⟩,Z3639,Z5005⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5280,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z1396 28),(R Z5818 u109 109),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u116 Z2707 116),(R Z7273 u75 75),(R u116 Z2707 116),(R u116 Z2707 116)⟩,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R Z462 u12 12),(R (R Z5444 u91 91) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1788,Z6120,Z1788,Z1788⟩,(R u121 Z2953 121),(R (R Z4816 u12 12) u76 76)⟩,⟨⟨Z895,Z5550,Z895,Z895⟩,⟨Z2050,Z6672,Z2050,Z2050⟩,Z3376,(R (R Z4885 u12 12) u76 76)⟩,⟨⟨Z1076,(R Z5696 u100 100),Z1076,Z1076⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6865,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3722,(R Z5033 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5320 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5838,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2770,(R Z7498 u111 111),Z2770,Z2770⟩,(R (R Z4766 u12 12) u76 76)⟩,⟨⟨Z605,(R Z5464 u91 91),Z605,Z605⟩,⟨Z1836,(R Z6232 u75 75),Z1836,Z1836⟩,Z3018,(R (R Z4834 u12 12) u76 76)⟩,⟨⟨Z924,(R Z5609 u109 109),Z924,Z924⟩,⟨(R u121 Z2125 121),(R Z6745 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3469,(R Z4913 u109 109)⟩,⟨⟨(R Z1123 u94 94),Z5734,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R (R Z2504 u80 80) u110 110) u111 111) u128 128),(R Z6898 u111 111),(R (R (R (R Z2504 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u110 110) u111 111) u128 128)⟩,Z3805,Z5081⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5376,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1692 65),Z5869,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2828,Z7707,Z2828,Z2828⟩,(R (R (R Z4784 u12 12) u76 76) u91 91)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5482 u91 91) u109 109),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1931,(R Z6328 u80 80),Z1931,Z1931⟩,(R u121 Z3058 121),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨Z973,Z5633,Z973,Z973⟩,⟨Z2223,(R Z6785 u80 80),Z2223,Z2223⟩,Z3550,(R Z4961 u91 91)⟩,⟨⟨Z1203,(R Z5765 u109 109),Z1203,Z1203⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6946,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3860,(R Z5165 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5237,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1288,(R Z5789 u109 109),Z1288,Z1288⟩,⟨(R u116 Z2647 116),(R Z7077 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R (R Z4736 u12 12) u76 76) u91 91)⟩,⟨⟨(R u7 Z341 7),Z5401,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1756,(R Z6036 u75 75),Z1756,Z1756⟩,(R u116 Z2911 116),(R (R (R Z4804 u12 12) u76 76) u91 91)⟩,⟨⟨(R u65 Z856 65),(R Z5505 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1990 7),Z6472,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3324,(R (R Z4873 u12 12) u76 76)⟩,⟨⟨Z1027,(R Z5679 u100 100),Z1027,Z1027⟩,⟨(R (R Z2293 u76 76) u100 100),Z6817,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3647,Z5009⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5288 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z1403 28),(R Z5822 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u116 (R Z2716 u100 100) 116),(R (R Z7299 u77 77) u80 80),(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,(R (R Z4754 u12 12) u76 76)⟩,⟨⟨Z483,(R (R Z5450 u91 91) u100 100),Z483,Z483⟩,⟨(R (R Z1815 u67 67) u100 100),Z6168,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u121 Z2957 121),(R (R Z4820 u12 12) u76 76)⟩,⟨⟨Z904,(R Z5563 u109 109),Z904,Z904⟩,⟨Z2070,(R Z6714 u75 75),Z2070,Z2070⟩,Z3386,(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5715,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2402,(R Z6875 u111 111),Z2402,Z2402⟩,Z3775,Z5039⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5345,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u95 Z1583 95),Z5843,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u126 Z2806 126),Z7547,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R Z620 u15 15),(R Z5468 u91 91),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1893,(R Z6248 u77 77),Z1893,Z1893⟩,(R u57 Z3022 57),(R (R (R Z4838 u12 12) u76 76) u100 100)⟩,⟨⟨Z940,Z5613,Z940,Z940⟩,⟨Z2177,(R Z6751 u75 75),Z2177,Z2177⟩,Z3493,(R Z4929 u109 109)⟩,⟨⟨(R Z1128 u94 94),Z5740,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6909 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3827,(R (R Z5094 u91 91) u109 109)⟩⟩,⟨⟨⟨Z269,(R Z5382 u109 109),Z269,Z269⟩,⟨(R u65 Z1700 65),(R Z5964 u75 75),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2840,Z7799,Z2840,Z2840⟩,(R (R Z4788 u12 12) u76 76)⟩,⟨⟨(R (R Z781 u12 12) u15 15),(R (R Z5486 u91 91) u109 109),(R (R Z781 u12 12) u15 15),(R (R Z781 u12 12) u15 15)⟩,⟨Z1953,Z6352,Z1953,Z1953⟩,(R (R Z3120 u92 92) u128 128),(R (R Z4856 u12 12) u76 76)⟩,⟨⟨(R u28 Z981 28),Z5642,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2243,Z6794,Z2243,Z2243⟩,Z3570,Z4976⟩,⟨⟨Z1223,Z5769,Z1223,Z1223⟩,⟨(R u116 Z2590 116),Z6966,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3868,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5266,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5793 u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u116 Z2693 116),Z7158,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u1 Z389 1),(R Z5432 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1760 u100 100),Z6052,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2920,(R (R (R Z4808 u12 12) u76 76) u91 91)⟩,⟨⟨Z875,Z5514,Z875,Z875⟩,⟨(R u7 Z1996 7),Z6512,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3351,(R (R (R Z4877 u12 12) u76 76) u109 109)⟩,⟨⟨Z1047,(R (R Z5683 u100 100) u109 109),Z1047,Z1047⟩,⟨Z2308,Z6834,Z2308,Z2308⟩,Z3658,Z5014⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5295,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z1412 28),(R Z5826 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7317 u77 77) u111 111),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4758 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),(R Z5454 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1820,(R Z6184 u75 75),Z1820,Z1820⟩,(R u121 Z2961 121),(R (R Z4825 u12 12) u76 76)⟩,⟨⟨Z908,Z5575,Z908,Z908⟩,⟨Z2083,Z6718,Z2083,Z2083⟩,Z3422,(R (R Z4893 u12 12) u76 76)⟩,⟨⟨Z1105,(R Z5726 u109 109),Z1105,Z1105⟩,⟨Z2415,Z6887,Z2415,Z2415⟩,Z3782,Z5051⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R Z5358 u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1606,Z5848,Z1606,Z1606⟩,⟨(R u126 Z2813 126),Z7581,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R (R Z4776 u12 12) u76 76) u109 109)⟩,⟨⟨Z654,(R (R Z5473 u91 91) u109 109),Z654,Z654⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z6272 u77 77),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R u57 Z3032 57),(R (R (R Z4842 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),(R Z5617 u109 109),(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨(R Z2187 u110 110),(R Z6757 u75 75),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3503,Z4942⟩,⟨⟨(R u7 Z1141 7),Z5750,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2542 121),(R Z6918 u77 77),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3831,(R Z5115 u100 100)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5389,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1715,Z5980,Z1715,Z1715⟩,⟨(R (R Z2874 u87 87) u103 103),Z7823,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z811,(R Z5490 u91 91),Z811,Z811⟩,⟨Z1962,Z6376,Z1962,Z1962⟩,(R u126 Z3197 126),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨Z997,(R Z5656 u100 100),Z997,Z997⟩,⟨Z2248,Z6800,Z2248,Z2248⟩,Z3589,Z4981⟩,⟨⟨(R (R Z1233 u72 72) u87 87),Z5773,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2611,Z7011,Z2611,Z2611⟩,Z3882,(R Z5208 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5275,Z35,Z35⟩,⟨(R u28 Z1343 28),Z5800,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u116 Z2699 116),(R (R Z7212 u75 75) u111 111),(R u116 Z2699 116),(R u116 Z2699 116)⟩,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u65 Z421 65),(R Z5436 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1765,(R Z6092 u111 111),Z1765,Z1765⟩,(R u57 Z2946 57),(R (R (R Z4812 u12 12) u76 76) u91 91)⟩,⟨⟨Z884,(R Z5543 u109 109),Z884,Z884⟩,⟨Z2041,Z6636,Z2041,Z2041⟩,Z3359,(R (R (R Z4881 u12 12) u76 76) u109 109)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5687 u100 100),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6858,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3670,(R Z5029 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5310,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1464,(R Z5832 u109 109),Z1464,Z1464⟩,⟨Z2752,(R Z7469 u80 80),Z2752,Z2752⟩,(R (R Z4762 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),(R Z5459 u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1827,(R Z6208 u75 75),Z1827,Z1827⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4830 u12 12) u76 76) u109 109)⟩,⟨⟨Z913,(R (R Z5590 u100 100) u109 109),Z913,Z913⟩,⟨(R u121 Z2112 121),Z6726,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3441,(R (R Z4900 u12 12) u76 76)⟩,⟨⟨Z1114,(R Z5730 u109 109),Z1114,Z1114⟩,⟨(R u46 Z2456 46),Z6893,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3787,Z5068⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z5366,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u1 Z1663 1),Z5858,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2821,Z7613,Z2821,Z2821⟩,(R (R Z4780 u12 12) u76 76)⟩,⟨⟨(R u46 Z667 46),(R Z5478 u91 91),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R Z6300 u80 80),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,(R u121 Z3046 121),(R (R (R Z4846 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z5629 u109 109),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z2207,(R Z6766 u77 77),Z2207,Z2207⟩,Z3528,(R Z4956 u91 91)⟩,⟨⟨Z1193,(R Z5761 u109 109),Z1193,Z1193⟩,⟨(R u121 Z2550 121),(R Z6933 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3841,(R Z5134 u100 100)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5393 u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1728,Z6004,Z1728,Z1728⟩,⟨Z2878,Z7845,Z2878,Z2878⟩,(R (R Z4796 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5494 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1971 u110 110),Z6404,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨(R u116 Z1003 116),(R Z5665 u100 100),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2256,Z6805,Z2256,Z2256⟩,Z3596,(R (R Z4994 u100 100) u109 109)⟩,⟨⟨(R u57 Z1242 57),Z5779,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2635 u52 52),(R (R Z7050 u75 75) u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3886,(R Z5213 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5221 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1271 121),Z5785,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u116 Z2644 116),(R Z7068 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R u7 Z338 7),Z5398,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1744,Z6028,Z1744,Z1744⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100)⟩,⟨⟨(R u65 Z851 65),(R Z5500 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),Z6452,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3318,(R (R Z4870 u12 12) u76 76)⟩,⟨⟨(R u116 Z1015 116),(R (R Z5672 u100 100) u109 109),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2280,Z6812,Z2280,Z2280⟩,Z3641,Z5006⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5285 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z1398 28),(R Z5819 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u116 Z2710 116),(R Z7278 u75 75),(R u116 Z2710 116),(R u116 Z2710 116)⟩,(R (R Z4751 u12 12) u76 76)⟩,⟨⟨(R Z466 u12 12),(R (R (R Z5446 u91 91) u100 100) u109 109),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1805,Z6124,Z1805,Z1805⟩,(R u121 Z2954 121),(R (R Z4817 u12 12) u76 76)⟩,⟨⟨Z899,(R Z5559 u109 109),Z899,Z899⟩,⟨Z2052,Z6688,Z2052,Z2052⟩,Z3382,(R (R Z4886 u12 12) u76 76)⟩,⟨⟨Z1077,(R Z5709 u109 109),Z1077,Z1077⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6866 u111 111),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3754,(R Z5034 u109 109)⟩⟩,⟨⟨⟨Z141,(R Z5321 u91 91),Z141,Z141⟩,⟨(R u95 Z1484 95),Z5840,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2771,(R Z7509 u111 111),Z2771,Z2771⟩,(R (R Z4767 u12 12) u76 76)⟩,⟨⟨Z606,(R (R Z5465 u91 91) u109 109),Z606,Z606⟩,⟨(R Z1839 u52 52),(R (R Z6236 u77 77) u80 80),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u57 Z3019 57),(R (R Z4835 u12 12) u76 76)⟩,⟨⟨Z926,Z5610,Z926,Z926⟩,⟨Z2136,(R (R Z6748 u75 75) u77 77),Z2136,Z2136⟩,Z3470,Z4914⟩,⟨⟨(R Z1124 u94 94),Z5735,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6900,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z3806,(R (R Z5090 u91 91) u100 100)⟩⟩,⟨⟨⟨Z247,Z5377,Z247,Z247⟩,⟨(R u65 Z1694 65),Z5871,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2829,Z7713,Z2829,Z2829⟩,(R (R Z4785 u12 12) u76 76)⟩,⟨⟨Z774,(R (R Z5483 u91 91) u109 109),Z774,Z774⟩,⟨(R u46 Z1933 46),(R Z6332 u80 80),(R u46 Z1933 46),(R u46 Z1933 46)⟩,Z3071,(R (R (R Z4851 u12 12) u76 76) u109 109)⟩,⟨⟨(R u28 Z975 28),Z5635,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2239 u75 75),(R Z6786 u80 80),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3564,(R Z4962 u91 91)⟩,⟨⟨Z1207,(R Z5766 u109 109),Z1207,Z1207⟩,⟨(R (R Z2584 u52 52) u58 58),Z6947,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3861,(R Z5168 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5240,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1290 28),(R Z5790 u109 109),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u116 Z2649 116),Z7152,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u7 Z342 7),Z5402,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1757,(R Z6040 u77 77),Z1757,Z1757⟩,Z2914,(R (R (R (R Z4805 u12 12) u76 76) u91 91) u109 109)⟩,⟨⟨Z864,(R Z5507 u91 91),Z864,Z864⟩,⟨(R u7 Z1992 7),(R Z6484 u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3326,(R (R Z4874 u12 12) u76 76)⟩,⟨⟨Z1032,(R (R Z5680 u100 100) u109 109),Z1032,Z1032⟩,⟨(R (R Z2294 u76 76) u100 100),Z6828,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3649,Z5010⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5289 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z1405 28),(R Z5823 u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u116 (R Z2717 u100 100) 116),(R (R Z7300 u77 77) u80 80),(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,(R (R Z4755 u12 12) u76 76)⟩,⟨⟨Z484,(R (R Z5451 u91 91) u100 100),Z484,Z484⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R Z6172 u75 75) u77 77),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u121 Z2958 121),(R (R Z4822 u12 12) u76 76)⟩,⟨⟨Z905,(R Z5565 u109 109),Z905,Z905⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z6715 u77 77),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3388,(R (R Z4890 u12 12) u76 76)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5717 u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2404,(R Z6884 u75 75),Z2404,Z2404⟩,Z3776,Z5040⟩⟩,⟨⟨⟨Z164,(R Z5353 u100 100),Z164,Z164⟩,⟨(R u95 (R u79 Z1589 79) 95),Z5844,(R u95 (R u79 Z1589 79) 95),(R u95 (R u79 Z1589 79) 95)⟩,⟨(R u126 Z2807 126),Z7548,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R (R Z4772 u12 12) u76 76) u100 100)⟩,⟨⟨(R Z621 u15 15),(R Z5470 u91 91),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1895,(R Z6252 u77 77),Z1895,Z1895⟩,(R u57 Z3029 57),(R (R (R Z4839 u12 12) u76 76) u100 100)⟩,⟨⟨Z941,Z5614,Z941,Z941⟩,⟨(R Z2183 u110 110),(R Z6752 u75 75),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3496,Z4934⟩,⟨⟨(R u7 Z1132 7),Z5741,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2535 121),(R Z6911 u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3828,(R Z5095 u91 91)⟩⟩,⟨⟨⟨Z270,Z5383,Z270,Z270⟩,⟨(R u65 Z1701 65),(R Z5968 u77 77),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2853,(R Z7800 u111 111),Z2853,Z2853⟩,(R (R Z4789 u12 12) u76 76)⟩,⟨⟨(R Z782 u15 15),(R (R Z5487 u91 91) u109 109),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1954,Z6356,Z1954,Z1954⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨Z982,Z5649,Z982,Z982⟩,⟨Z2244,Z6795,Z2244,Z2244⟩,Z3581,Z4977⟩,⟨⟨Z1226,Z5770,Z1226,Z1226⟩,⟨(R u116 Z2598 116),(R Z6968 u111 111),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3875,(R Z5193 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5269 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5795 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u116 Z2694 116),(R (R Z7174 u75 75) u77 77),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R u1 Z392 1),(R Z5433 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1761 u100 100),Z6056,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u116 Z2923 116),(R (R (R Z4809 u12 12) u76 76) u91 91)⟩,⟨⟨Z877,(R Z5522 u100 100),Z877,Z877⟩,⟨(R u7 Z1997 7),Z6532,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3353,(R (R (R Z4878 u12 12) u76 76) u109 109)⟩,⟨⟨Z1058,(R (R Z5684 u100 100) u109 109),Z1058,Z1058⟩,⟨Z2310,(R Z6836 u111 111),Z2310,Z2310⟩,Z3661,Z5018⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5301,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5827 u109 109),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7398 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4759 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),(R (R Z5456 u91 91) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1822,(R Z6188 u75 75),Z1822,Z1822⟩,(R u121 Z2962 121),(R (R (R Z4826 u12 12) u76 76) u100 100)⟩,⟨⟨Z910,Z5583,Z910,Z910⟩,⟨(R u57 Z2086 57),Z6723,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3425,(R (R Z4896 u12 12) u76 76)⟩,⟨⟨Z1106,(R Z5727 u109 109),Z1106,Z1106⟩,⟨Z2418,Z6888,Z2418,Z2418⟩,Z3783,Z5052⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5361 u100 100),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u28 Z1623 28),Z5849,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u126 Z2815 126),Z7583,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u46 Z656 46),(R Z5474 u91 91),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6276 u77 77),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u57 Z3033 57),(R (R (R Z4843 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5618,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R Z2188 u110 110),(R Z6759 u75 75),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3505,(R Z4944 u109 109)⟩,⟨⟨(R u7 Z1145 7),Z5752,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2544 121),(R Z6924 u77 77),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3833,(R Z5119 u109 109)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5390 u109 109),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1723,Z5984,Z1723,Z1723⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z7824 u111 111),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5491 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1963,Z6380,Z1963,Z1963⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z999,(R Z5661 u100 100),Z999,Z999⟩,⟨Z2250,Z6801,Z2250,Z2250⟩,Z3591,(R Z4983 u109 109)⟩,⟨⟨(R Z1234 u72 72),Z5776,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2613,Z7017,Z2613,Z2613⟩,Z3883,(R Z5209 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5276,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z1349 28),Z5810,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u116 Z2701 116),(R Z7265 u75 75),(R u116 Z2701 116),(R u116 Z2701 116)⟩,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u65 Z422 65),(R Z5437 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1773,Z6100,Z1773,Z1773⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4813 u12 12) u76 76)⟩,⟨⟨Z888,Z5544,Z888,Z888⟩,⟨Z2042,(R Z6644 u111 111),Z2042,Z2042⟩,Z3372,(R (R (R Z4882 u12 12) u76 76) u109 109)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5688 u100 100),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6859,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3691,(R Z5030 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5312,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5833 u109 109),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2761,Z7490,Z2761,Z2761⟩,(R (R Z4763 u12 12) u76 76)⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z5461 u91 91),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1829,(R Z6212 u75 75),Z1829,Z1829⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨Z914,Z5598,Z914,Z914⟩,⟨(R u121 Z2117 121),(R Z6732 u77 77),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3443,(R (R Z4901 u12 12) u76 76)⟩,⟨⟨Z1115,(R Z5731 u109 109),Z1115,Z1115⟩,⟨Z2463,Z6894,Z2463,Z2463⟩,Z3789,(R Z5073 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5373,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z1666 1),Z5864,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,Z7663,Z2825,Z2825⟩,(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z701 u77 77) u80 80) u94 94) u110 110),(R Z5479 u91 91),(R (R (R (R Z701 u77 77) u80 80) u94 94) u110 110),(R (R (R (R Z701 u77 77) u80 80) u94 94) u110 110)⟩,⟨Z1924,(R Z6304 u80 80),Z1924,Z1924⟩,(R u121 Z3047 121),(R (R (R Z4847 u12 12) u76 76) u100 100)⟩,⟨⟨Z970,(R Z5630 u109 109),Z970,Z970⟩,⟨Z2210,(R Z6767 u77 77),Z2210,Z2210⟩,Z3534,(R (R Z4958 u91 91) u109 109)⟩,⟨⟨Z1195,(R Z5762 u109 109),Z1195,Z1195⟩,⟨(R u121 Z2551 121),(R Z6938 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3854,(R Z5137 u100 100)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5394 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1729,Z6008,Z1729,Z1729⟩,Z2888,(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5495 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1972 u110 110),Z6424,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u116 Z1006 116),(R Z5666 u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2259,Z6806,Z2259,Z2259⟩,Z3613,(R Z4995 u100 100)⟩,⟨⟨(R u57 Z1248 57),Z5780,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2637 u52 52),(R Z7054 u77 77),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R (R Z4001 u12 12) u76 76) u100 100),(R (R Z5214 u91 91) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19490 ok19490)
