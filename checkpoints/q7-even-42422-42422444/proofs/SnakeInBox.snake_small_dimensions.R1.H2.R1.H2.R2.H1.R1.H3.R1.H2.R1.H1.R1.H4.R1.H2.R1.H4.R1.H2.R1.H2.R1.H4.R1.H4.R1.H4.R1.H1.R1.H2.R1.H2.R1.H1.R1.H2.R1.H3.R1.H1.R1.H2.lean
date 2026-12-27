import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s13517 : Store4 := (node (node (node (node (node (lf 90117) (lf 1080961229026328720) (lf 3260681) (lf 14630764634)) (node (lf 1695889) (lf 13356253318) (lf 3506533) (lf 1080989263351119972)) (node (lf 8043618171440365453450) (lf 1080987069898670284) (lf 835608) (lf 7010429357724455305228)) (node (lf 26940786663433) (lf 1612349146651181094) (lf 8634103141776224976940) (lf 891803991590617126))) (node (node (lf 1335435) (lf 1531963) (lf 3162407) (lf 123151745466440)) (node (lf 14027071633) (lf 129206375243971) (lf 3252619) (lf 720657306387382280)) (node (lf 2080595991) (lf 52232641372183) (lf 6845808664) (lf 7010555458514021908492)) (node (lf 129204361732267) (lf 7315742765) (lf 12080627764) (lf 8781587032269226901566))) (node (node (lf 188423) (lf 11732412989545260630046) (lf 3359035) (lf 8412670172889455689804)) (node (lf 954848892909928580) (lf 112713499443340) (lf 3506559) (lf 747687700647411720)) (node (lf 2885984291) (lf 1826911) (lf 10470015004) (lf 747680007421476886)) (node (lf 11611234469) (lf 131957436039342) (lf 125351037157430) (lf 11611234469))) (node (node (lf 1269899) (lf 55531042054213) (lf 3244363) (lf 1080980466318491732)) (node (lf 1677910025) (lf 13893198023) (lf 12080021528) (lf 891820483057057800)) (node (lf 8412526040113556504708) (lf 123710025113761) (lf 1053934678895804456) (lf 7674701306558673305632)) (node (lf 12819243183) (lf 958549) (lf 918836587021303866) (lf 12819243183)))) (node (node (node (lf 155659) (lf 11363716796102272647188) (lf 3211535) (lf 15033417824)) (node (lf 1695919) (lf 48933166964805) (lf 3457383) (lf 855760903269236748)) (node (lf 18143888236557) (lf 5839167571) (lf 5771952152) (lf 7674512144379207122956)) (node (lf 2751766537) (lf 16107995304) (lf 12080037940) (lf 8781505956480817807402))) (node (node (lf 1597603) (lf 12819325099) (lf 3309863) (lf 123152148201544)) (node (lf 1812127763) (lf 8634004080183119200394) (lf 3375485) (lf 855766396733407240)) (node (lf 6375596055) (lf 53332287348809) (lf 1008926169741606936) (lf 5903633724897170210836)) (node (lf 6862972516324592599178) (lf 7315693645) (lf 14227767350) (lf 891820484265033796))) (node (node (lf 1368199) (lf 1564846) (lf 3309887) (lf 8634103159368411021388)) (node (lf 954862087519248516) (lf 5436465223) (lf 92368305455144) (lf 882796790993436680)) (node (lf 11476983971) (lf 69825364451415) (lf 94569274638376) (lf 8781505945485701529622)) (node (lf 1433647) (lf 1657386792662171728) (lf 1080989262411497526) (lf 1433647))) (node (node (lf 6346382602072256233604) (lf 1026937276964839618) (lf 3342673) (lf 1080980467258097748)) (node (lf 1677893641) (lf 16040714439) (lf 125351036895256) (lf 108857557303304)) (node (lf 88859811120682653817520134) (lf 15101198496) (lf 11543167020) (lf 6494001601647080685604)) (node (lf 16040452267) (lf 1007707) (lf 1053944575842664506) (lf 16040452267)))) (node (node (node (lf 548883) (lf 4228309015) (lf 3326223) (lf 1032294)) (node (lf 3288473609) (lf 48933166964745) (lf 3285391) (lf 882809988421550142)) (node (lf 10805813403) (lf 12544308436063486509076) (lf 128649974579224) (lf 7231817308207136849932)) (node (lf 11879653543) (lf 131407411765419) (lf 116560312827956) (lf 882809986475393086))) (node (node (lf 4630585349) (lf 1532085) (lf 3244331) (lf 1053967664244621384)) (node (lf 84672462880915) (lf 44535388921869) (lf 3473789) (lf 82469277843464)) (node (lf 10625473221738958618640) (lf 48933972287513) (lf 125351171489816) (lf 7305604288900155785236)) (node (lf 1417261) (lf 62129856929895) (lf 15301640246) (lf 999907975236354118))) (node (node (lf 79791760533807327459983364) (lf 5033730115) (lf 3162439) (lf 1080976068271980620)) (node (lf 84022336846697872777953286) (lf 7449731147) (lf 442379) (lf 855780690384781320)) (node (lf 55528894341157) (lf 15034212558) (lf 102265856147496) (lf 7674737329858134196246)) (node (lf 7449485359) (lf 16175194289) (lf 12482953274) (lf 7449485359))) (node (node (lf 647185) (lf 1630279) (lf 3318163) (lf 1080987063388258400)) (node (lf 5972893705) (lf 62128917192781) (lf 102259413696536) (lf 122052099637256)) (node (lf 783718705347707014) (lf 1876069) (lf 125355869110316) (lf 792723700276658212)) (node (lf 1450033) (lf 1720444884832075870) (lf 835656) (lf 1450033)))) (node (node (node (lf 1335429) (lf 3691421737) (lf 3277079) (lf 1008922871206674504)) (node (lf 10805715085) (lf 48933703852041) (lf 3408241) (lf 693631310173929480)) (node (lf 10805813389) (lf 14295793812) (lf 1008922871206674456) (lf 7010501415318493364236)) (node (lf 58827831877675) (lf 15772237994) (lf 125356405981236) (lf 8191246185913173721150))) (node (node (lf 11074183301) (lf 1482909) (lf 3309873) (lf 8456552520)) (node (lf 99516339626131) (lf 114912724082885) (lf 3383707) (lf 882793492458504200)) (node (lf 15033704604) (lf 122610245001371) (lf 10469425180) (lf 7674755343157132083220)) (node (lf 59926403964965) (lf 110620845065368920025317422) (lf 6845694006) (lf 59926403964965))) (node (node (lf 221195) (lf 13624729795) (lf 3293511) (lf 8634103163766457532500)) (node (lf 1237126) (lf 14027448523) (lf 11543085080) (lf 936853181466918920)) (node (lf 99517145063557) (lf 53332689952801) (lf 119858042454056) (lf 7305631313796454940698)) (node (lf 4228243495) (lf 1007667) (lf 102261427077178) (lf 4228243495))) (node (node (lf 81605370723245044590002182) (lf 98531217821735768226848774) (lf 3375461) (lf 1080989262411513956)) (node (lf 102814874558611) (lf 132506252353741) (lf 14227767320) (lf 6051198665889813790732)) (node (lf 1384489) (lf 15369543845) (lf 8412634126500250615852) (lf 7305766428382346068006)) (node (lf 11216124826914795094032) (lf 3318163) (lf 1032278) (lf 11216124826914795094032))))) (node (node (node (node (lf 155653) (lf 1080961229026295952) (lf 3293449) (lf 125359358771296)) (node (lf 1695883) (lf 13826056326) (lf 3359079) (lf 104461456883720)) (node (lf 981886983751221386) (lf 1080978823360118928) (lf 16107044888) (lf 7231790286609372577804)) (node (lf 2751782921) (lf 1974501) (lf 8855464070661142249516) (lf 7010555475006696325162))) (node (node (lf 1597579) (lf 34638576050203) (lf 3211559) (lf 128649974693960)) (node (lf 14027202705) (lf 129207314784459) (lf 3449251) (lf 855765297221763080)) (node (lf 4228112411) (lf 53332287348821) (lf 128649974693912) (lf 792710506137124876)) (node (lf 129204227498147) (lf 7584194661) (lf 12482723894) (lf 999903577189843006))) (node (node (lf 319495) (lf 12819316910) (lf 3391803) (lf 954875278034370636)) (node (lf 954862087519248530) (lf 114362968211596) (lf 9060286475) (lf 792723697592205320)) (node (lf 2886000675) (lf 53332690034775) (lf 85768752660508) (lf 7305766419586253045782)) (node (lf 11879686309) (lf 131407344681134) (lf 1026943867054456886) (lf 11879686309))) (node (node (lf 1400971) (lf 55531042086981) (lf 3457357) (lf 116556689096788)) (node (lf 48929945346057) (lf 14966972619) (lf 442392) (lf 936856480001851400)) (node (lf 56628540153895) (lf 15101313232) (lf 1080956277062680616) (lf 855771896036704288)) (node (lf 16040468655) (lf 958517) (lf 8412670162993851039802) (lf 16040468655)))) (node (node (node (lf 286731) (lf 12148056213) (lf 3244303) (lf 15301656676)) (node (lf 927837190414745734) (lf 40136939708425) (lf 3359083) (lf 720658412006014998)) (node (lf 15944730714125) (lf 12544308436063486623812) (lf 123151745351704) (lf 666609716570521612)) (node (lf 3288670217) (lf 1925227) (lf 98960878780468) (lf 855780692129726512))) (node (node (lf 7158066364012550996100) (lf 12819325083) (lf 3326247) (lf 1053965465221333064)) (node (lf 10134659219) (lf 8634058124478159274122) (lf 3391869) (lf 882787994900283400)) (node (lf 6375858207) (lf 53332287348761) (lf 119855223881752) (lf 7010438369321756573716)) (node (lf 8633913991695816810634) (lf 7315693613) (lf 704566) (lf 936856480538820676))) (node (node (lf 1630343) (lf 12819316910) (lf 3350935) (lf 8855464088253328293964)) (node (lf 1237015) (lf 6376005711) (lf 12080701492) (lf 891803990382395400)) (node (lf 93469629776035) (lf 123710025195727) (lf 98967321215016) (lf 7305793441184017317910)) (node (lf 3288719403) (lf 1657386792662171696) (lf 125352782102582) (lf 3288719403))) (node (node (lf 7526974222789667537028) (lf 1026932878448541828) (lf 3424597) (lf 8634103170363527299168)) (node (lf 5972893717) (lf 16040845519) (lf 6845546520) (lf 999907975236206600)) (node (lf 88859811120685952352403462) (lf 6913040483) (lf 102266124582956) (lf 7010528450110397169700)) (node (lf 12819226791) (lf 1007675) (lf 14227767368) (lf 12819226791)))) (node (node (node (lf 548899) (lf 3691307031) (lf 3162391) (lf 15704506474)) (node (lf 5435957257) (lf 48933703852101) (lf 3309935) (lf 936853183950094398)) (node (lf 10537361557) (lf 1745092) (lf 131948912115736) (lf 7305604284502109274124)) (node (lf 11879653541) (lf 15973834954) (lf 12080300084) (lf 8191237178713918963774))) (node (node (lf 10000375941) (lf 1532077) (lf 3326251) (lf 1080989262411497544)) (node (lf 1220629) (lf 42336231399437) (lf 3506557) (lf 720660604922314760)) (node (lf 87046200935750735069642768) (lf 53332287234073) (lf 1053967664244621336) (lf 7231844334202947633172)) (node (lf 26941055131685) (lf 69826572574827) (lf 835638) (lf 1071965570348023878))) (node (node (lf 79791760605864921497911300) (lf 5033746499) (lf 3211591) (lf 1080976069211586636)) (node (lf 84023517438318590189256710) (lf 6375989319) (lf 128652189450312) (lf 96762929217544)) (node (lf 95119098552483) (lf 14967062734) (lf 11274879016) (lf 891795195497594902)) (node (lf 3154468903) (lf 16174948529) (lf 125356808634426) (lf 3154468903))) (node (node (lf 385055) (lf 56630687899719) (lf 3408225) (lf 123153758863456)) (node (lf 1269787) (lf 62128917192777) (lf 102260353220632) (lf 5534689831825006821388)) (node (lf 92370185240710) (lf 13134604257418382426180) (lf 11543756844) (lf 855774095059959844)) (node (lf 62125695672361) (lf 1720444884832075838) (lf 16107044936) (lf 62125695672361)))) (node (node (node (lf 1597573) (lf 3691421721) (lf 3293463) (lf 1026937269984591944)) (node (lf 11879456909) (lf 99740291179273090748661770) (lf 3441009) (lf 720652908340805640)) (node (lf 2214846487) (lf 52232775721031) (lf 119852807929880) (lf 738667310608580620)) (node (lf 90067113590792198824411146) (lf 130857655943338) (lf 12080431156) (lf 8781541996272953114686))) (node (node (lf 13221666949) (lf 1417373) (lf 3424565) (lf 1080992560946430024)) (node (lf 117110136283283) (lf 114912724033677) (lf 3408255) (lf 891800691847462920)) (node (lf 15033704592) (lf 14899962058) (lf 102265050841116) (lf 7010483406417541988374)) (node (lf 26941055082509) (lf 131957436268750) (lf 131948912115766) (lf 26941055082509))) (node (node (lf 352267) (lf 1613893) (lf 3342663) (lf 8855464092651374805076)) (node (lf 1677910037) (lf 14027448519) (lf 94562832187416) (lf 104459510726664)) (node (lf 125906229469349) (lf 53332287299617) (lf 123156577386536) (lf 855768597501820954)) (node (lf 7449468967) (lf 811059) (lf 1080966172667084858) (lf 7449468967))) (node (node (lf 1187979) (lf 98531217821735768159698950) (lf 3391845) (lf 125352782119012)) (node (lf 120409073868947) (lf 123709085556881) (lf 704536) (lf 6124985642184786214924)) (node (lf 2751782949) (lf 15369535652) (lf 8855355984270085161004) (lf 855775194571587622)) (node (lf 797232803100295312) (lf 3482023) (lf 125358956118106) (lf 797232803100295312))))) (node (node (node (node (lf 286725) (lf 1080961228892078224) (lf 3326217) (lf 15033221216)) (node (lf 1433735) (lf 113263053914246) (lf 3408231) (lf 666609718516678668)) (node (lf 1286173) (lf 1080987069898670224) (lf 1032216) (lf 7305577262904345001996)) (node (lf 3288670245) (lf 1876137) (lf 1053936877919060012) (lf 792726998811541546))) (node (node (lf 1335443) (lf 11585104751532957909034) (lf 3227943) (lf 119853613269064)) (node (lf 936845490254913676) (lf 129207314768067) (lf 3187075) (lf 81369766199304)) (node (lf 6375596059) (lf 48934106603593) (lf 131948912230424) (lf 8191210129628363997196)) (node (lf 129204361715875) (lf 7584194637) (lf 102263037575222) (lf 1071961172301512766))) (node (node (lf 581639) (lf 1564858) (lf 3473723) (lf 8634031101774372962380)) (node (lf 954862087049461892) (lf 1695823) (lf 1105944) (lf 90165859352584)) (node (lf 11208532131) (lf 69825498701915) (lf 1080949679992668188) (lf 855766398478565398)) (node (lf 11611185293) (lf 1974385) (lf 125351171489846) (lf 11611185293))) (node (node (lf 1663115) (lf 97926681079912863791333380) (lf 3211601) (lf 8855491114249139077204)) (node (lf 5972893719) (lf 16040714443) (lf 4832280600) (lf 107758045659144)) (node (lf 88858040197222780681601030) (lf 15101313184) (lf 8855491090059883266088) (lf 8191210140623480274976)) (node (lf 11745452199) (lf 1040507) (lf 8412724206189379584058) (lf 11745452199)))) (node (node (node (lf 548875) (lf 12148048020) (lf 3260687) (lf 128658162139236)) (node (lf 1187857) (lf 48933703852103) (lf 3391851) (lf 855771897982861344)) (node (lf 18143888187405) (lf 12544308436063486623764) (lf 125351037042712) (lf 8191020978444014092300)) (node (lf 97318121824421) (lf 61030076604459) (lf 102266661453876) (lf 7305793463174249873470))) (node (node (lf 872488965) (lf 105015911211163) (lf 3162411) (lf 1080987063388209224)) (node (lf 10403094675) (lf 1679437) (lf 3416479) (lf 891795194289242120)) (node (lf 1318945) (lf 48934106505241) (lf 1053965465221333016) (lf 675621313871790100)) (node (lf 8633913990596238000266) (lf 7315497005) (lf 14630469686) (lf 936857580050448454))) (node (node (lf 40133852209157) (lf 1597507) (lf 3547567) (lf 1026932873683042380)) (node (lf 30238650343447) (lf 5302214727) (lf 442375) (lf 91265370996744)) (node (lf 1351717) (lf 15034212570) (lf 11274731560) (lf 7674728322658879438870)) (node (lf 3288719399) (lf 1657386792527724592) (lf 12482838586) (lf 3288719399))) (node (node (lf 7527046286980775231620) (lf 1026937276495052932) (lf 3490133) (lf 1026943868799320160)) (node (lf 2214797321) (lf 1712209) (lf 8456159256) (lf 114355115524104)) (node (lf 96218610196643) (lf 7181475939) (lf 837764097147093036) (lf 765702102512386084)) (node (lf 16040452263) (lf 208915397509228) (lf 704584) (lf 16040452263)))) (node (node (node (lf 1138821) (lf 34638307581975) (lf 3211543) (lf 112157031759944)) (node (lf 3288604689) (lf 44535120437257) (lf 3342703) (lf 104461457096766)) (node (lf 88521223348365) (lf 1745044) (lf 8456306712) (lf 7231844329804901122060)) (node (lf 96768366002340) (lf 15973834922) (lf 119858847760436) (lf 7674737351848366751806))) (node (node (lf 11074117765) (lf 1532061) (lf 3178801) (lf 128649974825032)) (node (lf 29139004497941) (lf 44535388872717) (lf 3539325) (lf 84668301131784)) (node (lf 123705863938193) (lf 1794139) (lf 1080989262411497496) (lf 7305631310497920057364)) (node (lf 26941055131661) (lf 69826572574823) (lf 16107044918) (lf 8781650087062056714310))) (node (node (lf 79791760605869319544422404) (lf 13356277955) (lf 3227975) (lf 1008922871206690900)) (node (lf 84023517546408279781031942) (lf 7449731143) (lf 981870486713761816) (lf 882809985133166600)) (node (lf 99517145063587) (lf 53332690018385) (lf 116559507521576) (lf 936831191771381782)) (node (lf 4228243499) (lf 132507124760752) (lf 12483084346) (lf 4228243499))) (node (node (lf 647199) (lf 98530627489893313900199942) (lf 3490145) (lf 1080987064327864416)) (node (lf 50031738724379) (lf 101553901283135817486237712) (lf 1026922976333217816) (lf 5682263784414951669772)) (node (lf 95668787273862) (lf 13134604257418382426148) (lf 1026915279751938092) (lf 8781505953182282924068)) (node (lf 11215841098488869093392) (lf 1720444884831944766) (lf 1032264) (lf 11215841098488869093392)))) (node (node (node (lf 1204359) (lf 3691323417) (lf 3178785) (lf 1053958868151468104)) (node (lf 14026940557) (lf 99740291233317385788735498) (lf 3457393) (lf 675621309442588680)) (node (lf 4228128799) (lf 52232775720983) (lf 123151745466392) (lf 7010528436916257636364)) (node (lf 90068884478223274941366282) (lf 7584194667) (lf 128654940913716) (lf 936853182003937342))) (node (node (lf 13221798021) (lf 69823216705591) (lf 3473717) (lf 128651317035080)) (node (lf 117110136283269) (lf 114362968260804) (lf 3441023) (lf 936836688792256520)) (node (lf 1335331) (lf 14899962010) (lf 837755301054070812) (lf 720658409657204758)) (node (lf 97318390292645) (lf 131957436268718) (lf 1026932871938015286) (lf 97318390292645))) (node (node (lf 614411) (lf 46734412161093) (lf 3162443) (lf 1026937271729553492)) (node (lf 18143619768329) (lf 14966989007) (lf 94563771711512) (lf 999903577189629960)) (node (lf 8412490009117514285188) (lf 1585320401457315920) (lf 131952670539816) (lf 8191210137324945391642)) (node (lf 11879702699) (lf 679987) (lf 8412634134196832010298) (lf 11879702699))) (node (node (lf 1187975) (lf 113263053914246) (lf 3424613) (lf 8855491123045232099428)) (node (lf 837755303000948874) (lf 132505178579089) (lf 15033171992) (lf 6272559594774731063308)) (node (lf 22542605918217) (lf 61029808136231) (lf 8412670155297269645356) (lf 7305793449980110340134)) (node (lf 1080961229026328744) (lf 3178761) (lf 14630568026) (lf 1080961229026328744))))) (node (node (node (node (lf 548869) (lf 3959873587) (lf 3162383) (lf 131956428636256)) (node (lf 1695879) (lf 44535120453701) (lf 3424615) (lf 666609718919331852)) (node (lf 18143888236565) (lf 1080987069898653840) (lf 116553870278680) (lf 7453151215494289850380)) (node (lf 26940786647049) (lf 1974441) (lf 8855491092258906521644) (lf 855777393594843178))) (node (node (lf 1597587) (lf 11585104751532957909018) (lf 3260711) (lf 1080983764853276744)) (node (lf 1204243) (lf 8043708269824413548682) (lf 3219847) (lf 720658405899026440)) (node (lf 4228112407) (lf 48934106603545) (lf 8456421400) (lf 8781505939988143390732)) (node (lf 129205167022243) (lf 7584194605) (lf 589878) (lf 7674737355146901635140))) (node (node (lf 1237127) (lf 12819316910) (lf 3522875) (lf 1026932872072429644)) (node (lf 7822230220957683957892) (lf 5436465227) (lf 11275395112) (lf 792724797103849480)) (node (lf 11476967587) (lf 69825498701911) (lf 1053928081826037788) (lf 8191210135125922136086)) (node (lf 792728653582860428) (lf 62129856716849) (lf 1053967664244621366) (lf 792728653582860428))) (node (node (lf 42334217805837) (lf 125908377247941) (lf 3244369) (lf 1053958869493825620)) (node (lf 2214797333) (lf 14966972615) (lf 5771804696) (lf 936857579513495560)) (node (lf 88859811084653856798556166) (lf 123709957996704) (lf 1080956278002286632) (lf 8781505950983259668512)) (node (lf 12819226795) (lf 1007723) (lf 8855464078357723643962) (lf 12819226795)))) (node (node (node (lf 286739) (lf 4228309031) (lf 3293455) (lf 15301853284)) (node (lf 2214731785) (lf 44535120453641) (lf 3457387) (lf 855777395541000234)) (node (lf 88521223397525) (lf 12544308434414017740820) (lf 6845693976) (lf 8781316788803793485836)) (node (lf 11342766245) (lf 109412288176133265261609002) (lf 12080185396) (lf 7674728344649111994430))) (node (node (lf 2483101701) (lf 104466155389082) (lf 3195179) (lf 125351171489864)) (node (lf 10403111059) (lf 44535388921925) (lf 3441021) (lf 936831191234035720)) (node (lf 53328528777241) (lf 53332287332425) (lf 123153758814232) (lf 7231817312605183361044)) (node (lf 8633913991695749628042) (lf 1957999) (lf 15033172022) (lf 8191291226307494019142))) (node (node (lf 79790579942186610048679940) (lf 4765294659) (lf 3227973) (lf 1053954470105104460)) (node (lf 47832447000599) (lf 6375989323) (lf 1105974) (lf 93464394285064)) (node (lf 55528357437477) (lf 123160269373646) (lf 92363809013800) (lf 882787996242837526)) (node (lf 4228259887) (lf 16175194321) (lf 116560715481146) (lf 4228259887))) (node (node (lf 253969) (lf 1026937276964839556) (lf 3391835) (lf 1053965465221382240)) (node (lf 5972959257) (lf 53331750395977) (lf 12482723864) (lf 999913472794427400)) (node (lf 783718705347707014) (lf 7181492323) (lf 11543314476) (lf 7010555471708161441828)) (node (lf 16040583343) (lf 69826438225983) (lf 15301640264) (lf 16040583343)))) (node (node (node (lf 1204357) (lf 11437260579116744491030) (lf 3227927) (lf 116554004594760)) (node (lf 5436219409) (lf 48933166948361) (lf 3375473) (lf 666609712007053320)) (node (lf 10805813397) (lf 14295793812) (lf 116554004594712) (lf 7305631306099873546252)) (node (lf 1400875) (lf 130857655943338) (lf 123157382692916) (lf 891817185730150462))) (node (node (lf 13221601413) (lf 1482925) (lf 3244337) (lf 131948912361544)) (node (lf 46731190542357) (lf 12249124497688531337228) (lf 3359103) (lf 855771894291628040)) (node (lf 10805805200) (lf 12765696389844703002650) (lf 128649974824984) (lf 8781505944386189901844)) (node (lf 24741897609229) (lf 69826438324327) (lf 1032246) (lf 999913472794493008))) (node (node (lf 79791760605869320014209030) (lf 13624713411) (lf 3260743) (lf 8412724220483030745172)) (node (lf 10134634630) (lf 7449862223) (lf 11274616856) (lf 891817184522125320)) (node (lf 95119098552453) (lf 53332690018337) (lf 11274993704) (lf 7231844337501482516506)) (node (lf 7449468971) (lf 1007699) (lf 1026922976333332538) (lf 7449468971))) (node (node (lf 647215) (lf 98531217785703672605851654) (lf 3514795) (lf 1053967664244637796)) (node (lf 50031738740763) (lf 123709085573325) (lf 589848) (lf 5903624713299868942348)) (node (lf 95668720124038) (lf 13134604257418382180388) (lf 1080958476085690412) (lf 792724799788285990)) (node (lf 91882494582086001678942224) (lf 3187075) (lf 14228111444) (lf 91882494582086001678942224)))) (node (node (node (lf 1204363) (lf 3557105689) (lf 3244321) (lf 1080980466318344264)) (node (lf 11879587985) (lf 129206509478091) (lf 3482023) (lf 693635708220506120)) (node (lf 6375612447) (lf 48934106488855) (lf 125351037157400) (lf 765688908372852748)) (node (lf 90068884532267569981440010) (lf 7315742821) (lf 131953475846196) (lf 8191291221909447508030))) (node (node (lf 73735) (lf 69823216705583) (lf 3424567) (lf 131949851967560)) (node (lf 810733704834072708) (lf 114362968260748) (lf 3473791) (lf 87966836064264)) (node (lf 2617548835) (lf 14698496154) (lf 125354795368476) (lf 7305658333195195957270)) (node (lf 11879686315) (lf 1080995317913600174) (lf 1080976068271767606) (lf 11879686315))) (node (node (lf 1155211) (lf 55530505183301) (lf 3195211) (lf 1053958868151615572)) (node (lf 2214797335) (lf 16040730831) (lf 1026915279751708696) (lf 1071961172301299720)) (node (lf 8412526037914533249156) (lf 1585320401054597152) (lf 11275321384) (lf 747685504979615776)) (node (lf 11879702695) (lf 958565) (lf 8855355991966666555450) (lf 11879702695))) (node (node (lf 1433745) (lf 113263053914246) (lf 3457381) (lf 1053967665586847844)) (node (lf 981870491076804746) (lf 132506252353681) (lf 15301640216) (lf 6493920523659648335884)) (node (lf 3288670247) (lf 1612349146651181126) (lf 8412724198492798189612) (lf 882796792335859750)) (node (lf 8855234388183685070992) (lf 3227913) (lf 131956025983066) (lf 8855234388183685070992))))))
set_option maxRecDepth 524288 in
private def p13517 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5040d9819c88f30f1c0fc4205845a079c12141fd840a01fc0fe447583320ecc3c4446b84221d02217c36b06e90c26241847884df0c24137430d88ea1302137c323085e0c3423584bc819302b407e40c38192005c061426984d2006c13743cd89620fec1e6483f85460cfa1bdc26706f520f617c8368896711b425942ff85ba0bfc045481b8086116422a87ef100a002c0b3405f80be02640454037806e01aa3fbc121024a048c3a347dd84ee11263fb8052881f028440d424180820c8424987dd01a9073e0e7840f0892090241dc7f700a120e605780d6906f02bc07e44a18326128241ac21101a120ce1e88200821f02b408780fc90630224181440980b607541118408905f10840cf482d830612423fdc13f0ff61fc40b2482b85d20a12404c0a3101112d60e984b490530b9c1424827822e04da412c23b03f52036023808a9007027c09b47ff83c22072220c441044912e617584b88fa707bc3e9441f85ce0a0a099c41f02651fd61e283888883110425447ed805209aa2b3c40708220ff422d85668f7f0a6402b456780a6001c13a45658642035225cc1ef078105860128160896b050c403842d033d12b61ff8052895707bc124442d8442090a0e2c05b0366050421640a981ba02a208cc03502320712252c80304ed10b60e5842c8947010c3f6449f87ca1efa1fbc04507ed125602e856689270b3c3ff415f8072057a243c11b10190fd608d87f487e30f941fa4053807e014a027c03f009d015601f805480a300fc0284057807e015a1c7c3e7071d05960218164833b016c0ce4277808a09da14dc05d053509d6022827484f7011413d4279808a09e20b4c04302d105ae021816a82cf010c0b340d580820352068c04101a108261f1820886230f84188430f87c20c3a186c3e10619067e02d819e853b017414e43e987ca0fc2112c3eb04490cde1f48336844f0fac113430b87c20c2a1f9c3e507e50dde1ef837686e70f7c1b9437587be0dd223ec4a3090d10fe251843e88ef128c23e445d895a12aa203c4a5080d1136252845c888f1134223447588ee11d2236c47708d9123e24f848e8913127c2444463893e118a23fc49f08fd122e25c848a890712e4241444b88961252234c44b08d111c6238849287db12d41f644b389660fb2255c4ab07d912a625483ec896312c41f644af895e0fb2248c0430ac902a6054804109211fae16d87ea885f0f9421747e380c61f8a0e0c06303811f0602587c08fa302843e842a780ca0a9a036c05f00d90aa603282a882ef01240bb4173809205ca0b8c04902e105d60248174835f018c0d741a980c606a20d5c06303551ef603187bc835b018c0d640d9808e0362035c05f00d501a602f806881ff018407f40fd80c203f2080c06102010a0602582808507012c141427d84b209f23dcc0490f7110b6216819c904702ac06b41c58132017c0e2806881af011c06b427f803a009c13f428580960a12224c471089110a610984289043018440e481f804e005c13644098812067a40ec0a310370b740454819878e0bd2405c05b10011fde21383fc8fd70124141456784a6202a2b2c1d30fd5129e229845f894e117a069c06303ba022a03cc0790fee034a155c0650555158e2b18565076e159a40bc04903be022a40ac2150851204e10a880090230ec431e480f858e00fc129828f04ed102e03c840b07fe014a208c41100f1203601f80dd01a5202e1c6829c880f101c03c47ed8fda059a404c3d304051fee01f817d005e013a21bc3ff086d1fd606e808f03020734214c03f0ff611c42148165001e00143fa47fb807e100c20d87fa89430f4c0ff444f8942113a22dc44b08b51f7e1e882028337016c0cd4443895a110a237c4ad08dd103e2078078885b10b43ef81f4885f0d1c1fa411581320452204c079081210ba403c4a5085910962508424883f107c1ffc4a107fd04c606e81309003010403c87f701a9110625c84408f7f0fd425bc3ed0f7e12da24ec7bb08f11086253842e87f3010c40043f7884210a41fb83f907fa116424e4805881601e224ec49d00a511562508454900710a423884589003050c0b347ff84a60c8413d47fd81c21f9a3fdc04f000603423fcc06505b2022a206c40d00f1105e25084168fef105c250840a881b10343ed80d088730fe421c449d800e09da08ac05f022a1272209c4a508251f9e02780790fce0ff23f8c7f10841124609080d088a312942104427894a1142204c4a70811106620c8491084d1fd6068804f0fe7104c3f8c4a507f91fbe1fc8428891b12b424647ed885201e41fc840e8fd7050c0b247e983ea10d603c84350fcf1294203449d806601a20b7c04903d605140b743fb87f61272081c06102051f96173836288d7128c235443b894610ea3f1c1e703510af615182bc860f0f941f883c9096e12e424b43018602020418347e187c20c94184830a8383051c0e081a88f9709643e5415f817e00940af47df894a10d23eec4570fb7124420c47d98106021c01547d787be0ddc3eac3ed08fa128c257427d80960b8413e47d385d6022a3e8c36105ba0c123e7c09f04011f360f183c08f97019417082a68f87019412b87c28f930b6c3e3c04b04aa09fa3e2c36105ba0d3a3e1c2b905b20a9a3e0c2db04f91efe25c84a88f7b05240d4447b895a11ea3ddc4b9096d1ee60a481e502ed) (q (ReplayFast.packedGroup 6 0x1d5a398c7310e091cbe39781090e651cc639a81090e61134e1c684d2906700bc41940ef81be03b407786b090c7009405f40ff866a03fa0fac43903e920ee21b81f49067061c027482d874e0e8c2ba4509863e142238ec2d90b0d11e600b871c886b074421a8478838b1bfc37c81c50df91c76013826a86b3084c38e435586aa0d62251c1df0405003600680130945026e04d8608903307b40ba47fb858e0bd214fc2c3060a0a7c1604489891212fa24ec3f3093a210a3f4c09705961fa23c2c03d0aa11aae2af86ab0b411e0e04b8818881700fc2054779842620b23b6c06303ca022a3b5c2cd04a609d20d5c39303551af605786bc8acb04a42b244cf898a086c26747638122014a391c2d5027e121a38fc38b077d1c76108877888f3074423c45e9873e218a206c3e50bd1073e020840c823b04740e7471b83c620ca252c20f10e9121e1be84a50ff5004614a803100a1001e06e8007051e1f6c2438011000620ea185c3df06151c660f1884a87e30d141f845e987d60f9c2f441bb8e321e0c38e81bb0ed515460328550836b06d43c28723036e1dc20dac1b5036606ec38f41b58e3606d43b6476185ba0d42396c0890e591d360ee81e307291cb604081fa8e2f1cb407480db0d61154612b802a8a9b02240d4452b871a06721adc35b067d14a60f783c28a3b14742a645278f161dcc0d9878686230f84188451d847a154228dc1ed02e1010e02187168657146c29483490a390c8e191832a868714ac1a185268b9f173c11e85a8887f10fc25e454b9126152a09dc08102751aae10f85048ceb1d34355828f0e9519ce03f82488ce3095414046218762221230bc08106a5141e1d8848a89330bec17b808a87bb00a40ae433787ba0cda245c3ab07be1174254888f0932122c1e581b30a0d12ce33886730ce90e86259839d07420e7c2c1451b868a0d1c28d450786da0e3a097c3e7025d0cce10e84e086630f7c447432b8666185c1958506864f0cc431083270a15145e040835086630c94198851c86670ca41998516892f120c24b4673876219ca352c8790d490d6e171835085fb0bf415f435786de0ec41c7435586aa1e7c1ad876486ab0d5c1aa876086b31d8c3ce83590f45224e449821b043e1532449c4e30432135a448c5af043613f22c3c257055116061398758896712cc1d383a30b0112ce33e83ab0b0d04be3ea8862813715040978504806700cc04d80688877022412443db86260c5412b886686170eac22e4209865e0984185406d895e10ec23b820907b60dd201ac03500d910f621e8208862312cc188488f87ce0db41cf85ed8faa0dd229fc5ed0a7d223605680be818b009c00d80c4911711b4240488986d60e8c42c4887876a0fa2332c665076a197a31bc3b3076e18da338c3b3076e19c2330c3b3076e1982331c3b10cc52216139837e8fc309843f0487790ee18ea1f9c3b507e51c8627d82730a0117b609784fe86470cbc19185ec8267023c099440982461022003c093000d10a60c184288e331c8438c4479812e11e2224c093089109060948240909f0b5442748478146211a250c0a3094120d60938834892b0b3424a4493808a124a439c03d10e51ef60f287bc91070df41fb488187ca12c243fc14f075610ba43ec1df02e921ee0a2817290d30e8c1b947dd85ca07a41c883be87ef1f741fb4729828621a2352c7290d62036c35248798e52039434ec0eb0d39204643b88110c7121de1da83b30c6921d609f81d902c921ce0c981bd06f2051c0ae486f81da023c027434f85c60ce41a7482585420e4a1dec09f104a04da1ddc3bb01120ef2396c6a501c21cb23fdc37d10dd1af619c80fe812b046c04a80788457098419287a882230074088822b01f91aee35c86bd050e1aea357c2870d5d0fd610a83f482670374099804e8eb30ed41bf4717812206040e6840700f20ff4001804e87f3074c1fc471382fa1fea359c36b06e51a860ec88148d3f1a7c3ac810b0e2d1a7e08681070e251a6e15183928d331a64350869702121a7a34cc6990d36042c3594699821a041c34c44c7899e131410e84c68fbb004c00287dc81cf011c07346a781ca1a9a073c72910e6039c06f869c90e7011c39486a701b61a82394c0ed01d20384394445782d6106406a40078802115c1478275000e0142214c0e108510fde1fb816690e304fc437c1db02cd12b62568466889f113c23047d98fb20a12436c257054d21ae03e807b04ae00ec01547cb86721f2a434c1d302d5219e01d826a90cb01240b880210115097e1d4825e90c70db41b9425f84be0dca430c361067a043c18a446385460b020d0c1a107290ade2588463056d217e23b849a88830f84103823d0881217611e8474887b11fc21e4721836e06cc39047198e3206d43b7485b80ca018419f4445891e111242cc4b108fe0dca25bc4b707e511061f5844090af07940a48170831b077c0a2818d02e111061d08199088121560a28853831e05c2253c2cd04a609ec253829c90a30b44129837d04f5213e1be8278909b01741678406845b08b407e484b813e022a424c2e90505211e1e982db060521160ee81bd028e06a2421c3a3085d0ac615882af0e0520ee41d827481c71c2c07186f29083028404c870888930b24147844904f11d3e14c82950e9d10ce22584328e83018c0f3808a80f3010403c44c18396) (ReplayFast.packedGroup 6 0x1c1c3e1870280df02240ea80790df603cc386827f0e0a036437980a700de024c44e87090dfe1f2c0f181dd01aa1c3c37e841b06fa227a120c1d500f21bec06c86f30452029c0f781e90e021bf40938215101507ae0ea80790df603cc38680b10dea03643798229014e0ce4383805d03d6090438781ef0e02049c409424183d602c437a80f30e1a0ce4383833503aa01e437d827f0e0a0364379822906fa003c2538701071a079c37e41eb81120754079870d01b21bcc053806f0126227438486ff0f96078c0ee80d50e1e1bf420a845f01621bd413f8705066a0ce424a870680f30364379827f0e0a1ffc34b834303be1bfc44e80d90de607ac380812703ca1bf402d8229014e038c03c41d584fe1c1406c87ff0de503e600e801f011a024c04582dd0e1103ce07c86fb01e607ac1a140f381f21bec01280f30e0209fc38280a701b21bcc4428565082e03e437d8129008200940ea86fd03ca05da07cc7fb04f61bfc13f870501f21c3c1be841901b21bcc09483210452029c12084571001106613f870501b21bcc05381dd03c21bf438082150832159207cc27b0dfe0364379812904fe1c1419080b10dea08a405381e3113203ec400852b042a1bdc380809f048603e409b40fb81621bd4013802500b6017437e80fb0e0d14ae13d86ff03c6226406c86f3025209fc38283210452029c155427b84f61a5a155c0df00f109ee44e827a81f70b941c881af01f60aaa13dc0d90de608a40948428801b206c006827a848309fc38280d90de6029c00e801f011a024c045870905ba0b6438682410e0d03ce44e86ff03be14aa058c0d901e602c23ffc31f0e151fee06c82130de51f2e06c86f3003a007c3e5427f804e09fc14247cb8ffe028c3808817042a1bea394c3c5078e12e438742ad8062024c25682f50e0e0ab43e5427f84fe03643798025011205dc10986fa84ff09fc173870d01b21bcc162812905b61c2404980a704520b84383805d0ff6073a0c6c181031a00140b2441988321ca2442c0d91109229638e87150d2d228e0bf86fe91430b8c3834353866a0d4a44cc01d003e0234049808b05be1c2244ac2810e091efe0c186968ec7063c37c452f805e2262295c19102e108a60e483430df607660ec87010392091c0e986fd03b208a438044a180520a02208c38d0df9102604981830a5e0ef63df870a84f30774250418d83021d8a08fc1d7031a04ac08f87010dee07841478093077a05e438a81910df50636147809305aa01140eb805b080e0ff413c837d0df6063437c802f112a014a13cc05b03ae0b5402280930822116c147827903ff0364379419d83ae14aa09ec0930d2e0a3c20486fb03be06440c6885710ca05c40ff86f90dfa0bac171813d036200bc387870703ae0e340ce843107fe062402944098d2e0b24049804506fa1c3c17581e3077e12e41c587011142034c04586fd00c2050c20486f49143076402386f3024e10a244fc7ef0e51024e049869687ef060c1fb483985a61c1416b82cf0e1e20e438344a1837a128244ec0910d2d226e14187049133215437c4279864209e244bc1bd03fd1cc63988700912b06340c486f8911f05e40f68191031e1a5c37f86f9111e1c1404b81ed0781223e01782ed05d21f1c447870307160a5439c83fd100e113426086fd0fba1c1c15782c704a20a6a447c1ed05d20efa442c2110de51f7e0f187de910709f4383416b850a0954381400f824e010410a8457100a2004212800f02d5115e004800b08ad21e60f586bd0df521360a081d302fa059a41cc25910551fc63f88052905f09f4382442d81ba1cf20cdc1cb036610b40cd481586421cf23fdc0e10d2d1f8e21486fa84430a4438541058442041407e41d580b60754402452f81e21c2a04bc71d008a1bfc04b8187005e014c1fe852f0df60734232870f05d60b943868707109a049609481250de620e437a452f8e3a1bfc04b8187005e014c201843907fa109c3d5870f05d60b9438687070ed60c8429786f28f571bfc0c3809703a205a41e3885703ee06cc37e473d81ae1bca39cc09300a51c7614786968867075c0ce843307711bb60c086968d7b1a5c232c09703b60604091c28f0e29040e15c871c815f1bcc071881480e70ab403987010246049c37a86f306721af40578235020501ce171806f00e612e42948247078a0e2c1c8822105ea1bf441784648dcb07ac12441698dfe074404b8179051e1c5437d83c7031e1be4017816900a51a9e1be824f05aa09ea2b9c22904761f8a2b5c56b0dca0a3c3d5456b850e0a2c37642b58b6208f42e942b38ad215ac11e8572826304c435f80e10e7904c607886a6811f023c09842af855e1ce41598708855f0ad41578706895b024c25687fa90eb0abc3fd838d08ca117c14d47fb855e1fea398c21109c51a7e00c802904d910de11c813685771a7c39841f980ca018c1cc4169886e07e209fc13f02fa05a201bc2bb006d21660bb8194873f0dac42c412f873e04ba297c0d7068700940bb432b86560d0c2974435812e10d225bc3e5047a12da3f6c3150eaf032419f473580321fb238cc2670625113e175871884cb094414d844f04c91cce01d83128c2308f41038224860f0ed418345d58c22175411e85b28e2b0b54441471185b60a0a22ec36301420d92085c3e108b9041e388810b020e1c52388c711021a))) (q (ReplayFast.packedGroup 6 0x12b2043c0550e121bfc00f804b019a021c34b409380aa1c2437f801f0096033434b81790326064437c86fb010f021c1fe8451109a21c437e870f05d2034a043c697005e1ce4041c2990e15015637f801f0096033434b86850d0e0bb400e83d305b6211c38780d30dfa075c04186fb0286021c0bc819302ce1be4211842b08a200bc210844b07fa21bc37b87d10e1a1c2c41c80f100aa0a5c38182b90e0e0e340ce83b903720f32043c01f05b6020c37d804b01a61bf40a183d3003a1c3c06681fd0362021c2118421033a220a043c11f0d2d020e0c881df10c9007e00f83d301061bec0c884a28107007c1e980830e0a1a5c043870701621c0c14587050106007c1e980870e0e02c4381824f003a1c3c3df809281630ae418140878e0a007c00e870f05aa0f4c0668253010e09dc2298093084205e410181fd03ba06c437e81430339024e16a84870e46050c37c82790df9021e1108696803f020c38280cd0d2e1c24049828f0592038c383880f08aa119c00f86fd00c6205c37d80b1078a0f4417a870f0562076c043887302fa1be200fc19701c61c1c38286970e120a3c04181230df6064400f88170736134c3874123819a1a5c40784590fde047e0c183f881c71c1438482c90d2e0a3c0498083019a019440b86fb01c602c408f86fc8163033434b81dd01a608041018047037a05e437986f9042602c208fc1d307ed03ee0ee889681c7020c03288170df61c24382869707a21c3c0ed8183010f1a5c04981228107033438280830e5a06c40668083058a022434b87df1012080c3878709078a06fc0e186fd0df2050408f84330e1a0e3445040838112021c041869702f2064c0c886f90df600bc071870f10e210ac228845b07fa03cc384881d05b21c34383849303fd03ce147873881c71a5c0178007003a0bac384870d102a1122066c697000e01dc37d80f302f2064c37c802f019a1c141be870f003a0f4438d8709051e04f439c870d07fa109c22884a50e02038c1728707102a1daa071c37d0e1e078c1df838b096a06fc37e40cd819a1c2442387c904fa0b02066c69701e6064c37c802f02f2033416282e105d21c1c38780e305da0a5415784ad04a21ce41d883fd089a0a6a066c69701e6064c37c802f00ee1bec0bc87c70e060a5439c83fd08a2129438081e1019903ce03b86fb0fbe1c3c1be870504fa03cc38488470f920b02079c0f303ba06fc0fd40f9885a1bda079c0930fbe1c3c03b86fb06fa1c1413e87070d2e1bf406a80e38ce21c0a06ac38d05da0b440188295055e0944132887506e21fd2066c04b0116008c14240b1827e00bc3f840af836607da03cc4350e1d011638286fb039a011404982c5000e1af438782e505d61c1c386805d04a61c7403c40a782521cf204ac70f05ca1c1c175870d0e3a094c02e804501260b1400381490dfa072c03cc125100a115440a827480df01dc17386ff050a1c2c14c80930052093412a82590e061c1c163806f02f2215c28d86fd0e1e0f1c43a406f84aa1c0c01882590e0e1c2c14c82e70126014c25683c70e1e07b40374077832221f2039c181113a001c1ff805701ae038a038c6f3024e02ba037c40508d20ff422682c70f8e1c0c1588031095a09443c1829b078a1c7c3874041805e074444e871500a61bec1fe8049100e074426087150dfa1db437d401f83da219200ec01d0dfe1c2c00f83cf05be0f0200fc89d03de07a40f687010dfa1bec107817f092211441fe869701e2015c14b82910e061c1412a882a803b0b7c1e787cc802b001c06b400f8ae608b2006c69700e201d403b800f002600340f1881c8027001c01080150046019438382cd0fb21c12007c0490fc5003637b86ff001a1a5c06e8730801b1bdc34b82c5001a0d4417f84b8801b07b40f786fb07ea1c02003c01f003a009c06c86f304fe1c1405886f5000e0b1416a82d3059a0b24387870d0e0e1c2419c82a70f8a0d3c37b849903da078c0f786fb0dfe1c041fa8696800f02c437a80d90de608a4053801d003e03cc38681d5001e003438780fb05d6022c00387091082208437b86ff0d2e037404a4007801e03cc386800d0e1e03ec07c81d501b21bcc11480a7000e1bdc08d82aa800f001c007800d0e1e03ec079870d01f2075403c86fb04fe1c1406c86f3008208a400e801f089e1c7434b86ff0ace004c22c845b0fde10140c680cd00ad004e13f87050e3a003438780f30e1a001c34b80d90de608a402081d5001e03e407d856705d602c437a80270ed609d43838013067201cc1534007801a1c3c03c86fb01e61c3400e801f000e1bdc22788a2800f003c079870d01f2075413f870501b2001c379400d81e61c3400780f903aa02c437a827f0e0a0364379801d001a1bfc410870900de1bdc003c0070d2d01be0378179001e03cc386801d01621bd400686ff10421c240ea80790df608a413f870506fa007c425809f0e3a1a5c171872d0406213c0be8707078a116437c8471037a10441dc406f801e03cc386801d01621bd400686ff10421c2413f870500f21bec07c82291149003613f870500f21bec1be80f30e1a003c07c81d501b21bcc114801d003e1bb4006811b0dee103c34b84650e11003e0ea80790df609fc38280d90de608a40f5806f04821c3c1be800f0e0207840f386ff0dfa1bb443c83f90e1210ac22d88510d4e) (q (ReplayFast.packedGroup 6 0xf04172839880030014000800b000e1bfc05281d10039001e02a81d900010016005809f0dfe00040e586fd039a1ee437d4001802a1bcc005808d0d2e000403a800500122102002c001001a002c05280050e0e001c4174005802a1bcc16882cf000900360008075002a1bcc005808d0d2e028c38480098fc6001c3828697059601bc3864007802a1bcc00582c905aa0b4c3848841000b1c3c006870c8003001437d800102f2002c001c07f02e9000600a86f30d2e0384005800900260ff440380150de6048437a8001000a1bec00380030dfe01fc10286fd001e1be40c7816e801f05040cd40098002001437d80070016023434b803f00821f9a003c00700b6016437e86f50292003a002c697002a1bcc07080090dfe1efc00080150de6002c34b8011000a046c37b884100261014234801f0e0a1194255870e803f002c00a86f302361bdc42081290e1a048437a87bf0002020434b801f0f8e1c0c39482ac803f002c00a86f302361bdc42080830d2d004e00580150de6046c37b8841011a0ef434b400580121bfc3df80150de6002c04680810d2e00fc20388050fce010c1fe8425000a015c0b382731135004602d80590dfa081437a4009802a1bcc005808d0d2e027c37b811b0851000e00a86f30016027c37b811b01461c2404680810d2e00fc20387e707fa00c4011805680030054379800b011a020434b803f0e02049c00086ff0146027c38486f701ba002437d82150e26000c37c4009800201dc37f40018d2e00040c38181008a1be40a286fa8003002c0468697007e00543798701024e00044028425082e101c20e83fd0102002438180130df60854350818d00220134079801e80271a5c0098041805e1be40a2800b00fe214a009c0150de61c040938697007e002c04680010ff9002634b80310081000638080150de6002c03e8697000e016c02e800100121bf438380130df2051c3c28703008a01041fe841301c220d2022c00b00fe1a5c0bc818102e21bea020c00b011a1a5c0038047009e210407c40138e021a5c00a86f301c21a5c00480150de6049c005808d042203443f988328023005437981270016023434b803f000e1c2442080a30dee1bfc054811d0dea041404740038026101c0e783fd0006004402880238e060a3c00fc7c70e09004e00580a30e120054379808d0d2e016c00486fd01a221cc3ed870308020042005c00700821c14005801305ce029c386401380821c1434b80230df6002c00a86f3024e1c0402587410dfa004c1fe84510ef1004e022870900821c1434b801f00461bec0c0804702d5002e022870900260104382804b003e008c37d81cd0d2e060444e80530dfa01843818031052a011c20583fd00ba002c228870702ca0b843a0820f0e010186020870504aa010444a4053808a1c2400980410e0a007c01186fb039a1a5c0c0889d007e016c40283ff008e1c0c12a882b00f1011e01882950e71011602087110e09004e020870500261c3c168888280270114386801f00461bec0e6889d0d2e060400a80710e020104382804b00261f4a022c01f00461bec0e6889d0d2e060400a80710e020104382804b05960b5c16787090e1e1c1c0f787f880831a5c11080410e12007c01186fb039a1a5c0c0889d0e2a007600e870e808309c400f80230df6073434b8181113a1194022828f05921c3c02086fd00c607a404580470de6014c261803f080e2014205856707fa10940028057019e0592029c127010e1c02020c0230df61a5c00f81cd05920a3c232870f04e201140a180410e0207bc02980870de6203403080650dea1c1c129852900e60e2c2188461033e03dc14e408783de048408d86f50dee0184088808a80a7008c37d814300b60b2434b828f003e07340c0889d007e001c20388050ace0ff4212805702ca033c39e404180461bec0a1805b05921a5c00f81cd0302227401f8007008220142128165042a1cf2020c007024e1cf2011c697003e227401181c903da1c3c0f286fd00821c240438705051e014c37c81f102d221ea043c0410e12008c0f286fd03da1c3c0e48089003e227434b87c70e0609f401882950e0e024c06a4053805e061c0d9883b00a5010602087eb0e09010601181e503da021c0208707072a040a020c02303ca1bf40f6870f003e22740f8838d008205e40c781c48083008c0f286fd03da1c3c1c6801f113a07c4020887b0389021e01181e50dfa072400f86970e0600c414580870127227434b8179031e014c37c8403036607d2043c6970e060a2c00f818b0aa501060c586968047012400f8697010e1c243fc870700461c140c580408047021c384804905b6022c01187c08083021c384804901261c3416e876d01161bf400e870f071a007438782dd003e1a5c11080410ec61322049c69704420b3402e80870e12007c44e8697003a1c3c0e881250a5e102a043c0870e0a007c0f8869710aa1be4017818701e6100c21c87ab012605c404a88648127021c382801f03e2215437c8697030e00bc079840308721eac387889d111e0f1404b80930df9025e0e580ae8127012400f81f10d2e025c3b64087894205da00fc6ff003e015603b86fa803f1a5c0c180870df2007c37e86ff019a0fe422883fd00aa1c242048696803f024c02a87090dfe007c025869701a603ec43982e1078a1c0c3838031052a) (ReplayFast.packedGroup 6 0x1e220f5c36b06fe0c241ba41e98bc6197432c84750af907160e286610cc906f600f81bc83cf014c04481be83cb01fc04083c083c7078c100409787be025a0efc5f90b5608f42e841c58cd2198c33340a786ee07144218263014d04f636e8799051e1e7a007c07903be04a401885d507be0984359848108ee11b418783d7095d00361d0840d095e0fb4258847d088e123c006862f0c62175c2ba800f0c650036006813c83430cc43eb8109034209841b5865e836f1a5402b8683052e1a420b7c12f03ca175204bc3e10d1e05bc32c408381060cc40d0408387be12bc23b8109085e0db42a3866f012e020c327413f87c204fc34941338776055c2b787750f1206dc393406787ca0fac344853d0bc2019c2b640ef82720f7c099868c813704e41f283eb013617e407785a483cb0dac084402d8eba1d9436e87470e4a00b404d40df8ece037c3a441df87460ea42df8653047a177a073c51f01ce14d20edc2450062015c0c340e581ca1d1407086da81e30764072c0e501e21aa20ecc79d0db60a3c3cb41d787b61d5a0eac7d700f1074e19586dd0f260a2c3cc419b83361b6a0c3c077023f047c07680df0d51047e39d80e10d6d04261ef85ec8083061c271402d805a042408f8040839f001c0e741d18db60a2c3cb41cf869a0cac3d141cd840221620e4c7bd0329047e08f84d482d70a0c2a6816a838b0ddc21782630ca1070e1528756837f06a40c741bd85420e620dcc3df07c2196a093c3b1024d06ce1ad833c836306c41d383a5074615e20d8c1b10b060eb432541b187520eac2bd41a3831e0e820d0c6310c6a18ec24e863c833f17742de86490af21104326417182e2160a0cec5c30bca19ac2bf885d0cd905c60b885c882cf059c31d41718d02196c33e84410bcd02160b8808483371e7414a87908323066c0c8828b052a1e520cdc78f0daa0a3c3c6419990da014a0cbc7550e9e1ac20c8c6d7050e1b620b5c27d0321021635d808501be1abc356406f80de14420abc16b02ad064e36582890d9101de289850f0a2a0ed403b419190920e6a03bc4f10a1a139428980770a29063e0028394831b00ec13640c186f203020bfc18d02fe060c369418d8d9a062c3bb418183021b320c3c1870426083c3a2418788d61dea060c3dd04d9006e013801b018106063bf828b0f0105f60c5818903061da20b4c62d02d215120b5c81102d501be037851282e303840b88674810b021433a4171852a0a2c3a840f985ba0d92037c50f09b601bc2864023873a148426e84e709e60dbc1d8802281cf039c26f853101f213d20b7c5e3033215f207cc0f9001d05ae31b863e82d3176c31f85bb009a189a0b3c63f0c3e16ec2ed84410aed0596311861d0c7a09bc315415d8a461444194852c82af21dc31e40e78a6a039c298403f830e00fa0a9c11500d2050e17d8368828308f41f9413f8c820bc432b400d801a183a04bc65f0c8a025c30e413d8b9217142e380e70b8104ce29f860282630e8c359403f807e1f9a05ec7570552032405e412f80f20eac15941298b9e17da093c3b30cf5008e1038022801b15c4306800d0ba504962b8860d0332174a091c2310489048608d8366820305c428d81a0817b0cf41718756805702f401540f58e660c52056c0ad020100ae05d802a809b08f41f8834501ea013208fc345093d03de07b882d0c6500c62d380310b99011e0238552823b01fc418411b810204da046c21f043a162a024c0490119044602487f8821b01242a8410b8092212a02fc04900bd0416024881c8057012401540fb870e154a07cc48d090903de1d583a30aed008e0cc802281e70f942fa40ef819e1a2a073c36f0c41038e130836b0fc2222c43440c5818a1d1a06ec32d04e61ba4070875281ab0dac139886906121d62024c049099e132a024c049098d01f60bf86c280930124105807c810b037c35c407d898a01f421b80e680930354042807d0092065411b820081b70d643a1820f0e7d03561c384c681a703143a240d187be2222066c497079503160628321063a1e5a062c799063e1e8a061c43f042d02c60d18394815f038406d86a281531cac07486a8814f185432182610c8d01561a08054814b0c6c18e8742812f0dac12f409587be04ba049c2db0fc9023e0b8885703be071a045c08b0a7502360a981570055022e2a0823d0a71021e22e813706c9020e085847307c20974177832f06220d7c08682b680f30ad43074077874612da03ac219066501ce1d18306806f027401b407187ce122a037c3e70a0d019613e87c9057d018e05f87330185018616c80b0802b00542b58291051a0a243714015802a018414b82930dcd01863d382990dc1005600a87a880b3098402c87e080bb208c18a401d803a09aa02cc88b06e5005600a87ac80af0f7c1f0861a80ab0dac44384890eb1014e1cc839303d20f02009c3b50025014619183270c3214641968654809f11f43ac404d8976110c2378337044d012e01d80c504d9011e27b821d0b4d011600c80250181010e03f81368083046c0994031847a17d2007c199001d008e1c784450449007e01481a9035a07a44124017804a005c0ae401d804e006c05f40158ad60a54374401387460dac1e4885f06e500460778130801f0e741ab400d83321842005c09d00d1002638b80e501e21a72003c4e30a0a08f427740058776)))) (q (q (ReplayFast.packedGroup 6 0x149c02d81cb0a92071c119881902e605d43d28019004a00a4058807f011202dc06b82850ac61e5c11d83d505aa03f403586db01ca1d6c17c8351005e02443fb803e800702f4051817310f621f405e8857046a08cc2a48019036a000c03440bf8a4e08dc2a440bd90fa02f40c5818910f61dc205ec6d3030a21ec36240bb9126138205bc3b507661582056c3df074612a2030c2b900c21cd4134847910d60c5204dc1d9015a026a052c0a501a502ce33882810e22009c06b8196815f006443140ad85320a443ca40478be6011c2c783e301e6169c10c8553070a17bc2fa85f1074612a400dc3b50f76120c1f9820f0035011e0028046815308e440140a789b207cc28140a5814a0312051c51d0abd026e36b828d0db1025e20f82830e220482037c3df00dd012602481c681270d1c1ae830d110d02161da867e8107156c2cb821f09f901f6041817d00fa1b02041c18502f606243634077887a210a011c1510045019613e8065058101be04a87d7073e16740a8858480db0f7c036404f809e126a033c1470329015e0d3818e80a70a8c3f6402b875600aa01cc03902c202fa026c47f110100ee1b58580803b0c5407a801d062500d607c836880671fb418a831304ae02f2018c1df006209cc2ea402b829e0422011c27303d5007e00f83628003041c3978000803f185c005401b86d60e02006c3db0fd900161c38004801704dc1b440058462091411b800b001a00c4002838500460eec0ab801b0e6e1e94075806e803719c41dd81570f3608dc11c8231041600ec3d2801b04d206340a9801f0265006e05d80d7003614243a44023870a08dc1188023062a08340ac804c8047082c0154005846200341c2800504160c640118031048a00b606c80a88047015c03b4005801a08dc1c282310062091400283bb02ae01bc00dc6df01c203a44118736800b08dc118800b0472083401180af00a600141ca80350f7a06941b487cf032900361188245046e006c0a6815502b600cc033840d074206b4016809703420032038c0930505019e019801b02b2056c0aa8231048a08dc0b5804d005a003e033800f03a101360268268806700cc00d4051821a0afa00dc20d001601441c28239005601c400d818c80e308dc1d08231081a19c412d824500ba0164072808307be1f54038408381ce14ca038c5e90d6614da015c385046e08c4038802b04d101c61c28237047208c40388043031e1f3c0e4407186d20d9416e805305720f6a02cc5d503be03740034051846208dc1c28313005a0144122813d0e2206dc03380590019019e3c686d505221e4202cc3bb001e09840e287a480a308341c28231046e08e4189802d048a04f40288059072e1ef40d581dd0329016616f805280a30914016813d000a0b6401ac395006a1ef418180a3032900d61ca87bd01360652016c0790baa04a409781df06d60162002c1e30fba00140b6814a805706f40c6400f852e0a2436b400b846208dc007814d041605540ad800b035a0c54016802b048a0eec0b88125024e1832015c3a1081a0682005c02b001e05640ad8155046e08e41188035001601360de826c8017053402880f300ae03dc2f784b108fe0134231800b057901360b488430a8617642dc86250c7201343144051829a00b40b582450322002c14f807f037d00b601880790baa04a4097842f04c2075424083e507ae11b410486088057003c0ad8155029a08c4122823704720c040d8802b081a06b41dd802d006a09a404181710bde06740f482f3033e09743c74035801e00ce1058314805b05bc03c402b846e003c0ad81b1047200d4180815902aa082c0a68231048a00ac18b80b700ce0214257847702d606442f780a70bd500ae23c810d03cd003e007820c8047078c0df83950e9a0722007c00f046208e402888230272004401180c90365008e12281ce801f003c1188245046e08e40bc837b0272208c01583a1077600cc077811f00de01c4338802d0eae040c0f781d902ba12cc19480230a4900b609c811f015a0d34078832b006e00b2038c1391046091408f813d0e221d84064833d03a500ce003882302720042015c8230272091403880b30272065400880330e9a080401581e50a2e028c032869b06aa03c428540b390460044003409b8e9a00aa038c7b9072a07b40c7402b8066080405182c2801f08340158237070a08c405980df001e026c0b381650ade17bc0ab8070813708c41c280b301be003c134809a827b064414182810112020401481cc81bf00ac1dd83850462091411b82390272208c09f813d02ae037c037413d827e08e44118385060208c412281d7062619c4078c34d01e20cac09e413f846200ac2068237070a06c403c85d507be12bc23b86b304b60c4a015c02b041902161ef813f037100ae1188239070a00ac04281391046076a042c385005609a41188239046e021404dc301048a01440cd402b846208e411b8385010a091409c882301de061c180802b00521cd41408190805707e40b581bf005602240e1819903210216106803103be1754139807906d60f7c15981b1060204e4411800701360c2c257848508ee0dfc35983af04b60e4c13e8084816f022c094800f016e001a057c0890102063c1008149032902a605780a881c31d2407086de83c707940f181cd03da06520f7c79b0f420a3c36f4125824a) (q (ReplayFast.packedGroup 6 0xd4400d8067062a021c046810f00ae161a00dc01b00de1bac05a86f080df018c02d87b080cf003c0414049814200540108099013e020403f8029004a00641c4826b05fa0f541e18391014e0c54040835300fe208c08b80ff049208bc00180a300c1008603e8005004200ae05783148043026404f8025004200a40408285014200541c2838700ce012433981e504b6001403f8235072a068c206806f0055019e04f87b900cd01f6050808100520e1434f82850029014e1c2869f0052014c11a824500e9014e3e0805280e300a43e0838500e21a7c182807f046a090c03ac091003901c616e82db01ae022411a824b0d3e08d40488061814a01da029c82906c5013604a83148067013400b401f8066180a009c00f00760e1c0078097003e014c27f850100c2005c02680130a09018600f800f0a02014c27f809700ee02b4022805d0a0a1eb43a8831d00e5014e007807c806b020404482dd0069011633883128003000415d80b30d3100de007803a806b0444046402d8d5a084436b401f8046003e01a800e803b007400f86d700ca1e5a00fc0b101661b6a00ec7910daa01a43c6400f8246003c002801f041600b2007c231048a0014007805d003a039400f400f84620014036820d047200141188245008a208c0b9800f00e2010c0028045048a08dc0548115035206ec2a4403584620076002806c80371ebc3db80690ddd003600e800d06d208dc029883d006a006c38c80610625007611b800d06ca014c1b48233062602dc01a8037023a0c54411810501360074057838500ea023c06040b78706007204ac867062501e6037809507ca184a015c07900561e6c3d080b50f49020e3558345010500d61b2803506a5026e043801b0626026c2c34027850e009a05ac28d004d02ce145802681630a2401340ad84e6009a055c329004d006e19f801a814f0a8c00d409b8696006a04bc0230a05024e17980268123009c0ef8031025208ac03c403f870e00ea015c02b007d023619d801a810f0cf400d4085864a009a03ec3850075014611a8136802b0054013403d84d200f440f805080ef13ec00180bf004501d60e0818e80e3135c051811e80db000c051401b803601c42ca85ad070e08642ac401b80da18041c285fb0b5a17fc1f280ad003617f2038c00500db000c2ac406b8526009a034c291004d019614b802680c70a64013405b851e009a026c261004d011e2e583b50b9100ae01583b707621a0201fc677024e19e2015c0850cf9009e023800301f5007e00184d6802f000c2aa8005004613e2001c179001e05cc0328237001e051403281230462005c00f8003043a001c053876f03121b4200bc065003e05e4034400f801e048c032400f800608742808505003e024c023800f00d613f2007c01f008e005c0078003043a025c39080da802f000c11c8074801f035c001821d00b602ac007820d09c1003e065800f046608dc001805b003e167c2cd85a10b1a058c0a08207047a030a007c179004e007c001801706f20a040078046803f01941c18003043a13fc282850107be08dc26c83ab009a21fa007c01f041e003a001c5a700c616ac0bc8003062a00fc19684e2800700ac2d581790b520c94001803f02fe083405e823700e200541e981fc80cb008c02d84e0805716dc03183e500ca05e40648383046e16cc2d8802b0ad101ae03584fa80cb16bc2db85b300d616aa031c58900b705e4449403b8176008e058802304360e1c1c280470076167c2cc8593065a09cc067805b01c6164202dc05d01661d4a01dc0230436166a011c5b30b12016c01d80230b12224c2d185a9070e0e141f585b5016e16c202dc5b7112616ac1c383850626011c2da80910b61008e2c48023016a224c1c383850b6a16c40328151046615a201dc05b070e011a011c023046a14e2011c58900c602c42db8387008e0e142d885b5076a0e8c06280b907d204ac2d184cd09a216ac11f803b004602343f480cc80cb0e8c03683d900ed018e0bc80b080570dac015405381ea223418a403387ca006c056401f8302064c14b82910ef9003618a823b027208dc0198233026e028404f801f00a60c4c006806306f20e14012810100b301f42a54033847604e4043823b01a2034c08c823b008604e41198861062a208c11d8315062608cc0198247046e08ec133815f00ca08cc1c3804700b2026a069c23b0086046c119823701a6216c085805f038e0c5405781ae81a708ec09c80d3010f0d8404340d38476034609c823b003d02f611b80bc81931574049c503043a16d2035c3290125008e1d5802280a70c540358052818b02e41f940c1802201f426b409385e6024a05fc0050aad02f601e80c081730dac1d183b5097612f425f847b08fa0fec0988759050e0f2205bc26101a102c6449854b043a1622048c25b01a902361d183b50076125c1e4406b822620fa02dc08d0a9d00fe118803f00b6028c41180e500b6135a034c23703f9016e001817f00b602a4034405b800600fc02d8231025a01ac05c800701ae0042035c12d02fe01ac36680ed000d01ae0bd820f0306168c36288450d9e088c35a88370022138a034c75f03061afa02dc77b03061b6a01fc2450462000c12481e102fe152a017c2350489000e372887d017a215c43d80030462028c05f400390f621f405e88570d56000c3c3878b0ee6) (ReplayFast.packedGroup 4 0x1d4c10882130f2e1b943c040058156182430385af003e1812001c085002d0006000800505060e1400780d9000600bc11a801b00960074004800680070a0c00080050006010c0bb8385026e017c04f8195007a0052000c005070a003c01081390086002c03d8001013e0c54006817700720652010c117062900160508005104e0c52002c0a100a20e1c06c87d1050609141c2800f000a012c03a400580120012001c0150d3e00840018014803b009400e8063016a1b5a001c69f070a000a012c6d90f2a01a43ce4003848a004c0018063016a01b436b4003848a000c051801d8db6016c3cb401b8122006c3cb879d004e1e4200dc01b0f2a02c43c7401b80d602d43c640198046025c2708093112100060008235000200740008231007e00a40008019046601fc02b83a10462006c0128235018e035c35284ff006601e2014c00100430e14118803a803b08c40154001805200dc1c283870002013400d81430036009406b807f04860204014828506a20044002c00700c100060408029050a009434f80150002014c0384001810200a41428015013a01fc121801d000a006c012801901fa031c000808a803700a4040828500fe028400a801b0d3e0de4010809f001e05d402c401b801e012438c801b026a00aa00dc38301420054010808100fe))) (q (ReplayFast.packedGroup 3 0x10ec044811b01b2014c0bb8040800b00041c38045000a10ec02e800700ee00c400e87d10149001e0008235023500161c28387001e001c00582ed001a01dc0048004801b001c0058063008a000421d805d0059002e0038045000202241c2838700261f44005843b00ba036c0bb802d00ca01dc052800504220bdc39a874a80170e1c2da8001002600d416f83870fa201141c285b7001617043058349008e1ed2005c001002600d42d98077069201ca003c04500020e1c21d805d0f2e001c00580130fa20b7c3d887b307de16da005c04500020174003800f070a0e1c176813b0013008c1b1809709d213b402a84ea800f) (q (ReplayFast.packedGroup 1 0x41c280110a0213fc28280ad07460dac1da804f079100160078387012d000e007838705da00041b480188003000409d800f000a01dc00180230002) (ReplayFast.packedGroup 0 0x6e036403b80050006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13517 : (runProg 6 (evenMask 217) (s13517,get4 s13517 0) p13517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h68 h76 h79 h94 h96 h100 h116 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u127 := (R u124 (R u123 (R u121 Z3045 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3046 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3047 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3048 121) 123) 124)
  have u128 := (R u124 (R u123 (R u116 Z3102 116) 123) 124)
  have u108 := (R u124 (R u123 (R u116 Z3105 116) 123) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s13517 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z1232 u96 96),Z3355,(R (R (R Z5631 u32 32) u96 96) u127 127)⟩,⟨(R u71 Z322 71),(R (R (R Z1815 u100 100) u107 107) u115 115),Z3782,(R Z5861 u127 127)⟩,⟨Z650,(R Z2077 u100 100),(R (R (R (R Z4833 u32 32) u76 76) u96 96) u115 115),Z6892⟩,⟨Z976,(R (R Z2635 u52 52) u59 59),Z5299,(R Z7614 u108 108)⟩⟩,⟨⟨(R u65 Z29 65),Z1447,Z3498,(R (R Z5673 u100 100) u107 107)⟩,⟨(R u71 Z369 71),Z1903,Z3854,(R Z6733 u68 68)⟩,⟨(R u7 Z716 7),Z2207,(R (R (R Z4871 u76 76) u107 107) u115 115),Z6983⟩,⟨Z1053,(R u62 Z2781 62),(R (R (R Z5351 u32 32) u96 96) u127 127),Z7790⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1574 u32 32),Z3589,Z5711⟩,⟨(R Z488 u76 76),(R (R Z1975 u110 110) u118 118),Z3885,(R Z6793 u68 68)⟩,⟨(R u1 Z817 1),Z2401,(R (R (R Z4990 u32 32) u96 96) u127 127),(R Z7223 u108 108)⟩,⟨(R u94 Z1107 94),(R (R Z2876 u115 115) u127 127),(R (R Z5475 u91 91) u107 107),(R u94 Z1107 94)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1726,Z3665,(R Z5780 u115 115)⟩,⟨(R u28 Z554 28),(R u71 Z2016 71),(R (R (R Z4786 u32 32) u76 76) u96 96),(R Z6856 u68 68)⟩,⟨Z915,Z2489,(R Z5183 u115 115),Z7456⟩,⟨(R u71 Z1163 71),(R u62 (R u57 Z2971 57) 62),(R Z5541 u127 127),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R Z1313 u30 30),Z3384,(R (R (R Z5637 u32 32) u96 96) u127 127)⟩,⟨(R u71 Z332 71),Z1820,Z3789,Z6067⟩,⟨Z654,(R u57 Z2086 57),(R (R (R Z4840 u76 76) u100 100) u107 107),Z6896⟩,⟨(R u28 Z984 28),(R u116 (R (R Z2715 u100 100) u115 115) 116),(R (R (R Z5314 u32 32) u91 91) u96 96),Z7659⟩⟩,⟨⟨(R u65 Z33 65),(R u94 Z1475 94),Z3505,(R (R Z5688 u100 100) u115 115)⟩,⟨(R u1 Z398 1),Z1920,Z3873,(R Z6755 u68 68)⟩,⟨(R u7 Z723 7),Z2247,(R Z4876 u76 76),Z7038⟩,⟨Z1070,(R u62 Z2789 62),(R (R (R Z5433 u32 32) u91 91) u96 96),(R Z7799 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),Z3611,Z5739⟩,⟨(R Z492 u76 76),(R u7 Z1984 7),(R Z4144 u100 100),(R Z6810 u68 68)⟩,⟨(R u65 Z849 65),Z2413,(R (R Z5060 u32 32) u96 96),Z7264⟩,⟨Z1129,(R (R Z2899 u52 52) u64 64),(R Z5496 u91 91),Z1129⟩⟩,⟨⟨Z294,(R Z1759 u100 100),Z3696,(R Z5787 u127 127)⟩,⟨(R u28 Z560 28),(R u71 Z2022 71),(R (R Z4807 u76 76) u91 91),(R (R Z6865 u68 68) u108 108)⟩,⟨Z941,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z5209 u32 32) u91 91) u96 96),Z7490⟩,⟨(R u71 Z1171 71),(R u62 (R u57 Z3130 57) 62),(R Z5583 u127 127),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u28 Z1347 28),Z3390,(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127)⟩,⟨(R u7 Z340 7),Z1827,Z3823,Z6569⟩,⟨(R u94 Z681 94),(R Z2162 u46 46),(R (R Z4845 u76 76) u100 100),Z6924⟩,⟨(R u116 Z1003 116),Z2761,(R (R Z5342 u32 32) u96 96),(R Z7772 u108 108)⟩⟩,⟨⟨(R u1 Z39 1),(R u126 (R u94 Z1533 94) 126),Z3521,(R Z5694 u100 100)⟩,⟨(R (R Z436 u89 89) u105 105),Z1928,Z3877,(R (R Z6760 u68 68) u108 108)⟩,⟨(R Z779 u32 32),Z2257,(R (R Z4889 u76 76) u115 115),Z7061⟩,⟨Z1076,Z2826,(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z7827 u108 108)⟩⟩,⟨⟨Z163,(R u1 Z1666 1),Z3642,(R Z5744 u115 115)⟩,⟨Z514,(R u7 Z1993 7),(R (R (R Z4319 u32 32) u91 91) u96 96),(R Z6830 u68 68)⟩,⟨Z882,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R Z5102 u32 32) u96 96),Z7273⟩,⟨(R u7 Z1139 7),(R u116 Z2911 116),(R (R (R Z5512 u32 32) u96 96) u107 107),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z306 7),Z1765,Z3756,(R Z5844 u115 115)⟩,⟨(R u28 Z566 28),Z2044,(R (R Z4814 u76 76) u100 100),(R (R Z6878 u68 68) u108 108)⟩,⟨(R Z966 u115 115),Z2560,(R (R Z5241 u32 32) u96 96),(R Z7518 u108 108)⟩,⟨Z1182,(R (R Z3232 u59 59) u64 64),(R (R (R (R Z5593 u32 32) u96 96) u100 100) u115 115),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u28 Z1396 28),Z3427,(R Z5665 u100 100)⟩,⟨(R u71 Z362 71),Z1836,Z3827,(R Z6715 u68 68)⟩,⟨(R u94 Z692 94),(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z4861 u76 76),Z6950⟩,⟨Z1032,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R Z5346 u32 32) u96 96),Z7779⟩⟩,⟨⟨(R u65 Z69 65),(R u126 (R u94 Z1545 94) 126),Z3550,(R (R (R Z5701 u100 100) u115 115) u127 127)⟩,⟨Z472,Z1951,Z3881,(R Z6785 u68 68)⟩,⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z2336,(R (R (R Z4953 u32 32) u91 91) u96 96),Z7158⟩,⟨Z1083,Z2848,(R (R (R Z5449 u91 91) u100 100) u115 115),Z1083⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u65 Z1698 65),Z3649,Z5775⟩,⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R u71 Z2007 71),(R (R (R Z4771 u32 32) u76 76) u96 96),(R Z6851 u68 68)⟩,⟨Z904,Z2463,(R (R Z5119 u32 32) u96 96),Z7300⟩,⟨(R u7 Z1146 7),(R u57 Z2944 57),(R (R Z5527 u100 100) u115 115),(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z317 7),Z1790,Z3775,(R Z5854 u115 115)⟩,⟨Z631,Z2070,(R (R (R Z4828 u32 32) u76 76) u96 96),Z6887⟩,⟨Z970,(R u116 Z2602 116),Z5262,Z7598⟩,⟨(R Z1207 u32 32),Z3326,(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127),(R Z1207 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1233 u96 96),Z3357,(R (R Z5632 u32 32) u96 96)⟩,⟨(R u71 Z326 71),(R (R (R Z1816 u100 100) u107 107) u115 115),Z3784,(R Z5993 u68 68)⟩,⟨(R Z651 u79 79),(R Z2079 u100 100),(R (R (R Z4835 u32 32) u76 76) u96 96),Z6893⟩,⟨(R u28 Z978 28),(R u124 (R u116 Z2703 116) 124),Z5300,Z7634⟩⟩,⟨⟨(R u65 Z30 65),Z1461,Z3500,(R (R Z5676 u100 100) u107 107)⟩,⟨(R u71 Z370 71),Z1905,Z3861,(R Z6739 u68 68)⟩,⟨(R u7 Z719 7),Z2243,(R (R Z4872 u76 76) u107 107),(R Z6988 u108 108)⟩,⟨Z1056,(R u62 Z2783 62),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z7791 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1600 u79 79) u91 91) u96 96),Z3591,(R Z5712 u115 115)⟩,⟨(R Z489 u76 76),(R (R Z1976 u110 110) u118 118),(R Z3927 u100 100),(R Z6795 u68 68)⟩,⟨(R u1 Z823 1),Z2402,(R (R Z4997 u100 100) u115 115),Z7258⟩,⟨(R u94 Z1113 94),(R (R Z2877 u115 115) u127 127),(R Z5488 u91 91),(R u94 Z1113 94)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1729,Z3675,(R (R Z5782 u115 115) u127 127)⟩,⟨Z555,(R u71 Z2018 71),(R (R (R (R Z4800 u32 32) u76 76) u91 91) u96 96),(R Z6858 u68 68)⟩,⟨Z926,(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z5184 u115 115),(R Z7457 u108 108)⟩,⟨(R u71 Z1165 71),(R u62 (R u57 Z2972 57) 62),Z5545,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),(R u94 Z1331 94),Z3385,(R (R (R Z5638 u32 32) u96 96) u115 115)⟩,⟨(R (R u71 Z333 71) u79 79),Z1822,Z3801,Z6175⟩,⟨Z657,(R Z2157 u46 46),(R (R Z4842 u76 76) u100 100),(R Z6897 u108 108)⟩,⟨(R u28 Z987 28),Z2719,(R (R Z5315 u91 91) u100 100),(R Z7701 u108 108)⟩⟩,⟨⟨(R u65 Z34 65),(R u94 Z1476 94),Z3506,(R Z5689 u100 100)⟩,⟨(R u65 Z415 65),Z1923,Z3874,(R Z6756 u68 68)⟩,⟨(R u7 Z725 7),Z2249,(R (R Z4882 u76 76) u127 127),Z7044⟩,⟨Z1073,(R u62 Z2790 62),(R (R (R (R Z5434 u32 32) u91 91) u96 96) u107 107),(R Z7808 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1605 u79 79) u91 91) u127 127),Z3613,Z5740⟩,⟨Z493,(R u7 Z1986 7),(R (R Z4262 u32 32) u96 96),(R Z6811 u68 68)⟩,⟨(R (R Z859 u89 89) u113 113),Z2429,(R (R Z5075 u32 32) u96 96),Z7265⟩,⟨(R u7 Z1132 7),(R (R Z2900 u52 52) u64 64),(R (R Z5498 u91 91) u127 127),(R u7 Z1132 7)⟩⟩,⟨⟨Z295,(R Z1761 u100 100),Z3710,Z5839⟩,⟨(R u28 Z562 28),(R u71 Z2023 71),(R (R (R Z4808 u76 76) u91 91) u115 115),(R Z6866 u68 68)⟩,⟨Z943,(R u57 Z2509 57),(R (R Z5222 u32 32) u96 96),Z7503⟩,⟨(R u71 Z1172 71),(R u62 (R u57 Z3131 57) 62),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u28 Z1349 28),Z3422,(R (R (R Z5649 u32 32) u96 96) u127 127)⟩,⟨(R u7 Z341 7),Z1829,Z3824,Z6581⟩,⟨(R u94 Z684 94),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R (R Z4846 u76 76) u100 100),Z6925⟩,⟨(R u116 Z1009 116),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z5343 u32 32) u96 96) u107 107),Z7773⟩⟩,⟨⟨(R u65 Z66 65),(R u126 (R u94 Z1535 94) 126),Z3525,(R Z5695 u100 100)⟩,⟨Z440,Z1931,Z3878,(R Z6764 u68 68)⟩,⟨Z780,Z2260,(R Z4890 u76 76),Z7074⟩,⟨Z1077,Z2827,(R (R (R (R Z5438 u32 32) u91 91) u96 96) u115 115),(R Z7829 u108 108)⟩⟩,⟨⟨Z164,(R u1 Z1672 1),Z3644,(R Z5751 u127 127)⟩,⟨Z515,(R u7 Z1995 7),(R Z4500 u100 100),(R (R Z6835 u68 68) u108 108)⟩,⟨Z891,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z5115 u32 32) u96 96) u100 100),(R Z7274 u108 108)⟩,⟨(R u7 Z1141 7),(R u116 Z2923 116),(R (R Z5515 u32 32) u96 96),(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z314 7),Z1773,Z3759,(R (R Z5846 u115 115) u127 127)⟩,⟨Z599,Z2047,(R (R Z4817 u76 76) u107 107),Z6884⟩,⟨(R (R Z967 u91 91) u115 115),(R Z2581 u52 52),(R (R (R Z5246 u32 32) u96 96) u127 127),(R Z7535 u108 108)⟩,⟨Z1195,(R (R Z3233 u59 59) u64 64),(R (R (R Z5595 u32 32) u96 96) u100 100),Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u28 Z1397 28),Z3428,(R Z5666 u100 100)⟩,⟨(R u71 Z363 71),Z1894,Z3828,(R Z6716 u68 68)⟩,⟨(R u7 Z710 7),Z2194,(R (R Z4868 u76 76) u107 107),(R Z6955 u108 108)⟩,⟨Z1044,(R (R Z2771 u113 113) u125 125),(R (R (R Z5347 u32 32) u96 96) u115 115),Z7781⟩⟩,⟨⟨(R u65 Z70 65),(R u126 (R u94 Z1546 94) 126),Z3566,(R Z5702 u100 100)⟩,⟨Z476,Z1963,Z3882,(R Z6786 u68 68)⟩,⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R Z4966 u32 32) u96 96),Z7193⟩,⟨Z1088,(R (R Z2872 u115 115) u127 127),(R (R Z5451 u91 91) u100 100),Z1088⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1712,Z3651,Z5776⟩,⟨(R u28 Z549 28),(R u71 Z2010 71),(R (R Z4772 u76 76) u100 100),(R (R Z6852 u68 68) u108 108)⟩,⟨Z905,Z2472,(R (R Z5120 u32 32) u96 96),(R Z7366 u108 108)⟩,⟨(R u7 Z1148 7),(R u57 Z2946 57),(R Z5529 u100 100),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z318 71),Z1791,Z3776,(R (R Z5856 u115 115) u127 127)⟩,⟨Z644,Z2071,(R (R (R (R Z4829 u32 32) u76 76) u96 96) u107 107),Z6888⟩,⟨(R u28 Z972 28),(R (R (R Z2611 u113 113) u118 118) u122 122),Z5265,(R Z7601 u108 108)⟩,⟨(R Z1229 u96 96),Z3335,(R (R Z5626 u32 32) u96 96),(R Z1229 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1234 u96 96),Z3359,(R (R (R Z5633 u32 32) u96 96) u115 115)⟩,⟨(R u71 Z328 71),(R (R Z1817 u107 107) u115 115),Z3786,Z6029⟩,⟨Z652,(R Z2081 u100 100),(R (R (R (R Z4837 u32 32) u76 76) u96 96) u127 127),Z6894⟩,⟨(R u28 Z981 28),(R u124 (R u116 Z2707 116) 124),(R Z5303 u115 115),(R Z7639 u108 108)⟩⟩,⟨⟨(R u65 Z31 65),(R Z1469 u30 30),Z3501,(R (R Z5682 u100 100) u115 115)⟩,⟨(R Z386 u68 68),Z1914,Z3866,(R (R Z6744 u68 68) u108 108)⟩,⟨(R u7 Z720 7),Z2244,(R (R Z4873 u76 76) u107 107),Z7006⟩,⟨Z1062,(R u62 Z2786 62),(R (R Z5430 u91 91) u127 127),(R Z7793 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),Z3594,Z5713⟩,⟨(R Z490 u76 76),Z1977,(R (R (R Z3998 u32 32) u76 76) u96 96),(R (R Z6802 u68 68) u108 108)⟩,⟨(R u65 Z840 65),Z2404,(R Z4999 u100 100),(R Z7261 u108 108)⟩,⟨(R u94 Z1119 94),Z2878,(R (R Z5494 u91 91) u115 115),(R u94 Z1119 94)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1735,Z3690,Z5783⟩,⟨(R u28 Z556 28),(R u71 Z2019 71),(R (R (R Z4801 u76 76) u91 91) u100 100),(R (R Z6859 u68 68) u108 108)⟩,⟨Z938,(R (R (R Z2503 u108 108) u110 110) u128 128),Z5187,Z7458⟩,⟨(R u71 Z1167 71),(R u62 (R u57 Z3125 57) 62),Z5566,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R (R (R Z1338 u89 89) u92 92) u122 122),Z3386,(R (R Z5639 u32 32) u96 96)⟩,⟨Z334,Z1823,Z3803,Z6313⟩,⟨Z663,(R Z2159 u46 46),(R (R Z4843 u76 76) u100 100),Z6898⟩,⟨Z997,Z2735,(R (R Z5327 u32 32) u96 96),Z7769⟩⟩,⟨⟨(R u1 Z36 1),Z1487,Z3517,(R Z5690 u100 100)⟩,⟨(R u65 Z418 65),Z1924,Z3875,(R Z6757 u68 68)⟩,⟨Z758,Z2251,(R Z4885 u76 76),(R Z7049 u108 108)⟩,⟨Z1074,(R u62 Z2792 62),(R (R (R Z5435 u32 32) u91 91) u96 96),(R Z7823 u108 108)⟩⟩,⟨⟨Z156,Z1659,Z3620,(R Z5742 u127 127)⟩,⟨Z499,(R u7 Z1990 7),(R (R (R Z4317 u32 32) u91 91) u96 96),(R (R Z6814 u68 68) u108 108)⟩,⟨Z864,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z5089 u32 32) u91 91) u96 96),Z7267⟩,⟨(R u7 Z1135 7),(R (R Z2904 u52 52) u64 64),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u7 Z1135 7)⟩⟩,⟨⟨Z298,(R Z1762 u100 100),Z3713,(R Z5842 u127 127)⟩,⟨(R u28 Z563 28),Z2030,(R (R (R Z4812 u76 76) u91 91) u127 127),(R (R Z6874 u68 68) u108 108)⟩,⟨Z944,(R u57 Z2512 57),(R Z5234 u127 127),(R Z7508 u108 108)⟩,⟨(R u71 Z1174 71),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R (R (R Z5589 u32 32) u96 96) u100 100) u107 107),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1358,Z3424,(R (R Z5658 u100 100) u115 115)⟩,⟨(R u7 Z342 7),Z1831,Z3825,(R Z6585 u108 108)⟩,⟨Z689,(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R (R Z4848 u76 76) u100 100) u127 127),Z6938⟩,⟨(R (R Z1017 u68 68) u92 92),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R Z5344 u32 32) u96 96),Z7777⟩⟩,⟨⟨(R u65 Z67 65),(R u126 (R u94 Z1536 94) 126),Z3545,(R (R Z5698 u100 100) u115 115)⟩,⟨Z452,Z1937,Z3879,(R (R Z6775 u68 68) u108 108)⟩,⟨Z799,Z2295,(R Z4891 u76 76),Z7075⟩,⟨Z1079,Z2830,(R (R (R Z5440 u32 32) u91 91) u96 96),Z7831⟩⟩,⟨⟨Z165,(R u65 Z1689 65),Z3645,(R Z5754 u107 107)⟩,⟨Z519,(R u7 Z1996 7),(R Z4743 u76 76),(R Z6848 u68 68)⟩,⟨Z892,Z2459,(R (R Z5117 u32 32) u96 96),(R Z7283 u108 108)⟩,⟨(R u7 Z1143 7),(R (R Z2928 u118 118) u128 128),(R (R (R Z5516 u32 32) u96 96) u115 115),(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z315 7),Z1787,Z3762,(R Z5851 u127 127)⟩,⟨Z609,Z2053,(R Z4820 u76 76),Z6885⟩,⟨(R (R Z968 u91 91) u115 115),(R Z2582 u52 52),(R Z5252 u100 100),Z7538⟩,⟨(R Z1203 u32 32),(R (R Z3234 u59 59) u64 64),(R (R (R (R Z5597 u32 32) u96 96) u100 100) u127 127),(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u28 Z1402 28),Z3469,(R Z5668 u100 100)⟩,⟨(R u71 Z364 71),Z1897,Z3829,(R Z6731 u68 68)⟩,⟨(R u7 Z713 7),Z2196,(R (R Z4869 u76 76) u107 107),Z6973⟩,⟨Z1046,(R u62 Z2774 62),(R (R Z5348 u32 32) u96 96),(R Z7787 u108 108)⟩⟩,⟨⟨(R u65 Z71 65),Z1566,Z3568,(R (R Z5704 u100 100) u127 127)⟩,⟨Z486,(R (R Z1971 u110 110) u118 118),Z3883,(R Z6788 u68 68)⟩,⟨Z811,(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z4978 u127 127),(R Z7198 u108 108)⟩,⟨Z1103,(R (R Z2873 u115 115) u127 127),(R Z5458 u91 91),Z1103⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1723,Z3661,(R Z5778 u127 127)⟩,⟨Z551,(R u71 Z2012 71),(R (R Z4775 u76 76) u107 107),(R Z6853 u68 68)⟩,⟨Z913,(R (R Z2475 u46 46) u64 64),(R (R Z5124 u32 32) u96 96),Z7367⟩,⟨(R u71 Z1158 71),(R u57 Z2947 57),Z5536,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1813 u100 100) u107 107),Z3778,Z5857⟩,⟨(R Z646 u79 79),Z2072,(R (R (R Z4831 u32 32) u76 76) u96 96),Z6889⟩,⟨Z973,Z2632,Z5271,Z7605⟩,⟨(R Z1230 u96 96),Z3351,(R (R (R Z5627 u32 32) u96 96) u115 115),(R Z1230 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z1248 57),Z3382,(R (R Z5635 u32 32) u96 96)⟩,⟨(R u71 Z329 71),Z1819,Z3787,Z6031⟩,⟨Z653,(R Z2082 u100 100),(R (R Z4839 u76 76) u100 100),Z6895⟩,⟨Z982,(R u124 (R u116 Z2710 116) 124),Z5307,(R Z7656 u108 108)⟩⟩,⟨⟨(R u65 Z32 65),(R Z1470 u30 30),Z3503,(R Z5684 u100 100)⟩,⟨Z387,Z1919,Z3868,(R Z6749 u68 68)⟩,⟨(R u7 Z722 7),Z2246,(R (R (R Z4875 u76 76) u107 107) u127 127),Z7008⟩,⟨Z1067,(R u62 Z2787 62),(R (R (R (R Z5431 u32 32) u91 91) u96 96) u100 100),Z7798⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1603 u79 79) u96 96) u127 127),Z3596,(R Z5738 u115 115)⟩,⟨Z491,(R u7 Z1981 7),(R (R Z4138 u32 32) u96 96),(R Z6807 u68 68)⟩,⟨(R u65 Z843 65),Z2407,(R Z5047 u115 115),Z7262⟩,⟨(R Z1125 u118 118),Z2888,(R Z5495 u91 91),(R Z1125 u118 118)⟩⟩,⟨⟨Z267,Z1755,Z3691,(R Z5785 u127 127)⟩,⟨(R u28 Z558 28),(R u71 Z2021 71),(R (R (R Z4804 u76 76) u91 91) u107 107),(R Z6864 u68 68)⟩,⟨Z940,(R (R Z2505 u108 108) u128 128),(R Z5191 u127 127),Z7460⟩,⟨(R u71 Z1169 71),(R u62 (R u57 Z3129 57) 62),Z5574,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u28 Z1346 28),Z3388,(R (R (R Z5642 u32 32) u96 96) u127 127)⟩,⟨(R u7 Z339 7),Z1825,Z3806,Z6457⟩,⟨Z679,(R Z2161 u46 46),(R (R (R Z4844 u76 76) u100 100) u115 115),Z6900⟩,⟨(R u116 Z1000 116),Z2741,(R (R (R Z5340 u32 32) u96 96) u100 100),Z7771⟩⟩,⟨⟨(R u1 Z38 1),(R (R Z1499 u89 89) u125 125),Z3519,(R (R Z5693 u100 100) u115 115)⟩,⟨(R u65 Z424 65),Z1925,Z3876,(R Z6759 u68 68)⟩,⟨Z771,Z2253,(R (R Z4888 u76 76) u127 127),Z7060⟩,⟨Z1075,Z2825,(R (R (R Z5436 u32 32) u91 91) u96 96),Z7824⟩⟩,⟨⟨Z162,(R u1 Z1663 1),Z3635,(R Z5743 u115 115)⟩,⟨Z503,(R u7 Z1992 7),(R (R (R Z4318 u32 32) u91 91) u96 96),(R (R Z6825 u68 68) u108 108)⟩,⟨Z877,(R (R Z2451 u79 79) u127 127),(R (R Z5090 u91 91) u100 100),(R Z7268 u108 108)⟩,⟨(R u7 Z1137 7),(R u116 Z2910 116),(R (R Z5511 u32 32) u96 96),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1764 u100 100),Z3735,(R Z5843 u115 115)⟩,⟨(R u28 Z565 28),Z2041,(R (R (R Z4813 u32 32) u76 76) u96 96),(R Z6875 u68 68)⟩,⟨(R Z964 u91 91),(R u57 Z2518 57),(R (R (R Z5235 u32 32) u96 96) u100 100),Z7513⟩,⟨(R u71 Z1175 71),Z3231,(R (R (R Z5592 u32 32) u96 96) u100 100),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1367 u59 59),Z3425,(R (R Z5663 u100 100) u107 107)⟩,⟨(R u7 Z344 7),Z1833,Z3826,(R Z6713 u68 68)⟩,⟨(R u94 Z690 94),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R Z4859 u76 76) u107 107),Z6939⟩,⟨Z1023,(R (R Z2769 u118 118) u125 125),(R (R Z5345 u32 32) u96 96),(R Z7778 u108 108)⟩⟩,⟨⟨(R u65 Z68 65),(R u126 (R u94 Z1544 94) 126),Z3547,(R (R Z5699 u100 100) u115 115)⟩,⟨Z453,(R Z1950 u46 46),Z3880,(R Z6784 u68 68)⟩,⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z2318 u46 46),(R (R Z4894 u76 76) u115 115),Z7144⟩,⟨Z1082,Z2836,(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127),(R Z7843 u108 108)⟩⟩,⟨⟨Z166,(R u65 Z1692 65),Z3647,Z5768⟩,⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R u7 Z1997 7),(R (R (R Z4755 u32 32) u76 76) u96 96),(R Z6849 u68 68)⟩,⟨Z902,Z2461,(R (R (R Z5118 u32 32) u96 96) u107 107),Z7299⟩,⟨(R u7 Z1145 7),(R u57 Z2943 57),(R Z5526 u100 100),(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z316 7),Z1788,Z3763,(R Z5853 u115 115)⟩,⟨Z615,Z2058,(R (R (R (R Z4826 u32 32) u76 76) u96 96) u100 100),Z6886⟩,⟨(R (R Z969 u91 91) u115 115),(R Z2586 u52 52),(R Z5255 u100 100),(R Z7584 u108 108)⟩,⟨Z1205,Z3318,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u28 Z1408 28),Z3471,(R Z5669 u100 100)⟩,⟨(R u71 Z368 71),Z1900,Z3830,(R Z6732 u68 68)⟩,⟨(R u7 Z714 7),Z2198,(R (R Z4870 u76 76) u107 107),(R Z6978 u108 108)⟩,⟨Z1049,(R u62 Z2777 62),(R (R Z5349 u32 32) u96 96),Z7788⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1568,Z3575,(R (R Z5706 u100 100) u127 127)⟩,⟨(R Z487 u76 76),(R (R Z1974 u110 110) u118 118),Z3884,(R (R Z6789 u68 68) u108 108)⟩,⟨(R u1 Z814 1),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R Z4985 u32 32) u96 96),Z7220⟩,⟨(R u94 Z1104 94),(R Z2874 u115 115),(R Z5461 u91 91),(R u94 Z1104 94)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1724,Z3663,(R Z5779 u115 115)⟩,⟨(R u28 Z552 28),(R u71 Z2013 71),(R Z4778 u76 76),(R Z6855 u68 68)⟩,⟨Z914,(R (R Z2480 u46 46) u64 64),(R (R (R Z5126 u32 32) u96 96) u127 127),(R Z7419 u108 108)⟩,⟨(R u71 Z1161 71),(R u62 (R u57 Z2970 57) 62),Z5539,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1814 u100 100) u115 115),Z3780,(R Z5859 u127 127)⟩,⟨(R Z647 u79 79),Z2076,(R (R (R Z4832 u32 32) u76 76) u96 96),Z6890⟩,⟨(R u28 Z975 28),(R (R Z2634 u52 52) u59 59),Z5292,(R Z7608 u108 108)⟩,⟨Z1231,Z3353,(R (R Z5629 u32 32) u96 96),Z1231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13517 ok13517)
