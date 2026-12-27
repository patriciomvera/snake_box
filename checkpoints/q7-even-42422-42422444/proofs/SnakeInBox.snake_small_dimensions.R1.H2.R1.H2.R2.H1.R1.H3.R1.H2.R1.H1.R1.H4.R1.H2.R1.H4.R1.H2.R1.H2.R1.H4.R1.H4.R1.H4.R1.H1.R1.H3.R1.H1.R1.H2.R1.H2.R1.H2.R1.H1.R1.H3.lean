import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s38481 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85770362912779) (lf 7969849206241004863510) (lf 155653)) (node (lf 53328528777233) (lf 1080958476085542956) (lf 53328528777233) (lf 53328528777233)) (node (lf 8486430125394151096454) (lf 8855419056655101018196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 8191029983444245594120) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1138699) (lf 900822189384204346) (lf 6494001601647080685604) (lf 1138699)) (node (lf 7046832137) (lf 8855274923874838855732) (lf 7046832137) (lf 7046832137)) (node (lf 8707854107422429315212) (lf 131949851967594) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023639) (lf 7969849198544423469064) (lf 2023639) (lf 2023639))) (node (node (lf 1812111379) (lf 119853881704455) (lf 792726999885283370) (lf 1812111379)) (node (lf 16040583343) (lf 981901273039798326) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 1130496975293464602) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375401) (lf 7969759128750899150860) (lf 3375401) (lf 3375401))) (node (node (lf 85232590957989897477251082) (lf 7822257242551085383708) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732412989545260630046) (lf 1080966172667281466) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245099727) (lf 1130534360165761072) (lf 122610245099727) (lf 122610245099727)) (node (lf 3440987) (lf 7969759133148945661972) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335431) (lf 98965375074356) (lf 6051252716781923729434) (lf 1335431)) (node (lf 15235080355) (lf 918828890439909420) (lf 15235080355) (lf 15235080355)) (node (lf 12101532535098123517960) (lf 8486484176279750525014) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 69826572574823) (lf 720650714149552136) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95118293082253) (lf 954873081225707592) (lf 792723701350400036) (lf 95118293082253)) (node (lf 783720904639398026) (lf 8412670159695316156468) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 1130525561388253192) (lf 16040714439) (lf 16040714439)) (node (lf 69826438225983) (lf 8191327221019652587528) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46732801187861) (lf 1035953267949748324) (lf 855785091249979448) (lf 46732801187861)) (node (lf 3959873587) (lf 1035947767908483126) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 1130507970812559392) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3424565) (lf 6493929535256949604372) (lf 3424565) (lf 3424565))) (node (node (lf 8043618172539877081226) (lf 7896161312436369653788) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 963880277863219272) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 1130534361507938372) (lf 15369789635) (lf 15369789635)) (node (lf 3359079) (lf 891794097059708948) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630618117) (lf 1026919677798285323) (lf 7305739400187512029210) (lf 4630618117)) (node (lf 810742502000967812) (lf 8486484153190006341676) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979623499) (lf 117656200757334) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856913457) (lf 7010510420318724866056) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187975) (lf 1080976068271767563) (lf 6789167522324991524902) (lf 1187975)) (node (lf 95119232770189) (lf 981883683269722164) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 137998105378828) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 7453151215494289850380) (lf 3514795) (lf 3514795))) (node (node (lf 86871553228934) (lf 774704901438930972) (lf 972881980096708670) (lf 86871553228934)) (node (lf 101167217918100) (lf 131949851967542) (lf 101167217918100) (lf 101167217918100)) (node (lf 119311374647496) (lf 1130525563267301412) (lf 119311374647496) (lf 119311374647496)) (node (lf 3350935) (lf 8781343814799604269076) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 981870487788011548) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 954875277631717452) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062975421309026468) (lf 6051162634893771505672) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359091) (lf 8191075027137100775446) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122439) (lf 117656804573238) (lf 747685506053357600) (lf 1122439)) (node (lf 2617548809) (lf 900818886352879668) (lf 2617548809) (lf 2617548809)) (node (lf 1495237412451287052) (lf 1035953265466703968) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023603) (lf 6789194527430081380360) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 981902375571374166) (lf 8191210143922015158310) (lf 2214731789)) (node (lf 7449485359) (lf 102261024309302) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237843) (lf 1130491477466808342) (lf 121510599237843) (lf 121510599237843)) (node (lf 3408153) (lf 8781343810401557757964) (lf 3408153) (lf 3408153))) (node (node (lf 3825377289) (lf 810733701276532764) (lf 1071975465952804952) (lf 3825377289)) (node (lf 1531963) (lf 8486457139288823463994) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 1130507971483648042) (lf 14832853205) (lf 14832853205)) (node (lf 3440973) (lf 7010501419716539875348) (lf 3440973) (lf 3440973))) (node (node (lf 4228112407) (lf 6862999537914772619308) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 8855464088253328293964) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 7453151213295266594824) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 837755301926486044) (lf 747680008495218710) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 286731) (lf 837764092583575559) (lf 7305793441184017317910) (lf 286731)) (node (lf 10805813393) (lf 837764095133827116) (lf 10805813393) (lf 10805813393)) (node (lf 1646665) (lf 116555346870356) (lf 1646665) (lf 1646665)) (node (lf 1630361895557480490) (lf 6493947543058389352456) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 614411) (lf 963872584167505978) (lf 7453232293481722200100) (lf 614411)) (node (lf 10920940896786848202760) (lf 900818887963639860) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 7449731147) (lf 1130488177992351752) (lf 7449731147) (lf 7449731147)) (node (lf 2015416) (lf 7305793433487435923464) (lf 2015416) (lf 2015416))) (node (node (lf 12013707411) (lf 119855223881735) (lf 909820590197129258) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 116555346772022) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215052822) (lf 1130511268944838682) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195179) (lf 792710507210866700) (lf 3195179) (lf 3195179))) (node (node (lf 120407194837147) (lf 837755299711893532) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 1035930175990972474) (lf 12819325103) (lf 12819325103)) (node (lf 122610177982622) (lf 1130534360702631992) (lf 122610177982622) (lf 122610177982622)) (node (lf 3277151) (lf 7010591491709087449108) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597579) (lf 900818890849321012) (lf 7305631313796454940698) (lf 1597579)) (node (lf 1351717) (lf 8412670155297269645356) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 1026938369496318038) (lf 13490512009) (lf 13490512009)) (node (lf 110620845065368920025317422) (lf 6789140484234552836104) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552966797) (lf 981894678989979720) (lf 7969849213937586257956) (lf 112711552966797)) (node (lf 1417261) (lf 954862085505450036) (lf 1417261) (lf 1417261)) (node (lf 16174932169) (lf 1130485979237498892) (lf 16174932169) (lf 16174932169)) (node (lf 925793) (lf 1071931485487693832) (lf 925793) (lf 925793))) (node (node (lf 117108525670533) (lf 126453166194790) (lf 7453376419664914595896) (lf 117108525670533)) (node (lf 12550824099) (lf 126450683084854) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1130522264463933472) (lf 1777753) (lf 1777753)) (node (lf 3359031) (lf 7453160227091591118868) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 8486457122796149047324) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 981894678385999944) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 1130534361642156102) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3228009) (lf 972858890352525332) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11074084997) (lf 98965375500340) (lf 6125057710773940551712) (lf 11074084997)) (node (lf 1026919682631049348) (lf 1035922479141093420) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99740291179273090748661770) (lf 119853881753690) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194289) (lf 7969741112153366380552) (lf 16175194289) (lf 16175194289))) (node (node (lf 1302667) (lf 963886877818667092) (lf 8191147093527231856678) (lf 1302667)) (node (lf 130304007577765) (lf 1080962874132398132) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698586323) (lf 1130491477332590612) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 8781316788803793485836) (lf 3244301) (lf 3244301))) (node (node (lf 2214780949) (lf 7895981168451274506268) (lf 909834883848290372) (lf 2214780949)) (node (lf 34638441930775) (lf 900822186498523194) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558297154224275482) (lf 1130500274633703462) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211591) (lf 6789122476433113088020) (lf 3211591) (lf 3211591))) (node (node (lf 720662262378037388) (lf 85769021292572) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907571876035) (lf 8412679180088710447180) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616103) (lf 6789032397843495747592) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506547) (lf 6493992586751244533782) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1122313) (lf 9060483126) (lf 8191183119025716002848) (lf 1122313)) (node (lf 7046832167) (lf 98962489393204) (lf 7046832167) (lf 7046832167)) (node (lf 13758980293) (lf 126450951569504) (lf 13758980293) (lf 13758980293)) (node (lf 1859795) (lf 7969786148149640167432) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 117657073090646) (lf 8191246172719034187814) (lf 3288604689)) (node (lf 4228243495) (lf 1080966172666970166) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237781) (lf 1130500273559961622) (lf 121510599237781) (lf 121510599237781)) (node (lf 3244315) (lf 7231844329804901122060) (lf 3244315) (lf 3244315))) (node (node (lf 5973155849) (lf 8855247889082935050268) (lf 5973155849) (lf 5973155849)) (node (lf 1414162721943142426) (lf 963872581281824826) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832803997) (lf 1130522265135022122) (lf 14832803997) (lf 14832803997)) (node (lf 3375445) (lf 7969732111551181389844) (lf 3375445) (lf 3375445))) (node (node (lf 10805829783) (lf 8043591158634331406380) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172895966150788) (lf 112158642618444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 8781316786604770230280) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 954848888546885643) (lf 8191120063133374562326) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328907308) (lf 891795196571336726) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 7527172396562072010796) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745223) (lf 1026937271729553492) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177901) (lf 6051252706886319079432) (lf 16175177901) (lf 16175177901))) (node (node (lf 1663115) (lf 102263910301754) (lf 7010528450110397169700) (lf 1663115)) (node (lf 32438747488291) (lf 7896125296833490157620) (lf 32438747488291) (lf 32438747488291)) (node (lf 1695947) (lf 1130496974085505032) (lf 1695947) (lf 1695947)) (node (lf 2056379) (lf 882780300735184904) (lf 2056379) (lf 2056379))) (node (node (lf 14161207443) (lf 125351037239307) (lf 828759095439196208) (lf 14161207443)) (node (lf 11879686289) (lf 117654187327542) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881991) (lf 1130525562596212762) (lf 122610110881991) (lf 122610110881991)) (node (lf 3375405) (lf 8191264172823892541452) (lf 3375405) (lf 3375405))) (node (node (lf 102815008776339) (lf 7822320292945868685340) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819308705) (lf 102263037968442) (lf 12819308705) (lf 12819308705)) (node (lf 53332690018337) (lf 1130522266477199422) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440993) (lf 8781478922788425629716) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 954862086377865268) (lf 7453223280784909303834) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 8043744281021662281772) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502109321) (lf 117656200675414) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192058031) (lf 7453223270889304653832) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7527046286980976582794) (lf 109958276907019) (lf 7969885242734605287460) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 8486466143189543338036) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174882961) (lf 1130494775330652172) (lf 16174882961) (lf 16174882961)) (node (lf 3227907) (lf 6051198665889813790732) (lf 3227907) (lf 3227907))) (node (node (lf 954862087519248530) (lf 131948912394251) (lf 8191264197013148352568) (lf 954862087519248530)) (node (lf 31339638464533) (lf 125351439925302) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401673) (lf 1130494776941264932) (lf 5973401673) (lf 5973401673)) (node (lf 3440955) (lf 8781325800401094754324) (lf 3440955) (lf 3440955))) (node (node (lf 1279038238836817932) (lf 8043744272225569259548) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161600707) (lf 1080973869248675912) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339044) (lf 1130534361910591562) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3441003) (lf 6125012669280108625942) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221601413) (lf 102258474139655) (lf 7453223284083444187168) (lf 13221601413)) (node (lf 127005338427555) (lf 1026915281496997932) (lf 127005338427555) (lf 127005338427555)) (node (lf 8043708269824413548682) (lf 8855464095949909688410) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 6494019600652427411464) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 116557561462868) (lf 7231952430489609371686) (lf 1433735)) (node (lf 1062946280693907620) (lf 1035926877456089140) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134467) (lf 1130500273425743892) (lf 14430134467) (lf 14430134467)) (node (lf 3211535) (lf 6051225687487578062860) (lf 3211535) (lf 3211535))) (node (node (lf 2214780937) (lf 8855211860285916020764) (lf 8781560015069509140550) (lf 2214780937)) (node (lf 93696104730989123407855638) (lf 7896125300132025040954) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 1130512369261789222) (lf 121510733373595) (lf 121510733373595)) (node (lf 3342663) (lf 7969714097152671875092) (lf 3342663) (lf 3342663))) (node (node (lf 990879889489035404) (lf 1026906485403975708) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747322053) (lf 981896875395989580) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798918) (lf 5903624711100845686792) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3219847) (lf 8191093041535610290198) (lf 3219847) (lf 3219847)))) (node (node (node (lf 598025) (lf 126453166161974) (lf 882793494874718240) (lf 598025)) (node (lf 3825606693) (lf 1080962874132054068) (lf 3825606693) (lf 3825606693)) (node (lf 130305886871749) (lf 8456585312) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023543) (lf 7010591485112017682440) (lf 2023543) (lf 2023543))) (node (node (lf 1187981) (lf 117656804900950) (lf 8191327237512327004198) (lf 1187981)) (node (lf 11879702695) (lf 109958276907062) (lf 11879702695) (lf 11879702695)) (node (lf 990910679573217428) (lf 1130514567211335702) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3473693) (lf 7453223273088327909388) (lf 3473693) (lf 3473693))) (node (node (lf 10330573028833030733832) (lf 963856087936057372) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1126004372998013082) (lf 963872583295090746) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690034775) (lf 1130504673351368752) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490133) (lf 6789149498030877360148) (lf 3490133) (lf 3490133))) (node (node (lf 12819095707) (lf 900814488306368556) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 8412679184486756958292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 6124994647185017716744) (lf 62129454243913) (lf 62129454243913)) (node (lf 981870486713761803) (lf 8191147084731138834454) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 1335429) (lf 94566456066059) (lf 972859989864153110) (lf 1335429)) (node (lf 12013838499) (lf 900814491930394668) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 116556689129556) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080994217999302828) (lf 7231844327605877866504) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 80999653353768227677749252) (lf 102263910383674) (lf 7010555471708161441828) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 918833288486420532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 1130511267736879112) (lf 13893198023) (lf 13893198023)) (node (lf 16779149532) (lf 8191246156226359771144) (lf 16779149532) (lf 16779149532))) (node (node (lf 1220629) (lf 131948912312331) (lf 972874283515314224) (lf 1220629)) (node (lf 1080961229026328720) (lf 1080981565829988406) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122609976631495) (lf 1130494776672829472) (lf 122609976631495) (lf 122609976631495)) (node (lf 3522861) (lf 5903633724897170210836) (lf 3522861) (lf 3522861))) (node (node (lf 6862900449933387776138) (lf 900805695837372444) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12752191648) (lf 7896161336625625464904) (lf 12752191648) (lf 12752191648)) (node (lf 6913040483) (lf 1130512371275055172) (lf 6913040483) (lf 6913040483)) (node (lf 3424613) (lf 7969876226739257507860) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483101701) (lf 981883680853491723) (lf 8191102050933888303130) (lf 2483101701)) (node (lf 99517413499013) (lf 963864885371519020) (lf 99517413499013) (lf 99517413499013)) (node (lf 50033081294923) (lf 1026938371241181270) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957436039342) (lf 8781388844198808289288) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 647185) (lf 954875276826345483) (lf 972867686445547556) (lf 647185)) (node (lf 1351106279510409228) (lf 8412697181293080428596) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 131955221430416) (lf 1130511268005314572) (lf 131955221430416) (lf 131955221430416)) (node (lf 3293443) (lf 6789068428839538032652) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 9329164394) (lf 7969876249829001691198) (lf 1237015)) (node (lf 1387137825643986964) (lf 1080990361923141686) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510288969) (lf 1130507971080994852) (lf 6510288969) (lf 6510288969)) (node (lf 3211583) (lf 7231817312605183361044) (lf 3211583) (lf 3211583))) (node (node (lf 121506840682651) (lf 8855401011470265925660) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613893) (lf 1035937873914544200) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 138004682096744) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211631) (lf 6789122477532624715798) (lf 3211631) (lf 3211631)))) (node (node (node (lf 73735) (lf 109955995058187) (lf 6494001599448057430048) (lf 73735)) (node (lf 126455515504774) (lf 1080958476085968940) (lf 126455515504774) (lf 126455515504774)) (node (lf 981897982089117834) (lf 1035947769519194202) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1666396739890462770) (lf 7453250292487068925960) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695919) (lf 1080980466318344203) (lf 8191183122324250886182) (lf 1695919)) (node (lf 1433647) (lf 1080962875072053300) (lf 1433647) (lf 1433647)) (node (lf 1531272257522516036) (lf 1130514567077117972) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326223) (lf 7231817308207136849932) (lf 3326223) (lf 3326223))) (node (node (lf 5972877321) (lf 7379508363183486566428) (lf 8781650087062056714310) (lf 5972877321)) (node (lf 3825655861) (lf 918836585679126586) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029675162) (lf 137999850209318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195211) (lf 6125057704176870785044) (lf 3195211) (lf 3195211))) (node (node (lf 4228128799) (lf 1080949679992946716) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 1035940071327137868) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 6789068426640514777096) (lf 135805726941383) (lf 135805726941383)) (node (lf 810733698323546123) (lf 6789149499130388987926) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 900799099506311300) (lf 131950724382774) (lf 8191327234213792120864) (lf 900799099506311300)) (node (lf 7046897701) (lf 7896044232040197341236) (lf 7046897701) (lf 7046897701)) (node (lf 13758931085) (lf 1035953267077333092) (lf 13758931085) (lf 13758931085)) (node (lf 7986798679) (lf 8191183105831576469512) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 119856096346202) (lf 8781650069469870669862) (lf 11879587985)) (node (lf 12819226795) (lf 1035940071326974006) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 1130534358420930582) (lf 1761367) (lf 1761367)) (node (lf 3211559) (lf 6789149493632830849036) (lf 3211559) (lf 3211559))) (node (node (lf 50031738740763) (lf 85769020948508) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148527) (lf 981886981804605498) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451415) (lf 1130514568956166192) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424599) (lf 8191102047635353419796) (lf 3424599) (lf 3424599))) (node (node (lf 14966841503) (lf 94564442882092) (lf 14966841503) (lf 14966841503)) (node (lf 127008023060679) (lf 963886876946251860) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161893) (lf 7231799291609604079624) (lf 7584161893) (lf 7584161893)) (node (lf 1035913685262712860) (lf 8191183113528157863958) (lf 1035913685262712860) (lf 1035913685262712860)))))) (node (node (node (node (node (lf 286725) (lf 85771236130844) (lf 8191210135125922136086) (lf 286725)) (node (lf 6509830161) (lf 94566456148012) (lf 6509830161) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 981901275455766612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1630363545429098570) (lf 675614717875765256) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 106507) (lf 954865381221548043) (lf 6789149506826970382372) (lf 106507)) (node (lf 7046897673) (lf 837768495193604148) (lf 7046897673) (lf 7046897673)) (node (lf 1695823) (lf 1130480481410842632) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 8191210127429340741640) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 119853881704459) (lf 8191183124523274141738) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 116554675683382) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 1130500273828397082) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3408169) (lf 765688909446594572) (lf 3408169) (lf 3408169))) (node (node (lf 85232590957989897410068490) (lf 7896044218846057807900) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732696719070832476190) (lf 102263037886522) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610245099679) (lf 1130507972423172152) (lf 122610245099679) (lf 122610245099679)) (node (lf 3473755) (lf 6789194534027151147028) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597575) (lf 837768496066019380) (lf 6125039693076896153626) (lf 1597575)) (node (lf 12013887651) (lf 7896161321232462676012) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 981902373625217110) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324327) (lf 6125057697579801018376) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112710479126669) (lf 954873077803057163) (lf 8781442902787499622436) (lf 112710479126669)) (node (lf 837765199746654346) (lf 8486457135990288580660) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040845519) (lf 137997836943368) (lf 16040845519) (lf 16040845519)) (node (lf 14093884494345342271550) (lf 972852293282758664) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 99516339626131) (lf 125351439925259) (lf 8781505964177399201848) (lf 99516339626131)) (node (lf 12550840499) (lf 119853881704502) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 1130511269347491872) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3473717) (lf 6789077440436839301140) (lf 3473717) (lf 3473717))) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 963880279876485192) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1130514570432561222) (lf 15369789603) (lf 15369789603)) (node (lf 3424615) (lf 7969903248337021779988) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630814725) (lf 1026919680415924276) (lf 8191183115727181119514) (lf 4630814725)) (node (lf 1026919682631049378) (lf 981879283881033772) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 58829979639883) (lf 1080981566769725526) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210993) (lf 7231871349203642138632) (lf 7584210993) (lf 7584210993))) (node (node (lf 1302673) (lf 112158642372619) (lf 6789194543922755797030) (lf 1302673)) (node (lf 130303739125925) (lf 1026919677798645812) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107603027) (lf 1130534357749841932) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 7969660049559096819724) (lf 3383707) (lf 3383707))) (node (node (lf 963857191810515078) (lf 7379472334386467536924) (lf 999903577860980798) (lf 963857191810515078)) (node (lf 99517749035156) (lf 7527172404258653405242) (lf 99517749035156) (lf 99517749035156)) (node (lf 1794139) (lf 137999715991588) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 6051252713483388846100) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682645) (lf 981870489130188828) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042086981) (lf 8855392030659290234956) (lf 55531042086981) (lf 55531042086981)) (node (lf 129757741613220) (lf 6124949611188743929864) (lf 129757741613220) (lf 129757741613220)) (node (lf 3391859) (lf 720658410730946582) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 117653515976715) (lf 7453250305681208459296) (lf 1237127)) (node (lf 7046750245) (lf 954862082686631988) (lf 7046750245) (lf 7046750245)) (node (lf 182524098199564) (lf 125351439925344) (lf 182524098199564) (lf 182524098199564)) (node (lf 2056419) (lf 7231916385199915925512) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 981902372551442443) (lf 855775195645329446) (lf 3288473613)) (node (lf 3154468903) (lf 1026922976333217846) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 1130493676490096662) (lf 119311307530437) (lf 119311307530437)) (node (lf 3490073) (lf 6051252709085342334988) (lf 3490073) (lf 3490073))) (node (node (lf 5972860937) (lf 8412526031313100505116) (lf 1071978764487688286) (lf 5972860937)) (node (lf 34638576050203) (lf 8855392020763685584954) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 1130511270018580522) (lf 14832853197) (lf 14832853197)) (node (lf 3457357) (lf 7231862348601457147924) (lf 3457357) (lf 3457357))) (node (node (lf 6375596055) (lf 7379508371979579588652) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 1026932873683042380) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071983720075411622) (lf 7969660047360073564168) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 900805692213133323) (lf 8781397859094644441110) (lf 900805692213133323) (lf 900805692213133323))))) (node (node (node (node (lf 286739) (lf 918828887084204043) (lf 8191237156723686408214) (lf 286739)) (node (lf 88521290514576) (lf 8412553061706957799468) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933166964805) (lf 1080980466318442580) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355938164155175485482) (lf 6789095448238279049224) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1155211) (lf 981886982408585274) (lf 7969741127546529169444) (lf 1155211)) (node (lf 10920940896786848186376) (lf 8486403092794760036404) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 6375989319) (lf 1130491476527284232) (lf 6375989319) (lf 6375989319)) (node (lf 16510550200) (lf 7453367386077380771848) (lf 16510550200) (lf 16510550200))) (node (node (lf 14161191059) (lf 119855828156506) (lf 999892582744703018) (lf 14161191059)) (node (lf 11879702701) (lf 1080980466318344246) (lf 11879702701) (lf 11879702701)) (node (lf 122610110882003) (lf 1130512368456482842) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244331) (lf 7010591487311040937996) (lf 3244331) (lf 3244331))) (node (node (lf 102814874558611) (lf 8855274910680699322396) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 8855473085556978401338) (lf 12819325087) (lf 12819325087)) (node (lf 122610177917086) (lf 1130511271360757822) (lf 122610177917086) (lf 122610177917086)) (node (lf 3318163) (lf 7305739396888977145876) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 918833285130780683) (lf 7969714100451206758426) (lf 1335443)) (node (lf 3557138469) (lf 8486457131592242069548) (lf 3557138469) (lf 3557138469)) (node (lf 119310502125705) (lf 1035945568885276758) (lf 119310502125705) (lf 119310502125705)) (node (lf 110621361578709332299202606) (lf 7010501413119470108680) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 6346382602072256233604) (lf 981894675969933323) (lf 855774096133701668) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 8043744285419708792884) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174915785) (lf 1130488178260787212) (lf 16174915785) (lf 16174915785)) (node (lf 3187075) (lf 5534689831825006821388) (lf 3187075) (lf 3187075))) (node (node (lf 117110136348821) (lf 126452897923174) (lf 8191246182614638837816) (lf 117110136348821)) (node (lf 12550824083) (lf 7114326070) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 1130525562998865952) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408183) (lf 7969669061156398088212) (lf 3408183) (lf 3408183))) (node (node (lf 18143888187405) (lf 954848890023739420) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 1026930672914923592) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1130522267282505802) (lf 1876069) (lf 1876069)) (node (lf 3309929) (lf 8781623037976501747732) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221568645) (lf 1080962874132037643) (lf 6493992592248802672672) (lf 13221568645)) (node (lf 1368103) (lf 94565114314796) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 1080983764853325914) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177905) (lf 8191102041038283653128) (lf 16175177905) (lf 16175177905))) (node (node (lf 1433739) (lf 981901273039798283) (lf 792724800862027814) (lf 1433739)) (node (lf 130304007577741) (lf 98964503003188) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 1130493676355878932) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 6051207673089068548108) (lf 3260685) (lf 3260685))) (node (node (lf 1543675913) (lf 8043555121041219354652) (lf 972885278631592004) (lf 1543675913)) (node (lf 31339772698647) (lf 8486403096093294919738) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224209946) (lf 1130504672680280102) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227975) (lf 7010483405318030360596) (lf 3227975) (lf 3227975))) (node (node (lf 990879889489084564) (lf 1080949679992864796) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289283) (lf 8486466156383682871372) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 630578721601978376) (lf 57731273252903) (lf 57731273252903)) (node (lf 3252619) (lf 6789140491931134230550) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4899020805) (lf 6442893323) (lf 828750299346173984) (lf 4899020805)) (node (lf 3825524745) (lf 1026919677798301748) (lf 3825524745) (lf 3825524745)) (node (lf 14832738507) (lf 1080990361923141728) (lf 14832738507) (lf 14832738507)) (node (lf 1859763) (lf 8191147077034557440008) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 1035945571099918422) (lf 891803992664358950) (lf 9731940489)) (node (lf 7449468967) (lf 102263037575222) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 1130504671606538262) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277083) (lf 7305631306099873546252) (lf 3277083) (lf 3277083))) (node (node (lf 10330428900450144256008) (lf 810733703289798684) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 105015911211163) (lf 8412679170193105797178) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 1130525563669954602) (lf 14832738461) (lf 14832738461)) (node (lf 3391829) (lf 8191093040436098662420) (lf 3391829) (lf 3391829))) (node (node (lf 12819112095) (lf 810742497369554988) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172896167501956) (lf 1080976069211586636) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454243941) (lf 5682272789415183171592) (lf 62129454243941) (lf 62129454243941)) (node (lf 954848892238331932) (lf 765694407004733462) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1106053) (lf 1026915279751708683) (lf 7969903249436533407766) (lf 1106053)) (node (lf 2886000675) (lf 7822320301741961707564) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 1035944469642133588) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676941) (lf 6125039683181291503624) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 1035930177937129530) (lf 7453250307880231714852) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 8043699249423435006004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695943) (lf 1130500272620437512) (lf 1695943) (lf 1695943)) (node (lf 2056429) (lf 8781532959386884407304) (lf 2056429) (lf 2056429))) (node (node (lf 12013756563) (lf 126452897726560) (lf 7969885249331675054128) (lf 12013756563)) (node (lf 16174686381) (lf 1026938369496236086) (lf 16174686381) (lf 16174686381)) (node (lf 122610110881943) (lf 137999044902938) (lf 122610110881943) (lf 122610110881943)) (node (lf 3440941) (lf 909804097522712588) (lf 3440941) (lf 3440941))) (node (node (lf 120407194820755) (lf 8043681221830785957916) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819243169) (lf 1080966173606936634) (lf 12819243169) (lf 12819243169)) (node (lf 6510338081) (lf 1130525565012131902) (lf 6510338081) (lf 6510338081)) (node (lf 3514795) (lf 7969849205141493235732) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 963869285364187188) (lf 7969732114849716273178) (lf 1089541)) (node (lf 99517413499043) (lf 963864884700430380) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270217) (lf 8486529212276024311894) (lf 14564270217) (lf 14564270217)) (node (lf 131957436235982) (lf 7969732104954111623176) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 7527046286980775231620) (lf 1080973870792310856) (lf 891802893152731172) (lf 7527046286980775231620)) (node (lf 1351106279510458404) (lf 8855401024664405458996) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 131955221430472) (lf 1130496974353940492) (lf 131955221430472) (lf 131955221430472)) (node (lf 3252619) (lf 6124985642184786214924) (lf 3252619) (lf 3252619))) (node (node (lf 954862087049461892) (lf 8456585223) (lf 999900279326097464) (lf 954862087049461892)) (node (lf 1387139475112869924) (lf 1080989262411497526) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 53332287332425) (lf 1130496975964553252) (lf 53332287332425) (lf 53332287332425)) (node (lf 3473723) (lf 6051225691885624573972) (lf 3473723) (lf 3473723))) (node (node (lf 1279039888305586188) (lf 963856088607408156) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235342531) (lf 109959619280968) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 1130525566756962392) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457387) (lf 8191048005539336503318) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074183301) (lf 102258474139659) (lf 7969732118148251156512) (lf 11074183301)) (node (lf 95668720124038) (lf 1035922479409578028) (lf 95668720124038) (lf 95668720124038)) (node (lf 927853687049044106) (lf 1026940570264436826) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 7010528434717234380808) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 1026937269984591883) (lf 7305739406784581795878) (lf 1695879)) (node (lf 1062946280693907596) (lf 8855473082258443518004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134419) (lf 1130504671472320532) (lf 14430134419) (lf 14430134419)) (node (lf 3244303) (lf 6125012663782550487052) (lf 3244303) (lf 3244303))) (node (node (lf 3825475607) (lf 774704906270769180) (lf 8191327255104513048646) (lf 3825475607)) (node (lf 93696104703966975552176150) (lf 8043699252721969889338) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610245066907) (lf 1130514568285077542) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408201) (lf 8191075026037589147668) (lf 3408201) (lf 3408201))) (node (node (lf 1302559) (lf 1035913683316555804) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 8412697194487219961932) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 6051198663690790535176) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3416479) (lf 738672809240461334) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110510650499205) (lf 9060565046) (lf 8191246169420499304480) (lf 110510650499205)) (node (lf 3288637449) (lf 98964502659124) (lf 3288637449) (lf 3288637449)) (node (lf 112713566560397) (lf 131949851967584) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 7231952413996934955016) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715081) (lf 117656200593419) (lf 972868785957175334) (lf 10805715081)) (node (lf 12819243183) (lf 109959619084342) (lf 12819243183) (lf 12819243183)) (node (lf 972894631594852500) (lf 1130522263792844822) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3490077) (lf 7969732107153134878732) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 981870486713974812) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 981886979791339578) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701915) (lf 1130507971886301232) (lf 69825498701915) (lf 69825498701915)) (node (lf 3539285) (lf 7305658332095684329492) (lf 3539285) (lf 3539285))) (node (node (lf 14966579355) (lf 954857684640120876) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 8486466160781729382484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161895) (lf 6493929528659879837704) (lf 7584161895) (lf 7584161895)) (node (lf 981870490002604060) (lf 792716004769005590) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 1597573) (lf 94567329153068) (lf 8781623039076013375510) (lf 1597573)) (node (lf 15235063971) (lf 918828888426643500) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 1080980467258097748) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 7305631303900850290696) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 1080966172666970123) (lf 7305703376888051138596) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 7896161325630509187124) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 1130512367248523272) (lf 14966972619) (lf 14966972619)) (node (lf 8523735135) (lf 891787499989942280) (lf 8523735135) (lf 8523735135))) (node (node (lf 3557007381) (lf 9060728928) (lf 8781623053369664536624) (lf 3557007381)) (node (lf 1466419) (lf 117656200593462) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 1130496975696117792) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309873) (lf 6051207677487115059220) (lf 3309873) (lf 3309873))) (node (node (lf 8043492070650799079562) (lf 918820092333621276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12752126112) (lf 954873078608461896) (lf 12752126112) (lf 12752126112)) (node (lf 7181475939) (lf 1130514570298343492) (lf 7181475939) (lf 7181475939)) (node (lf 3457381) (lf 882786897804951572) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630585349) (lf 981883684142137396) (lf 7453250302382673575962) (lf 4630585349)) (node (lf 125906229502117) (lf 8855401020266358947884) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829174317131) (lf 8855473100950141190230) (lf 58829174317131) (lf 58829174317131)) (node (lf 1080995317645164718) (lf 6272640657369000624136) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647215) (lf 981896874993221643) (lf 8781623046772594769956) (lf 647215)) (node (lf 97318390292645) (lf 8486484157588052852788) (lf 97318390292645) (lf 97318390292645)) (node (lf 131955221397648) (lf 1130512367516958732) (lf 131955221397648) (lf 131955221397648)) (node (lf 3318163) (lf 7010429357724455305228) (lf 3318163) (lf 3318163))) (node (node (lf 3691241495) (lf 131950456062064) (lf 7969885257028256448574) (lf 3691241495)) (node (lf 1387139475112755220) (lf 126452293746742) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14564384981) (lf 1130511269615927332) (lf 14564384981) (lf 14564384981)) (node (lf 3244351) (lf 7305604288900155785236) (lf 3244351) (lf 3244351))) (node (node (lf 86322065875085) (lf 963856090620674076) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412128323) (lf 109959619362888) (lf 46734412128323) (lf 46734412128323)) (node (lf 129757741859012) (lf 5460866824533992112136) (lf 129757741859012) (lf 129757741859012)) (node (lf 3285391) (lf 7231844335302459260950) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 109960491499574) (lf 6789149504627947126816) (lf 188423)) (node (lf 1035923583015338118) (lf 94566456573996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1080983764853407834) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 7969759126551875895304) (lf 2056439) (lf 2056439))) (node (node (lf 7600842271574581133446) (lf 116557293273172) (lf 828753597881057318) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 900822184887795766) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522515988) (lf 1130525562193559572) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227927) (lf 7305604284502109274124) (lf 3227927) (lf 3227927))) (node (node (lf 2214764553) (lf 7527082315773431414812) (lf 999910174930747466) (lf 2214764553)) (node (lf 466999) (lf 918836587021303866) (lf 466999) (lf 466999)) (node (lf 9224371956933029609626) (lf 1130534359494672422) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260747) (lf 6272631656766815633428) (lf 3260747) (lf 3260747))) (node (node (lf 2080595991) (lf 85770363551772) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 112157300359244) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 7010429355525432049672) (lf 131407143297191) (lf 131407143297191)) (node (lf 810733704162213916) (lf 7305658333195195957270) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 109960357789828) (lf 9060728886) (lf 972865487422292000) (lf 109960357789828)) (node (lf 7046733833) (lf 8043618184630142189620) (lf 7046733833) (lf 7046733833)) (node (lf 14832738445) (lf 125352782151780) (lf 14832738445) (lf 14832738445)) (node (lf 7986798647) (lf 828737105206640648) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319057) (lf 1026940568519524363) (lf 1071947978162110502) (lf 1319057)) (node (lf 16040452267) (lf 1080976068271767606) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 1130491477735243802) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227943) (lf 7453232280287582666764) (lf 3227943) (lf 3227943))) (node (node (lf 50031738707987) (lf 1080949679992520732) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 1026922976333529146) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 1130522265537675312) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490135) (lf 747678908983590932) (lf 3490135) (lf 3490135))) (node (node (lf 8191210140627843104918) (lf 1026915279751790636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127008023044291) (lf 981901273442500692) (lf 127008023044291) (lf 127008023044291)) (node (lf 7047258185) (lf 7305586267904576503816) (lf 7047258185) (lf 7047258185)) (node (lf 1035913685531148316) (lf 828744801788035094) (lf 1035913685531148316) (lf 1035913685531148316)))))) (node (node (node (node (node (lf 548871) (lf 810742494416699403) (lf 855766399552307222) (lf 548871)) (node (lf 10625756950164884652048) (lf 7822257251347178405932) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8486466157489772093574) (lf 1026937269984690260) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1630363545429098538) (lf 5903651732698609958920) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 221195) (lf 954865384912748602) (lf 7010510435711887654948) (lf 221195)) (node (lf 10920940896786848202788) (lf 7527172400960118521908) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 5302214727) (lf 1130484879457419272) (lf 5302214727) (lf 5302214727)) (node (lf 16577667257) (lf 855758702970912776) (lf 16577667257) (lf 16577667257))) (node (node (lf 10134659219) (lf 119856096428122) (lf 828755796904312874) (lf 10134659219)) (node (lf 1450033) (lf 1026937269984591926) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 1130504671874973722) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3457321) (lf 7453277316283856453644) (lf 3457321) (lf 3457321))) (node (node (lf 87421711769747) (lf 8043618171436002656284) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732696719070564040734) (lf 8486529196882861523002) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 122610177982670) (lf 1130514569493037112) (lf 122610177982670) (lf 122610177982670)) (node (lf 3490139) (lf 7969786154746709934100) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204363) (lf 900818890580885556) (lf 7010483408616565243930) (lf 1204363)) (node (lf 15235113123) (lf 8043735273822407524396) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125765) (lf 8855419057754612645974) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438324303) (lf 6272631650169745866760) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95118293049477) (lf 954873081494143048) (lf 7010591500505180471332) (lf 95118293049477)) (node (lf 837764100167843978) (lf 954862084163272756) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893214409) (lf 1130534357481406472) (lf 13893214409) (lf 13893214409)) (node (lf 1040497) (lf 8781623031379431981064) (lf 1040497) (lf 1040497))) (node (node (lf 117108525670547) (lf 1080989262411497483) (lf 7453367412465659838520) (lf 117108525670547)) (node (lf 12148170915) (lf 119855223881782) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 1130512368859136032) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3506485) (lf 7010438369321756573716) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236565) (lf 954848889352650780) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 981894676372734024) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1130525565549002822) (lf 15504007363) (lf 15504007363)) (node (lf 3457383) (lf 909808495569223700) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9463472261) (lf 1035926879670681652) (lf 828747000811290650) (lf 9463472261)) (node (lf 1026915284114751620) (lf 981879285223211052) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 1026940568519573594) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194349) (lf 7305658325498614562824) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433745) (lf 963886877550231636) (lf 7305703377987562766374) (lf 1433745)) (node (lf 130303739125901) (lf 1035926877187604532) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107619411) (lf 1130485979774369812) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 8191020978444014092300) (lf 3178765) (lf 3178765))) (node (node (lf 117657878806662) (lf 7527046286976412385308) (lf 7969885260326791331908) (lf 117657878806662)) (node (lf 101167217803412) (lf 7822320309438543102010) (lf 101167217803412) (lf 101167217803412)) (node (lf 52232909840411) (lf 1130534359360454692) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178821) (lf 6125039689778361270292) (lf 3178821) (lf 3178821))) (node (node (lf 121506840682637) (lf 1026906483659112476) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 954875279644983372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455)) (node (lf 3424627) (lf 6125057705276382412822) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 119852807667723) (lf 7969786161343779700768) (lf 1368199)) (node (lf 3825606695) (lf 963869282075590708) (lf 3825606695) (lf 3825606695)) (node (lf 1495237412451287052) (lf 1080989262411497568) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056403) (lf 7305703361494888349704) (lf 2056403) (lf 2056403))) (node (node (lf 2214731785) (lf 117656804655190) (lf 7453376409769309945894) (lf 2214731785)) (node (lf 4228243499) (lf 1035930175722176566) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 1130494776001740822) (lf 119311307530389) (lf 119311307530389)) (node (lf 3522841) (lf 6125039685380314759180) (lf 3522841) (lf 3522841))) (node (node (lf 3825475593) (lf 8486313007608072929308) (lf 3825475593) (lf 3825475593)) (node (lf 1414164371814629418) (lf 954865384040333370) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853149) (lf 1130512369530224682) (lf 14832853149) (lf 14832853149)) (node (lf 3490125) (lf 7305649324896429572116) (lf 3490125) (lf 3490125))) (node (node (lf 6375858207) (lf 7822230229749414133804) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 8855473095452583051340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108012517094375590) (lf 8191020976244990836744) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 900805696709787676) (lf 6494019608349008805910) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 548883) (lf 954857688331354156) (lf 882787997316579350) (lf 548883)) (node (lf 1335331) (lf 837764095804915756) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 116556689047636) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177957) (lf 7969687068957837836296) (lf 16175177957) (lf 16175177957))) (node (node (lf 1269899) (lf 981886979388424203) (lf 8191102056431446442020) (lf 1269899)) (node (lf 1400875) (lf 900818889976905780) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1130493675550572552) (lf 7449731143) (lf 7449731143)) (node (lf 1769656) (lf 7969876220142187741192) (lf 1769656) (lf 1769656))) (node (node (lf 10403111059) (lf 119856096591962) (lf 7010591507102250238000) (lf 10403111059)) (node (lf 132503030849709) (lf 116556688949302) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748167) (lf 1130514567479771162) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260715) (lf 828739304229896204) (lf 3260715) (lf 3260715))) (node (node (lf 120407060603027) (lf 837755301054070812) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015844126878) (lf 1035930177333149754) (lf 105015844126878) (lf 105015844126878)) (node (lf 122609909481630) (lf 1130512370872401982) (lf 122609909481630) (lf 122609909481630)) (node (lf 3375457) (lf 8191183112428646236180) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597587) (lf 918833289358835764) (lf 6272631660065350516762) (lf 1597587)) (node (lf 6778363941) (lf 8855392013067104190508) (lf 6778363941) (lf 6778363941)) (node (lf 14564270277) (lf 117654858498134) (lf 14564270277) (lf 14564270277)) (node (lf 110621361574202983892762670) (lf 7231862342004387381256) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7526974222789667537028) (lf 109960223260744) (lf 7453367401470543560740) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 963869282746941492) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758963857) (lf 1130491476795719692) (lf 13758963857) (lf 13758963857)) (node (lf 3195139) (lf 5682263784414951669772) (lf 3195139) (lf 3195139))) (node (node (lf 810733704834072708) (lf 126452293746699) (lf 891813888269008952) (lf 810733704834072708)) (node (lf 837768498751226002) (lf 131948912312374) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973401685) (lf 137999447556128) (lf 5973401685) (lf 5973401685)) (node (lf 3424567) (lf 8191029990041315360788) (lf 3424567) (lf 3424567))) (node (node (lf 10477894764999764770828) (lf 8855392004271011168284) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235326147) (lf 1035937872303882312) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 1130525565817438282) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359083) (lf 999880488116797460) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000375941) (lf 98965107228724) (lf 6789140497428692369440) (lf 10000375941)) (node (lf 6912663591) (lf 1080958476085887020) (lf 6912663591) (lf 6912663591)) (node (lf 99740291233317385788735498) (lf 119855223930970) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507124990128) (lf 747672311913824264) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695883) (lf 981901276328181844) (lf 8781442903887011250214) (lf 1695883)) (node (lf 130303739076749) (lf 8855464075059188760628) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 1130494775867523092) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 6272568601973985820684) (lf 3293453) (lf 3293453))) (node (node (lf 3825393685) (lf 774704904257503260) (lf 999906876395864132) (lf 3825393685)) (node (lf 34638307581975) (lf 900822187169611834) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 1130507971215212582) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260743) (lf 7231844334202947633172) (lf 3260743) (lf 3260743))) (node (node (lf 990879889489084556) (lf 85770363469852) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311491) (lf 8855401037858544992332) (lf 125907840311491) (lf 125907840311491)) (node (lf 56631493189671) (lf 5534689829625983565832) (lf 56631493189671) (lf 56631493189671)) (node (lf 3449251) (lf 7231862349700968775702) (lf 3449251) (lf 3449251)))) (node (node (node (lf 139273) (lf 9328918582) (lf 855771897110446112) (lf 139273)) (node (lf 7046897703) (lf 1035926877187260468) (lf 7046897703) (lf 7046897703)) (node (lf 15906480331) (lf 126452293746784) (lf 15906480331) (lf 15906480331)) (node (lf 1728691) (lf 792708308187611144) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 1035945571368353878) (lf 909818391173873702) (lf 10805715085)) (node (lf 7449600047) (lf 109957605818422) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 1130507970141470742) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293467) (lf 7969714092754625363980) (lf 3293467) (lf 3293467))) (node (node (lf 10330573028833030750228) (lf 837755296490635292) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1126004372998078634) (lf 8486466146488078221370) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 995415378645057692) (lf 138000118644778) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3424597) (lf 738671709728833556) (lf 3424597) (lf 3424597))) (node (node (lf 14966595743) (lf 8486313016404165951532) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 8043744303011894837332) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 5903633718300100444168) (lf 57731273498697) (lf 57731273498697)) (node (lf 963856087935844363) (lf 7305703369191469744150) (lf 963856087935844363) (lf 963856087935844363))))) (node (node (node (node (lf 1138821) (lf 94565113888779) (lf 8191264178321450680342) (lf 1138821)) (node (lf 11208532131) (lf 900814489917128748) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 1035944470984310868) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676909) (lf 6493974564656153624584) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740152582149) (lf 1035930178205564986) (lf 7969759141945038684196) (lf 24740152582149)) (node (lf 90068884478223274941366282) (lf 918833286473154612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827023) (lf 1130504670667014152) (lf 1827023) (lf 1827023)) (node (lf 2056413) (lf 7453376393276635529224) (lf 2056413) (lf 2056413))) (node (node (lf 14161240211) (lf 126450683084811) (lf 8191246178216592326704) (lf 14161240211)) (node (lf 132503030833297) (lf 1035945568885194806) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804250415303) (lf 1130534358689366042) (lf 135804250415303) (lf 135804250415303)) (node (lf 3457325) (lf 8781559983183671934988) (lf 3457325) (lf 3457325))) (node (node (lf 120409073901723) (lf 900805693824106524) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416589985) (lf 918844281589432392) (lf 12416589985) (lf 12416589985)) (node (lf 1585320401457315872) (lf 138001460822078) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375461) (lf 8191210134026410508308) (lf 3375461) (lf 3375461)))) (node (node (node (lf 872488965) (lf 963869282075574283) (lf 6789149501329412243482) (lf 872488965)) (node (lf 125905692565667) (lf 8412679162496524402732) (lf 125905692565667) (lf 125905692565667)) (node (lf 972888033719779464) (lf 1026938369899003990) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131957436235950) (lf 8191093033839028895752) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 253969) (lf 1080973869248479243) (lf 8191264186018032074788) (lf 253969)) (node (lf 1351106279510458380) (lf 963869284760207412) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 113263389507728) (lf 1130500272888872972) (lf 113263389507728) (lf 113263389507728)) (node (lf 3260675) (lf 6272559594774731063308) (lf 3260675) (lf 3260675))) (node (node (lf 7822230220957683957892) (lf 9060728938) (lf 8781650079365475319864) (lf 7822230220957683957892)) (node (lf 1387139475112869908) (lf 125352782102582) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6510288981) (lf 1130500274499485732) (lf 6510288981) (lf 6510288981)) (node (lf 3506491) (lf 6125012668180596998164) (lf 3506491) (lf 3506491))) (node (node (lf 88521223397525) (lf 8412679153700431380508) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 1026930674659786824) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727093284) (lf 138003608305758) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3506539) (lf 6051252714582900473878) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13221666949) (lf 102263909990454) (lf 8191093047033168429088) (lf 13221666949)) (node (lf 1035923583015338118) (lf 8855473077860397006892) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982156300426) (lf 1035947768177016922) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811059) (lf 7231889363602151653384) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 1035944471588290644) (lf 7453313359374526644262) (lf 1433759)) (node (lf 1062944631225090188) (lf 1035926878798266420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 1130507970007253012) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 6272586616372495335436) (lf 3260687) (lf 3260687))) (node (node (lf 5972959255) (lf 810733698457960476) (lf 972886378143219782) (lf 5972959255)) (node (lf 1515577) (lf 918836585008037946) (lf 1515577) (lf 1515577)) (node (lf 122610245001371) (lf 1130522264866586662) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424585) (lf 720657311219318804) (lf 3424585) (lf 3424585))) (node (node (lf 2214846491) (lf 8855473069064303984668) (lf 2214846491) (lf 2214846491)) (node (lf 125908377215173) (lf 981896877409255500) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526599) (lf 6124985639985762959368) (lf 131407143526599) (lf 131407143526599)) (node (lf 3383707) (lf 6272640665065582018582) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79174032212100) (lf 7113981963) (lf 891800694129475616) (lf 79174032212100)) (node (lf 7046832165) (lf 7379535397975390371892) (lf 7046832165) (lf 7046832165)) (node (lf 14832738501) (lf 1035953265735155812) (lf 14832738501) (lf 14832738501)) (node (lf 8523800663) (lf 7305739390291907379208) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456905) (lf 117657073336406) (lf 8781623047872106397734) (lf 11879456905)) (node (lf 16040468655) (lf 963882476215304246) (lf 16040468655) (lf 16040468655)) (node (lf 990909030104334484) (lf 1130525562327777302) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3522845) (lf 738667311682322444) (lf 3522845) (lf 3522845))) (node (node (lf 50029725442067) (lf 85768349859868) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227823600260169882) (lf 8486484160886587736122) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701911) (lf 1130511270421233712) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359063) (lf 7453232284685629177876) (lf 3359063) (lf 3359063))) (node (node (lf 12819095703) (lf 963864884029079596) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 963886875604074580) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274569) (lf 6789077433839769534472) (lf 7047274569) (lf 7047274569)) (node (lf 85768349646859) (lf 7010591492808599076886) (lf 85768349646859) (lf 85768349646859))))) (node (node (node (node (lf 1138823) (lf 98965106638900) (lf 999881587628425238) (lf 1138823)) (node (lf 11476983971) (lf 8412634126500250615852) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 981902372954128470) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856929895) (lf 7969714090555602108424) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017446539126980612) (lf 102263642112058) (lf 7453277329477995986980) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 8043735278220454035508) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 1130514566271811592) (lf 16040714443) (lf 16040714443)) (node (lf 8523735103) (lf 8781541966586139164680) (lf 8523735103) (lf 8523735103))) (node (node (lf 5704491029) (lf 8456503307) (lf 1071953475720249392) (lf 5704491029)) (node (lf 3691421747) (lf 119853210615862) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 1130500274231050272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3375413) (lf 6124994653782087483412) (lf 3375413) (lf 3375413))) (node (node (lf 8043618172539944263818) (lf 8855355975473992138780) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12349472928) (lf 954873080621727816) (lf 12349472928) (lf 12349472928)) (node (lf 7181492323) (lf 1130525565414785092) (lf 7181492323) (lf 7181492323)) (node (lf 3506533) (lf 7969885233938512265236) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1409392645) (lf 98965106982964) (lf 7010591495007622332442) (lf 1409392645)) (node (lf 125905692565637) (lf 963864886713696300) (lf 125905692565637) (lf 125905692565637)) (node (lf 50032947060803) (lf 1035945570495938646) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407076245678) (lf 6494001586253917896712) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81605370723245044590002182) (lf 1026932871938015243) (lf 999889284209819684) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 981883681927544884) (lf 97318390292621) (lf 97318390292621)) (node (lf 131955087179920) (lf 1130514566540247052) (lf 131955087179920) (lf 131955087179920)) (node (lf 3350935) (lf 7231790286609372577804) (lf 3350935) (lf 3350935))) (node (node (lf 5838921751) (lf 131949851967499) (lf 8191246185913173721150) (lf 5838921751)) (node (lf 101716973625493) (lf 131948912394294) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 1130512369127571492) (lf 14564384969) (lf 14564384969)) (node (lf 3277119) (lf 7969687075554907602964) (lf 3277119) (lf 3277119))) (node (node (lf 121506572230805) (lf 981870487116922908) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734412161093) (lf 1080973870188331080) (lf 46734412161093) (lf 46734412161093)) (node (lf 129757741858980) (lf 5682227753418909384712) (lf 129757741858980) (lf 129757741858980)) (node (lf 3309935) (lf 7305631311597431685142) (lf 3309935) (lf 3309935)))) (node (node (node (lf 319495) (lf 116553870131211) (lf 7453232291282698944544) (lf 319495)) (node (lf 3288653861) (lf 1080958477025542188) (lf 3288653861) (lf 3288653861)) (node (lf 42336231399437) (lf 119855224012890) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 765686710423339016) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 116556688949259) (lf 8781478932684030279718) (lf 1187857)) (node (lf 3288719399) (lf 954865381221548086) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 1130534358286712852) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277079) (lf 7453178237092054122508) (lf 3277079) (lf 3277079))) (node (node (lf 3825475605) (lf 7896017197248293535772) (lf 1071967769371410506) (lf 3825475605)) (node (lf 466997) (lf 8043735281518988918842) (lf 466997) (lf 466997)) (node (lf 9224362949183415074970) (lf 1130500274902138922) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3342667) (lf 6493992585651732906004) (lf 3342667) (lf 3342667))) (node (node (lf 4228112411) (lf 1080949680932519964) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 1080976068271931468) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 7231790284410349322248) (lf 135805189808295) (lf 135805189808295)) (node (lf 85765531074571) (lf 7969741119849947774998) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 109960827576454) (lf 8456159243) (lf 1071944679627227168) (lf 109960827576454)) (node (lf 3825606665) (lf 837768493180338228) (lf 3825606665) (lf 3825606665)) (node (lf 15906480269) (lf 1080989263351119972) (lf 15906480269) (lf 15906480269)) (node (lf 7986667575) (lf 8781478916191355863048) (lf 7986667575) (lf 7986667575))) (node (node (lf 1450129) (lf 1035947770123173978) (lf 7453277332776530870314) (lf 1450129)) (node (lf 12819226791) (lf 112158642372662) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 1130493676758532122) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260711) (lf 747674510937079820) (lf 3260711) (lf 3260711))) (node (node (lf 85231410240267290920763402) (lf 85770363125788) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705583) (lf 1035930175722487866) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658228184424664121374) (lf 1130525564072607792) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359067) (lf 6494019607249497178132) (lf 3359067) (lf 3359067))) (node (node (lf 1318945) (lf 1035922479140749356) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 8412697198885266473044) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161865) (lf 7453160220494521352200) (lf 7584161865) (lf 7584161865)) (node (lf 1080949679992307723) (lf 8781478923887937257494) (lf 1080949679992307723) (lf 1080949679992307723)))))) (node (node (node (node (node (lf 155659) (lf 810742500255236140) (lf 8781505945485701529622) (lf 155659)) (node (lf 10805829789) (lf 8043618180232095678508) (lf 10805829789) (lf 10805829789)) (node (lf 8486466157489704943750) (lf 1035944469373648980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545428901930) (lf 6051225685288554807304) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 352267) (lf 963872580610506763) (lf 7305658340891777351716) (lf 352267)) (node (lf 10920940896786177097736) (lf 7822320306140008218676) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 6375989323) (lf 1130485978969063432) (lf 6375989323) (lf 6375989323)) (node (lf 2015448) (lf 8781505937789120135176) (lf 2015448) (lf 2015448))) (node (node (lf 10403094675) (lf 1080983764853276683) (lf 8781505956480817807402) (lf 10403094675)) (node (lf 7583703085) (lf 1035944469373550646) (lf 7583703085) (lf 7583703085)) (node (lf 103367511405016791359471638) (lf 1130507970409906202) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3522857) (lf 7969786150348663422988) (lf 3522857) (lf 3522857))) (node (node (lf 102815008792731) (lf 837755299040804892) (lf 102815008792731) (lf 102815008792731)) (node (lf 96114251522628260181950494) (lf 1026922978078392378) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1004422578034032798) (lf 1130525564609478712) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3539291) (lf 792714905257377812) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335435) (lf 900818886352863243) (lf 7231844337501482516506) (lf 1335435)) (node (lf 8338730055520019054755) (lf 954857685445673004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 981902374967394390) (lf 14564270279) (lf 14564270279)) (node (lf 69826438291535) (lf 6493992579054663139336) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112710479093893) (lf 963880280480464968) (lf 828752498369429540) (lf 112710479093893)) (node (lf 837765199679471754) (lf 8855392017465150701620) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16174932173) (lf 1130484879725854732) (lf 16174932173) (lf 16174932173)) (node (lf 1040481) (lf 999873891047030792) (lf 1040481) (lf 1040481))) (node (node (lf 99516339626117) (lf 125352782102539) (lf 8191237175415384080440) (lf 99516339626117)) (node (lf 12148170899) (lf 125351037239350) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 1130514567882424352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522869) (lf 7305586274501646270484) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236557) (lf 8412670146501176623132) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 981894677043822664) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 138001997692998) (lf 15504007331) (lf 15504007331)) (node (lf 3178857) (lf 8191327227616722354196) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10000343173) (lf 98963160465419) (lf 882790196339834906) (lf 10000343173)) (node (lf 1026919682161262724) (lf 1026915279752134700) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99739700883462732043010058) (lf 1035947767908532314) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192107185) (lf 7453232278088559411208) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695889) (lf 963886874261880843) (lf 7969786164642314584102) (lf 1695889)) (node (lf 97318390243469) (lf 98963160825908) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 1130488178797658132) (lf 14430150867) (lf 14430150867)) (node (lf 3195149) (lf 666609717644263436) (lf 3195149) (lf 3195149))) (node (node (lf 117658348609670) (lf 7822194192156302082076) (lf 891820485338775620) (lf 117658348609670)) (node (lf 34638441930791) (lf 8043681238323460374586) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558297154224275530) (lf 1130496976098770982) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162439) (lf 6493974571253223391252) (lf 3162439) (lf 3162439))) (node (node (lf 121506572181645) (lf 1035913683048071196) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853827) (lf 963882476886474828) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616135) (lf 6493884492663606050824) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473779) (lf 6272631657866327261206) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1630343) (lf 119856096297014) (lf 792721502327144480) (lf 1630343)) (node (lf 3288653833) (lf 981883680853508148) (lf 3288653833) (lf 3288653833)) (node (lf 182524098150412) (lf 125352782102624) (lf 182524098150412) (lf 182524098150412)) (node (lf 2056371) (lf 7453277314084833198088) (lf 2056371) (lf 2056371))) (node (node (lf 3288473609) (lf 117654187327499) (lf 7969885243834116915238) (lf 3288473609)) (node (lf 7449468971) (lf 102261695397942) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237829) (lf 1130496975025029142) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195163) (lf 7010483400919983849484) (lf 3195163) (lf 3195163))) (node (node (lf 5972959241) (lf 810733701947621404) (lf 5972959241) (lf 5972959241)) (node (lf 1414164371814629402) (lf 8043744288718243676218) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832804045) (lf 1130514568553513002) (lf 14832804045) (lf 14832804045)) (node (lf 3539277) (lf 7453223277486374420500) (lf 3539277) (lf 3539277))) (node (node (lf 10805829787) (lf 7896017206044386557996) (lf 10805829787) (lf 10805829787)) (node (lf 8412670170696942895236) (lf 1035940072937799756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 666607518621007880) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 918820090991050763) (lf 7969759134248457289750) (lf 918820090991050763) (lf 918820090991050763))))) (node (node (node (node (lf 548899) (lf 981879286095626284) (lf 8191246163922941165590) (lf 548899)) (node (lf 2617548835) (lf 837764097147093036) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 8855464092651374805076) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177933) (lf 693629116385280008) (lf 16175177933) (lf 16175177933))) (node (node (lf 1400971) (lf 981886982677020730) (lf 747687705076613156) (lf 1400971)) (node (lf 58827831877675) (lf 7822338320538517733428) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1130494775062216712) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 8191237149027105013768) (lf 2056411) (lf 2056411))) (node (node (lf 12013723795) (lf 125353386082400) (lf 8191183127821809025072) (lf 12013723795)) (node (lf 16174686383) (lf 981902372551442486) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748119) (lf 1130522264061280282) (lf 119311441748119) (lf 119311441748119)) (node (lf 3309867) (lf 7453340366678639755276) (lf 3309867) (lf 3309867))) (node (node (lf 120409073885339) (lf 7527172387765978988572) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819308721) (lf 1080966172667363386) (lf 12819308721) (lf 12819308721)) (node (lf 1004422578034032798) (lf 1130514569895690302) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3408225) (lf 828743702276407316) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597603) (lf 954862082686615563) (lf 6493992588950267789338) (lf 1597603)) (node (lf 6778429477) (lf 954857687458938924) (lf 6778429477) (lf 6778429477)) (node (lf 13490495625) (lf 1080981565830070358) (lf 13490495625) (lf 13490495625)) (node (lf 132507192058063) (lf 7305649318299359805448) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7527046280383705464964) (lf 1035937874786959432) (lf 882795693897973796) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 8412679166894570913844) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174915729) (lf 1130493675819008012) (lf 16174915729) (lf 16174915729)) (node (lf 3219847) (lf 5903624713299868942348) (lf 3219847) (lf 3219847))) (node (node (lf 954848892909928580) (lf 126453166358630) (lf 8781541992974418231352) (lf 954848892909928580)) (node (lf 1482805) (lf 8456503350) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 1130534359092019232) (lf 6510288983) (lf 6510288983)) (node (lf 3359035) (lf 675621314945531924) (lf 3359035) (lf 3359035))) (node (node (lf 1279039888305635348) (lf 954848891365916700) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624729795) (lf 109958277103688) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339076) (lf 138002266128458) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391851) (lf 1071938082557460500) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074117765) (lf 98964502642699) (lf 7231862355198526914592) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 94566456492076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 8486529214475047567450) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 8781397851398063046664) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 116557293027412) (lf 7010591501604692099110) (lf 1302663)) (node (lf 792728653582860428) (lf 1026919679543509044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 1130496974890811412) (lf 14698602707) (lf 14698602707)) (node (lf 3162383) (lf 6493929530858903093260) (lf 3162383) (lf 3162383))) (node (node (lf 5972877333) (lf 8412490002516081475612) (lf 909835983359918150) (lf 5972877333)) (node (lf 93696104730989123407855654) (lf 900822188511789114) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 1130511269750145062) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293511) (lf 7305631310497920057364) (lf 3293511) (lf 3293511))) (node (node (lf 990878240020267148) (lf 8855464061865049227292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 963882478899740748) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 5682263782215928414216) (lf 61029808136231) (lf 61029808136231)) (node (lf 3187075) (lf 7969732112650693017622) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899086345) (lf 126452897726518) (lf 7305793446681575456800) (lf 4899086345)) (node (lf 7046750217) (lf 98963160481844) (lf 7046750217) (lf 7046750217)) (node (lf 13758980237) (lf 131948912394336) (lf 13758980237) (lf 13758980237)) (node (lf 1126035161941164210) (lf 8781442887394336833544) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 11879456909) (lf 117654858416139) (lf 8781559997477323096102) (lf 11879456909)) (node (lf 11879702699) (lf 1035937872303685686) (lf 11879702699) (lf 11879702699)) (node (lf 990910679573217476) (lf 1130512368188047382) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3440925) (lf 6272631652368769122316) (lf 3440925) (lf 3440925))) (node (node (lf 10330573028832359645192) (lf 954848888547098652) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1126004372998078618) (lf 8855401027962940342330) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 1130534359763107882) (lf 1826911) (lf 1826911)) (node (lf 3473749) (lf 6494001592850987663380) (lf 3473749) (lf 3473749))) (node (node (lf 10671579287) (lf 810742499382820908) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 963886874932985940) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274597) (lf 6051207670890045292552) (lf 7047274597) (lf 7047274597)) (node (lf 963856091493089308) (lf 7969786155846221561878) (lf 963856091493089308) (lf 963856091493089308))))) (node (node (node (node (lf 1204357) (lf 1080958476085461003) (lf 8191327228716233981974) (lf 1204357)) (node (lf 11476967587) (lf 8486403088396713525292) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745221) (lf 1080980466318524500) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906480301) (lf 6789122469836043321352) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 102263641948218) (lf 765702103586127908) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 8412634130898297126964) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1958095) (lf 1130507969201946632) (lf 1958095) (lf 1958095)) (node (lf 1941725) (lf 7969885227341442498568) (lf 1941725) (lf 1941725))) (node (node (lf 7748434236364146507923) (lf 7114326027) (lf 8191327243009885143088) (lf 7748434236364146507923)) (node (lf 16174686353) (lf 117654858416182) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 1130493677161185312) (lf 119311441649815) (lf 119311441649815)) (node (lf 3506477) (lf 5682272796012252938260) (lf 3506477) (lf 3506477))) (node (node (lf 120409073868947) (lf 8412616103305648078876) (lf 120409073868947) (lf 120409073868947)) (node (lf 12752191664) (lf 918844283602698312) (lf 12752191664) (lf 12752191664)) (node (lf 1859683) (lf 1130534361105285182) (lf 1859683) (lf 1859683)) (node (lf 3391845) (lf 7305793440084505690132) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409359877) (lf 963869285632622644) (lf 7453232287984164061210) (lf 1409359877)) (node (lf 125906229436579) (lf 8486466138791496826924) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 8855464093750886432854) (lf 1663051) (lf 1663051)) (node (lf 1080995317645164718) (lf 738665112659066888) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 385041) (lf 109960223506504) (lf 8191327236412815376420) (lf 385041)) (node (lf 1351104630041640972) (lf 981883681256456244) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1080977173958426768) (lf 1130507969470382092) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3285391) (lf 6493920523659648335884) (lf 3285391) (lf 3285391))) (node (node (lf 954862087519248516) (lf 8456585227) (lf 1071957873766760504) (lf 954862087519248516)) (node (lf 11363446580124630417428) (lf 126450951569462) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 5973385289) (lf 1130504672546062372) (lf 5973385289) (lf 5973385289)) (node (lf 3522875) (lf 7010456383720266088468) (lf 3522875) (lf 3522875))) (node (node (lf 88521223397517) (lf 8486466129995403804700) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 1035937872572366920) (lf 15235375299) (lf 15235375299)) (node (lf 130307497681093) (lf 1130534363252768862) (lf 130307497681093) (lf 130307497681093)) (node (lf 3539307) (lf 6125039690877872898070) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221798021) (lf 109960223064118) (lf 738678306798600224) (lf 13221798021)) (node (lf 126455045701766) (lf 1035922480751755308) (lf 126455045701766) (lf 126455045701766)) (node (lf 981896882577490058) (lf 8855473103149164445786) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 679987) (lf 7305676339897124077576) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 116555346771979) (lf 7969822193439333613606) (lf 1695903)) (node (lf 1062946280693858444) (lf 98964503085108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 1130512368053829652) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293455) (lf 7010456379322219577356) (lf 3293455) (lf 3293455))) (node (node (lf 3825393673) (lf 6862999529118679597084) (lf 999907975907491910) (lf 3825393673)) (node (lf 3825655861) (lf 8412634134196832010298) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029675210) (lf 1130525563401519142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490121) (lf 8781370836397368541204) (lf 3490121) (lf 3490121))) (node (node (lf 2214846487) (lf 1035913684658733084) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853765) (lf 1026932871938179148) (lf 117111478853765) (lf 117111478853765)) (node (lf 127008828350631) (lf 6493920521460625080328) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539327) (lf 6494001593950499291158) (lf 3539327) (lf 3539327)))) (node (node (node (lf 900799099506311300) (lf 9329000502) (lf 909815092638990368) (lf 900799099506311300)) (node (lf 3825508361) (lf 7822257255745224917044) (lf 3825508361) (lf 3825508361)) (node (lf 15906480325) (lf 8855473108646722584676) (lf 15906480325) (lf 15906480325)) (node (lf 8523800631) (lf 7453313342881852227592) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187977) (lf 119853210615819) (lf 999890383721447462) (lf 1187977)) (node (lf 11745452199) (lf 112156629106742) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573102740) (lf 137998776467478) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3178785) (lf 6494001588452941152268) (lf 3178785) (lf 3178785))) (node (node (lf 50031738724379) (lf 1035913683047727132) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 981886980462428218) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 1130512369932877872) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408215) (lf 7969741118750436147220) (lf 3408215) (lf 3408215))) (node (node (lf 14966579351) (lf 981879282806997036) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 8855401042256591503444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227529) (lf 7010438362724686807048) (lf 62129454227529) (lf 62129454227529)) (node (lf 85771235885084) (lf 7231952421693516349462) (lf 85771235885084) (lf 85771235885084))))) (node (node (node (node (lf 1204359) (lf 98959670804491) (lf 1071939182069088278) (lf 1204359)) (node (lf 12013854883) (lf 8855355984270085161004) (lf 12013854883) (lf 12013854883)) (node (lf 12101532535098123534344) (lf 8412697199984778100822) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 69826572574827) (lf 8191075019440519381000) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81000834017453136398098442) (lf 102263910547514) (lf 7969786163542802956324) (lf 81000834017453136398098442)) (node (lf 102816082649251) (lf 954862083492184116) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 1130522262853320712) (lf 14966972615) (lf 14966972615)) (node (lf 8523604031) (lf 909801898499457032) (lf 8523604031) (lf 8523604031))) (node (node (lf 5704687637) (lf 9329164384) (lf 8191210153817619808312) (lf 5704687637)) (node (lf 3959857203) (lf 1026940568519524406) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 1130504672277626912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3391797) (lf 6272568606372032331796) (lf 3391797) (lf 3391797))) (node (node (lf 8043618171440365453450) (lf 918820094346887196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 8043744296414825070664) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 138001863475268) (lf 15504023779) (lf 15504023779)) (node (lf 3539301) (lf 8191246162823429537812) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483134469) (lf 98962489376779) (lf 7231952423892539605018) (lf 2483134469)) (node (lf 125906229436549) (lf 981879283209945132) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829040083011) (lf 1080981565830152278) (lf 58829040083011) (lf 58829040083011)) (node (lf 1974385) (lf 6789149491433807593480) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 112157300195339) (lf 1071946878650482724) (lf 1187979)) (node (lf 130304007577771) (lf 8855419039062914973748) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 1130525561656688652) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 7305577262904345001996) (lf 3449251) (lf 3449251))) (node (node (lf 84023517546408279781031942) (lf 6641602571436743295004) (lf 8191327250706466537534) (lf 84023517546408279781031942)) (node (lf 101167217918116) (lf 8456585270) (lf 101167217918116) (lf 101167217918116)) (node (lf 14564368585) (lf 1130514568150859812) (lf 14564368585) (lf 14564368585)) (node (lf 3309887) (lf 693635713455046676) (lf 3309887) (lf 3309887))) (node (node (lf 121506572230797) (lf 8486484144393913319452) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505183301) (lf 8043735291414593568844) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909249589412) (lf 5903588682303826657288) (lf 125909249589412) (lf 125909249589412)) (node (lf 3482023) (lf 7969714098252183502870) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 116557561364534) (lf 7969741125347505913888) (lf 581639)) (node (lf 3825524773) (lf 837768490630168628) (lf 3825524773) (lf 3825524773)) (node (lf 182524098199620) (lf 1080983765792981082) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023635) (lf 8781415865796572561416) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 116557561708628) (lf 7969849215037097885734) (lf 1140957193)) (node (lf 4228259887) (lf 981886979388424246) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522401300) (lf 1130488178931875862) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293463) (lf 7969687071156861091852) (lf 3293463) (lf 3293463))) (node (node (lf 5972959253) (lf 8043591149838238384156) (lf 999917871512141912) (lf 5972959253)) (node (lf 1515701) (lf 954865382027067450) (lf 1515701) (lf 1515701)) (node (lf 9224371956382669815962) (lf 1130504672948715562) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375437) (lf 6789140490831622602772) (lf 3375437) (lf 3375437))) (node (node (lf 6375596059) (lf 810742494550982700) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 112158642536524) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846534) (lf 7305577260705321746440) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 85771235541020) (lf 8191102048734865047574) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 109960827576452) (lf 9329164342) (lf 6272640672762163413028) (lf 109960827576452)) (node (lf 7046897713) (lf 837768493851426868) (lf 7046897713) (lf 7046897713)) (node (lf 130305886822541) (lf 126452293779558) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023655) (lf 7453340364479616499720) (lf 2023655) (lf 2023655))) (node (node (lf 1204243) (lf 1035947770391609434) (lf 7969786166841337839658) (lf 1204243)) (node (lf 16040452263) (lf 963886874261880886) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 1130494776270176282) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 7453250294686092181516) (lf 3309863) (lf 3309863))) (node (node (lf 85232590831888008332066826) (lf 7379535384781250838556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705567) (lf 102261695709242) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658223678075989245982) (lf 138000521297968) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391835) (lf 7453250299084138692628) (lf 3391835) (lf 3391835))) (node (node (lf 6509830173) (lf 94565113970732) (lf 6509830173) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 981901274113589332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282160193960349040712) (lf 7969669054559328321544) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 1080949681804935196) (lf 7305766419586253045782) (lf 1080949681804935196) (lf 1080949681804935196)))))))
set_option maxRecDepth 524288 in
private def p38481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c34784890c02290c14a87090d5e1b4405e80e919f6151469540059a6a33f468b8d411a7e040c0748004a4d30bf492752678d260bf491e82d10d220e3492dc02b248e00bc34780d703f207d422c8ce919c6337c6788cf5055618042a28a42a4af339c68d8d5d1a0235ac6b380e905c202140818005891e1514002523d8d22499a124c6930d22092492d808b247a498417e925705a2499e10e82a680870844043847908de36846d8804307460042932c04500f1495e91e9261071e36240328d4524b6495c13b92331949498e1178c28a4c348f46a2925b24ae356c1308ca5008a462a920c1eb071948f692d925704920b1c0278d812482033c9308d5b04ce48f2930d24124bf0354067920ca49b06dc92a5241a4b609241638d81249a32949208d2f072209f46c4524da4b6013c030925ea4834934068924124c23292920d24d01a24902930d25b009e497e92b8074a49b496c0279257249a462c652525b84921a4c92d808f24bd496e124869324b6497e16a824924b20e4c697838f1b1205740b28cdd194a014c8da525d8fa21b9a92dc24924b20bcc34882bb054e08746ad8d45049249641c7825f1b114966349869105a60b5c04782f9240d495e12486930d2202fc062831101e20b4c922c2d7240f085c1534249a47635bc1249207072636041568cc301da48ec6b792070726360412482ad1986022c1558d45009e491490b8d890156070466e804f02c248f23a3c7cf0e8d1ade24d858a800b05fc37386eb0d5e1adc368875b017a001422352258dd61eec3ad5207a48a34bc90b8d8902ba059466e8ca5008e481c03a46f7817a489437b52558d221a3c929c08d0339487e90f81a70116330a928c69124970e34179839ca48b491403080d1194a0e449268d2ea48b0e44922838f1b01491691d8d6f04920aac6a282ad19864914697924b194a493692781f52499493e348838ca49b054467c524b809e49260758074a48f07c48fe5245849248ec6b780c501aa0bcc6c082ab055a3514661804f072234bc91e924182b6054466e923119f148f603a8ca4a46b1b743dd86fc84931a441249217071a03149204249849248d491e524185fa0bcc6ad8d8104ce09746528d452443012403a42498d1e203c12486650cb6030c0fc81f503e207ac6db8cf91a2a040c9108db123664902921c14700ee10a428e52419b52149c2808a30a47f1f543e0523d8d1e199432d81f903ea07c46db8cf91a2a15146d891b31b52149c2808a3ca4771a44916c08f245948e62378454a33f02448cf52378d761bfa91ac68f0cca196c0fc81f503e236dc68a85790ae615146d891b30a4e28ca919c04500e91ebe3e987aea46304140a0522f8dfe02f435d86d6a44f1a443479226a45b0be415152238d1e162a124c69103a6488c1c6424384860064124522b88624822914c08d244d488e0e9868f0196036491186910d1e078c0ef8cf91a2a489e08681a0a44b1f3c36752238b1636da910cd151a5e487c90d80850d2a1a3c2a2894b02fe07340e586eb009a02bc35b845b0eb6111c1d184791b41487e0d181a5034e3374661921d809a02aa90dc68f0916121c90ccda9236636c290bc691019e03441c652158d22484e06180c507194846032920f85fa483610a8252a41707d40a0520980c201ea903c0f50739481634986630092012c2e05203803600bc1205201809610ba8ffc0f300e947f6348868f23f702340d051f9893e162a8fbc6630cb617828fac3d123e7159c27751e9a3d21cba8f8c21f044219ba8e4c56b239147be1268fdca3db14fc343471f8fa61c7a281c67907de140a8f5c0d90b1946968d280308e531f5439451e98faa1c728f3c4c309b547962b18698a3c704f41a847c58f8a19623b6c6ef0dc71f343b646c18d821b8a3bec0710a6237fa361c6c30efa151a8f0c0530489477e3b491dd8faa1df235fc7790a8e1afc3c051db8cb21e043e687c4a3b31da43bac7d50ee9475e348836f06e20ca415051d5948e1a9c52851d3866a474637787218f9a1c828e7c317061e036a8e6c02b005a16a28e5c22505f60a828e4c209014607328e3c67d0a5e471609e8504a387198c8b844bd85ee0a82259c4b3018e12f28e0c5bb237f1a5c27751bd898213628ddc017005a0f8a8dcc219042e0dca8dbc36f06e6023c10b82f90541146628d8519022d46d603080f500e914961d78524a367024424c83af08b146c6096802b048d0dce3488372a35f030c063858aa35b146c2c351ab818e035c105474d8e9a1eec36e51a986460cfa8d3c0cd01a600c28d2c219043619ba8d1c06709320ffa8d0c0911942467e24d8458a33b1a042c2519b867a04b28ccc0670d0e19fc3408406a32f018407d843300ed465625180daa3273e9c79684ff1f3d46460f68586a31f03cc0f4820aa31b03cc8c5c06100e946263488b90a30f018407a8078a30b0bd431d452581221264228451f8a4a197c28f5183993a1514650518183da082a8bcc091075245e22c4c49300ce108c1d384008b0b162406b8584a2ff07b48bec4950b1545ee030849308521002217c06101ee10bc03b517988d212442285177892610a41ff5175847e08dc01851738cca45c62b586988f2f1f4c3cb516f888215328b6c115033545ae334865f0bca177c8b4c2ff04a5459e26584cd0061096e10e82f704b545962b884c50a8d) (ReplayFast.packedGroup 6 0x4c965918b3f264715cc59553218dae02f298fcd0714b233b298ed31d03ea29640a08105198d4c7666f92ff19894c6e6758a591a091dae3e9876aa6330c7c19a531781ea49ea98ac2a71ac127fe3488a0d14b60dec4ff5313863e0cca988cd8f0912365a987c08d0d220a94151802b01aa47f2986c08d0d1e199c3488a6f07320d040f3810703414c2e0f3924c94b307bc52c5309811a1a3c34881070376067a936c0ed24d94b560a8814b1992493465352799a0218046864271860a49e40028271060a49e400286b31a9609741338d3725aa3252138c26504e209f46988c8f25ab012496a530599fe09946825183a306322293cc69106020e34359830524f14c0e24b80daa5fb0b6c16e8d46a5a7128c2c54a53850235624a0c04725a91ace969830500f64c0c4a0830107224c14529923b24e21a3c3489217071a035c0fc86390c7e4bf46728d470d66355c02d82db06124b5e245848725ad4bf61298019042a4b5497e8ca304e6350a4a0c301260a0e4434a868f0cb61a4433281cb2612019490a838d04b2094c06481f90bb6006429380ab25f6254c4a58941129204f42bc8cf4a613339468c930782923332982c69103ea0e32981c30500f60c04348930183e20e3297fc107248d4bf613a8281191e323410a92dca43b030c064921ca5f74bec97e8ca7034a32aa97ec1ab034e331a97dccc919f606a465652d3a5de0e4496a8017008e0124969920b04ba4bde665814919c5482e031920aa5e34b6c68d52dd867a0902967c301249d4afe03081d32512005c1c8814114a54a26030921500e934ee18f92ce94a74afc66f81d519c11aae18282e08c4f017436a86fd017a189c12742e1849201ec02e82e1251203a497892f714a6022405e86cf0d561b1497d8033008a0124025925924764ae412e8caf1a76117404e52b9a5ba4ae465952fba5e24b5603092d494a74bc49798a5300f54b261348dae94a7001432d86630bd2018412486930d1e03dc03a80150036011402492590c9a4b2c52992c925f3124422c52f78d1e120c247848d25e6369497ac1f90b154bce03080f7085201f2978c07b25df099c1348ca2a5db054467852eb82a233ba974c68f1ace46cc6b252db82a2339a944c07b25b60e4494452e78d1e1154961845b006a026a972c2130b9e093a971c7cb0df54b8607380e319054b269648d3ea5bf09741338c8ca5bb0ac41568d32a5b70e4403092d325ab03dc03a52d38092097468b52d182b63222944c267191502063478c9d2366326a03dc249000a1a4403d806303ea0e441c680cb01b20be46a3814114b233fc68c86950d1e00b40828459199a072c6a981a50c0227042a292d480f7001404086b319ca01ec0eb92d081031a440408085010e33fc6a381f125111ace06e80e7191e0184969407b800a339402d824925b20b8405e86d30d661d2c03d92d18722346203dc05b25b205440a48155191e33346aa8061008e01ec2158431231635446a780c3018e35641d092d10b8e0fda96cc68f0912123496bcd532366354296ac58b1aad1c6e02d80bd0e3604fa969c0e701c6323c9198cb0a5a31a3c27c85010b1e355a967c33323d20d9a966c7d50e5d4b2e2e485cf1b4d4b2615482ab2476359a963c0e701c648e464152c581ae0e32961c68f012246cc22a846f19754b0607480e719154afe0eb81db19f54af6347858b1b0d4aee27e8c22a5730aac65752b7967e2cf43108b36a56b354c2e78da2a5671f4436352b1a47232c2957c68f19fe34342e791b31a1548fe32c923f0f294ab634d8c5ca55703c4954c04f01554a9e3e88708a35b10a403b4a55893e46b2529ca5314ae187c52a52a583aa069c05e809b25471b3c3e786c4a543022c02280aaa53f1a445c6861f17114a76031807725371a540228047039d48e62489238a53312242468da28d7b1d4405e86bd0db14a5e35992958da602f2949c0bd07e61b4c948c7cb0e954a3e02e805f1aa14a3610682a6a473022c3479238a5170e9428083f6a35b1a3c8d65289a3fa0be401582a6a50f493468e52858d1e122424692279af246cc6bb4a59811a489a52aca5514b2188c52e5283a3663692920c69124814a06079922086130c2405e46af80ea011c0248cca800b092400286af05fa1a44920839ca4ff1a3c8bf527d89f2161293dc04700e9496e0488a438922036a357d25924760bf403286950d221a3c1c89215071a094c06480d703a607e40f88019005e083410a81cd08b2496c3578d1d1a0632d469a8d5d1afa35e40d38545055e252a357c05b24f6290c35782ab055a32ba521c05b148634fa93dc695039a1a3c6598d331a02346c6b38d6b0562069c2a2894aa4b707d4064923b24b6339a002c2fd00ca4834002527983d60e7238dc6db0f961b4a35dc6630cb6124c2ef43098dae0c2435d871aa4ef01d46445275a4ea34440f18cdea4eb076c0ef8cf4a4e718046785271810a021c680526f8c4627b2936c08b03824872935c04524cf019403a4005800a495e17e922580ca094a002c69305fa022c91e82d104921a3c00c802b005e491c93480c301ae074c0fc81eb015e02ac22c845b034600140fa9256800b00ac923820d00321a4c17e923d05a2019404382e724ce016c0028a431a0635f46bc8103091e1514300844b244a05fa375c7bb0dd5290e13982ab0d5e01d464e46af85ce)) (q (ReplayFast.packedGroup 6 0xd6c37b8395192a052c98d46f78dee321c674828119ed1bde349814b069a320c6498c8f04a60bdc648857785a60ab44ff437f85c204ec1bd82030d2a19941bf8c1909e214ec2bb86f7027a07a466f437f82760b84101837b06fe047c1af8ad68def04ec170872f028e15dc09e8cde86ff199c1a08d0506ae2b5a1bec6f706fa1a3c5918b3f040604ec170872f06fe331c52c81e723fa3314015815719a62cac1ca857319a2336c133858b199a0364129437f82760b841be872f0296058498d83950d661a3c5918b3f14b2079c8fe8ce90056099c6728b2b04a615cc06c858b19e90df653f813b05c22cfc1bf837d0d1e2c8c43a82031912321452c81e723fa493464380ff19062cac0a68573192a32841ca858b0b0a324c24184f901c61c6a53fc20305c204ec0798a6f8e5e1a54333866500ea01240259205068613d45988a6f161208bc08f8cca8def21dc101813b05c21cbc1bb86950d1e1a441cd8cfb19922964670814b191603d403a8017008a08160e8819e840704ec170872f0d1e1a44101808d14b24c24083819f23fa068c0da80d501ae074c0f986af040a1bdc0a880711a564c94397865b0cca0dec09e834d18822eec68c852707f2096237bc37707361a4c64186f7069a323c1b3923d191a324416a82af13fd1bde9938ca0840b24d4499865b0cca32a46708cf5190e020c070805900e208142bb85270dee0dec3508af119f20fe431e46f7884e2eea2bbcb1706f63102102c68f040a2cfc2bc8b22840b1a3c1bc837b18ba15c42bb86f7040924d649a8ce102ce321a49ac15902aa322a499ccf31a52054464f48738cb619942908ce51a32355c6aa84fd0b2230b2397c93506f621ca101c13b06ee080c66f872f19120184023807501ea03cc1cd472f82ae05446828cfb072a1ace68182811a251abe06180cf24f5080e09d837700c604140a0814501aa035c0e981e903ee0e6c68882030d463452101ccfb09f2018c34a82ed0d42123c49b893318e216440ff82031a1e276c05e8517039a1b4c685804d24721f2c9248d0d0e9632241d2807107e11a8e324863886cf0bc490642e18d2246243538b7e82771a441708ae706ce0d6c09d931f1a0e360c3578cd502921a8c1ca8d208d5f1a3c3488b772312041c8fe81f31b2615cc5bf46a38d2229fc3498d7307364ce40f3924d1a720b5c1158a0c82770b84348836714fe2b9c1ad889711321a8c35781f1071a0bf4179813b15a249446b8825d1a6d04ee34882e115ce0d9c1ad8a7f1132225c351813b0d5f1a4434a8d05198e0e440e5811b13111a8e34992ff1a0a0e3c68186a319fa08ac12e86b319fe0b4417e923c8d474bfc1c78d03242a483c0298cff04ce49da1b3c69105c22b9c3338367067e0d043518ad11a0d1a8e348889711324cba1b3c69105c2225c44c93310cce0d0c99b866706861a441708ae7112e226409d928885c31a5434786910d4621cc43b8367242a1abc1c8838f0e5e296497f81f1248e0e340ce8017060207440498075263a4b5464581d702920b846eb472f871e1cbc17e8301257e01ea397c68f16462cfc348838d03f24c8c68846af86ce1a8c43986670d5e29bc19f8341265a014c97f920f260a33fc681826b236a3222357c3670d461a441ae8d0503e24c9c1c680d925790d9e3518d0706ce4c341ae8d8286cf4c7c351836714de2af419e933486cf0d5435186630d260c7c1b3872f0faa1c741998229045e16f459846a38d461abc568835b1b052b463488ad1072607ac1c682fd26524c14681532983d60e4c33392ff248e49341a0802b002e4964120525186b6352a568d217073a494417981f103ea341466f834b241a33fa357c69115a2485c1c786af071a032c17e830100f64afc97f813aa57f340c1338c89257e0b82357cad1242e48541c886a3045207c40fa8cfb19be05240a886af19112b4656886a3263e341c99c8d73072a3484994808d0d1e1a440d0932b03394ca611480cf01864ca40a886af192d4cae34a802b002e041c9958240a673023434786930d220c141cd81e703420674926802b003e005c104824100ea0b4c64b82a704ce0bdc6a64ad18d460cf45689336a6570b1c0e84ad18d460cf490b8ad1011a04ea03dc07b1a912b4619e92888d47199c351833f06862af497f838f19fa340c13a8d12957b199c1a1868f0d22341c69c808d020e067c8fe8127019e030c03a8c9704f63652351c35b0d451f5e3538ac68eff1f4c3bf46a3a65619dc19086a306ce1cbc39887d50f9a1c743968333069e098c12e865b0d1236541c78d7e8d474cac33b83210cc6196c1b387310e6e1f343a1872d0fae0d3c125824d157a2b44351861b0bc12af63478abd0ae62b1a99bd31f266b3354994d3290296012464b413b94b21a54347869107220e3c0f89247242a06741c6801703a20c0403a8093263a04ec96a82e119254c76670931d2667056c64352899a0e331c1c88cfb02b632240249288a66304649978d070722485498e8cfb02a249ec644532f8d1e1a4408392ff033e47f498f81b5024e030c690807502a2325a996c66726594cae190835b26554cb66c18d0525fe0d02995c6670d220d9c39787d50e3a4cac6c18d0503e24bfc1c6834105fa0bcc56b8d4b1ae20974199532b8cc61a4c1af8ad7066608a411785bd18f54ca60a4814b1a42463464b53278d1e) (q (ReplayFast.packedGroup 6 0x2bac2b98ae0a553054468c81ed1aae4b5c06a92411a9a10fc67f808503a6035c06480590d224cb46ad86390c7e4aa46a382a305520c4c6a480e705be0c22954c0d502a234649208d4d05ca035c9968d5b0c7218fc0f68d5725ae081c9548d49072a055c6a552a9887e33fc04281d30186032402c80e706120aa415682ab19624aa4698532d82a234640f68d5701aa04e49208d4d0cb610fc67f868f0d221994350932d1a8e0d8c5758b790a8a354c09e91b30a4e2dc2996c1511a3207b46ab80d524823534350843f19fe035c064868f0d220a9c017821708b234c46a98545164a0d246a5839504e63522995c267265309bc6bf519b80a6466a991c36307014c5606a80c90d2208341099314a51300d494452d18b8a18f2944c1a7013133266b78cc71a891cbe31e8d80887f079c21f92892646079c0f880d701aa334c9948cc90e5e123c90d86390c920e6a664c087010602246598875a472359a397c72f2512079c66992d08e5f4a240f381f114b2074c06480590d1e1a4443a81570e5e054468f8d21265a33241728035020e02f40cf86cf03461f3c362809905520abc9958d1690eb079c03480e52582037c43a8d1ca65f0b9416d8d72a65b32b49848cc890eb05cc09d81e701ae03540728cad247221d4693532b842a26ac96e532983e64a240f39316a64f035c06a8485091236946db85db8bb618f2992c6011b594c8e0a88d18a5af1a3c96b531d85da35ba43ac60110e94c6e6b083491abd4b460a88d1aa57f05446974d4384e60a046a1528994b233dc944828119d14af620783f2a547171412a528994b210fc67280cf06ce338c13d8cf6887f05cc09d81e703e607c452c81d301ae035406480590d1e1a4494492d119c233b467a80e505d24a8c98d92bd257e02f465486cf0da21b4c01a87cf0fa21f2c36286ad0df609846718cc719ce084c21f824f033e17140d1863d013233e414786a115d54c6e0f881e707354c5e0a88d2aa61b123c90d53079a4e46cc69252d184de4b42982cd1b198e345a97bc0e51a594b460f381511a594a2694492d0a5ab09bc6ca52d183ce07c41cd8a5903e633d495181f119da0ba40f38ce101ca05cc09d81d301ae035406480590d1e1a4495e80bd0d9e1f3c36292bf195200d43978cc5020e067c0d1809b0132116c1548455261e33c467386010d4633e221fca5903ce338406b80c90d1e00b407f810708b200446628cf1087e06ac04d52bf94b2079c670930902b6331295ec0870106339c15e8ca8a5471a3c243848b19e246cc677528983ce07c41a6927782a23482928c69105e64c0291ec6d705261c3e3c5870ea40f1a4469a8d5d011e481a907d20f1a29331e10b8cc6a443018c0fb85130285483e1b18d6ea41b11646bc5205842e0b4a8c4c2ef1a8d1d463a08750857b022c34882bd054535c695180bc9a531b4405e4cf39aba0d8c6b94cd3811e0b82665c3c922e9331e348808f05760a92397c14b0e5d24ce49a8932966304149054af186c605f2568c36305252af626285710a912a962b88c6694ff01941b34a6f810e0a4a35dc62f0d7527fe8fe810703a126ae04686950d1e1a4400b8053009e067c0d081e703a1259e349869105ae0b5449bc2ef054d0b8634882e090eb1a8c697419d811a1a3c348819d0d2a47f408381d10126296496a8cc50e5f056c67046cd80c2011c8ff46b980c24c5a1bec70f0f161b321bcc08b01de0b1c95442e1843a0bdc153420384062a9408e89668407046c08f89aa82771a54333813b06ee0b84397820306fa07f41cd8379198e072c35c837b13b64bec077811b02b62b5c644922106851ae609d837706fa07f41cd837904061a540e5897925f603bc66382e114de4b421bcc13b06ee0df40fe839b04060b8434a868f0d2202341bc86b910ea07cc0ce81d1012603bc49b8a6f25aa321249bc13b05c2080c1be81490d7121d609d82e104060df435c8379264e052466d46b986f22cfc3478b2314b21ae40f9932319e91ae652c89fe8aef1c3c008878b0d710dfe67a86a119f10de652c808d06ee07f41cd872f0d1e199c1bc837b126e0dfc53f80d501ae07cc67a887519ca096491e836704a61714673834319c600bc1068ad70456116452d829519e20c4c38484870c721f442bb8cf890eb29641bf8a7f018633141bd808d06ee07f41cd86950d1e1a4455e819f03a21ee452c804f0e5e21d255ec0c314b233140468017030a1ee44ed81ab19520b1c0554a7f94b20dfc4ffccc5011a0ddc0fe839b0e5e1a543478691033a47f40e8801701de21d603a93328f73338c1318cf68e0b0bc4129437f94b20d34983837b06ee07f41cd839906aa1cbc333836706862b5c1bf89ff04564bda1bfc72f06ce0d341bd8321060a0c4c640837f18f608bc2fc8333050a1bde391862d8f7e1c121bfc6630d2616f21bec20302760b8439783770d2a1a3c333869106fa0de41bd8c5d127224dc1bf839b19f62964670834d1a320bc412c923d06ce094c2e28d1b0686345c015802f041a2b5c115819f0342296c14a81d101ae0c4c054870908b218e45f487d11a4e34bc21c85778f7218b21bfc20302760b84397869306fe331c52c81e723fa4934662802b194e0d241a68cd3199a0e5412982f719a215dc667437f85c204ec1bd89390e5e1a3c348837f14b2079c8fe924d033a00ac00b820900ea) (ReplayFast.packedGroup 6 0x1ac9ae80d701aa176c975d2eb1a494db6035872f26ba4c9c6699367087e49c40e980590d1e07d49b4836305ca02f49b786d10fa21b9c384873b02fa002c14c936d1b4a36dc8d99324a6db10fc0358cd324e2074c02c80bd0daa1eec39e935d26d94c9e06b80d50d1e1a8c9868da5264e4d0a9b7c1a300d6334c9ae936703ea4da41728363087e49c40e980590d1e02f436886d50fa21eec384873d0e764dbc6d28db71a5646cc0d281a71b5a336c65f8601243a0aa414b536fa6d20b941b1936d8a8a48649b5c6a1070548663479218a6d31a3c6c68d93236615146c75367a5d215146b553658c02363a9b1c15119d94d866b082e71b2d347e12482e725e1294e68f815114a50dfe938868f0d224d845bc818302060dfa9b0d20f06c6339c6b586a10a0215fa9afc45b08a9338e6738ca919c64874999c21126654d7639d806b07da035406786630cb6177c12c535b8cca15bc32d83ed0a4e1a3c3488b7916e215142808cf0a6b301ac669843f26af04ec93c8d14a6ab32f46618545089b180422652db80d6334c96d53538d1e1a842a289c2a63b0b9498e52a38da61f2c3a5839f005e016420792a307e51cee39d872ea5b707dc96d535188b2359a9a7c3951b054d360fa8d1f9a3e055c670534ba672364c0f58d2a99d705449a04a5382ca33aa397ca530e5e35cc0f581f51a3a0544674472f80d6334c5298d5d087e340c06b80d501921a54347869106c61cbc9428d810c72176c6bf8d77082a122c2428d7d1af207b422a92391a3a12ac0e68cb5034e25fa397c06b19a6294c6ae843f1a060d8c06b80d50d1e1a443978d77236635e42ed8d812693180434e8b90a41b0b941b1800d001e060c22282988e5f10fc0358cd324e2294c6ae82e503a6016405e86d30f961d2c06b80c90d1e35fc20a872f07e60e7c1d2920c8e5f035c06a85c50b8e1cba129c02f04a54d1e28086a116e14d1635e83f49a6f12243478d37091e12340f69282a68746cc6d65299a53236a42428db0a683364c0fb8ceca67f1b3c05e52d1a472363a92fc2811ad9350e99782df1ac1294e035925f1a8501ae968806b14a63522035c0d701aa1a8c035533581ce192468e52f783fe15f2968c06b04ce09bc39d8d7ea5531a3c243848b1b1e189e8d98d8c80d7189c0fa806b2437486c17582ed1a99486e6ad82e91b2d01ae97b862703d207d495480d501921a440358d5b1a5e365c6db921b1ade0a9c10b82611a89486e21f8d15010a074c02c921b017a1b443e887090dce035c06180c90d1e0d8c10982930552487c0be8181000215146d8845508b64a9495ed239198501ae97b862703ea4aa421f868f00d6355c6c98d1125a235ac1b192bd09121234941d2831b594af69688d6b042610fc688808503a6035c06480590d1e02f436886d30fa21f2c384874b053218046d691b308b236941cf83a90b9e4af46ce52d181aa032434882a7042e09846a0406b8c4e07a40fa806b07354a262a28d7880d7123c97b843f03a6035c06480590d1e01ac09d8cff251249c46809279017a18048d984590da64abc685839f07521f2c684874b25794a2621f8caf998e098467e406b891e4bdc31381e903ea074c06a80cf019201643488085017a1b4c36a87cb0f761d2c3c4806b25a232bc6908d271a361a842a282a70afe00ac27c8144995f123c97b81d300b2021405e86d30f961d2c03592d10daa1eec3c486cf0f9e1b1431381f501aa03243488caf267e1a8499a85451ace0a8c15e82a9251232f299fc08501aa03243488d6105460af41549289196d4cd631381e903a6035c06786630cb615fc2be84f90b224cd46b28d69084e4cf62f08404a66b10fc06a86950d1e0af40e681ff138532be24792f703a6016404280bd0da61f2c3a5806b25a21b543dd87890c4e07d4331865b07da17a46578d4d1aa61a842a285930af932be24781d300b2021405e86cf0f9e1b1406a80c90d22173c99682a3057a331c1548261251232ba996c68f1ac2359c350854518b14b4606b80d5019201643478691086e1164017839f07520a9c6b18d47260e4ba2035c48f25ee074c02c8085017a1b543dd873d0da61f2c3a586cf0f9e1b1431381e903ea035c064868f25a246cc22a845908b60e7c1d49239265a32e40358cbb034e4b9a65cc0851a9e32c401d81a7013501ae04280590b9e0fcc035840f254a32e2996c0591a32349469193078b9e4af2968c1d30d1e4c1c9688d8ea60f1a841b1838299ef1a3c3488cf71a414c163008b76a5ef189c0f481f5255210fc06a868f0d22039407380df19f634846958d2f1a3a32b415e92391a3633de69383630c0215145bb46278c4e33da96ac0e70c9233a2968c545255b180495652a98c4e07dc67bcce504de33da696c3050735189e0a892a90c4e34b2903c20706f134de3478489091a4c1a39dc0d701aa1a8a313c43f04de344c137826104ce0d3417481d301ae035402c8691010a34dc68e92f7260a084c1b18aeb07021cec39e87cb0f761bec313824f25a234ba69bc26104ce09ac1a681ed266a035496a8363240e0e546af8cc71a6d4b563478691265a2b7a696d2a91a5a4b5299dc6011ac134b606a815125524904696533983da07e469047d38b9236523e1c7d30f86196299bcd93248234aa99ac26f1b694cce15482929a5b09bc69653319a2207b467d532d8d22)))) (q (q (ReplayFast.packedGroup 6 0x1ac02180e7016e10e41c2829703da07ac0f48cd3019e1a3c6b08d6519ce35ac6b786a10892309c27e8d69084e2ea41ff83a71ac6106c6b6444981aa035c035804301ce02dc21c8cd31ade0a5c0f58d6103da35ac35081e91aca0e14347865b0cca1484213806f175110e631c85db0c9235da1c2c04301be035c05b92c3052e07b40f581e901ce01ac66980d50cb61a44332936926ce1c2c1b1838504a610e46d686a1089214846d584fd16e1112605b829703da035406b806b0086039c06f838504a607ac9b492c3087236b43508cbd1b46334c9b3836301861a442138b4f096a11e46cd841b1b5d10e605b829703da035406b806b0086039c06f838504a6334c9b381eb26d20d8c0f4870b0a8a18046d2843902b236ca21cc04303da037c65f80d701861a442138b4d096a11e46ce841b1b690e1621c8638816f0a5c0f681eb03d2010c06f806b19a61a3c32d86910cca0fb42938449016e294c5ac836316ee2d9c5bc8ca90c021a841c2873b19e932a66db850119f12d66332865b07da149c3478d9319da365c65b850124724d946114a538cca196c1f685270d1e35846738d6b1ade14043508c26816f1124332829703da196c0f483ed0a4e07ac02180df01ce01ac66985770e161cbc1b1873b070a151405b8d7c8e774af439d8875a47232fa39dc691268d0e166d88dad0d424d6a05bc06b19a6010c06f829703da15dc0f5872f06c607a43858103089202dc21f9271074a15146db8cbf0c020e149038d408e5f364c65b854525a11c2e5789239195115de6b58cb30a8a21d2224c665052e07b432d81e907da149c0f5804301ce01ac66980d701aa1a3c348863925aa11243248cf31afa14045b344498086039c06b80d50c720a5c0f680df0873192465a8d7d24724a221b3c6491ab90a5e02180e701ca347414b838f26990a5e02180e501be32b491c8d2700d6334c68d82971a5e180434786911a420d9c1b183a316ee348c21e847916b10d9e02180e501be32b491c8d2700d6334c68d82971a5e18040738d1d016e10fc93880cf1a4233dc1b18d2b03ee3384081838506ce345a1c2c059007208442bb8298852f010c07280d701aa4cd431c404380d610fc06b80d50d1e4d740218d0b2366176c9ac4043a6ba1cbc21f806b19a649c40e980d701aa0164021843903d207ac0f68297264e02f436886d50fa21eec37387090eb21cf438585db0d1e1c2c8d98385089249cc081818306c6364c9568d8e889333e42248d96870b35846738d6b1ade1a841c2839526351c2e6778d651b1a11260818363030510e6021935d087e01ac669927103a6035c06a80590d1e1a4439d81f903ee0a5c5298cbb089246cc21c8ceb0dce1f44368870b017933ae0bf818102060d8c6764cbb94a61cec0fb81f900864d7406b868f0d22347c65d8ceb23661c2e385931106c62de45bb8625257d33ae6929299034e4b0a65dcd1f14a6035406b806b26ba1cec0fc829703ee010c397843f19a649c40e980c300b21a3c05e86d10fa21b9c384875919d632ec8d992730206060c1b19276a4e733b4678921da41a113265dcd8d06c632ea68fc4390e75294e06a80d700d61cec2ed84488e774d740358cd301ae035439d8a53052e07d468f4a538e7601ac397935d264e010c21f8cd324e2074c02c80bd243a0e3c0fa8a52a43b1b543dd87890da21f443ac87090dce49c40e980d701861a3c90e818102fe003490f83631b1a365c8d9844d1b1d487e36a87bb0f121b443e887591ac235949748d1b1ad635bc22386a108b615f42c88d69084e12d290ec1d30186032434781a30db233ac90e8d8d1a4246cc0d281a71b1e335465b8601009a112c22d80aca43b1a3c348836319762de45bb91b31a6f1a849924ceb9a5e365c90f83630552060c00582928db3358468d8d6b1ade1a8497b40bb8db202f2021d35d0e5e10fc0358cd324e2074c06b80d5019e032402c868f008607ac0f69369052e4d9c99380bd0daa1eec39e873b017646cc129836319ae4dac6d64cd786c61a449a44af199ea151467842539b6e151490c40bb8d1e36942a28da304a61162021d35d00d6035c06a868f262e07e40fb8297008611248d985db0e16054405d470b99f21224678444983ee4baa14bc29705ca0b9c6c685db1b2d0a5e6698d611aca176c98e404380864c5c0fb81f926ba10fc0358cd324e2074c06b80d500b21a3c05e86d10fa21b9c38482972366176c21c844902fa002c081829924e633e2224d317087207e42b7836319d6348221cc06b19a64b6c68d429799de35946c6810315e1010e98b81f708924dbc02180bb9a6e34ba021c06b19a64d7466b872f087e49c406b80c300b2069c021848925864bb2021c1a7017605d40bb86912432487c661844308720aa41638b59052e3514021870b19c71f2c3584cd7a5d212246b74449a62e07dc0fc806b19a64dbc2248cc5a63a4d82224d31703ee4dbc0bb81a326ba1cbc21f806b19a649c40e980c30192016434780bd0da21f4437387090eb24bc465d91b3198a34bc99c8d27241a1804224829708b6025c15480b1195933160bb81a303ee1cbc21f806b19a649c40d281a702a23314654837919c532ee0d18d25034a069c66b8cbb06f248749998d3ca5e301ac66992f0a62f4db49b8931719e94dc69b6868f0a8a4bac8d992ed1a4d4bae9ae92eaa6df) (q (ReplayFast.packedGroup 6 0x24434785768e8b05ec32d868f089246cc33185e90072010c34883630e8a1a845c68b910c3a2e4c2488a528e8b290c358c68f0122010c2bbc49101fa1ac422c403b8d222e3412683868073010c34880390076334c6b082fd071900ee01c803b0aee0be41778d4d04ce35ca2bbc03b0892024434786911a450f1630f8621253e05dc4e9409f8492365a01dc0391ac200ec01c8d6105e632b201dc043249d00e6224809102f64c340ef808500b21a3c349803901b20b6422a845908b600bc00d839f0752027c66982f126ce358c6ae803b081e039c2bb80bd01261b3c16987cf0d8a1d1404e83c5257216ac122409f88920244347803901b2116401782d901a21a4444e82ef054a027c36bd23919c1027e154817b0cb61a3c22491b301221164016930d03be010c348866514861a8491c809f170615c45b881410a4d027e0428059017a1b3c3e786c501221a3c22a845b02ee027c9738cb1196a173c36b4a439ab6099c6c0489d82f635bc44e80df0aed00e6224809102f64c340ef808500b21a3c521803900ca334c9b3931d017a45e42488d6325461162521c09100861a4406e80df0aee0a9c0108a42807305ec1bb921b0d1e1124048930d03be021402c8691017a1b3c3e786c500722274691c2a7005e4be25acc03501392276350817b261a02140ef83772436016405e86cf0f9e1b1432d868f089246cc33185e901221a449b38d470b9e2e340bb8577092200d49af809a80730244042868f0d2235bc15182a7055200bc10b84571a8a116c2378039013a330a224c545089222746c782fd05e62d6244ec17b0a8a36c444e8d6708920b6498681df010a016468e806d01793476350836303be1b541c1c7bb0e7a0e0a68bc4f9028d22760bd930d010a077c22482d900b215141778d7901ce032c1708d531b620be46c786a10dae17246d746d7817a1b5c3c587bd0c8618aa224c17b0a8a36c402186911a2e34746918d670d220d8c350889f113a036c07e84489a3b05ec2a28db11a2e359c173930d03be021402c80c71a3a02f407280e701be349c6bc8cbd0726363c1b186a11a4a0e546c28319058e09dc69f4d258926368c34886bb1b5e171c5c64d1d82f6151468b8d6700861a4468e8d23871a363a68ec6d50f761cf468e4d1f9b62198c32d86911a3d345e2a28d169a3f17a495a8b8c9a2f1a440478d169a3b36c41b181df05ce4daa68bc2e1054e354c10b82611a7d2d1e048849d0d1e1164011836786ce18e20bdc17b168e0bd417f8d7d16e7099c6ab4b47892e05ec31c86491afa0a046da470b850236520bdc70b05fe0bd416c80d9019615140ef817b010a1a3c5b991b308aa48e42348459073e338468b84ab168e34746cc841b1b4d347620a840f1b3d345e31985c519d633de6a882671aed33ae02c848b252e32ea670c0e701be32d265dc0590e960fcc2078d4f04ce35d2656cd5d174f099c6a34b7385fe0bd45accd79169b099c6a9470b8a8a010c24b86390c921c2c529c68f14a52d1e3488b4f0ae62d22529c09108b2008c1b3473b892e18e4324870b9af20a046d743858d22023c1538021070911261bb80fb07350d9e347809106ce11521c2c6930d22023c15182a701b6085c1c2429787e20a4627c814282f705ec14b844901a20c041488d92889333d42248d9302a234ac1c881571b0d11263488363052235ac010801d054d0a5e0bb8179010a016414b844905b20bd418082fb0e5e35849548d7301be00d41568d710131112624b80430d1e18e4224809108aa116425786b18046036a224c2970a8a05ec5788d8f02a24904693443f855609c214bc5450d1e1a441b182970042007401180d101a60a9c9a8417b80861a44031817b05221c2c6c9429180861a4c34883631ad6023c17d82a3054e085c24b843e82f7018c0218691052e05ec385936882f7018c14b854502f605dc0bc80850086016434783ed0916112424b92cf0e5e363c06f80350122115422c845b073e026c36486c70f961f4435886d100220a4405e470b86020e32224c06300861a3c24b80b71ace35840488455060218e41b3c4af01b50a5e2a280430d261a441b1829726ce023c17d82a3054e085c1b38da3092610fe31c80db0c920e1607882d686cf1a4404782fb054e00bc347849d08b10a5e1b1854502ee05e4042804300b21a3c1f6848b052e03ec24b80b71ace15dc048845501be00d406d845b01360b646b8429789160fb42a2808500b21a3c24b80b71ace346c2bb809108aa039401a845b254a0b6416f83670c7102de24b86630cb6023c170806f85f601ae2f2863c8087035406b843f0086039c06f806b1a0632ac91c86a326b101ae02180df01ce01ac06b80d50d1e1a4414b81eb03da02dc9618385087211240378d931b5a36dc1b1930480df11241c2804301be035c05b92c3052e07ac34786910e162ddc5bc806f0d424d92037c3850d221a3c3858b7900de2d9c2ba8b7280df01ac1c2829703d2035406b804301ce02dc21c8da903da1a3c32d86910cca1484213806f168d1c2e22480d501ae01ac02180e7016e10e41c280df25860a5c0f681eb03d21a3c32d866506c633b46cb8d8f0c021c2c29092bb1b211c2e14b81eb01aa035c035804301ce02dc21c844906c6365c06f92c31b1e180465b8d8d070a030c3478427174e12d423c8d8b08363652224c0d501ae) (ReplayFast.packedGroup 6 0x36dc6b586b11b5a367e1d2844c9a7b07740ef8d928c4f010c34883830c4d1bee07e80da8c4f00e4021868f0df603f469e84830d464c4447f86269a7b1bec07e8039008634f46c98d85092a1a8c47f8d8d14aa4d8a69ec6fb01fa00e4021868f03be34f4351809f11fe363403391b31b1e369c06d82ef1b3d369e347808f2676241247fc09f1a9a1a3c331865b0d220fb42e785e911fa23fc62a8b7518b2036c30f82ef18ae3584186828f148134f637d8d4d010a01642488493092e363c6c6921b013e0e942e780bd0da61f2c3a583f3082a365237dc03900861a3c37d84830b16120c3478d3d261a36dc2468489268636aa69ec4830d451bee3a286fa9a6f0c4c15146fb8072010c34786910df61a8c69b8d571ab61a8407e8b791216243406d8363231134de0ee808500b21bec351921b017a1b543dd878900721a3c3488d3d07da46cc6d3921906c62ddc69b8b78a433019c0219219249f35ac911c0fd1b65486603381dd0d4600e4331865b0d42367427c921908124cf290cc0390d1e196c5d484270d0d48360d393529b4f07740428059017a1b443e887590e121b9c01c868f0d220b8490c80fd06c6084c9068447111e0604149845b012e068c15480b1198534f601c80430d1e198c32d86910bd236ac91185cf11fa31545ba8c5906c61a8430f8d6b1b4e315a351c2f50d451bee24b921b0df6124c69e46fb80721a3c331865b07da17a437d8d571ab62276350889d18b11bee0ee808500b202f436987cb0df6036406680390d1e1a4491185cf16ea31641b1837b0d4235ac946824ea44700e434786911b6e0b84903c36322f31a7c5bc4db58fa21d626d9c08f05de036a22ac09108a936ae34786630cb61a446d28da90bd21a8462c8b7918ba242c30e836318be35946d3c2ef0d22023c151831501b5368607c820a9b3f4ab46b04d9d8d4215fa69ec0390d1e1a446d28d511b521a845bc83631aca331c1308d3c9b33351c15e8cb09b2f356c2e58db89b2332dc15e8d609b0b1a3c6c2406b87da01aa6c2d17f1a4101ae331865b00d5355634881d5071a34826a7c68f171f024422c4b8b97162e443108b8e97171a4494f8b8a9a4b0d34691c60115cd33de03282f101b532ee331865b1975176e17f85da99d71a3c02184830b1500ee0ee80850075332624f84a31b5132ee17a806a99731a3c02186b6995b05646b44b938086488a5b8c0430d1e354452a849f19ca163c28881591aa9225e6bd815919d1224e0478691054e085c1398d3090eb1a3c8fc403980721d16021872f8d1e45f2170cd6f011e0b846ad8261199105d6021817488930fb424280b71acd0e1616f82e91a9105ee17d838482eb1a3c969403b82060d3438d403982f600e401d81750d62364c224872e8d631d1404281dd06c61ac23a2c0df10e91ac66db82e70d1e46cc6d2848d0122016405e86cf0f9e1b143588d7d247212441c38cbe8d631a3c8d988971b6e369424682e700b202f436987cb0e961bec3588db705ce3694246804300b2198c32d86911aae17a410985cf049e224c1fa834d09f2051c67a4175807200ec6b5809105c2355c3a28174912f1a3c8d98da5081e45e46ce474580860bbc2bb403b82f600e46db80430cc6196c3488dad0076037407280e701be34ac6be8cbf0726022c6c982bd1ad618041b188970e8a0bc406d84931b4a177c6da8b598b8e2e223a2cdb71aae1d142e48db48e8b198c32d86910bc22e2239ecd571b6e198c32d86911b4a17a436bc5cf17110af617782bc807705ec01c8dad0076364c36b872f9aae00141c783931b0e059469546d7807211260ba843d80861a441c1c2f3071900ee0bd80391b6e00ec6698cd71ad500ee0bd80391b6e122404281dd00b20bb405e86d10fa21c246ab803b1ad618041b18213053100ee01c8d5702f636dc244808503ba016417680bd007605d61338d7c8077023c36887d10d5a1b3c3e786c50072021402c869105de0af415182a7197e0aa4106803516b2026421e8175002100e60bd8043089200e401d83830dae037c39782fd0aee001236bc03902f6112401d8383013e0b9c048930d03be021402c868f017a1b3c3e786c50dae00146b987450e5d0e1e15683868daf112401d86b180860bc42bb438383be02141b186b105e21b5c35882f105ca4c3402c80bd16e21b5435083828d6301b4172930d00b202f436a87bb0e7a1ac49b58b71a61a0b9402c80bd0d9e1f3c3628d8101221a3c95e8745855a12441c3d35f16b100ee01c844902f61d1401d838701be1cbc17986d6870f05ec22480390e8a00ec04f80910d1e036422c83a9073e0b648d9930d03be021402c80bd0da61f2c3a5838705e633dc67585cf1a9201ec13e8d4a870f05ec04f805926d235349838d8a8077024434780d908b20ea41cf82d90cb646cc33185e9261a077c04280590d220d8c01d80bd01be4b0c95e86a1171a173c958403b85b2196c33185e903be1a4436a87bb0e7a00ec3508387171a0934529cd51113b171c6ac403b8daa1eec39e86d30f961d2c32d86630bd24c3402c8d5b1b52368401d840f0af20fc23a2c44900861d142bb86d68e8b00e40bd8745013e0b9c34784492366024498681df010a010c02c80bd0d9e1b4c3e787cb0d8a227467b923922f2124422a845908b6008c1cf80db197603ec2e78cb91a31227635884488aef))) (q (ReplayFast.packedGroup 6 0x1a8a05bc1e103ca33d452c8d1080f7353404f868f0cc6196c2f48d8d0b9e315201cc68f0cc6196c1f685cf0bd223f462c86a1249d001603682e100f600e405b8249000a05d413392d8816f0a4401cc07b05c200e43478691016e05ec986838706c62ddc5bc862503010e1e03d817b261a33ac6c9417b816e01ec241804302f601942ed82ff168e0e1c6c684851b1d0e1e241863900862d1c01c868f0d220d8c39d8b77111e10ec06d84af16a505ee170868f02f6112c5b98386889701ec1c3826725ad11261568a06870f0b8403d868f070e316c243817b1af90e1e03d82e1090a122c6bc8cb91af902de03d82e1016e4c341c3848d091233ac21cc68f25050e1e34781819b6e05ee8bf839a82eb4a146c040b780f60b8402180b702f64ba424381751ad505ee2458449197235aa05bc48302f501ee17080b703020e1c002807a870f0a440c0437f892e18e20c0c0b705c200e4042804300b21a3c3a2843919a6350c05e86d10fa21b9c38487590c4e0dfc1c38181013e36348d98d8f1b4e1804226844b001a003c22d817f052a068c15482ad196e03c40584181a52e350c3a280850d1e1a441b18b77111e060c0c0800b0202040c0d1829305520ab415592c3112649cc94686011b4a29546d1438786fe189c3a2808500b202dc170843919a6350c05e86d10fa21d6436787cf0d8a00e434786b1013e367c6c78091247212441c38cb68d630dfc3138745010a016405b82e10872334c6a180bd0da61f2c3a586d10fa21d6438486e70072010c347869106c62ddc5bc888f03060604006800b0202068c14982a9055a0aac3858893251a188c35883f7112f13e42c7489399ba330c6a2805311391c2e348868f00720d8c4478b79010a031c24a84910d624d5435080ab19ba014c6a2437f8c4e1d140428059016e0b8421c8cd31a8602f436a87bb0f1200e4021868f0d2635bc6b0837f252e1c2c2c78da50d4219346b6864118bd1c2e6b7803909f232b46ce8da486ff10e46698d610c4e35bc3a2808500b202dc1708d43017a1b543dd87890da21f443ac86e700ca00e40b980430d1e0e6c8bf837f0d62345c6ce46278e8a021402c80b705c210e46698d43017a1b443e887090dce189c38582ff00ca00e404280430d1e1a441b1888f0306002c14982ad092e036c07882811981189e669925e887302dc48288930c4e0b8401c8693112e356c5b884391aad224e31380b707da224c52183631209290e32d86630bd20b8401c868f0d222ddc5bc8b750c46290a44ec0f10155224e05b89050072189c32d866307da17a405b868f112e356c6a38893172622746ab489381b2224a44bc267016d189e3a280b705c2225c9978626920b099c6a64897892e02dc1708c57174d1d160ee81d51b0a34f2313c039010a01643478691017a1b443e886e70e12099c6a68363111e060c0c0800b03460a4c15482ad055632c49558d30816f0b8405b8627000a4ca46a44627816e0a4602192ce816f0b8401c808500b235cc0ee80b71b020bb405e86d10fa21b9c3848759052235dc62d862719a648746ae4627892635cc6c080390d26225c6be84398d4219343478c5d0cc6196c62f861d0bc23162148c2e11ae607740428059016e360417680bd0da21f443ac803900861a3c1488cd31aba189c8be86b085231d1448240b785c235cc0ee8497016e334c17f84391aba0a4420a8d7e816f0b8424b8d7303ba00e4042804300b21a3c3488385017a1b443e886e7016e35dc0bd889719e645e46be40b785c235cc0ee8039010a0fb405b8d5d19e60a440c181810826103c07f8101034635ec6ba8cd100aa13ac0974ce986c60d3456f4c5b8d1e489a03dc27d04ce01ec6a5489780861a3c2c7851b0a22225a62bc04302f524161f6865b0cc617a43478d731a9236046be888b8d42173c62c4291810a0164170932f017a1b4c3e5874b0da21f44373828d0072010c347869119e6222c0c180ff001a040c1f8829119d11bee3478c5f18b6188c62b46279ae64a346c042e18072010c34783050c4e019466982f105c2120c37d84391aaa027c07e80db121a18944824d55a61a00e46758da48df7120c17883ed0aee1a8c94c42e18c4e0bc402182e103ba35541c9927f1a790b8631382f100861a441c682e10c4e0bc46698065060a00e40219297087248648c486fb253d486604f80fd0aee486406d46fb8d1e1a4437d529f8d1e35bc6b086a101fa243406d5297892a125c93b9289252e4a346d2529789263632946c68f0d220d8c3508b78a513125c2498da8a4ef124c6b242e18c4e0bc40218691071a0b826d5c0bd1b6a1b42170c62705e2334c01c80850086016493b86a3198a02f436887d10eb24a246d5808500b2189c66982f124ee1a8c66280bd00ca00e4021868f0d220b8437dc363111e1bea93bc62719a6021402c9277092e331405e928d092a364a946c6d10fa21d6424b862719a6125435852778c4e0bc46698039010a010c02c8497198a02f436887d10eb249dc944cd61013e15dc6cf8d8ea4ef021402c80bd00721a3c348920705c31b543dd87890c4e334c01c865b05c21a842be85931a360e5434452199b4e363a8c4ccd30072010c347858b1b4932b66b2851b0a2232b46734da58d1e1a446d28d6b1b6e46cc1b193051b5936ae36887d10eb2189c66980430d1e162c358c039010a) (q (ReplayFast.packedGroup 6 0x5d49ab800d1ac2351c6738d6f069a0a441f6887508771a3c6b5936708731a8459242919ade198c32d8d650bd2189c34e8b3a830300143478691191e321c64b918319d10036006817526ae0a5c148800d02ea4d5c21d844b14aa0fb414b80f500d61a3c21c8d8f1a424da404f860108524a740c089c1034e32da21cca5507da4d5c938857f19ae354c693843900ba4c3468e8429017a06040708cbc8aff0d8c52a83ed01ea1a3c3488d2f04a610a494e8181130a11660d38cc28523018c148444b8cb6198c2f4829701ea018c348844b1b1e35346c6809f11fe173c300844d971205dc4e9929b00e9112e3478363089636c468f86a10b1636b2225c68f0b160b861b1869105c218045c886a10e790b8632d86630bd236a46db854505c110f66ad83471b1110ee0ba800d092a0d9e24983671b1e36b46d883630d42347a1b3c3671b2636dc1b186010e790d9e32d86630bd2151494b82e100f6180404f42e18d1e1a441b1928d1b2e2dd214bc0050d1e198c32d8691191e325c64e8ca506c618045bb918314aa17a436b8c9a8523050400b91fe833b1514002868f0d22481c64b400d801a0014648806323fe4a6c8c740399ace35bc2448d4700ba1a3c36986d50f961eec3a58789033a00e46b5419d800a32446b38d6f091234046b086a10a8a05ec2be857f0a5e463c6b4842b253905ee6b786630cb635942f48627265900366b381751ade12246a3805d000a324407a8d0100c601ac9388d1b02f6003405e80e1246632ca0c0c04501ea018c03c400d9ade12246a3805d0d1e1b4c3e5874b001a00e652a858f1aca13e41d2862707ed003636a87bb0f121b443e886e71ade12240028c9101ea351c6b08d6b0a8a1b640bf8039001a487a0bdcd6f0cc6196c93b84950926189c6b585e9265901fe025807e81cb0114924406b80d60b941718d4c80d7112c6b040438526002c10981831aa615146ab4037894632ea002c043006e49a4002809100861a3c34880e5034200b422c80d90339001601b8005008649a2002c005027605ec01b80e5033a0be4180806b049206043008b4c833b010c01b924103390396072817b887a00de002843b05220014021868f006e0b840328cd3070e0d9c0bd86b7016d05ee34791b3012200140218691052e05ec68542978d1e02440218691052e05ec002804300b21a3c6818cdf24e23454073848d017a1b4c3e5874b0922353c1cf83a91a12103c1f884f90a02163c6884297800a010c02c8a591a0649c468a80e7091a02f436987cb0e9612446a7802d073e0ea4684840f052d0d9e032849d05fe0d9a170c291006e1a3c04880430d2203940bdc1a1005a4be201bc037089a334c39d868f0d22023402181a1020e29641708037089a334c39d868f0d22023402181a1020e2964002813b19a615dc0bd86010d6115de3858cf880d735e46ae86011b0100de00280430d1e1a4424b8037089a019417f85db1a16023492a81a101b6041c035444d852203940468a5900861a3c34881a1020e15dc148932a80d71a5403540e5800a33fc00282671a0500de24b80430d2a1a3c348844d011a49540d0801f020e00dc17f80db00d703ec07881d0806f125c2268a590c4a0a44072868f0d22023402181a1020e01ac17d803705c1189600280430d1e162c05b40e580860394073928719c100de1d2848501120e143478691011a010c0d0810714b2016405e86d10fa21ab40c080370aef33940a58ccc806f1a3c348808d0086068408380ff00b2084c008803704ce3342226c291000a1aca1c3d32f1a863572148c00500861a3c34882911a0e4c7c0468386852305d40218577089a334c1788291113911362bb800500861a3c3488625089a02448d984591a1600b40d0444d82ea15dc021874505220bbc3478691011a010c0d0810714b21a8c170868f0d22023402181a1020e2964002813b0c021132351c68f0d22023402181a1020e296436746258aee1a3c021858b0cb605d433183ed0bd2486c2bb80050086016434780b70c4a10dc0488459005a0e7c1d491fd1a12345468892af081e123435083f3125a1d2c3e586d3017a037c91c8caa8c4b196c0ba866307da17a490d8577000a04ec02186652532241452c82910a4e0bbc31280870d46180495a8dad19e21a8444946a38d1e1a440468043034203fc52c8005016e33e46548d5b069a1c6c07280df0d45241632d866307da17a400280431a2a33fc688873b01fa1a842e7808f05de24ac06d42918d2a1a3c34882908e7700149ab4577800a04ec02180d90e76334c482928924ee18042bb84931b45241606c80d302ea334c44e868f0d22033402181a100560954331865b07da177a47ec0870e352276002813b008634542bb92788e77036402185770e75224e2808c3c8e7705d406c80cd00861a3c348874514b206840158107054e1cea312c65b0cc60fb42f48d6b0c4e18923a2c0050276345467f8caf24f11cee002813b089a1b3c30082e08e17180467346cf99f21ac60a58cdc85c30b8467846a39a5e493466146279ade173c6a346259ade351c67386a1069a2cea226c17b19cd112e1748d4688774c7c683868f0d22023402183878342041c0a58cd48523023492a81a1003e041c14880da85c3052c66c429181de03e40e8418194b2339c3478691011a010c0d0810702f7052c6674175892e) (ReplayFast.packedGroup 6 0x1a3c8bf8005033a32820fdc363001a0e140ee80850d1e1a4c34882d3089207ec15680e3140e202450685450886355c05e821324791126002868f0d22460c2248c8280ef0d8c07d868f22fe001434986910cca324c6be80610a8a223c04e82d11a6a281c1578cb5008a02bc9368077085e465c8fa8cd11aea35ec26b8b5c88b3001464880fb04164a6c8c6444d885e120221dc6d5017910e6022918c82030aa4950926d0346336c080817c85c30114030924883f71a4c169868f0d2232d465f8545140e05ee95c809d80924632008c39b001b001432d86910cca003406480d503a600446838d0d191233fc044805d05d205d49ab8d15198e0af415182a7091233f465582a9003200fc04e803701c24cc467d856f0d4207a48cb8cdf1a1e14841a684fd163502760028c8908ba10bc6844011801a035406480050cc6196c3488011013a325c0ba81fb02f635820fdc09d02ea4c4404f921b001a353498a8d8f000a325c00883ed03a6030c067860105c207ec99c842924ca01740028c97010a32dc07080bd0da21f443848079052a01241578d3883f733b434781fb26d22c8c1a5934e85c3030c0f481f70aed094e02491b482f70a9c01782e0813b0274008800525e6327204ec1752436004400680d501921a54331865b0d22094c04e81ed02f6331c15e82a7039a00bc1708085000a1a3c6478c87194a322c6468c8300ba0d34244803f034e03844bc92a5088225ca0bdc00d013a07b412981750022030c067817b085249940bd86950d22073421c8363087618044c4843d8d5e4bea21dc6911ab634bc6618cf9069a069c4b644399ade351c6598ce71a360d340d3869d12f9027632d825302ea00441f6800d01aa0324331869103f60274153802f05220b862f0917a852300143478c8f190e32948c18ca1069a10e204ec29106c610f404e42919ade351c673834d0875094e0ba801107da003406180d501921a440f481f700d610a494e825300320114153807a84a7030c067807880f71a3c348807b06c6094c6d2928d130a116469742538d2215141298d2b197e18040d38988813b1a3c3488ae715be1804129407b9ade32cc68d920d1ad501ae0028695194a460c6508c8b251a324415e81cd241a320a008c085001a074c06b928f19764a6490d806b1b1e353404f8d8d262a0e942e7809d19da040c03d86011ac236446638d39007e004435687d10da21d2405e928b01c24d2a03dc65b1a9a035c65d809f1b1a173c0028c970cc617a434a869100f62e242a281771b26274c0f686af039502766a680d71976027c6c685cf0cb6198c2f486950d1e04e40f493411a42151403d86011ac2364415e81a7039a26fa035c65b001a035c65d86630bd20354064869100d6354c6d892b50afe035c65d8db1256a196c33185e90d2a1a3c0f481f71b5a1a8468f8c5906c605dc6b389d7057a0732035c00d01ae32ec32d86630bd24a3c04280d501921a54348806b05c207b42c78291051a331c15e82a3054e0734154820d089a18946a88ce51a32366469883a50206069c01f80e10022027404c4625869a1ee2226c44d14a64b2c226c68f0d222b94590817712ed0a4632d86630bd21a44148844d1aa2351c6ac83630c022d622c7c65b0cc617a434a868f0d22356c67c8da9069a36e42e58ae51642483c0bb82bd039a25da170c00d01ae32ec06180d5019e032434882e1016e05e401d82a68aff33c41a68ae5166e2cec1b1861f1ace34dc59c444d869a189c1b18ce685231a4414883631a4505ee0028c9106c615fa035c00d01ae32ec06a80c90d2207dc05b82e100d605e60bd8d6a801b0034002844d192d0036348800d011e0bbc15380210b1e05e2225c44b256e188c30e8b408b1f03f424980da889b0034047869105de01ae03582a688971a3c5908b3708822be20bcc691001a023c17782a7004205e4222c0fd06cf125406d417982ea1a44006808f05de0a9c05b806b81ea01aa05bc65b0cc617a4002868f191e329464d91831116328204ecce30d9101ae010803b803201d201bcd7101390036331865b0d22003401b935703ba076c69e8d8f1a9a358404f8ced14aa18042f48d8d00f6173c0bc8b88806f00ec68381e1016e00dc66f403b83ba076c69e8ced006f295401b400d80d649c4002868f001a05d49ab844b089a00ec64b8d8f1a9a027c67680f50c0211141a58d83072a0d9c2c58577800a325c1f680670d1e4da42148079008e011494d92fb13810d9e24f8366888b040c109805d07da1a3c5919369093e163c27c813f0dba1eec37e87d3049d00ee035868f0d220d8c01d8d5319e236c402e821302060d345758ae70d42188c6d6824f093e163c37f84f90f161b7c09f403b80d60fb41b1857f01ea00ec312834d19ae33e221ec0951b4a4a341ca843c812b1514578834d1aad00ee1b1868f0d22214442a8adf15ce110c2a285770c0211140818d5b1b6e3324109858f09f200ec09f86dd0db61eec3e586b50e1a1ba4008829302fa00cc04a82a9034602ac661444d889605d49ab865b000a198c34885e90d46325c6c78d4d1b1a027c03080f50b9e1804226807a8d47196c0ba86630bd2112c9ab800d0d220d8c3518d5319e236c495a834d15c91a8e225817526ae1cbc17046278d220d346778cf90aee1b5a312ccd71ab515fe0028691191e321c6928ca48897))))) (q (q (q (ReplayFast.packedGroup 6 0x2964002868f1926321c9708c83190a0b7c02d81e1007a01d404c86c70fa21b4405e848722fe328203ac00505520ab49878c9080d70e6c008c01100ca00340b9813b0e0a006401591fd018601d40088cd3000a3274021cc9102ea1804652403f830235aa01dc02d07d100e6348893680230034008868f0d2202340f381a1002e007c92a81b501f229641ca8075000a321c642814d192900460068011000a00e464b4011801a004401cc0f500c2023434a868f0d2201d49198017008e0812019c05b00ba3392008c1730276296404680050d1e1a446478c9d1916321c02e82e9011207641a68175194a12243008c91261e331c15e82ef054e0aa46468c830056038401f803723fa11040f98b250d423282006c00d19a600e468693570022342c02f848500760e6c6818d07000a32240798cd31a020b949388065013a01d467e80170066011402582ab013e32ac6848cdf01c611740f08036807700e40068cd302ea4d5a01cc043001a00e401d8d73000a325c0798cd31ac2363c03286950d26027403a8d3905a2011c022929b00960aac66a8cb700ee362a01dc0050076325a021c039008603cc006806500fa01d400c806b00ca198c32d82570d0e10ac2ef409f80ca01ee0f4814080d7010c0068065007203cc03a801922d1010e03d836300d600e40068cd30086003405b8019013d010e002868f194a45fc021409f99a6027c076808b000a324c032868f0d261a4417f80b7042a323416882ab0156281c1039195230502de17f9224813f0014649868f0d260b4c8bf844880f701ac006806519a600e40028c9101e6359c6ae86950d26027403a82d1008e011494d804b199e32cc95c8d6300ef12040d4845d128901ae01c800d02ea01ac03d803b80ca01dc01d407b800a327466b8ca480d700e407c800d19a601940028c91246600346698cb3000a32446b380390d2a199c34983951abe01ac699833f0076011c94d804b199e358c24081a9066211744ad407780321c12035c065250100ee07c926680730e6c0068cd300ca0014331865b0d260bc401c81750076325c6c78d61013e18040358d8d0bbe365412a85c7003208542178d390b7a362c2d68c74807705d401c800d05e2334c03280050cc6196c3498691007632746b38db106c601ac6d185df1b5e09542e38019042a10bc69f85bd1b3616b45c2403b82ea00e400682f100ca1a3c331865b0cca00ec07a806b0bbe095400c802700f21114219807680d7125407a86950d2610a403c80450096120425a403b99a600146528cd7192100e60068cd324e20194002868f1a7a00e464b8d8f1ac234846c980f5090e15140ba809f198a180448085771b1a367c3ac87d10da202f40709233196d00e601d8dad02ea36c4350800d19a6359c6938005193a1a54349803904a632f40e682d51a7e069c1578952807700340ba806b01ea0bc466980650d2a198c32d8039039a01ec1f685df0076095201cc0f524d5004625085da801b004401c800d19fe340c0028c89013a097467e4039801a00e40088d4d1ae6001464b809d04ba34e204ac2fb0c7901de2c281f70a4500e6347801122fe00e2021c0051922460c9468ca0807300440068005007232746a98d79013a097469f4039801a004404a80050d1e00e403b80b7191e355c03085450d4224240728042816f01dc02e80430872001405b918319421a8414881e90d1e019c04780050d2a199c34886650282051c01581050a2e0a9464284f10582300c1a1811f1581010e2448043011e0e140ee80850d261a4408080d1018a03540bc809d05ae00ec152417b8c3a31620bcc0052306328497080bd0daa1eec3c48d9d09f2051c148407780860014652809d0339010e04780050d22324c079809d0086006402289670549010e002918b192500e60068011012a001403b829302f200e46478d471aae07ec021928c82f3003400880950d26030c0f4820702f60a4404e82d1254100e60068095002201dc1498489007205e421c829082f30044244803901da022c04a800d06061a3c348806301b605e414b83630c02010c5bb4179892605e201cc05d001a004403b8095070a0774042800502f607ec6598c9102f2038c0798493007202f2149c0050d1e1a4c3488ca51ade483c6db809d0a8a0b446a282ab140d01de03b8d5c833b356c12e8d44830318046db4101811e1a4c3489245054502560c08693001a025404782fb0d220a8c153821705ae0044076802f00420064331865b0cca035c0f481ed0c7a04040ce85e5232e14848bb419d800a4b7c64741818d26003404a808f05f61a4415182a7042e0b5c00880ed00424c0a080c02100320014331865b0202324a04ac00d012a354c9648d78812b025406b80d50c7a030c067800d0cc6196c00881e903da05ec149819d03010a4e6ae8d4704d235b20bdc00d02f607ec03b417b8d260b4c002868f192235746a38d6b19ce15141a6817b13ed06760228101a35a179204ac00d070a07740428005012a32746a98d6700ba084c1b1839b0872359c6bc868f0d261a441698cbd055a038c5038293141e1c243e886d1017a15ec8bf8dac812b0034347801122fe116403b81fb08720672021c04506c603ec347917f070a07742a280430fa21ce48cb806101f61a3c8bf838503ba196c332932324860252021c0850dce1c240808042833b) (ReplayFast.packedGroup 6 0x1adc3af4b85831e15625bcc3d523812dd62d1803096e715cc2a54b71810a022452184c30f021b8c26d4b59825213d25a9c5a30b4200c25a6c4c90aad2d1e09081b096471bd415b4af986260e6a1b4c31f06d12bc6344838f0c992b9e044808308c52b46044808714a529560fe839894a7166c3044a4389861532506c2f906d64c02503c4630d9e1bc24fbc017048127662b1855c93830e9c21283fe937f01440564989867a014c123474d83da03ec1b3473f80b6140439f874d027d0e06990803d0701261624b863692f3160426785568af7185c24045538aa615ea4bbc0c7018a18e24b9c1ef0281259e08381e7036a06624a5c43300f9251632484ba8bb3150c2c245d58baa17643374109872a03e493681c1009a0b2c16380ad0f4a042249bc9370296058c80949379e5205647d149098ad21a62482c34d0c49240617081c891ff0ecc1d8866e913b11ec0e280ac91271de41f1488b892610023acc759026521d6213840490e71e042a34851804a0502404c06303ea036a3eac02b02591f4e00b918a8fa300548c547cf8c961a623e6c0d909691f2e1c580da8f930bcc0fc84448f8f183c8b847bf83f21efa084c12f026e042419f47c580ae0f8a0ecc1f500c607623e0c6cf08bd1efe18091948f1300d406f87888f7b159c27847bb89260ffa3dcc49309691ece1d383e28f5b00bc1f247ab8a0204fa3d4d1b904811e962b386988f47189c38e47a18926010a3cdc3d30c26470c2dd47998dba19623c9c47b0d311e2e0788479015d1e2604c837d05291e1607d820a8ef7071434c4779875a0eac3374771859a1a623b2c333069e1d8e394871c8ebb011c8c547598ad207323abc0fb09691d56024918a806f020c01b474b810e2b423a2c0891b3d1d0e2478d9c8e83017c972473f890e4a2a39ec05323611cee34891b68e7300148c1473780a64b72397c68f234105f6042817c852b021c14a417f810a05fa0c1c08503050fce02f83f28133020c04c43f180be0fc21fbc05f07ed0fd602f83f4849f0174127413f80b604fa223c089088d026e041809a8533021c14c472d80c649ea393c7cd0f891c663e687a28e2b1f343bc470b8f9a1d52384c7cd0e591c1e3e687988e0b1f2c3d446ff8f9e4cfa37ec7430e6d1bee3a187268deb1d0c38c46f38e861c1a374c7430de91b963a186e48dcf1e4c3c246dd8f261dea36dc7930ee11b663c987648daf1e4c3ab46d58f261bca369c7bf0f651b463df87a48d9f1efc3b146c78f7e1e6a313c7d50c4d1ade3ea87ac8d6b1f543d046b38f161ef2358c78b0f551ab63dd87888cb31f2432c46a38f8e1962313c7c10cb118961b181dd05ca0e022edc0650e09163e33f91ec8aff023c8e544bd811e12f2228c09108a102ce04580b2815f022c05744538122114a22bc09108ad095e032825684ab019412a425980ca0962153c08f054d0a8604782a08547023c15142a5811e0a921b7c69106dd156634785588ab71a3c2ad455d8d1e15722abc68f0aad100603384008283018c0a0414780c6051a03ec06100f902b604580ac8157022c05540b1811602c20a2c0630289050e031814280f3018403c43758d220dd21b8c69106e10db6348836c8af702348b6419b811a066a0ccc08d0331067e046819e8abf1a3c2af440380ce100a202c06708090ffe03383fe802310dc0084039811e00e2040c005010115de33f868688b30ebc8d1444d8092461a12dc06504b5112e0028ca4889300146504443800a327a21ec005193910e60028c9a885f001464c4407800a32521e2c00519250e160028c90866300146474303800a323215ec00519150a5e0028c86852700146424291800a320a124c005191108160028c9683f7001465141d986024c0a0d0c1e9033b018c9184181856e05ee39181798f7e1c52072c6130d3101ee031807a817b185c168409f8a7a01d6340868680d7005c8c6404380ce101a01fc58b0b1a133c2ae403d8f161cfa008c00d24a200341c982f30d2a1a441c680d7007a0af491d81cd062618e412491f70022027c09d4011801a0bcc348838d01ae00f491d83130c7247dc124868f00ea00341798691071a035c01e923b062618e412480c90072006415e8cc703f207d41c78005230600448fb844b017a33fc66f834b1a0900f601e803f008600341c782f30d220e340fa868f164601ac02281f9242e48541c9807902ea47dc62a824d086621ca035c005190e32541a58c8e808700f409d800d05e61a441c681f503f20e3c1bb8af10a8a4cdc0a98d86807f00f409d800d05e61a441c681f9071e0e4c34a868f039a00fc021843d1381010e0068691071a07e40fa837715e215146ab8d8701ca0d2c4bc403f800a460c021403d801a00f401f8045242e492201fc00d071e00fc67f8d0504da344a01fc695001a0e4c0e6803f071e0bcc348838d007a035c347806b0c02498431c8313087a2614147894a81cb4cdc0d38cbe807f00341798691071a07e42a28175007d02f62a28d571b0e097c6a0409f8d1e027c05e817713b60f144ec40bd8d222e2a04fcc5d0df6188462a40778e821d7203ac6fb0c3e05ea035cd471abe09b46b64043800a322c09d86950d1e073464181a7138100f6002804280231a54349844c801b0044006808d000a1a3c348806b03ce068400f801723fe327464b808903ce49540da81a3249a)) (q (ReplayFast.packedGroup 6 0x247c47c85751219247e2b88579123d336609e8ff91f8205947004ca1a0863ecc1a5903891bf05ac34448d1819623360139224919313e40b5887f0d11229618c839c90ff03340648091011a197c2c6855e90cf1a04344485f8cb2212636d84d8908b183434c484399c21c9241dc5b1105b1b1c39148298116023c1898ce890470c7408d833490430c7419a481b8c561acc99048119e86069c75847d1817e1f42407c38d0735201e2cd85b08fb70e34006416b90a2032c05f809101160054047802706be462c91287db0eb20e541c8800d0fbe05ac41188110482201c407822d10862124147881b0d3215ac2b2882d1076110477f82b121f9206e06680bf0c26183425c480f811e203a408c391072a023c4148ca082d702441af8759072200341ca80bf002a462c1aa816b0ad21a64410882910221a9c40d4829802a009c6768615048d208600a80270552090441486a71042227a418c4410c05208604788209053023c44888218456203e678880f06c6421471582672131203e8488fc7069a41fa406c5f90b611fce2cd828f0c0905ae3ac81fd0116009400a808f004e023409981cf0d2e1594169824102d62334407811f04563c6c7ac834d1ec105ae18e816b110a33ec448416b863a02fc00a918b101a1c943f986c10db62344408811f098608ac0b584db02b23c6a406d3190666047c115880c8fe71fcc08f86a711bd1fde22085468fe702fc00a918b0e4a1b6c360871d0e52023c046816b10ce1f9440688c900e208ac4528f1b0a7a341a3f2c53523cd1f7e43686a710fd1f6e0658027244a0d7c428885f0fb61f7c3f2811b10411f9600a835f017e462c3f247ef8a7601d23f2c85b011a046c411883b02ee1f9409e814f029620dc29d8e0c8fcb02347d88deb049a01c4422858f10511f7e42d8015017e462c3ef87e500ea1fbc09e87ef0fe6033406487f70b0e14bc2b890168fb7217c012801506be04b405f918b06aa2144047808d10621f7c3f087db06420cd438e87290fca219c03a87ee90cf0c8468947e590b61fcc06680c90a7e14ec3f287ef0b0e1fdc038813d0ae2380242dc091011a158467748319062009400a835f025a032c0139225017e462c428885b019202fc448820b03fe343a42dccd91063217c012801506be04b41aa88510116023c0468855104220c418f83350e4a1b0436a8cfd10b607fc436485b835e05c40bb807110ce216c29f8c8699fb14a40aa8c87035e05dc433485f804a00541af812d06aa1fac68588550fbe208442f831f066a1c943608d0d0196009c9128cfd10d920c66828d0907223c923f5c7eb023a046c41847eb8fb6047c3f54d0b9a16009400a835f025a032c013922510a2032405f87eb04163442689c67d027a34141a84d11817e00548c58d0f03fe2342685c025002a0d7c09680cb004e489405f918b06aa2144064808f011a342c3f087db06420cd438e87250e521b6c6868d0f1a2237546e6834d071a376a688c32102a2059c68283510c9e136a687cf451ba23c641a682671e960e3c7a34d0d817e03241054d0b804a00541af812d06aa3364411831d066a1c9436086db1a15341e6838159069a3dda0b5c16b1bb60d346ea4d0b819202fc448820b0a6a07fc64d81711ea22224038853d1101342678b8eab034e3c62683cddb02b23e4a682cf1f06c63c5a680c67d23c533661af8025002a04b406480bf0416340466c4d03898214b426d4cd9819603241c68cd9123d34060658027244a340266cc37b19b133f61aa853503fe05c467e8f449a0302fc00a918b03fe33fe7a28dd119fb09bc7aa4cfb898614d408f8cf989b633d619a8cf38df61dca3acc08b004a00540468759039133c6045808f011a3b4481682ad205d33be264855c99db022c047808d059e0b541ca8ceb8d2e0732428c0c910a133a630882d299cf1b4c3994ce5845a3272671c90d06f6219a66cc08b011a335e66c8cd71e9606a47734cd999b24092670c6db09b5337e2b9854899bb024404684cf0ab9336e340868a99b33cdc0d58ed699af06940d38eba99ab06a47764cd180a202ba111c223044a19ba667c66f044a0dca664c08705b64c82663c58d018612e2662c0fd0971330e2e783f49983114c5c781378ac604da65fc28104ca436a65ec1eb01b532ee0f680da84fb0bbc150426584ca39b413590ca84cb09fc132827d1c9932ce0318cb29973133c5c24cb78b3616ca49bc937196e052c0b1901b0c023f9a65bccb702b23c7c3008f30996f3e043008faa996b3b0c0ac8eaa9967019c28f4cb18a8a111a1bec2ad06f929be029813286fb02641be8a6e995f023c17c80da995b12342e383f2995707bc0868142925b126449642cb859632a607780ae994b0e64651c1c30d31328616882d3013a07140db877104920e141b18204993f15ac05481d094ab0ddc52a4c9d8b3216c264dc4c10a56136a64cc5d3192f1ad43ca4137899e1562098c137002e04c264ac4c909dd24b61d78400922b24b435389149927196c34343eb8b4608d42de43e187c2006c1f54c9181e202ba647c6870cba16f2646c6fb0665322e33585c099131b3c2324c878ac213242784c8586460dca641c76b0f2e16bc32984d898eb132427a4c5b87220dba1d5c6690b7a16ec02b83ab07c5315e35b8710974f0f6c2e04b93a3d24c625c8c61f0c0d2e2e2b28b849713) (q (ReplayFast.packedGroup 6 0x365669e8d328bcf179c32e85e29b27364c81481a91dd5364e0d581a51db536460a590109b1f019c0318fbd02963d3a6c6c0230026183c30683e49b17034c0118d84888f0e942234d899b1237446dd81a71b9d36266c48dbf035238126c4c1ab034a36f26c3c2310b69361630784529b0709347ec4d8180e217d41f78e9a9aff1c841994d7d8c1a16ea6bdc3130739356603180611ab135e630a86989aef047c26f4d7589fe3f126b9d08704e643126aec6811ab935c63d183329adf09741308e689adb215464e4d6b9f9e38cc0a890529ad3099c0b18f5c9acf37cc0a78dd69a9b3f740a8905e8a3f147c40e8d4c9acb0c741178599193a19ec91f4d6382b23f126b0cd6111ca14e44534d618a5e14c44564d5d80ce018c2638522903b034c06786810b19147e40e80650a3e35746b090f104de457a6b0c06500c635847ef881d0a3e15dc297891390d209344894d618a3e20740ac8d5d80ce018c0308ea11c0213fc74c451f80c62074033851f1a7d353640e868690df23ac1268860903b20746a6886e9ab305846ac8d5d1bb2357e0a98dcc9abb018c030815d1ab705246fa4d5980c605840308ded1ba2053470b416182c205940a8815b1e4505860b08f4902ae3c620b0c14b02c23ee26aac24f246a04fa3fcd1710ff1353606980cf0b161a3c06980c1096a34f48f24d499a7a1a626a3c4e90d3121be43780610892207406980c1096a34f43d24d4382a241a269ec0d3018212ec30784b490df20742a086810d1220742a0868100ce018c293866900ca17944378d4d003e004c1af81331a8634f40a581511ea5350e03180611c02356c70f486f9a9a019c030801f00260e441af81331a863a647538d4710dd350e0338d3d02963e547d68f9f069a21be2e5886e9a7b018c6ac481d81a6033c29e853f0b1a353440e8d491a7a0e546a180611d4e09a47354d49819e034c2c6801f0026352403180611aaa38046adc1491bc935560318d5502b63cb26a3c06300c238041a68e829a8735340318d551ab134f603180611c3e35547e0481d9a8e14fc06780d30a7a16346a6806711be1a243308d3d1a861924322839d00c2112406780c100c6082c34c81c3068220746abce791ff2052c7c64d47819e034c29e858d1a8e355c46f8d3c9aaf033c069853d0b1a14fc6a6806100c6355c7008d5984de40726abc0cf01a614f42c6853f00c2007c0098d5506be3504099813d1bca231408f88329aab35340a5801f00260d7c0998d5184de3eb26a6c06500c6018400f80131c963f7c0ab814b21b23de46a4c35f0265351e06980d100ce01942e2863b1a8b350c87b90e90b8e43e26a1cd4322ae17248ac4d438b96173c8b14d4190d21a9c43d4d3f91e21a9c4724d3d92561a9c4894d3984ba39b269bc71f066934d61a6906c9a6711d434c4d3184d2389a697ce1304d23852695c26f05024162693c2811ba534962b286989a47047c98c87250db6340a690cf871bae09bc7b74d1f99e64c62645c6150476322c19f481d86b60d7440e4d1d80ce019468dc59f0bc934662608d1723b2471a68bc11f193534568c58d1380324892688c56503a1343e2b484ee9a0b01146824d0d809648aa387d1a708011b2e250840086fb419c133906082fb031c062863c800747c4912400186c60ab4001817d0002002c1be40038dda1bac38786cb0e96000c04c4d0b8a8a060a1bec2db06f934260ed8103027d341e171824e92f3158c22789789a0b03ac03c4cfd893a0edc2294cf18da61e0a677c6b70e39269e677811b023e269a677c963023a2a82676cf651ed213fc78d476d812e1db2674c6910d311e863d0843499c7011c9044caf8a7e47d2650c3c109be1dbc3b986c70df616cc32a83368ca3166c2d7464f8c9e194467c492d899e155c4968526991b07ac65748f9845e0cdc39187250d8e1b6c2d8865309b5234634b88c9839a072c02680ae913f167c2dd489188be223e36c879c911315cc2a348858c2e02a4169488187920f64018476d83661db426e403b802e00ea43fc0510165216e2cd85b110ab32343cf47e18116023c30a823b05a91f7e3ef816b11a21f84344885510a2033406580c90d0219fc43f919d111222541c6889f11f2226431e8623121a0d2489a47e182d623443ef885510a2033406580c90fc21a2c33f8895071a227c44c863d0c4632823f0c7df02d61f8443388888fc314a43ef889110aa214406680c9017e022c0148015011a13e433e87e1111e338c442885b0a7e15a42c3888107fe01e40e7900f1c0213ac207900a911f15bc2b888c9111d338e2608ce303fa141438a87910b29338e045808d0392073408c85690aca221444784c1193615c4670c7690eea14123f0c4f90fbe224442a816b10a2033406480bf002a1f8442d853f111e161c10580790ae233623f0c7df10a222143f080c9017e022c0128015011a082c097811d1a1132868038ffd068e3f8a47ac11d1a051f7e0b588670fbd23a611685b48fbf1f7c47486a711e9247e1c68396900714f466d47df90061f7c2b788f91193024404685650ab51f7e3ef84f902d6234442880cd019603241c6858d1191237e33f86889193023c0468ca1121a0d8c09e8fe8900713e43ef816b10a2033406580c9004e0234464858711be19fc12a838d11f23284486837b19c605dc401490da23e400c1a590e091f3) (ReplayFast.packedGroup 6 0x224648cef11b9e09747824c57897a202c22d8085011202c40578019008a013c02682a105de2b9c5c8cb23206d2b9e04481b715ce2c8e5918e3104ce4272591c25d04c2399a573cf7520ba056c7234927900a0ad4405856f0dce116c0428083010e126c2298455005e006c1db83af0aaa249c6488ed4924f021404184bd054a0a8406282f905f602bc1b78ee11db63b4c33089198b9e17a448a48ef8106021c0bc822b056d230e24f8511138122d648c86a712791b9e34b80850112020c30a8611124a2b443da86d90dce11942a583b907860efc48388d9116a230626488bf8a7e13ba40ac9310c22205245ec2b708ca1bd43b3484b811223bc8b28902856b201415a86a9122d206611882b68c0f063c6ca42b590160ad404480870c0e2b445c88818908f0854912481990321854493460790161ed436c8ae6856b02240418087056a181c321c8470f690ad604180871096190c15a484b8112020c38b88478db2118a405c089010e211c30a860d0c2622fc460880b10962e44461484b8106021c3db86f5060e0ad2423c847117a183c49286a91221211e0418087108e212c62b860f1262205c568823116461eda62bc84b0106021c4058231117e0adc62b8ad09097184430b88c0908f211c7738617109622fa423c083010e08c415b87130e42211c32a859906662454775c35511bd211e043808304620adc42387129dcf2054425cad10b361ec4423c707101920fe08f8d02901b08bc4064805907e2014354884a900b211c306884115a21ed436c80890106183c41584650c22201404387b70dea3b9c2d682b69dcf1844402860d1082211c56887b10e0e166c11685b09dbf13bc76bc65f0d0d33962f78ce49d130bc412c4e638bde08b4721c287193a1e5c3814deb8056005c1234ddd842a095a6dbc66b0bc936be191836e9b5303c4058463785f618da6d3c4a325e9341e1098d069b370f0c65b4cd59b4e33548154bb7976e2ee430e8bba976f188430f8bb69b2f388470181491bcd2f9e5dc83bf17cd365626485589b1b19bc3bc85a78b4e00c26b9c3a70f7535261b9838c897b087425e4d3d9ae6099c6ee4c99893615542c5494f821a482a46ac8d5127e08bc4a748d5845608b44b146358bbe1a0c0a146338c66036431a441d8b3232743108c98882f105c20e840911aa103c20a8d951a7a018c03082971a9134f603184752019235620480d3018212d420b806300c210742048d3d11aa11d46db48d580c2018c14b86988ff315ac0e84417882e052c3fc84171b5210740a488d5081201846cd8e63081a386268ec4c309b11fe66cb8da9083a105c72184091b1a052c20487f909ce235434c47f991aa008c00983e707c636bc3fc86851a3923560308deb05791fe603280611cc61fe42e58d9b1c251fe646a811d0ff1398e0308d9b1c41390e0a484169c1b150c2c34df9848217026e7c08301123bea6d3c1ab034a3b7a6cbc4170296105c0a78061083a369c20480610886365a6d4c061080e107420480631b5237d42078d971fed36a620b814b1b52018420384091b2f034c0608d969b1f44d48988601220510766e784171bf204646c7841c9bf3105c0ad841c9bbb098484d441d80c2019c0318dfb082e10746e7c06700c210e42048d9b81a603046cd84b51a7a45c26cdc0cf0182082a6b0c6870cbe13c26a3c5bb11d719a427a441d8292386a20bc40901a6030403380610a3e105c6b0841d096a34f44758ddf00c2019c21c8d4691d7102469e80d3018212ec25a806700ca018c0308dcf1c1a37747218df91d2214042e582691cc619246cd85e70a7623aa706c4091b9e034c06084b51a7a01842068de71a8f351c6cd4da980ce01846d48e749b7b0b746de4dcf8ade034c067806700c60184011801f0cca196c34782971a9e47f429385010e7223826dec2e31ca136de6fc840d1c0510766e78dbd083636dc00280671c1a3e8420e90749c1b36f420d8db700ce018c0a890109c0b1a0c2934dbd80ce35846db8f9700c6402400284091a7a054420e906e9b73183444f4db7882a103c0028d610812018c7cd8db702a240326dbcd3d20e2107620e86989ac335846cac40901a6030425a4d619ac2105c2048023003e004c6ca84eb1b720f9c099833d0b7a198c6de4d95881201841498d949ac3102403084071ac2363434c4d9d8ee61bec19d4d618812008c009841709ce11d41f14417882e147c2b78cb30812034c06084b508ea36746b0806700c2378c7ce840f1f31367620b86950d2e102406980c11b3a12d220ec0cf0182070c10544178a3e36dc20b856f196610740328e05082a446413390f29c0b15bc659841d00ce0194889826721cd105e6db851f0ade32cc2048d6100ca01847348e4904d23a8a208c411082e3a226f5c0d30046353c6d2c391001910762048d60883310648a2841d228d106620c8da48827103c20a8413229536de6db86991b9f102469e4dbf905a16d26c6c0d3018211dc6c684b688173a6c2058e908083369c74b403780820ab401b4dbd89d636e46cd443f887e0e126dcc4eb1b5d36de069806500c2008c6a78db1802210f26d7c02300260f9c30983e29b5b184c8b84da99cf610347394da79d1a10347514da5883645526d1c7230c5a0a1a6cfc59f0b7936762b38d9a9a7334e47264d9b803e004c8b8812e9b3336d437c4d97896a)))) (q (q (ReplayFast.packedGroup 6 0x243c52987b10f6a1c8436c902d0786117a816d02b0d4e2bdc8148a1aa057288457e90298462281e18e8338921f024421b9025140e1a9c4878a47012e3b1434f869b1d763b241c4838b093a036a503cc6714a2025c7628593140e06ca812cbd70d4e2f8a80dd01b0faf1f5c56b501b886e402c52987b50db240341e18465012e404e4f786a713d5403654c86a71529402e56786a7158540261188d9aa00f063c7fec133039d249e49382a091af00ac01688d69bf3241c7fe802f076f0edc1d48df89ffb114c11291a69f67013c056406f9f2e3e640378fb29fef0d3c3b188209fd320b419c4fb98f3a1e7c37d86db1f633ec419c4fb386260b44169804f1f453ec632b84dc9f4703c40564f578db6137a447cd9b111e1192037cf97053a0a6c189806f1f453d067a08f57034e3b227d5c4d5032e156272cc22f193901be7cd867f1cb2127467e922500dd3e8e326849101293e7e1e191bc9f3b1a0c2ef4f9b875e12642294f998aca23ba7cbc56319d13e5624884ba95c74c6419a831d15c53e463838cb69eff12445c74f678aea307a7b2c01b07523d925acc56707ba2d627b2c4f51ea7041c0964f4b8ad633a279bcf370d4a1a9c6054f3798361aa46064f3181ae05025c2cb8519031a9c3548c809e3f2b6478bcac91e2b1a945654ad98d4e1aa456c4f138d36151a788c02b005a0a9c06c8b8e9e1f00b400d81329e0b006c1234eff89821c9a256c4ad01b53bee26e8ef18db61e72777c3b7075216ea112c225042e16f2776c1ef021a066a3b5c71f0ed60cd432b84da9dcf45948ef8c9a9dc303ec25d4edd8b3e373a76dcc5d18322cfc6208e678ae2346272cd2250bcd1476340853d0a39373e33f85de8c3f187c3118c6a8efb04f43be4db38ae615d45f64889898622226b6c03106563576269866e9a57130c52191df09b134562bc8c2a8f1b16548ee878c9a1715e466c4cc788d633a2493c2ef124d0da61b491e92625182e2ce86230c15330e10b85c0997f1bec19a4cb98df6208264cc3df047a1702648cf891f221a847c64c6f8e420cd262bc1e701b52e4663386a518c92e1663886a518dd2b9e18882d692e7367426f493d8d4e2aa2498c6810a81249e17d864c924b085c12349238ac623be347869891b317ac6b6400185be0002458c069197d10762f5841c913b03cc03e437d9a560df244dc495198d1cfe0f1873e88330bc468a4413882610620efc1df1a15212e2468cc2902f07b42c6474b85ca1d2a3a2c4850e891d0e0f287428e830b9c3a0480b8aca22c2303c5610c0d201610f82568ffb07cc64c47db8bd63272397c56519711c4608689728de303b444e4643800a1cba2f1c68f0d22067c016925301ae2e3c0f8800c8aa71a4406880cf00461a3c0698b8f0fb5131e191836c876b14ec6ae42c583e6154a059c6110c1e0b0c05980c7016202bc409801b08ad02ce308860f058611542298813003602ca161c6e7120e02ba15ac2b5100a02140448083010e178c26382c5076a3c4477f8edd0c860b0c40b88ef0e66230444d836b1e1e1a7c49e42c38106021c0448eff1016185416189251de22b443da86d908ca16b47894643858a0ed404180890c221834402864304863bc2321c60d0c221c421dac2c5100a0ad42f1880b08b61a5c321884b102e23bc37887331182226c46c87fd076a204c48cc49108a9236604280830362048408c88d90922115422984c9075213d21dac085010612f41da80d9093a126415082a3005e089422b818f0ab23b4c7708edb0cbe24621dac45508a600bc1da8b850549212e42582c50106021c40282b50c86183412187111ddd212e40282b50c86131c405845b0112020c04384bd0c8a124423184530ebe0ebc42549078032006c46bc2a101b2114a425c5e70d6e24542ce8608858b201415a85e3109603c426382c51016116c34b80850112334405880af009a235c40b88ef0e661e0c460889b1162241c2a68a43097e13d446c48d79016183422d80af009a013c02280b10e22021404490311c623d9c0db815b20a122c60c7855a858b202c34b86930112020c04386150c221dc4162892521262b443da86d908ca16b4884484b900a0ad4078880b08b6190c057801b102b124422948138d2e1c5e0c785590cda0dca388c22f0456204a321c4c71016022404186110c2a24943218ad0898f202c34b80890106021c49888150c1a248c11882b70e221c5c8ee86d908ca0ee41e183bf11ae22c448b853f09de131c264884a9183021404383688dcf031406382a1005e114a2f1c2b5100a202c34b80850112020c043856f0bc624c440a860d124608c415b87110e2e477436c854b08ca240c1dc83c3077e235c46088b08bc7201415a856f10161b9c45a860d124e178c1218089010e020c77f880b08b6424c57382cb2212011413d8e5895cf021c044909301063bfc405856f0dce116c87e8ae701d609cc72c4ae78106021c0448eff010a40ec05880af036e06ec02290631efe056c72c45e3924e201415a880b0ade1b9c0448083097a178c06282a10032085c57380ef1e26373c1318ef095cf02240418c911016116c042808901d602cc5c881bb15cd178e402880b056a15bc37384bd124e22d43068c570bc6090c73345e3810a020c0448edd03e612f46e7864705de3c4c78a82a10b92008411289151b66127c2f14e678106) (q (ReplayFast.packedGroup 6 0x27242e1502f84520cea816c5e50bc212841ff495381aa07e48eb451d8c263d2a15bc5650a3a0adc3098952a057471c19990258e3e1dda809c7810e2a471a803c2431fa13ee638a87809f6307fc0d74fab8c2233a27b3c4911dde114a303c82d193901be0378607191224627b2c5711635331e2b98f668c0f01bc26485610ab2331c3038f6510293d5e31885e71e270bc43264eff805a006c0964cf580e205c2663cc8900dd330e1b9836f05f20a82644c60f0ace33a2578c5791851271618e86f4917b1c843838339117a16ca0d8c31d02360d648e981b0933701541f2490f8d0619ba46bcc8d196d22f61dc811909e91c663d887190ba501be037860f198d1d7e3af82a090930a841c5836c8ca31944424879c912306fc16a48138cc21a223a7c6b30e9d1ed618e8af68ecf047c26d475f8b46330a37ac35706651ac602b83e68d471a9c51f89f9148e130c18e86770b361a8c39386d30f023c4c30140b3823a136a037c91900de1844307881301661bd4358806f016610dc3af876704621ed445e86a7012e2bc45818723063a224245ec097161a0c7457887231123046c19c47b58c1e40a23b3c61120351d7e3068c888d6302cc4cd441981ea10621dbc1410a4d0b0e1468a52816701bc3078611086e204c05989c50c1e1a5c3eb82c30d620edc5f447178a6e3282358c60d18f61a9c63142c38c221d7a059c2c30e2e1ed405982310786366c3ce879f0db61bec08f8fb0816701bc308860f1026183405988bc877733d426f40b38f6a0b0c38b806f0c22183c4098f9b01661a5c31f84370242025c3b383bb077a224435388d70b8a04c475f8ec51d8e122c1f985ff0d621d3a46bc60d164e31845d5831d0cee16743db809f0f623bfc614489180de1a5c16187170f6a10dc04b8767077a04843068bb5013e319c61c8c9b15e21dba3dac06f0c22183c409890f05861c5c03786110c1e204c30684370242235c812859b04623d5c33f889104861c8c09886d30f6a3daa7abc60f0c221a9c5ec902d19de1eda65cc35519721dca46bc1210c1e18343088be304623d5c1e08b97013e2f7c5e78c9b11ae1dca7abc1211f7232da46bc6fb20551c5e03786110c1e204c46b871692b73d5c3ce48d792b6235c1e182c3086e04847d58ffd8ec2117a46bc8d700dd256e4ad806e9f571c8437184df09ba14a432b868d06aa0cd246bc60f0c22235a4adc60d0c224752161c06f0c22183c40986d9086e01bc30880b30c1a183c4098fab1ffa0b0c307860d0c222a644ad8243045a04c408e8f6d1ed617ec542809f152a15d45484ffd952e258c04b82430262269c7588ec704f609d41318dbb1d6e3acc18b84189f5701bc308901290271a5c15b881296eb170c2de83df16e9228620b88a09bf30c741994c8d905a0cea4a9c5631f56113c0c7851d0ab219a4336873b06de170417c847307be0a840e68953004232324e4c66b0e75254e0518ffc80df3e5c037489191220cea4a6ccf5107d223e3b986e502e1154609e87730dca05b2232d26f13dd0ede1e180970ecd04d611889f480df04d428e84650dea01bc1db8465026a01bc34884371336223c3538c05203608c45e080970d3215445818373063a1984483876108c5241e390833311230d54344488f88ca01bc09a899b0a3a1a4434c8551181a0dcc1b88661145e3044118868902620e4408d81ff04863d0a232c1350a3a11944e2806f076e01bc09a851d08ca1b6421b8717121e22f411883c31122366a3dac69b0c051c5e4a986a7129914762b2871688cb01bc1db806f0a3a1f5c090843717d21d7c04b87b50d4e318c11883c308ca1d845958721140d1ed60908c7b07861ed23afca5b0d4e292a28ec06f076e14722a7c35712e514763af8121026a3e6c0378437120e27243538ce90a9e15441b8837306ee0c6c330866b0a3a025c4478b270cee0d5c19a87230e3a1b4c39487b7069e318412585e48a3b1a9c8128af7205a166c11886770e461c7431386c7098232dc5e383c10a3a2e524e4c907086e01bc09a875f02423e6c674854f0aa20dcc18d89c9012e223c59a8357066a1c8c578c6cf08c527265f18bdf205608c439187250d8e1b6c65b8c9b07822f3c28e8b96920f10dc03781350ebe048446b8ce90aa20dcc18d89070d4e291c4fc8357066a1c8c363822f1b35241e5288a0307860d5c19a87c10e451d9e09084650ec21d9c37186e909ba2d1c25f81730ab1235e51086a71435223e11883c3111d1d7e037875f076f2054017801b076d1ede2ce86230c051d7e09a806f086e33a42a8837106e61984805900d0b360f0c809809708ca1d7c35b86030c362bc2161c3c3012e11943b08707045a366a15bc8d7120e0b0c8034135826a0adc7cc86f5935e1a9c4d242b7826a01bc46b8df913920adc60c86a718110ade14684371912294c3db86f5203608c415b809720532f143538bc0a03728bc3538a26991330443538c04939304d44cdcaa90d4e2a7a09ac06f11ae37e41468437026a3e644cd89c593b61a9c4e4499b9f3222f452987b10e0e243c46a8d9a921f267c353899a917b274435389c48db325ac3538960826b01bc46b8df9120e0b0c373828d086e068c09a901b02421b644878be907861ed43538a4b0462025c45e47b594b61ed404b8c890e452fa65ed86a717d11ed652d9029167d1b66090828d086e) (ReplayFast.packedGroup 6 0xdca194c23112e50ade262857120262af20dfcef10b690346194851d1dbe03440df818f056e148479b8c0917822c0c5fd8c0d153e410c220831d180e1edc87c87b106ae35fa290c2b7037e061c0c5818f02e60344194851d1dbe05043d4860d19d224641d581bd18d6047c1ae852117d2292c5d783bd0a6e1b9a290c35d023e32fc26189c90d02148429484db0ed21dcc8ee86fb228a1ed419a49c9997e16148eb854113923cac5e3813d15ed32fe67d8bd098d72a248068ab7158e0ef48de47a99e3e2e148a58c6b0986047c3c086e3197d0ade0df83291dbe1ea20dfcedf0a3a0ca40688e6722b23cdc15b914b09863c7c08f835d037e1a5c898831b066a1c9436d8cbf89b6137429b91090d4a2ec20dfc3291cce456478f8edf0a3a034479b82b72296130c1ae811f0542330c336831b0cc20cac0df83350a961c9410386db0282136c29485218a4247e429141bf8cc20c6c8eb854109b61a2c3b98355197d0346194851d1dbe027c0688173031e32ac2c287a921fa18346748919037a06fc7948c0917822c0c5fd8bef181a45be22091789e53246404f85851e52468c8e5900d178e2bdc8b78bdea39711044e483550d1a1a24294865d1a560ee46be51a398e22b1c5958c2d22df047c09e85791e592726261844122de1e044e49187959629a45569179827a15e480a4f2997a22adc51f8c1d163a04f4296811f06b208ac7948eab08ba25ca87ecf1f170a3cdc63587810dc6272441f8359162131ae8a59179228a1a945ee49c9823e1c843718335107e0c7458847a9831e05cc28e869106460d7c1a0868d0d1204640de85290cfe21145c28f372296130c26d876f0ed21b4c8ee91790d4a31aa068d0fd1cce034434b89c90b7a0f643d440d19cce0a8466180d110250a8600c802b2361034687e8cc30656152c1c88371011e0a8406888810b7e1ea40278737039d452e62690778d4a312a733c32306be472a67dcb1d156e2e941ac853719f5346618e84c319f133ee58e8ab7174a0c7408f83bd0775152e0e581cd009a04ca194c51d1dbe1a9c19482b719f63cdc80d8c03178a3064554860d19d224648ac844102e606e4586831d06ae08ac199871d23ba461c2a5809f0b262e7482190770bea305267dc3290a3a0adc3538edf1a32399c8ac904322961a04344868706aa14a48d191b919f647a459f4cfb99f60c7457e84d989b22bca8dcc6a7201a2b5c26c8a8ca34729145d48ac123722f528a5c1730d4e468c353914aa3472ea45608b2518ba2f546138c590a66468a733c6a90d4e2fac62f8c8109b22ef268cc6a70a3a027c733860d19d245640b981bd037232ac68c914ba41a1e048a591871db5483626186a70dc61c548ff9207107e2c6a903c31d06b233ea8ffcab514e642648e34d198d4e2b045928c27023e346409e85931e31399e35486a715b2310c62f8e67168147de17f8002a3d30c7467d51e5823e0eea8f1c5bb00ae09028dcc11f077a1b9e11589728aff1a442bf43298d4e3b7c3738f3711b60ca48dc46e78dce0c8c35486a70a3a3b7c348835f23720cfc1a0809f0e7604640de884517d6310c62f8c811dcf110477346e78a3a1b9a670c4c119c12e6629c852f1731475e29b852d17411b9e191818f0e7646a41b986e71b5d46de063858c856f3b7c15b818f21fa159434891d70d02133c2c0866f0aba0cac8db51d78aca1a4434c818f12a6163406680d9018e126c8eb88d10aba0e448efc65f0d111b9e2b2818f0d220e2c1c88ce911a2031c373803f1015476606b84b4a10f04440a24ccb81ae12e21a1cfb922c90ca619190c50686421c30683291afa332c2de51d389361152665c18b1995472e39d833ea37b110429b8d2a8687049c11f8342a3730d7c498c68912621a328dbc453003646c60999146a35b1e043718d1ca087183433f8db92086367a37ac31d04561bd28d3c56f0a3d468e18e84c10cfa16741de885ea343451c02881cea32f13142b891c6a32b047c7735189910216ea8c3cabd179e45145fc494d823e25328acd0fd0c1a27248ac85bc98d7312c5ee8c6b08821eda8c1c61d18d945e65ef9145189945de24d8452a2630dcc1b782f922610ade0c78565056e156a889c11f0fc90ca6306911313920ca419588808f831f043c1427d842e09f28b6c59f0b7d45a63068d9ea087015c1d590430481456602b87a889b3130c2208533077a136422f91578d9e1dba8a5ccdf14862a642208ad6a28f072c0e780ed015d4516261916ea2631d7c1509119803200bc1f15113a1fa1cec2de4cdf8986337a884cbdf077a2eca843c5a30b42421a053c56b0c26006c05383df1efd440e18382b2a1fb19ac2d18cc2a1f308ac51349538192254a87bc49b0b19209620b8824853f41b41b640218042089c14f80daa1d315d468c50c5811a009c661509d864604ac1af8340a13342645608571156942662ba85731555424e06080d3097142461b78371011e41b258bc08d011e0dc257acb1715ea11045875087a0da00c40c58cc2a0ff031c2c3506d86520cac018506981b2031c18c5067888240527bfcf7f0901418e1ac8b2aa0bb182414683708aff0db42bf866ea0a30ea422950438d220ca42d1866e9dbf15a4348851d0d3218348218569096614fc76f504387aa12ca81dc52f188140e6104839aa06f197c2718686a06308ac19949c98b76))) (q (ReplayFast.packedGroup 6 0x2cbc3528b2c8c330c741ac803f1ae117a63cc8c30837b293c3528a4c807f19dc33e8c3080430ca40109131007e0cac0de8a4b18122f6c5638b2b20c6312411884c307860c7408f8333058733cc26e41bd81a20084898803f06560ca40de809f07c20dc416185e90986187c30c8af68c3f110485682310d46293a30cc31d172a0d6467c45e99782289c581823106b20c7442a914486e332fc5fd41bd837a3cdc78f84c3023e0dc43528bdd149a2cb41e1823106b2235a01fc6910ad635fc5c286910ad635fc01091310652166c01f81bd1e6e3c7c261811f06e21a945268b2d046219dc18e87a306710dc66398651013e2eca0dec717147d00fe348856b1afe44c4340818f0e5e133c66e897923922e2c79b8f1f0ade160c01f831b023e147c21b80db07120dc414682ef0c120e5c3d8835518dd008619481bd004230246168ac716560c74831894c80430ca401081bd065617a430f861915ee27e45348b11160611041e182310af213143618cb68c330ca401081bd0656187c2f485850c3201bc33b859b21f21b9c18e87e50986189c3ca8769107e28cc8048bc68fcb2f048b78bee8dcf2a5422091868c3f166c51f8c1d17f62c7455b91830cfa130479445e9986231c46268acb181a13142f446199e2e2e1479b914b0b36130c2f486a517ba30bc596844110e517a62cd8c31149e2cbc5ef867d04620c7491f8d9a837b0084068869106460d7c7338341036a06f41ce8ce90f9e1862227c13d0959008619486910ad635fc5c28f370b3600848a584c3089e3c7c3f287730db61bec2f486a5149a1b9c59645e998622cbc33e831d0cb1113e19486910ad635fc010914b0b0a0c8c1af8e6721f20cfc1a081b5045204641ce91bd04a61a946178d0b16590086348856b1afe2e14194818f13b2399c8e4865f0cd219b4862836f0e760dcc661838b051a12f4010844f1016127c25185e90c3e333c3d886e30fcb3c7c79b91a3107e1e663528c2e86530ca43f78329213a15a435380d10d2243e426c87990f8e1f9456b8c1b1442296c59f8c4104620c741ac8571098a40aa510c6a714422bf458d8af30882472a510c59b0d4e0c746408edb06b2288276dc31d0b361a9c22083bf2086117c8ac876094430c7451091b1179d32063538b9724322e8a60dd1ed0a7e197c34684ef09e2090c1aa83b90232306c46b8b3f2076310409e8fce983708c466c4ad797aa309c5928c5d148a19f418e83590b3608c419987230e3a1b1c3138cb7097e0ee41df84ef127714fc5d447e595ae404c56047998d521a9c78f8c8118862d0462f859b0cfa15c4262831d0f31136684e832b09922762194c6a70d221f9434091311276306c3e3809f1db60ca47fe920715fa136459f4ffd8d4e2c3480d8c19178a2e7418e823108820efc4838ffc86532c945228c0306522ea276dc6a7155246e45604c1b8d521a9c78f8c1b1682481c62f4a5da072036a49dd1310d021aa43538691031e1594195872f099e33744bc91c91afe160c01f8b8b1e3e320449d8a5d086e0c6c2cd80db0462241c1c487b120b91f9634887e523fe1f1c15086a7242e3b6c809921b15fa2c6c586844123293b6e76d8ad6a4371a9c90b859b20260c7490386a717f22f1490cc4412085485e5608c27164a483e601920d863a0d644a651ff8d521a9c78f8c811886306c5a0831d0b3619f426086270ed2345a3f2c69106460d7c73390f9067e0d040b9818f045204640de81b5073a161412987cf0fc947e67788d9a8fcb1aa435387e518bd33e608f853719f142b626183c3088232dc3ca91dd0a8e15bc03790aca28b366c8a250ad8786110412190aca3d320b465b48738af221ca2a4c3c323d112b62568548a3d30f045ca51db9de232da85ac2432169472e1df87c122c9410e33e84c520851b0e3618794a04b0cd481285048a4709840b7432b81a21a440c7856519d2186415086810e5e133c2c08583007e2e2c19581410a450b0e2cd8a95153e2b2c5348a890786130c33b853710be0c6c1615183956e40245e85145996e0efc5cd4717813e2adc58e8ba517f608c41ac811f0e2d19462fb83c10a6e1942439d14510e522fe1dc88bf230546f66188c73181a340c3b786c70fb6237c63651b1898a19f41188d70a3473034618883f1595460e5e883bf1749187e30f918318e545e618e8359023e0cd24a9c13d1ff10a860c789530cda330c26485650d221f1c1505159947a2c6c118831d120e197c45e5145863a19f439348f98bf223e27cdc5f9063a047c7cd46d78dae1e727cdc53511f1148e3408f9b08a6148c00d853b236144c634090fd86be1a2287cccab028a00ac1958cc2a087476c8b247998f32471a809cab515321314220834323fd336611789ee8fcb1f942b88abd0f021b8c64d8cd916191f965fc8c430fca1dbc36387db11be30f27dcc3c117893ca618e923e9dbf052c7f74c258ae615d46124d7f8c1e1a62667c59b0c092e2e3488ccf1985254e2b2818f171615744a990f693b3063c4ec8b8b089e254c2c64cfb86b62982678c24d1cc5320e07981d098d71c7c37049c98b3a19ec30e87b5849a174a3d4c019005604ca256cfb90a09129625284ac8ea733c430145ed8bda3272373c3590a6708c46fc45218a7615da194c5330782047c1ac83288a3b320c3a98420858711041e18d1d1a561dbc0b986d30586) (q (ReplayFast.packedGroup 6 0xcaa067c22f11b1004e69f883d019e004c41980c1107a019c0328063109a19f418e8359027a105c28f8575116e14fc46d84c1023e345c7938f1d0ed2189c2cb85cd0bca24aa426c83d10c2147a009c833107a007c00981330a3e15d4426853f116e0d7420b483381821a1a40ed1d1035d202e7fc8d431cf10306340883d018220cc067c51f0aea2132060c87b0d02197c41e8553019e030400f80130a3e2074405868510aa04cc6ac820b0aca1c5c34c8d8b08da424a42ac83d10aa15d42b988e09017218433f8065003e004c40588c510de04cc29a811f1eed202e03280630aea32cc40591ef125521ee340865f107a019c032806310f6105c28f867f103a218445b8caf0a7e3f7c2ba8cb3125609344678fdc9fbf197c069802311e215cc470856108a6155a659c06700ca15d428084fd1256093487348b7914e15d445b487b8d0220f428f835710c321842ba887a92270d241a38fde91cb052c0a48e20915b0c7c31348698a7a32ca41ec869228a105c456809f11ca147c033806500c604f441e858f23da244c8a988cf89f63f6a41ed145082e22b404f88e510d204f4032806300c2007c00988cf0a5a454c344835f107a04cc08f8f2f1e3a09bc6e65153a28a0194031867f12263f643428fdca2971844189864ca28b0d6c434441d8ce610722bdc0a90af5326630b8c98974f184c5d3418d8aca06321f5c61507d532562b08c9497331a445cc4d6984c235a2888c3110616036a87fd1bb205543e60909318a1ef03ec98150c985ae0b5418582a695cf028457350c581160244240404188260102223c4870a8a111a7cec3fd0c5e3e7285ac2ff0c9942b632f8661022d03ae07580ae81c716841e785ba8003038c0004bd797ae170a84ec15b029237ca83fc39300193ca68548f292175419e26484cd23f5418e22b800ca0bb18c4153504383ce47ea81dc1d1039a041c537502b80aa04ca80ac1eb0391404e06b900b88aa0032804c5a31b65401e16a82d7061a0a9a519c23f146522268d6888885670a3c1594ffd80a609026adc1611c2e356c6ec4cef851e2884677860484e30f1413882909fd310042c585269f270f3c26584f49abb1a0c6ae4f07811a023c1b94cb7812232da780cf0121fe3c1c157909e9e033e4c15582b11e013e4e77982ad21293ca635090b69e2f0f14006843f06051b0e24a858c831b06343614ee785de0a8a4ffc69913fe073276dc28f06c93a0602592089cd7030c8ec4e6782fa1932730c17d117936ce30685bc84e348ec13882ad070935c61c28d1d842e0a9210cc66b0432478a685c32306811f3606287cc99f307c48fd49f7805627da66ec0570b7532fe2a981cd03a202345cc810725fe01540068cb7875200c2650cc631ea2378c0a88f2a990309346034c6f86260b5a631cc2d1bfe056c7df4c2d8292052c70e4c1b81de33442e14bdb8d32198c2de4bd787c616842de4bc785f20a9a21fd22d087d0a563008294973300bc015868f23f6491c06b8b8b9a9e00325c2c0c320fd2b5e87b855c958f0c0431e4a5b830a072c0f48116949745dc2ae4a3f83121562397c72f1f2528ce8ba891b02460d02142c22b05092886115931293b316f4335833e92f3048c018491b864a0c9c018478b80a21e2a485d16122821a848af48e9892a12d246bc8d721920a0472548d784d209bc73548bf85fe095245ec4b5092e19323cccdb30f3121ce5ef84411899215648d890b0ae223c2405c8db0a5623c23f2d1530b9643c23e5ce7b2222099c86d47a38ad2459c018812509e11cbe39790008f332fbc2bc8bfa8e5f052c740427f8a6a2e62132c265050609fc1368e3c8d7f1afc861826f1cc115ee2b5857a8e2f15942ab46e7863e0c7457044518f8e1a642b284508d8713542ac46bf84d20a0471f438987121f2a351c53717511a6e6df83328ca319f426284410af21afc3014619874e100a301c579098a47122f4c11f1941169e3528a8c89b3476c68e44ad86be0e6201fc4c5007d113e1e085fb11d10dc62b484f0865747a4199432984623fa465b42a18d0619bc0dec5a50b4d03460da834080df0f0c4ad8d9a807f19f42274021807e1fbc01f80d122620084348900b00de2c9c5c88c05063a0d5c3e3809f06562eac1b884c319f101be068803f2262008480586910d4e1aa459a8c1118fa481c3e3832b18a500fe01080d10d2200fc84e84d921f216140de8c63164e30a46338b91188a1f1c037813d0af2419c5eb41bd8d221a9c3548c39166a31ec6298c7d027a15c43e3806f202a11045f1403f8042034434881bd18c62c9c6148c671722301401f84c10f8e2f5c1948ac30542311422085790a8e1e04371883e8653130401080d1164e399c0b9818f027a14b46228579095906f601080d10d221a9c3548c39166a304463e87c717c606f480582a1240e314a0decc7b06460d7c7338341031e04647738c52804300843f78021213a0ca406884d921f216140de8a4b185a2b1c5958c4918e208c409e8579200d06f601084d90b0a43e484e856906520344348859b037a1f1c03785e90dce186425f8657098a28cc6188bc70462110445e87b10c061a6c85a46198c322bdc4fc8b2f162211041188579216918662cd822f0c3117a62cd8a3f163a2adc118831d06b2186419984bf0e461b1c45f8cb6837b3c7c8a581bd046217a426286190c3f) (ReplayFast.packedGroup 6 0x13140644d2f874232b2690c05707d126a60f88116922715c459248b784f2429c86d82611cf509e613c826f04c638a213cd08304f638fa13bc277211e0a0c711427784ee09e4726485186aa244c48647cb9352047c4b246bf8d7e1f2c6e382691b851f2e13782811ded1afe7848efd1b95099613286bf0f9520c6065837d116e365c418826710a122de45b826f050205247eb48b7916e09a40a48df086fb0df46978e2099ab047c08e896a92730864121492f92960582494ca6913f208c45934895912a41241378e1091db3f0c69a9060912b09ec1318e12819734840658de704ce3dea428c1491fe520c60a48fe08197032c1348dd482c334e40b0889510a1058669c827504f6098c71e415d82c2356c0ae8dd1029a37b203fc0f500fd1fae07a807c8fbf006401783e68ea716744184423884616ea314c6130c5102ce26180b28e1f335479d46298ace0f6c8624547802a009c1234133990a1f7a064c4410ea6151a00ec0c9019a00a40128015004e0074387809f0085032e13782811edd00760668029019223b41ff80cb003a02fc0128015004e023446f8079244a46641af816b212214ec1c8838f02661d6431487eb04822254490cdd304ea375a476c0c9019a00a42139198919b0abc1568f5c915f185c8b841a78cc219ac2ef40c98192069a408c8111e6506a6771902103523d0a064c7df003a032406680bf0196233400a808f004e02346428b171a921984344838f0c52090444ac26f050209ec8404629990a022c00a808f004e0b3c314824682f728840bd82b290ef172c74e47d183523b920d3c1a7011e02343ef8b1706e60e3c40941a78fa2069a3fdcd931e69069e0d387de8c53022c047861505a5069e64292311ca218a406680cb0192022c047808d1a922b1c43b86612456225434483910eb209a43fd8dc71c12069c70a48999b8a22646e082ab1b8d226615682af1c4d21de06580cd0c7a009c12a922d0b962252438c6611b6d18a63e8862890a334c47114629a46237ec0648025002a009c43b88950b9621c444c892910a232143438141048e18a409e82631bdd214606580c9071a214244cc0cb019a18f244ac0cb019a18f4065802704aa0244723808f1c76393c2e389288c53172c49080910052005404788ed013e14ec45783e7081a17dc72a8e8b1d260b8c24283a50c0218a243bc6610196009c12a80c9011e02346a4837510a221dc49489391132172c1bd8e4090a32144065802704aa0334047863d1bfa394c71d85cb10e224bc1bd88949c7738ec3008e4e9ca7394c3008e869bfb032c0138255012239fc6fe8e471dd20d344384e51962e1f7a642c08f011a32126e2cdc51c4a0ac47284dfb9bf648c633f86890cfe032c0478027011a48942f2866b06e605aa6fdd2311bf548ce267855ea463033406580270c7a0954916ce9d0b9239126fdc921019200942fd88af013e050c4768dfb027a21c2915c08f1cae024474a8e9d0c023b744944b758c262dd26d1cda3066d489e017802d0659487e30985baa43b184434c48eb8ace0f6c4758ba681df03bc05642358b4608d45d3521b84a60e7290cc1eb04154446561822d13d5291e117822b148d29768888a5c896f11bc0788491096d485e21a89bf81e211e44df46318c6243da3dac67b0f6947fe6ac8e890c9947a686d8ffb069a44828f1c1e71b410a1637b8284a3b71ad438e51d9845e0d5c8e5c31d10b5087e17e9211244a087c19f47ad80321eb28e4c2fd00050c96192833ea38b18542de51bd81e6082a865c56707b613ba69cd0cb1a7238da865d0cb04ce098485050cba11e09cc86550cd8d260b4478b42db85ce0b8c16d90cca3771a3c2b08698a3731a5c16940eb808a03aa505ca0b045e27828d8c05509dd46b61bd832106c91fde26287f6a2bb184c2e15151820e042c2ac514f8ad213d2877c08f05f643da769c1ab034a3b4a876c2fb054d43962498404a04f159c27b4f51877e16ba7a7cee921da453c2e7915c9dd33ba487285c721dd3ba62e585c922a13b6676c81a9034a3ba276cced90356409a79acf351d7d29ae5358eb29e7b006c03c4f3b9d863cf40d38f509e733ce40d38f4c9e6b3d3c0d38f3a94d73cd40d38f4493f746b4535822b13f546b6117822d13bd233646680da9dfb099c77e51a3860218e28cac33d0e79461e8c3816702a23fba8c3d1951be521be8c3816710dd46560aa8e68a30f38cc0aa8dee8207040c0bf518382a23cba8bbcf2f1f5a14047d051758bc609228b7c35f0d191bfe17486fe9ae7108c6b9515f874a12141f950518922414284ec0711bcd357e00b915e83ef07dc0a3415d82ba357a45bc8b7213a375a6afc1fd02c2357c6ad515f805a0f928acc02f005a0cb43bc51538292054c75c494b81ee252a8a2c999132a15cc4c949c792ea09344e3512d843a0bdc912509391b2096408880d502813f7e02381329e4f051c0a280c3002e01e224cc499075e010a3a7c27b1ba918a62e383f70e9e18a26cac61105a1362e08281449ab30bfc12c4d4383ea051a69bc11f1a6d34fe08e84de9a2f16941fd85e4911f223c26f4cb380c64244086803091c3173c2e4912c91b70a6c01048d9a3e2095a467c043005e095a3d5c1e30f55231621980f711d122de0ad81511e4121ee2b08d9490df05447e7485590664c62426c821106733cc64d45cd845e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2c6e2417d888a3afc05c8eab01fe0bbc1798eb51d760d3421d87aa807b364c75b80b91d56078c2228ebf0a020b7407f82f5040200f438d817d069a3abc0c1c3931d7500f60078ead005a00ac04380891d6a00f4760417d9b263adc17a820101723aac0f184451d7e140416e80ff0e36083c8a9403d893a0a9c0cb8b8e801f111475f80b91d56016c16e808503b61294759800f1d6e05f407485c5007a3b14280848b01761d4472983f708120e8475e82671d0236ea01ec2131d760094007801f02fa129405c8173215a111475f803d090a3b044bb85e4807b084c75d8025001e3adc01e801f1a9203a412780db01723aac0ed808502e6016c16e80ff005a005c694925d071a0d848368183022e150c2694213801e3adc2528eb301723aac1a68212801f003c76480b91d56007c0128d4905ea389c127c00f092e3b220bec00f1d92125c6a4800f1d923adc01e8025003e05f406d4213807a03a401582130a4a0e047748eb4842702e4755801f004a352428d403d81d2003c76484a51d6602e475581db088a3afc07f8d4906020bec75d8eb5069a0d8c01e85250306122c2a192d31d89003e2528eb30d66003c06c84451d7e129475985cf01723aac0ed80ff1a920bbc1798eb51d76084c7238363069a342427c87411d8a1be492e8e0d0305003e2228ebf094a3acc2e780b91d56003c07485d51c463ada007c4a51d661acc05c8eab094a3acc711800e841f0d34704400f888a3afc24680b91d56076c16e808500b602ec3a89321246e129475985cf049e364c007820f1d6e0fcc758840900e211346dd45d5888a3afc05c8eab01fe007c0128d4901ba036c24a84911d8a1cfc76044a5894a15f6015825689a7134c5c2438181723aac04281db05ba016c1c0452581723aac04281db05ba016c312451b8906146677280da894b02e42228173094a0bfc77144a5a15a069c2ef8669022d044e08981150bb9122605c8eab003e00946a487c901fa3aec67b834d1d6511162498017088a12249048dba8913111405c8eab1a92329c0a88eaf01f612ec25a87c70415111605c8427085232d221dd2351a0d0a661788ee2807b1bb401e890482ff099c6aa40b9817205fc75b82f11d66356c73f8dba82ff05fc0efcdbb05023b1a0bfc0b9018a1f4a086c543171d02e605c8ebb1dc63acc6c98eb71ab636ec1358dc481730434756810f01fe00ac1bb80b905321bac0ef84a3093a05fc76241df9dc63acc0128ec71a9209a41378eb71b8636ea0bfcec103be0d8c0bf4375971e114c2b18558853300b408781110172043475681dd010a0b747718eb300ba080421d8025003e352424180db05323b1422280f71d6e099c6dd4299994e122c75f85d51b961b2a100c01f004a352406e93028173043475681dd06ee043c07f801f004a00ac6a48ec90532037406d8493092a124475f8ec51d821a842a280b90eb61d140bfcef71d6902e624a8ec509223b042a280b90dd61ab40bf857d034608048d58eae85333b240868ead03ba3b8c759805d010a0b7414c837508764a543569291091213e42528ebf1a72212c75e84091d0237ec6dd44a589f20434756802d003e00946a4851b1d8a1d0c2a185451d82222c2528524891335240a34375821e0434247848d09123b1475f8ec10a32126214ccd4905321a0c0a342999d92043475681dd06ee3b8c759805d010a044408782dd01fe00b400b802b194e19bc2cf8ef71d6a0dd410983630e1a1d2c14c82a90c023b0477e843b0dd6060c12285431d62467c1168ec50d422e1a77ec10f021a00b400f80251a92120c247848d08a63b1475f84a50a321eea386c08505ba03fc38692a70dd634a40c1848d0912150c75f91b31d813bde1b782a68c4b4c8401e86248bbb175c2ee866e9dd30d841534ee581f603dc71e8eae85bb0b7416c8ee38056489216eceb3003e0bac7648d49092e0b72767c38f1d6d389e6e18e2701b5388e1a5834d1c45342617585010b9e3422173c2f526050a5617382949d9703dc03e4e87a46e341a73fc26f1d8d352673f8eb31d0e36ec7638ecb1a923ada765cec71cfe3b0e1348eb29d0f3a1c763422384460a9a743ce7f04de3aca074c0e901ce3abc3158dba9cff030c06a9225003208548c58dbb1d6209ec7634e538a020fd271dc2bb063135568c58dba8c573b1c04e862b083236da664c4291e7a45ea315ceb30c561ace6c98eb68c573acc763839504da3ae2005c5c505ee3ad41788eb705fe3b2402d82d919921acc005862b0c823b1a005c0d901aa1a8471d400983c2016c1a68007252a1c6c971800b049d001e00380091aa90fe627c85c508120fe475f805f2689391e16c82f105e63acc75d8213069a342612792351a1138f60a88dba9c7716347624e279b7603e40a88eae9c473ae4704c38f1d7537f61fa8dfb882a3b1a6e5c0fb01ee109c7578dbb02ce3b0a6e3c1f90b1937161c78eb89b87018407a80da9b83021c172929485bb0b741718eb724463ad26dbceb104ea3ada6c9c2691d8d33f62349050996b32d46dd4977891a3b243df8cfd095e25da6adcec71a93098c1298eb09a73173c1d0848d07ed234630788d09a6b014c09745158a2a14343374d3182b2058c0b38f1893cb030c8c54947928e0abc1558ece928f3b2c1568fc8927f27944a3811f127d279608d811d13c928fe2b28a3e8193) (ReplayFast.packedGroup 6 0x286236ec13d06a5141e09e85068daf17cc4e446cb863e0ce235ecc8d0fb51ace11786ad8bde181e303833a8d370d7c409833e8cb3416c7ec81511c7d191e38182868c6b047c514444580be1112315d1cf073509de12182470c22481212fc27704bd1816180860503f20734969818f071918962518ac68c0b15946d345dd8c8e1a622eac51303ed173618f869a833306640cf81f30aad16be04989471f8e0ac47f245a5803200ac0974595950a0f0c5434587867a29ba2bec7cb023a046c55140b181da02c22aac12112e5089630682248a9b121c65843658c0a339c1b245258b7616847bf451b8c2246ea28cc04d1f45129608381e70335107e076804d0159060e20f818309d214fc29d8c31174607fc2948b1b094a2ad408d835910421c943608cf4894b0d7c210c8130681107e0c184e90ace1584294841f17aa2f7c0ff8afd056e04f40bb850716b62a641af8d0a883f1584252841f12761104262853f176615c48b287810e2a471c579441f894a13e40c185610ace14a42048421083e313462c81ff07de2c9409e8e6b21ca051c22f8fbc8a0f046c1ac816d18d6208222fd1ab0ead107e22084c508be15c4636859d07de19e420f854d02e605dc5c18b2f027a141c3bb86dd0f5e1824146837306361962269c8ff0805107e1f787810e1601c42fa841e88bf13143fb87810efe1c543c7850318da07fc2ca4421894a060c27385670ac21a5c294889f084221cc63383bf08be166c3b087070bf63d42210c1ff09a6314c2cd83bf00e217ec21086d70b5d134e22085710f1a4592252c1830ac214a46388c5d0a7631040ff8571098a16543c88715238e2cfa0c1c9db0ace267c2b089c30882273427385290a7e14ec4cc89bb098a15c48b281830d521e041df89dd0e2a27446dc850313ad12265398acb156a0adc56044738d4a2f7a13bc8b704da09da12fc8b704ee09ac12f8e36889b11342398e1504c24162239c27304ba384a226d04b1c22099c82444459a5e123435e443b8c2223421fcc02b002e09121f9c5671afd0e06846826f1c690d9e1e185cc85ef0f0c2d742e7a24244141b1904485bb08bc42d42af823a047c4b042ad855a047408f8968855b26b408d8aa6854f0a9c4d1811b15390a9e08e811f12bd0a66248846f08a90a56048849b197502d605a8f091dea0aac781424f8ae2310a109cc210aea311a108cc4b184a317a107c80b041e3f040ab8e1e841f05940a98e00840346ac2c641df8f6e167438c419786260e5a0c1c4410f821fda0bfc3d1204d04fe32e865f16f103fe14791ac81d3081c0dc81472159037607880aa81771a4448440b9860232f205ac0b522020abc85040b585620ab484b407783e2405201ec47319a1001e01e800703bd00f675b803d1d8d01861778e3a807b001c6dd826f04f63acc53f8eb0800f001c03b8eb6800f03dc0038ec91d8e00740308d49092e00f203bc0071d923b1c00e80611a920022025c04b231500f606d82ff1d85001e76380070b8a171c75f801f81ee3322003c0071d66364c6ad8eb6800f001c7638e891bba36da003d2f31d7e123476392011d7a10341d083f32522017c30d801d0c563abc03080071a92179c00f8049042a00c42d286351d5629fc896921103ae3adc75a8ebb01d2370200fc61b25e6179c8968ec724023ac476592f31d7e123475e840d07420fcc3a492a701ee00746a48eb51b6e084467b82f1092212a4760831905520a52007c0492411002e20a8cac801303f41734007888a3afc0078ead000e122c2428ec50ffa3b02003c0b91d56007c0128d49000e3b1405a80091d92128c28c400981723aac00b80bb1d6e00247578151236a36ea004c0b5000e3b1405d8eb700ee02e4755800b1d6600f416e84451d7e173c00481828177002c6c98eb2816b01dc0058eb3088a3afc05c8eab05ba02d406e8ec90b9e002405d8eba816b036403b800b1d66001c76284451d7e02e475580ff016a03a475b848905ea0bbc09f8ec91d6a1b7c2e78e8681bb01dc0058eb301723aac16e80ff06020bec75d8eb503c20d3447e407780163acc0038ec5088a3afc6a484f900ee03a401e8eb701b2122417a82ef0b0e3b2475a85cf1a0e36640cb407781723aac27c80071d8a007c012807703ae3abc3a680d9102d02ee17986b280ef02e4755800b1d6601dc1a58eb901763aec6c98ece817702e4755800b1d660d3403bc0dd00ee3adc062800b1d66005c0bf407780163acc2228ebf01723aac02d82dd05ea0bbc7648eb50b9e021c9178d068017001c76280b91d56016c16e8d4901ba036417b82fd05e20bfc75a8ebb1d6e3b2404381e101d202ec03b8197112e002c757862b1b7615f42e280b91d56016c06e82f11d6e03a416e82f71d6a021c17e8ebb03c24a5494884451bfa3afa005c0dd0afa0bdc75a808705ba0bc475b80e901723aac17e8ebb03c2005c0a8800b1b760fe49044197801e3ab42228ebf0a8615543a28ec082fb128c40b40dd800e3b1405c8eab003e00946a4874d092a3abc06d80f71c7900f600f80251a9203741b340078056001c75992571d76001c75982991d6e03a405c8eab03c611142b7800f1d5a04540158257244a3814005400781723aac003834d032e3aea003cd931d6e111475f803d1d92173c0be80b91d56078c28082dd01fe1754003871a832f364c75b80b91d56)) (q (ReplayFast.packedGroup 6 0x170a10cc2190b79389e2b88c6c9c47452c38c81969c3f12bc25380da9c2b11d44224245805e006c1224e11892e1924258808d07352bc600b80ae91932bc46224189840e15940c488c88b07133c2c14e0d89e210b427a4e09818646da702cdb104e1380625484b101b516362c681f30ab9175e33485d70a4d37f68d884f089a31a5c32642a189a20a826fdc107025d0b0e26182c32631373630789229b971f242b9857917413716054856b03992eae3538baa9b87357c0094dc18efe0082283c1ff0a5e141a02ad15100a9294e1478a529b7743b41694db783d2051a165c0510595369e2b48c8709e2133441e4d9990de36566c9905302b23ed26c9c86f1c21008e262867d06b2008a41ec83d039d36368c390649b073e443984cad849a3dea009c01319590236009808c928f004c4a347af80261eba4edc01313b5274600989d08f1f004c3c7471980261c6214ac013052906f600981bc8543004c150462b802618aa6b6c01324b5002600980088173004c05c4a5d802629725a9c01316a535960098d6c8c63004c3184d5b802643ba14fc013053d350600990f6996f004c65b4a33802628ca1c4c01307111e8e00987a29237004c48d4b75802642424ecc01316e9263e0098d8c9103004c440474d80261d323dfc0130f7d25e600991ce81b7004c06d4031802600c2496c01322cd24ae009916a921f0f0c4c747438e521d0a478c6170d3122ce4168ce49153130c08f890f0ecd229e08f835912bd2286293854090d345348a48545208d21867788f9e90af1c44496483da0860742412c56317290f2e1e591f28aa70dac929451f8026049c4bc441799e6034a0b2ce0302ca3f0a0a9c15702a638821dac23b0c2a2762069c31d066d030685b8ea104c243c2033c2671fc101967b78dd704c23d72009c01306b63502031c0970571008e09e831d2049004e011801300c6200c49840638026019403188df0a3e20f43538861125623c409e8d828027008c1af841700ce018c41e851f002603042b788690a4e228442b8825099e481c45440239ab6105c1da88a70aa620f428f86a90ae222cc45485610d32034c0118d85234e21ca6adc3b50a7e1a341af80129aab04740ff824d1e8935262f78d6498eb158463a4d479dbe3e1269ccdf104ba37ba697c44d230e059c0aa886f04ba37c268fc2611fad345e44c8f0102b216ba44ac89520ae388413090609a1302bc0e44d07827a3efa638cc7120050d26054861705ad04ae095914f0cda0d021a3c349068e3f821a5c34b21c533de80c850122a933d61398e488ccf31c480041778af215cc0bb89b2834f19ac33086670cda17948fb81a699cf0c8418f8a6899b3184c1ed85671a8d33568f382291b3933261e9921e997f47fc1268e4c997b09342fa8e4c99771a1c65ac65d0b7d32c62b484f696f3197432f853f16f1315e4e682568ec71d8c1a949cd8b4608542de4811a0d63fec0a88e7a8357291c88841a5834a20420d4c9bd136615e44e6408d811a315a0d2c1a9035606947684ba7a1322e9c55b4cada2ce13d2653c3a118dd323627f84fd222931c6638850109fa44ea638d13d09fe44fa637c05f091a4a4a4a3c669128d31ae1d483d308a531360ac905e829b3134738814d1bb531360a581571f11045e26a8116985b2bb459483ef16212f5606180d709752e9e565857915592bc65788c66973f15cc2b88ba286970d2c8024b8f845a3362466c8cd000d07d60fa8b8583d20e620f7c1c91a2207ba5a6c0fd09751bde37b828a93b718544ed83eb1101256e1e1895b05ed2b7627d84fd1ffd2aa605486171efd25de266812c8803432c3348ba6833f1a1c29489770d1104560cf92531dda045401680d70802149a551c1f324a52a7629c8cf4950b046c4bf4a779bb605647924a5f82aa37324edc9db0b7528fe66a89af02362aa20d7d0f923a206ba4edcb53047a170a4e8c3eb2311272652f896d02422b724cfc11b023a29da4bbc35512bf347c8f34947822e06f24a2cf551ba20a047a348e59eaa23947e142dd863e0b7249dc2cf04b60582172c2e905ca4302487ccf3067106660cc855c920b1a9c5d247418ac21d0238cc0fb0e31174e33985d2830715a40c148ff8d22433247ec691197d00060ee80009017099c40547cb884e1f2a385c0fd0e15234630b892284e3496413848b786263652458c6831a2d225e3088c6e90e715845a6441f8382107a425c43319c512960da84a483df07bc91444a18cb6198c31985e509421a3c8d991a30019206e308900688a3361422846038cea180a405c30511611ff60a78c2c8fef1a4478b443f8d2210fa3e9c3a7076213d23e5c4930ead1f265cf8ba90aea2e923e0c243048e085c8dc47af80a6469202ac12d0262015464a47ab881a34ba3c8c1e50d42206a269c65d0cd6198c269478f825204940de478d85fa09623bfc61112111dde3ad80208ec332bc32f91ec8eb7185c7a54751842e43b213bc611062609dc637474b8cfe3b7468d8d9f0e8b0bfc423420183da08023a1c3211a011d0664a8cfd16991cfe30b8ce88e3716643da4719892e02e2386c5f5049a43aa0d7c121035d1b2e2d8882d0d951c2e24b89448ba7167431185d28b07160c51f4703845608b456646f987a635f213fc27f23ae2e6c2988bee8b5f16bc4a38ecc8ddb167c48746eba44e23fa36fca150d4e) (q (ReplayFast.packedGroup 6 0x1a0e3418d6487030e0413d82631c95332e0618cca9e770c1c84f4e6585c2094c16948a5914a3a12722cd3d1c8a097473240e58ac6039279cce89073532a60278ca89e6b1844062830d05f238f423d82d28987130c4d084c51345251e3358946864b095c6ee83249e67350c0a381e915f1130e26184c113613b7e3b4872906a5004e76f80129e4b08dc1db4efb849a04f47ea4aa9a356464217ec25905fa2aa276cd0571fa6054471b4b5381fa12d21dbcb53076d3ae67c78ffb029639ea464c43509222322554cdcb073522662b58aa88a3b20f444c91a083270f0428e41178326045a5adced91e72001a507c7fb082a36224cbc8cd1eb522660288a0e9093035442442f787863bec17b425581b209522d7c5af02962262487c991121e265a240cf950901283e41e80af018647ea2e8c5990ba2325c2d848c981ee12e211cc8c9047116b685491390b5a45024c6c98d16b6025c507446b8ab211ac2af481190223052552caa518a5147e28f821095af2b5c2ac48118d4e301a0a9c1531021147e28f88c90bd6331c75c48c9842631642b88c3c8a3f08e42f588c88473084c6364233a4260e6a079c07d018603d407980c5101d049e09382330472147a78cc8af096515262a48b9a9e2f003421e827114fe0042095c35f10ce04aa1fdc3fb034d07560ea81d70492296414b4ea39dc21fe26e0cfa91b823a8a6cbc42f081a07ea6a6d06916990bc617880028817102c6cb49a98f9e12ca0d2c1a51b1123966b582611a99104e73482691c9110462a28e9e881723940ad918283b3193425784a7060207644d480da808301042098411081535763068e6711790a866ae82a100613c266e9825d1ba90f9e01683e69af711dc3d243f386060f1412e833082d336cc259412b82d20d7c8b7854107e604aa639d01702963e9a612c5690ad60f820b4c35f02d124b6140826f222e176c87841a5834a098426748a59c060d3472643f38d121a3433084eb068105a6346816918e61a2432d866107e60d0427486990c96117c749416982d222946124785a3e618a4496416998e61e148b781691e111e166bd819703d61e12784cf091e27196c3444f098d121a6433084e906812eae5d58d7a82d3185c259415782ae435c0ac8fd882af05a40ab8fdc9e071a945fb4e4f9c9e17242e5912e9c9f434c2e390dc85d70bac72285c71c9d3a7624b85e69d2b2e5c3538b949d270d7c1ce4e5f9b964892718d07b1c623a8a6b7c5db24ae0e6a67accf51ade38cc133909e99eb431c67a908a9c4742dc88b82731d41351e71182671a8d388e7bb814b1fb92ed633083f8975720a4711489388ea224a43bc4591b610bae2e4887685c70b8c1758e5e88d711ac40a490d97562ed2428c851121a3fe41a690d882cb0b8c17582e9220d054e0a981649d1700b400d812e9c63054480c4dcb818a0354105427d857609f25cfc493169918067188e390c0238923e4cdcb0f922e7c5d94e5d9762395e35286a91765395672e8e55081a395a72ace551d2618047454e579d2a3a743008e5698f31a9c63c4e5d9d3e39743008ea88817104c2054efda2c6442c300915a9def0f6c2594bbd8c261e92452c0d911492ec65de8bb0914b031c8d588a4849f1aa46184211849e0842776cc2f0d4e310a639c35f0a821a32612cb4d1dc20e72108cc2f18e615e4108424f984a093c1084bbd8d4e2ef2774c0d925893b9689790dd0b9644da743cbbb0d4e2eba525d1ab1dc10e0e1ce839907060bcc743491b86be237a11ac11d0bd616644ad40dd8d1e246a009c8eb0c520f6c2b386131f263dfc0278013046a03721d4c4c914960ea42ae4ee3a6262b7a692c65309b9322e2ce86230f69313e1268c4e9237185469247e184761f84645833f07920f6448d4edf87b631d2525c4c9149621ea769c22f1bf13b4609e8df4990701f46828ce319053b3e12b801924113b360a2815c9d9304a40928b52898f484489684c69d8f046c19d4d09823a047c4ac4a5b828e32ac6c580c303d234224ecc4bf23e506460a28147021e296a012c0250321175e32e85d690470f344ec435986b2208a2a9c1f10aa523f634a88fc879b16841e64045808a4a6a762c1c309d204c2022c0170bc61a54348868f008a011c41e40e9838603a26b2c6911ac9077e31181de8a4b184c2924cb3962e32ca228cd4f08a128ce51981269d87362c0a28327068137060a590189b5f027490d41898186062268ac1f9070532a61638ca8970b051c6a18b8494d70c7476048db863a2ba23e8cac70019160e3488dc0853f331c46441879b5e131c0c388db01b506460168017053e2dd414d819101b5133e5358ed30fa2408a109c2130ae634521dbc8811af90d162c184cf031a0eda159c2690565049e19f8345024e246a28fc51f12360d0269ac0c50186031c104838d0c551e46247879087f30cfc1a083f91a691c6626883970e320e7271ece3d05a13b0609083ba9d7f03b41694ebb9d7622f275ec6170f493aee07882d29d73314c2b88c389d6f1a9c5764eb58c5e0ff42f343cd879a487a759c04f00a60742758c59f1a360e9c8164eaf87b6487a6cec11f1b3a20fa756c5bf0b8619a48df49d18c2a2742755c0d51d0f030c18c4e7f81fa0c62729c0c501b212e2702ce05001922fe12a88bf1e25391e06280ac9c7b3ecc16942198cd6086271dc00f1d02) (ReplayFast.packedGroup 6 0x10cc07d807c8b5f07d471f80fb0e5907d603481fd0cb207d403481fd0b5d03ee07b80fb018616be82d8e3f0cb2056c0ce8f70816f273405b457b86be3ed434443d38d4242f217cc3490ea22212080d15d0c2a01e4699407f9eda379c1308f7a80f3198c64c8615238a16ec1e9847905f201e403f80c502020b4a17cc4691e2d07560ea82bc819b03342b5861505f22f6a066c091017e0334414857a85f30f3401882f9193e041c6e242f98ad6185417c88850d320e5478942f981520f342b58615057616bc06c82f9171636b22bdc57b07a612ea2d7c1010d31140e805869889ff452c24b8ac685370a6c16944b782360d640ff9002891b16cc36d8d2488ab0d6c58d43879bd63acc1c39005048d0e1e4a78242870b0e144ac811d150d0e16684811b13210d2e27f8cf4868f2b7433343018a62140a158c4eb2055092609e8248852310248724249881243948088db71b163c9c83a8fa102b63a6a09bc56310ae04da09dc5af01730ac44cb408b80321f5202fd1e9068e0d2a01cc7bf0116181201bc62b0412036a014ceb30481001600d802d005200bc348868f000a482401c80370c7e017c198805d0276003421e8db1242a3ba45e38cf901120f140958dbd11fe480c154824906021efc05c8809089249d4960848706110926349864c8277006c016802f086e092202fc63f0d1e334c12b92570bb648941c285c5040a00341e2849101aa0bfc0438437258e112c040805f0b161e442244037806e00e400d9209005a00bc09d8db10022092665b8d97010104ee00d9209006e0f149778330806f006c904868f005a00bc66985db24ae48941c283c5070e081400680d501b20bfc9638437196e47f422a844b010210bc124845b00be123425b81dd006e0a4201cc01b241200bc01c8bb10cc6196c0fd813b0942112c2f08bb68277176c91283c505fe190422540398cb61a244ec801b24121a4401788b1066200e443b86268073006c904802f13b222c4198868f0cc6196c67d838f007236c40088205070a46cc04083630bca172c189813b051e285a67dc9d90036482413483c491631a4c2ed90b5244921de331865b049609a445885e510ee0f124ecc01b241207ea313cadb049a2d2a1fdc6931c7607ea150c02907f60a8219cc12b06ba33ea194c59b04620ce4194871d077227643134763863a09343b186f49c8b167c33f902d108e036417f83ff1db9390644f88c30e950a162f98307049a0a1437a436586f60d925d1c11f00dd2e865d08ba29c370c1c6f74e0b845e440c38987210e0e40c432a880c97431a9c5d04df38ac635fa6f7c22b02f50a0e27d8501203109b613682831c8137b673890cf04de44825e2c9af145e025c5e24a99953227ba6cdc975012e27e20aec13102b935d63068f669ad3421c2ac4d3da1ce13f47ed4d319d7e2be22d0cd7d0b422052242c05f0112121494a4ccf83a207340838fde9713279429e807d2412030c00b81408a3b28a41158aa0899b15a464383711962133428e42a380420a8a552c78f229d29de73b8e790a8a382a14fcaa5053e30e2233c88b00810a3653b840d0836386a049c3c31b3608a48a588b7112e186c1468093199e2e242334c8d8dae476c4104aa5853e2a924f2c145028e005c4f24c71a22e32347f884fb1fd913fe6388d311a7a097472284ff1be134f671784ff1bdd34c669e827304ce35d2650c1631ad2297e0ac8f1c8ffb32846988a5f0ffa057c6f64a5f9a62297c6e84d1fa16e445c12e90f098e3409427f8fc91a3e37ca56ecadd18e134be6978cf49f0303bc0b04e5b828a421c00b802d0f7937de7c08e5b02963f9a53bd06f082a386218ac61105c201f418a82d68e5f1cbc53b8163029e37da209c0cb1b82104c0a781631be609a46f844139a8e104a6e0cdc1029e058c7014e83a25a3a2416743e7802e0f9a725d0e11d0609bc8a14cc39dae13ca424c2e11c9601f20cdc8490336330a81dc613191d4096722909aa0470f6c8ae5021a1a6122c86c5015855a28fc310857c9f6717d48aa4da19b420e62411c5731f6500c61f58031047a208a803c6a7172d3afe75f8e3c809f02ac00b804f1045134e26986190b7540165cc854a98fb1a9c567443f887e0c0a5c8cb910d4e1aa463e5003a3a206ca6d0cda1072d400671b87eb21413ffe117822d13c53f96117822d13d1120624084b2824b04940e842b1800e23341588f7c9fab1aa415647d39dfe1f4a7e3c6a7147d093e352824e97072e043528b829f8704a41eb914e951f32ac56b479787822a3a2f6c7970bd93ee68fc84dc8f7b1ef41f284f29f233e447dc4fc1811e022c1694fbf81aa035c31e4977a3ea25dc0bf4fbda4960e6221fc43f07893ed632d86989e0b00bc782494f8ee240ea0e5cb31129e072a7d9c5751361236e18f88da819315e406444dd8786137238dc6210bde1c6a3c2c3db0f090ea62b083a89da70d5c76943cb89960f2a5bccb7923d909c6347917f001a41fc138930b0e711e461768790888b103422242a783460a9a0efc67303bd01562b08055190d3e8e0e681d1020e33e27cac313116e225c89682e102c13e4e1168fd29b0f20b46c34f9187860efc5ce4f89878616d254cc96b012e2a627b7c78d07353d6e00d87a09d9319a4764914e9ea33db47c382731bcd3d1e24b80949e7b18546cf4e4b81ea0b5a6b2c1f301b5)))) (q (q (ReplayFast.packedGroup 6 0x44c459d86610a7e08a422a8341161a046464d876f0d8e1f6c6728b411756280a11bc62b06aa0ed4099812b0d122de4401869b0cc2197411f8237068204646648627076e35f409183b90d4e2bf422a8a03161a25f426081ff0ed918ae353862986ba29ca313c6a70d522d02302cce1107d178675783db0c523b222ced1a91a161cec08380e68b1b1a9458d457f823a046c531454d8d4a2aca284c55723f503ae0758cce8a0b0ddc6964365849a002a176c6890d1a197434086f91d5e1502172c59f0b7627043a54261911e256c13d806e84773dac7bc82611bc9033e5a08b3b0c3a2cfa064c0c9144e2c0c1b28c07190208ec60285ef05ca2a7c11780cf0626184417684c7a3fe423a067cb0305ca2a7c1ab831d06ca301c11d8c05019e302a172cb0306ca32041af832505c908ee0648a27098e2a7c11d869a898f0324513861516060d946408c071812131c5f7809f173617d403883eb04ae393426bc00f1091131e1b28c070b3a2c0c1ab831d0cf6320409e83530e561c7c3e18359098a26947cc8bfa88df227c6cf874b00ae1eca1b2cf3712362a7c0648a2716060c4c30885770a52252c6068c0906ca027c25584b117de3ccc5e0813d0ca20a5c5fd921d0aca26940988e3d023644b406543658192289c3088c0912362a7c5cd8365180a0fee44f8d9f0e96015c1d3827907c50d9658185fb23b10bb660382ed1d260e6c1ce8a9f06ee0d54581867b19020c743b242ed980e2c0c6ee8c81013a0bb45cd85f500e23932176cb031902377404e82ed0a7a2fbc6db813d1fc23f5c1408df085db2c0c6408ddd06b6002c1af809d0662032451382ed180a027c6bc8db70826070c09842ed960632046ee835b00160d7c04e85ab1bd601ec2c3841284f301e470a41df864a002a064c0c91e6d06e62ce86230371032658181df180a09e45cd85fb01922a7c8ec8c0884f3032454f81df180a08b460682a9013e2fbc581867d06b604f44e2831d0ec61c7460387290eea19fc2bb835106a614a41bb837b0d3e092c2848b5f0a0a0fb425f85e710e215fa064c1df180a246c1af812b180e1a242f780c906ca2c0a0efc60d1606077c54f891b190247fc17641df83be09e4197860d05522e6c2fa8c070aee36e48b48e410876015c90189f70d1e1aec5c58d4f2412491c39c8bfa84f30cbc15482790cfe10ec1d283fa84f32c0c37a87230c5a0d5c1158c07190209e41438071173510ee306867f0aee167c8b483a50e96480c49c85151c8909166268e1283bf027c5f7860d03be19c433f8c07160647fc64082ed048a2a7a0efc09f17de1a241aa83a5180e19e40ef43a58d0e18346dc83a3884a1d2a0efc35f153e077c58143658cfe301c6408279153e0bb61af82e586b6002a13cc09f17de19f4122c35703bf04f43b140c98cfe47fc606824b013e2fbc34b860f0c1a30245e08c050b36091432f867f180e188c0ef80c9086e2fec2ab84a901f509163068c050c1e2f0430884bd144e302434b8c0d1606027c5f786870a52194409e8bfb03ea3fac1478b5f1f26131c12141f58e2207dc6b441e5845a279a0eecbf10a6a30a20dcc28f06420d920d0c1a103723aa413990be83730a0413a8e3883434474737827b2145055e00588e11dc904be7d7901f029e4582096c36b178d03ee2c6858481cf04c409780532351026e3f083188123128c06d405988761a62005c1f520b6024471f800b21ae055c0b181a11ee1002e0738ef9012238fc06f8059010607d482d80fb0016082c8c081d303d607a486c90cf1fb2026c2048427085a436c869902121a214041d083f125224a5417682df05ca437486182790c92018204dc1f520b603ec005820b1a96024471f81e91fb2052c7b8812b1d8a2f546bf8e6a8017039c77c80911c7e00d406f80fb034604b40dc84bb0966124c248849708b6434c86a90dd01360e9436492910016436a0dcc12d03ea416c0488e3f1a9606e40ee87cb0ad615320eed0dd21b6007431f80e71df2024471f80df00b2020c0fa905b1c9e09941c990cf0f224364187874c8373024471f870b08dd04b60488427085a04b40dc864904c906e625590d121a6436c0d180e71df2024471f803501be43743d587492566026c04c845d055209e486a85a1048a2052096c42d21a2109c86983a121b6007420481f520b6039c77c80911c7e037c04180fb1016430c13c8393025a018410390cf206a0b9400481b5037243747b88445029607947ec85e121b104b600e90d301ce3be40488e3f01be020c0fa905b0726081c867800903ba437472782ed18dd02464a581f520b602443668f70821704c4096810b09dd024686b920121a207d482d80fb0232053c26b8fd903d2463c65883a30ad615940dc90350c0a43540488d6d0922394c4bc87188c0b039c77c845d177e151486c919d0d150e8e08c81f520b6435c0a78fd9231e039c38881ce81cf0e8c23e81f520b6039c0e28d4b0d3115363e7846fa1b60a0486143a3874611bc654825e88df09941d1cd0508661a32073c1f520b603ec10582e11c7e01644df90d103ea416c6a581d303ce07b40f581e9206a43648678fd9010a052c7b88109083e430c22d846f01ce0b7c86a83a3090e36ac2a645e183d248842898111151e16122d7c6e102e107d607d81f51c7e16bc7ec81490eba3dc22d7c1f51c7e16bc7b8815f21ae) (q (ReplayFast.packedGroup 6 0x32c23a8c69711211d3618e8ff6804f484c8c54015804e0054120401387b6004c200805302151c9e2cc8ed3045e17bc41d410b821613da150c12b1e7a0a841364031825600c40c94471831e11c238cc0711d9638da37cc6a901911a0e1af868917562ed2335c65d199111c62388c948c5718346dc83a301650a36146862a8c5f11041a142ed85da408c66c803113ee466a1dacf0707690a161ab828483b73774741410383b6040a1d9c5e30d261a545cc8029058e27fc0f8868f1356091c1d990128c0701a447241159546045227fc23f1e49061e642818689b302fc69a44d182363ec2150c6910b3e18541f585bd05421a0a227c7eb207201f21e7c68f000a418a136ce45079a480c30a80e308dd02ce30680b31b721c641e7846e84d737b41368e8504d6438a21dce6109a10c5675b8af284f31a9c579422397361a9c5ce41d985763d1c3264025802e125c1898af9004a1bc46dd4031a296125c18988290c2a033403c84af079a2ef4018827902621a646be847b0cd219ac32e82d303b20bec01282228327452c24b875709fe2be2049c09300de3c545648193001e0c521fdcddd04b622da0c9c093151201c40c942e587221e347098e4902be05546ea8b311be1064e0498a8900de3c545648193158a17d43088cbf14d1064e0498a8900de3c5456486110aee14a403882e50a4203240c983fb1585064e2fd819285cb024c544806f1e2a2b2403885771296452c3178a690c222ab479982e5027a2b0c2fd8e02812701bc78a8ac90c2212ac04f8a691e662a54556813d095212c421d8ac50aee163c17287d70a5203245618861012510ee534806f1e2a2b2418986110b8a09348ff8fe11fae17bc13a828115863f146f8823d23150e9631f8f1e855f19fc44f846f07461a1a059d169079a3912037cf1f0df22b142bb8a6900de0324290858f155a0abc5448ac30356090c03885fb027a38dc5c48fd280df01bc1d38ce714d21f5c37c8ac513d60a3c0598aad098219f41578ac30b361c9c39891ad15950abe33f91690c1a0e949018718816729a43eb86f9158a01bc4f583a7051e15dc04f8a89159603fc3988707089e2b0c6dc9169087634346b8406f8df22b140378ac30d2210ea037c0210df22b143eb806f13d608b40108acb12c21f5c11b8ab70aee14a45348c890192136405983c10ed22a243ba809f0c062ab2037c9eb12c22a5404b85ab0aee14a411682430e9a2a242c780c9055e01ba3a6c3bf0bf63bd443f90ae8df317143eb89eb0df22b0c3068acb14d247fc12681b9074e00844b0873b151212ac5bc8a951b5203240988097055e001a39dc4090bea01c471d8e4c8df31f5c4f58a6915960c362f78ce5192e322a14dc30d05351a7618f823126261c8c38e86d3259a1fcc34e8eda8def0d5c6f746c98d520e9a32ccff31cda052c7c344d3860e08ac37b9030884b2eb404f8c2a874f0e9c5c144178bf208bc2da882d066d0e9e269842514fa048404f83a70b1e2da45bf8b7b0192105c117811f09823ee45aa44d382422df404f84d316d203242608ae1084a29f46a4865916f5109648d835f16fa2b84192836482431cb45c18121074e2df2090cb490bea17145c181210e5a18341248b4900e21be471d86c91c6d04865c18229025629f4090874d0e5a183412480cd2012170c5eb805110350486212875104521cec09047518e5a184c30684b28e771cb45a48d9f0bea2df2090c2490192261c090872d16921cec3a88e3b21391d4639686150e9b08ac504473b84920cbc0984425825629f2124c2490e5a18343f780e30e32134a124c72d170204ac1248a7d084a15dc5be42498e5a09242cf8eaf096509265a4853b04911cb63968b83082e2dea396c12b14fa2b845a48b7b16aa1c361df85fb045e36fc7694425884a19665708357049a19ec2e286e716d204f41a9872b1a6e03245bc82491691109657087ef0192047c1ab8c8d16fd0926269842516fa2b841248b6889a72b845be84d316f61fbc5b4813d049a17bc386853f22de19648a58f331ab23f82386cb6916fa2b841248b4889a72df4570860d16f21fbc5a484d316d20fbc8ff870c884b2df45c085eb0be22dec5bc8b48882f105c53e860f15c2246c1af8b7d23fe0d960918364882f2b843738357084a2d242fd8416884b027c3b08b69129a032220bcae123b22dfa1d3c5770c1a45a46dc874b045210941d387190fde105a38cce451b3d1be65be8b690c1a2d2471d90e51b011b2604f8b4900e2003c1148ae1082e2df46ee8cbc882f2b8409180750a520324306889f0772246c53e811f082e35da333c3131d7517b611785ec8cb329f4504865191663b4a238c4c90ac2157423883a88c83192417a8e7e8c5741d4838840f1c410d0e1a191968c53025c25b44cd80421332313cdb71a860e6a2e0c9c9067509261f782488b7b33742de437586ea480c44543b380f235e21bac88b0b120ecc2e0408d81ae030c06a81ed011a0dd222ac217124d0ede5c78a5104562b3a1dac38906d90ae65919088846f183c7cb41919b16421c0c8412386b608dc1aa8b2f0d4a2cb45d589f90d121a04588866111be2ca4346886d06ba29a4095869b06820c9429f82291b5e046402980c904ca340c182876f0d8e05e467282b9164e3c9417681231b362bda11bc6a70c5208dc1aa8b350256237c344868d0d36) (ReplayFast.packedGroup 6 0x1d7435c839b0042484a039c6870cba197c04f80eb015e062c1b881dd01ea01cc1cd8021004d07764f285c50eaa012c8c585bf0032095c0ec8f03023e04bc2f985ef186d04be7d48f2f02aa3d52075c0af0316171434680eb05c2076c04f89e50d0e197c32e894106e207642c88599072a094c0e881c9238a1d4431b81dd0be618840974637892e18da2ccc5c505c2076c1cd809d238a077431985f30c4243ec85f825d223916461c8838f03a2072450691b88a6b2c5c0b544678232047c1b88bf6875b093418e867b0b3208bc40687950f3e1ca437986fb06a60a1c0a58a0681d702bc0c585c5013e03ac34b8615032218cc1be8c43163630e46208599101a325c36b437d83ba17cc310901f1d5205648b041dd963230dc61f85ef045e1f6a075c6870cb622bc04f80af0b8a1a347cc8909233a03ac1ca838f1d120c2c0ec81dd163208445fb8c2f049a14d487841dd8be618840ee8b11049a4184726816721e507762e28cc5130a124c6a2907d0b22242a0eccc4316362fe461885f3049a14d487940eb8d0e196c7cc919d0d322424457865d013e02bc2e2868d06be189c7e080eb1276076c0e389d101d20df43b08c43186217cc23341c79e0a34843d040eb838e07143fe40af8b8a0eb404f80eb0d2e47fc25880af06263ccc0ee81d9038e104a0ecc3130b8a1a5c8ff81dd02c207648dc44679c6216440b38ea683bb0b843aa82d6815f17141d68687096203ac2b2919d0d2e47fc2b4865d013e062c05789e50b8a1d548c5875d1b66006c8bd84671a8a192468f81dd0bde08bc85e4467853e17bc11790b91eda053c7e940af81d615a434b83ad0d0e196c3e3809f0b8a119c18b87c519a23d6c05747c58b8a0eb407586970ad2119c346838f072a027c34391ff0cba19840c5835f0f8a36cc44a881119560dbc416481190de204411781dc905b362c0f747c58d1a027c1af89f714de13360a287fc88cf1a348ff809f06be189c0b089f714de104a075c3ad0d0e196c3e3865f013e1714346835f108a06447da921d0486008426c84670c96191425480eb102e133421a81610342334412d86239a2e13ce51e862314711336170918b0eba005c00d883d1b0a1c5a075c68d06be0e6c3c68161240203ac3ae84f288cf1a34343865b108a0d7c90e82431f6a027c26c8467005e006c12b918b0c960582233c4a900850eb603a83ac88071c440ce814115e207221d6c5c508060eb42e290e4875b1a3400d9209005e095c40a881b17420d7c1d688451e0a1f3c0b043ad8d1a006c904835f0ad201041f083ad0062480c6d944039d96171440a8ba11036100c26685690d2e20b464787c508cd20b62e288151742206c20184cd184a0102266c8451906487402083e11336133240dc68d0d2a0f3c4058c8303220e4449a481599261f1a408c6031b26392412689fa90171a546418442831701d40c547f39bd6161a1fdc2d700921f02112d0f52236097413390bb013a3a920c5c5c50d1a0d7c5328ab50fe62acc0c591ff07f618344f38aaf061a1f5a0c5c68d06be1fcc559868714ca09340c58391071e350c11290f31fc2055483042258cba196c2f78aaf1afa211404992010aca42648ce88d683171a341af8ab50d0e2994126818b14f20dec87190df0bea17bc5d08aaf027e024c29a8a9a83171a341af87f315661a1c32e866114ca093441b836d06de32ac0c588090bea17bc5d08aaf1afa08944404809a1e63f840a7815902aa3dec72686cd11d91fce346835f0fe50cc6198804524111fce3528ab48fb7322c64b88068fab09341ab800a8fa71a9c1db440588ee12ca15dc39705760db212ac403080a00bc12a47c396761efe3538b288f671a9c61e47ab896611d4478476d8eda30f23c8c30700c51db63528c3a837f0f0c0df84dc8ecb047c408424f849e3bb23b0c6a50d4e30ba2a6c54d15691d6e1bd8a048ea71e3474483968e331a9c04946cb85c2012413b46b78aee0c4c44b83fb05c233d2345c7d307fd19ce0028b8a8c3f08ac51a461da6320e9a30cc571138517360328ca10b9a053c69c46079fde052c734406580ca3c2413982671eb117366508d6688e3235c80e40e7820e259c0da80e682b707f47bb814902b63f747248711120109161228fb6865f3eec70c814b1e990bde1978af70b9a2c9c2388aed045e0bda2e6cb7915da1a1c3f7865f0cba19fc5888c2d23822ca429886191f650bde1df82f7065e17ec2f78aed165211c42bb80c90a522e8c59542f78b6a1e7c37d82f712ea0d7476342f78c0e1a3433986070b9a032417b857716510bde57b83c30b6a1e7c37d83550b32047c19b865705ed17361aa85cd074e160c30f45cd8ce62bdc1b085cd0c3a0efc594858f15d919ce30387770dce1874594867f0d160d5442d8b2a8c3b0e9c3038599193a1b2c3ca879f02322cbc37d8673262622b41aa84bf19b60dc458884c10191181e30e8aed06ba14a4303861d065e16ac2a0856919062bb40fd87191212090c3088f188c3b0d7419784710a7a0324588811f1a46340c1d3876f0eee1b1c7c48af68c0f14ec2f480c888e31d84049853f0b1e0d741178b290bde11c44ba811b0c0d11c659588070f2a1e7c35b86fb26260e9c2c1875b01762cb457b84710c3a1d4c58e4761812616ac4fc89290a7e163c1ae8b2919ca1e7c37d833b0232046c4ba8371206e))) (q (ReplayFast.packedGroup 6 0xf640208b79026201340758395231a0a1c0d0825b1a2e13cc51b40eb80ea02f4346835f008232ec5bc813124021ff205ec68d06be010403a8b79026202ac0268599017a27dc0a2823d01d602742a6876d06f2046c161812f0be62f321bcc97112920a144dc42c38236001c09780970be628ea075c68d06be166405e89f7028a3774020807516f204c4075423d8d1a16641af80bd13ee05146ee80750d0e19740208b79026235f490080eb81d6045e1ca87fc81d704c420940bd80ea1a1c330865b0d1a0d7c0208b79026202ac02685990c2a35e405e83131e6620a44ed914b05a615b417d81171c0102f63468ddd06be010403a8b790262166405e83951b6e03aa05ec0750d0e197430a85bb07920ee411e8b7901560fac3468ddd0cbe0d7c02081310b320d5404787fd1a8632ac0a381f71966035406b80430c7631ac2af80bd0b1a0ab42be90150be6093487d40bd817a0de45588bf318420b0c5b643799e9e093457a408f8c2a19744f28e6504a6023c1cd89d1141a42b2055c075015602b6335868681571664020868d06be02ac39e82431bd6185c0a280ad0ffa01244928e64815b1a342cc835f015637ac0a2807500821cf41aa804d015a0e54075c09d082502ae026859900ea0104346835f06aa0de4034837d07a212940bf847b072a12ac05580eb187630cc2be88cd1c1511ee03a868d06be01041bc847b094b04c4023897688f701d42cc837d0d1a0d541af837900d20f4405789e5008205fc23d84ab01d511ee2be842487a3299455889e719e22aba1bec5990d1a0de44f2835506be01d402680ad0082225c30b88d105ae0e5435c817f06fa0f445328ab11536355404943d182361094117926316262fc49038c1e86fb25744d98971134226e47cd89b486f31a341aa835f00ea166402680ad00820de430b88d105ae0e541be90871956362c65781a512ba25c44db89b5098635221bec68d009a0de430b82d7072a0d541af80750b3202b423d89331d790de6346835506be01d42cc804d015a0de41be847b07a20f2c3d0437d828e12ac75543798d1a0d541af80750b32013405683791b1636dc1be43798d1a0d541af80750b3212ac0558041009a02b467a837908f60a1c6978d1707a232548fa8391094a19b41b782a486f300ac04581450b9902b612d82571bba096474481db0956006401580c5028a462c68b80ab946e161c4f3404d80ea010417080ab009a096c12b8ddd04b23a2400c80c5015902ae34392170cba33246d486150845013634682e100820d7c026873d1bd60de42cc8051828a104a026c68d05c2166403a804106be0144055847b02fe01344bb447b80821a341af8131050f1ff41ca82868157350c0a28147002e00b406180d701562e2c23d88f080a30b84020851900a23e0228cc68d05c2166403a80410a3216fe1ca81608a3314643d0802d0999166604f80748b2308bc1158a1c80bb017437f40bd9baa3ddc0b38f4480cb019412d825704b2076c05e80191c8d15fe12d88050f1a0db20afc1631a8d01d603a815e889b15fc4b7811f12a90df61be844c8a73277c4f0837b13dd02b605580bd015910967a18f6902aa3c6a0afcba1084a17d4020868d06be01c429c858d049a3b2c08c814f04ae00ac0a28dc0829f39240af814f1c2636dc6f8458d94ca046c4b84539974201c421285f500821a341af83551d96163404582571c9a09345328971162214e40ff81bb1c3a1b841ca871f205e33d22c6c0710bea379a233cd79243a30d436b8c36884b2e84020868d06be0d544db8ab1162a0d6408d87250d8230ac0ddc1ff153901ce7408ce309ed010634681bb0aee01cc03a8425174201c440a881b0b1a0e3c1c8835f21ca3b2c23381dd00821dfc48485b90485109603a80730aee10922c6c57700e601d42c68425881230f43538424891b08bc1e183370e461c94363848c8b1b01d403981bb0aee2f2c58a868d06be2ac45d0844f103601c42338569108a1c34619446797422f2c5588bf3023e14dc1de8de321fe3a321beccf502be0192145c15902c63c6a143c5cd19e906ee03a81ba83b31aa463041bb80e61a1c33f876c831702bc0f28aae815f08bc30f4073815e01cc0c586870cb63c620c5ced700e601d45d0868d031602bc03885f506aa07641b882870376119c08f828515fd0a1e1b88ba10bea288c29b811f1f510766039807517421a340c580af00e217d41aa8119037627d418e824d1b4608bc51a84b31b5a432c4058537144506ee115833b0e4618b4143828b049a0c1c58c41b78f1a3ce2075c58703762c643288c3680e703ac057818b0d1a0d54343809f0cbe1984338807305c206dc51d86a5147906de0db81bb850a16320dbcb191886119c12687630e9a04e41bb837b16de0dbc0db81bb0ff901ce34680af013e1a1c32e865f0b8a0df44f280730722082404e918d009600647e185bf04ae07643528b19186e09342f788088b0f28ec4fa8a350be60eb21bec68d01d6027c34385c506be161c6c5813f06fa0e540b08d5904b6188c0d045878d1a02bc2e28587072a36dc2098d5904b637740d0813b1476188451e4587839232ac3fe437d80e61a341af8687013e03ac2e28d8b027e077405785c501d641a48c2809f1d121a1c32d865f031633146578dad06fa07620eecf6f02c104fe12189f7027e161a039c0eb00e6) (q (ReplayFast.packedGroup 6 0x27dc028401f8002010427c8617046a007c03286870cfe37740978627082504be343865d0d1a0d7c02084f90c2e01941ca8475243e37ac266408f9bc637fc09e844c80cb010427c868d06be0b8404e800f04a60fec0478686803f234430b80eb000201cc020868d06be0d5403282e105aa0b5c44b912d072a03d40258cbb05221a1c33f84f90b0a279400f82b90a3e080c09742b99a8a15f48c942918d0e19fc31b40658c2e2344075800100e6010427c8585191e0192145d12d1d120b42144c04109f2030411c87c907de01c41488e9680cb1a341af828900ca1a1a144c9a7147e08bc343844d0cfe15f412685ef098e107415640658cfe010427c828900ca08bc744829f04750a260208f69048b14b429780c88407269c2268203045e472a11ac61703673ed434340eb800201cc346835f0ad61ddc0d980eb193e23440548395107a37ac1a440eb8d1a0d7c03981b306aa0104000856b0eee13e40c88235048a090c08f80c90a5e324c7e780eb0f8e04f41ca89f31e762c2a122c22b045e18d211ac24309f208d47b48ced1e3613f47b5849f048a0ec41d780fa848b127c8cc400180e61a341af813103663c3c04b82450ad608f41aa804102321ddc11a83030f8e0004144852b1e6d0a2629680c8848b22bc46880a9069222641ca88fc80031a341af8073026215ac11e81b30eee04640208355192600044788234847b04c417086cd199d0006346835f012e00040984235845608bc5238a0b10aa28a20d9c04109f202ac3cd827e812f04c453789f7019a37aa039c68d06be025c0d9808b00e61e14029840080e71a341af80970366022c02084f91b16159c11a80730796465411e893311e2366411589fb0efa1b7a11ec04109f21a341ca8dcb235648941ff834a8367159c6b040978eee025c1b88cb11b4e11fc8b940978ace010427c8191012e08d40398119047a19f418e81b30a62243409e852f052e2ebc47883290dbd06ce11e8567008213e40c88097046a01cc0d9877d0d1a0d7c121890d1ffe000211ec0970d1a159c11a807300820d7c11e81b3048627ec000423d8a6214bc57642359dae47d20f2c2e10d9a1abc83381cc80031a3402084f91b163f3c0d18e3302a2414c1c88395038206d48548cf5213e3bcc819912d000242520edc13d0c0637fa0d9cebd0cca110c6578ce28343141c90680c882b7056c82f41679dae343a0afc1451e66005c52d4159827a04e44fd8d6b20a61d740a480bc82ab0b343bd40eb8232318c17087f8817b090c7958f69027a27ea055cdad0f36202a04bcdad0cca432a03acd870a6501062bb8040809b28fc54c800680830134346835506be01042cc80bd00ea08a4055824d012e37ac0a28ddd0e7a03ac3fe814f072a057a075c04d0d1a0d541af80410b3202f403a82290156093404b8deb028a377439e8dd514be3dda055ca650b1a1ab45894097848608a403486cb012e29942c68b130d7a2c6204bc24d04b62abc4da8c37186a046c646404d8d1a02f41af80750486010439e80ab009a16641aa89b715622c545e58c3302360c742468bf3012e012412986cb0f8230ec27b83b9082d025e2cc868d06be010405e80750e7a2ac44db811b1bd605146ee87fd072a032a03ac0bd015601342cc807500821a341af835501d6068408c8155136e2ac458a8bcb1866208411787250daa05642fc8c3b112e12c451b875d012e21bc0d941598d1a0d542cc8155162a0d7c55881a1023201044db88210e4a1b5439186c7017a30cc11780ab1796022c12b81311dfe013407585b5077232544a0886f08ae36540d9839508ba0ae20aac1a1023202f42cc868d06aa059c0aa86b3162505560d08941049a1a341af80410342022c12b8599009a02f407581550b7e09120aac86f02b239240aa8df082cf1664346835f009a0d5405e804101d60684045825714ca09340ed88970a990566034827302b233d41ca860282b305640b38fb7072a3f5a0edcaaf03ca0f446b1908a83431a341aa835f0082166402680ab017a03ac0d08391046a08f45328a91155e09342f7828903b607941e8828b02963f3a0edc1db10110a264ae8007012e279c0ed8f7a847b1a341af80410b32013405580bd01d60d540d08391046a0e5411e89b516262f2408d824d06b2001c39180970da228d40ed82d7199a1a5c233423d845e17bc11e8971049a096c14590b8847b17bc117811b1ed908d64db8ab1162a2f2c619811b045e001c78d8f61012e0d3451b81db1eb10686346835f0082166402680bd01d606844db8ab11866046c117842483431a341aa835f0082166402680ab017a03ac3fe8069047a29944ae8a91155e0f44126889703b62acc1448a9b023a08d40d08f4485131a341af8599008208f44ae804d14ca09341aa80bd01d61ff403483d103b6133c44b8ab3155e17bc64382c305120c14167855307350b0e346835f14ca1c0435a871b1569096e2f78e42847b1a341aa835f0082166402680bd01d61ff4034823d0b1a046c12689b51cc617bc4a483ad112e26e211ec425015e08bc0ed8b13049a3d147bb81a182aa3c72075c35f1a8632ac6c581451b6e27940158017005a095c5ba81a5130625744b889b7136a26ec126822f06f6421205ec5990d0e197405e91c51b6603ac0a38eab0c4d03ae03a86870cba02f46d986330d1a0d7c2cc91c51976) (ReplayFast.packedGroup 6 0x15481b8371023215a4338819106be0d541e3858900ca05840ee824b225a15fc3c681b5040e107c1678ad70d860d1c0bf80c1019e0bdc3538d171405033e18e80d30e3a1ca436e40c1845627ec1db837b141501960218569206e37f43438fb50cba198432d804900021a341af839503ea03f43e78759097241a43d182bf044d01565bc81688093010c2b480491dae13bc2dc81b28093010c0b3868d06be3c1400080570aee091c10a8217041a010c2b48243055208a402084f90322068c1aa8687206e196c3388fb506e21dfc3b882c924021afc44d863302320ee427c874108ae012402a8efd22163a9c16d878880ab13e4108823905062e9c14f84170ba20c7431080ce8093147c46b40438d1a0d7c021805505c2003c024825316f21f0439e810b206e13c202ac04300aa1a341af804109f21a1c32d867f1bba01940608deb01dd030602a868d00861a1c32d80650cfe37741af804109f22de406089f701df051404740c18d0e19fc32d800103261eaa047c1170d1901968ca84ed0b721a6202ac0430d1a1a1c661865f0cba47048ca40438182330c4a080c11d5a010c346804109f2362c032835f00aa023c6cc8203025e34ba021c68d06be022c77f804109f2362c1ca8dcb235648942bb80430695023e02084f90d1a0d7c0498ba70a5e405c09e895503fe41e4047817e81830004346835f00ca015402084f9240207cc1ca81f50aee07dc5bc83d701de053c6cc812f01262e9c29780c0825f08bc09783131721053e27c8cab1b1606940a7816389f206a42ba8618829f13e4060823b0a5e058c4e3814e83ef07cc0fa9201008213e411281f7210e396c2788697191d0896000868d03e60e3c1e7835f1dfe13b44cd86990b6e36cc20241f7850e1a320fac5771d1107ce0f986870cfe0bf2035c57700d507ce900816083cf06ac0ff88d483cb347c7e78501216101960f2856100c905660ac8fce83cb3b5c346835f03ca000427783a900c907961628dfd1ea613c208bc7fd072a104a009c131002503ae8bb82631eee13ec69e40c3826235142be8de51aa23de2055c755197501ce131874e80d7096406c88ce80a304f4028857d202a09347f140519e42097478e401399da11342be89a7049a096a000c68d06be004c00080eb0eee0792000c68d00260b8402084f900d607dc1af8001012614bc02880730156045c06181f30eaa012c8c5870f003215dc65d895504ae25940ac91ee822f01ac02084f90d8502ae0f691bc80e7004c170806b008213e42b581cf03a2079c3614013808213e4346806b03ee0d7c00080930a5e014422180130ffa0e441ca872f00e61a643eb8613048602f41438607225a37dc1008777102e14e4251849b055624dc30040738ad6158c55440138d1a0d7c009856b0ace04c2009c0410d1a0d7c00080930a5e01cc0558013026101ce000868d06be024c02084f900d607dc116406b80821a341af8001012614bc27c806b0d1e158c0fa8073022e1ddc05587c70fae0894116c0510d1a0d7c000822d0d4e27ba116c68d00a20d7c12180410a5e08b43e98d98845b0144346839524da33d48968d16844b1a34028835f0486000402087fd017a0a1c1c883950c0e44b43978df70a720a3c1838a80822f01cc346806b0ac6010427c81f50d1e0d7c00080930a5e014402a81310ffa1a646bf83911b9646ac3098639048602f408b893f045a269a039c68d00d60d7c000809300e6015407580510d1a0d7c2b1804109f207d4347852f0d3235fc3098fd5017901ce34682e100d61a3c020835f0002024c29780510eee02ac3e387d703ca090c2bb87f9072a46343198019054a095c7808465044901ae346835f00e615ac3bb823505c207943fc806b107907962b58ce3047a07948fa42358d1a01441af80410002024c29780730156090c2b584f9032205fc6cc89fb03b6080e2bb81b682ff0104346835f012614bc27c8395174e388a039c0410d1a0d7c00080930a5e014427c80731b1604c40458737080203ac0bf83951b96489467a417f8a5e366446a89fb03fe341a075c4a519c501ce020868d06be0004049852f09f201cc4f2808f174e02b67d39017029241e2047c0410d1a0d7c049852f09f20e546e5809d231a2e9c6898d1e80e70104346835f0002024c297805109f201cc04787fd079605fc813839523560ffc1ed8ba718e2090c7508273216d01ce0a28147005627dc06a8ba7244a0302028c68d06be000402088d1046a15ac2b3807300a1023e346835f02620104049852f09f22e9c639808e80e72344032d27d0081014609880930a5e13e45d38fc71f4d007e08d894280031a341af801f00a200040568242800301442bb801f01d60004039903b00ca12ac3468e89071e0d7c020812f09f23aac0a382451ed242a48458fcf069a113208bcf691e5228fa032c051003e03ac000807309560104122868d06be045c115893f1f0a09d47d44051803e03ac0008073008213e4346835f04fe0144032857704063da4226857d070a0fbc12690b104aa422a101c22b127e3e14139825d1bc63b3c7bb412f91aa27ec2838a46822f3da484f893f060e0ab2032c0730002007c028804109f209fc34687eb08860e5402084f90d0e19fc74487fd028e07dc7558df30511014602084f90d1a0d7c4fb800f028a045c02084f90d1a0d7c2bb8ddd001e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f60008089018102b60008089017a02b4060c53f0a7a231c1a1885c815b000445180ad017f14ec5d040bd800202240418409015a02cc29d87e911061ddc45c8461077e11bc46940b3918e221c05d87ec815b000404484f90686150442980bb0fb902ae0008089105e14ec41a8343103d021e15a80010a5202140448087148634ac3c183b90da602ac3eb8ad1109e2104305889f122902ae044808514861e043719112811f000429480831072048c04788e30a7614f446588ab056a047c055888d10ca02b425b88bb1e961fc2056c089010602f2055cb931181023e0918839010a021c04788cb0156223446083690e621ccc39a82290e421b3c36986d52632134408c87f1015a23ac4818ad111f502b62b48089010622ec23082b50772242433284f4815720e404788cb0d22219428387f1056a2422047c83f0ee61bec8bc8864807f01ac47b891d000214a4047886b012600fc473853b0192047c5b8403f800214a40428579007d01ae035808f000214a40428083024602ac15a8ce91f32158c05680b30a7a02fc0ff811d035a1bbc39086e31a7e136c32b8335104e0ef441540bf8112020c3ec87e30fce047c05ec3bd09be455c23040b3816620043ec87ed21d21f72059c085010607fc08e81ad0dde1b8c64d8835096e218a056c0850106024c43581b10fe902ae04780ab015a0322055c08f015602b615a91ba8157020c417885d056a12dc7cc87e881230d9443e406b80d6023e1af891b0ea624541b2887d0d4e21aa035c06b0d9201ac04782b51f3202ac04880928157021404188c10e6a1b545a386a51001023e000808f01262474064886b19ce230429d837b0e62239c38481231a01023e354806b80020214041808700d622d4047812b06be43f46e6853f175619846d486830d360d0468e823f1bf63b52047c0850112020c043808f012624741d389170fea230439987350da61b543058ad1168e245448880c90b1e148405940918d4e213a047c0830d4e213c40084b710f901ae45a8f99056a1a3c3e38565243a06241af913121fa3ef432f866101a22b5a01bc013006d01965588ab513ce06e453c40518c3a024a025c0a90901010e90282d6808318441898d3080770ccc049402780421672009c207073500260f68090800315dc047868d06be0104013824509f200ec4f282e100020d54025839501ea106435c8065001234440ad8585015a01ac11c8043049a15d4489400980761a3402580f500820d7c01382451d9601941c785350d7210641298395011e13e44f2806900020d5402880ad0852332c004801301d60ab44d38a3f0afa17ac485405189f2226a025c0410002023c27c889b0d1a00ec055918b0032095c020835f004e0914765875500961d7404784f913ca000468f805109f210a434388c90cbe1c5c0358cf680a3347c27c89e50852394c0f2898501d6014422640ab81ee00ea047c03b1d9602fc047868d00760b841af80ab112e0104013824509f22794258875d2316012c05e801901821a5c06785ef0afa07440108391072a0a942d68f010a7228ac4fe8a4921d2295a067c0c10d2e00ec34680bf0962462c00c835f0082009c12282e10156225c27c89e50eba02f44d381d100420e541528f0123a90306346803b017e023c258918b0032095c1af8041004e091417080ab112e13e44f2875d017a10a406085ef134e3e642c2829f0fc90306346803b2316006412b835f0082009c12282e1017e02ac44b84f913ca1d7405e857d1f32161411c80ad072a347a05fc03b0c1a02fa047c041004e091427c803b13ca023c09e9018817f323c71d84b10ea9023e346803b06be023c055c6cb0485023e346835f0082009c122803b05c2225c4fd90b880cb012c055404381260324260804318c22f64117811f037d010e33c8043164e20fc18e813d049a3b7a021ce590f3a1b6c41f403b8086009c000804109f21a341af8065011e12cc0e38161017e33142498435007640ac143406580860004032808f9ca60962032c0010086023c060806502c103068348cc4811f1a1c32e865b0c2a47141f586991bba023c05fc0430002010427c81470c4e035c662408f8d1a0d7c0208027048a010c27c808f0262070c2b285851c6201ac4968ea080d708442f9823880cb009c02084f90d1a0d7c6ee89f7028a01aa021c02700021a341af80430c1a1a1c647865d0b7a35f4032911900620902032c68d0082009c021860d191e1a1c27c824506be012432d91ff011e04c409f884503860c4c57c8e311b1a09a414082e48093051479989f68087009c000804109f21a341af8043007605148158065005e0122032c68d06be00040138043008213e401d902b028a0fa400c804984ae023a021c0270002010427c868d06be010c03287cd04b201246f5806b94de023a024c68d008213e4000804300ca43943e68259004e09fc1af86b706960e5418b804902b10196346804109f20004021802706be1e8421a8f0f00d6023a021c145028e00b43d08e6a804f010c013816680ab024c3538488809327ec0d5852f03b5009e02480430ad21a1c81b86610cba19fc7da83711bfa01541708e8100961ae436683c7017e40e467581b70f46009c1b5822680ab000402180490d0e197433f80550cb615a403287ad04ae26a40b040658d1a010427c800100860124343865d0cfe) (ReplayFast.packedGroup 6 0x48c6f781a5067604843928c6d171a1b040dd802113ad06962be811f00422d82090c07902621a9c010812081570bac05541939d32403c0a8907282fb1a9c58d41638c1a10b42e1414385623b32069c1630352208c4dd409580020024306817d0432193424b8193085a36e404a84b10b8616ec10d88bf0cba2b1c7df809f13ee050c34483b506aa19a400a92030cc61ebc2cb82291296186c1cd820b1f32027c29f80cb034a034c08f901a834b2e9c23888d702963a9a069c53f013e14a40d29313063e33bc38e80d30eea22a40648bf5232e2c220d2c3a7023e1a9c5b241938c1a193424b8193034a11d427387cd08de18f20d2c19302fa0024306864d0b8636e42dd89f706ea19a432e8fbf087605042b388a0832718340d2819308de35720c9c17d032618340d285410c9a02dc34280090432252c0d6889f0b3e17943c584691c0a14520d6c60d095e05f40c98ce9034a15040b5864d016e1a14004801b1296125c09b81ad009e14942348e05108906b63e384510fa106960be853b01c635740ccc5e105d9064e34488df126219747578d5c83131a54449417d8c1a04ac21685bb0cba43f2071c62b0aed006e00d920301c60f345eb40fb8192130408f8843263103762358eef0abd00c667e80fa804b2de4255856c801320a4004802507d6452c01882a120b901e66f48ddb0d423792012c0090c2a0c4c169866700f21e4a004c8290c2a276c25883eb229612ac24b8009158e167c211874a8013125c0048615004a140a004c3131052185434780dd01ca1a640048f350312276c2588e0107d6452c26a8e3d071641740048a0d0c4a157c2488ac680131a3c072819302fa1a3c07280dd00822be441484b11aea452c17d8e11001248ca0bec68f01ca03740208af9105206644ed8d752296135417d8e1102fa157a0ccc68f01ca064e06e845f15f1062634780e50a3618542378030830315f40988cfe82ff1ecc61540479fb637c42e380471fc505a66548c1a82cf10542068e8e82b7173c89541599a82452a088ca8d06f629d2082c111020a00b400b83850a761ef201fc03f194d055601f8d2882a700fc94a414f807e0c220a2c3c3045e048c24686550cae16cc77884dc827f3774145412f9b5e1a6a093c5ef0ba104664f18a8d061a2a2a08bc595077e1e5a085c6a715a904263538a72820f18343448bab1f32197c32e8db31afa16f490189f707c608dc2b18cfd033103de115879081eb15cc2bc8b1081df1a9c04c40ed8d4a0262075c1230bd103a675e84b281a71f5c6118bff1a462dda068c0d114f62aac55d8a6713d21f5c1478efa81a3034c0688b0f14622d9c37b8c2281a728945ff8def16b903469068d2315bd033e6fc8ee28183483458e40b39602268c0d08bec813300040468ac1164a02645d4853d0a7e483c613408d964a0d6c046409982460304038840902562b04592831d0132183430a8c5f148a17f42694099881204ac56080c101662c9418e8001113e367c1dc826d0a76026460140c198a617ec204812b15822c948ec8c5c816701c40598c5318b22c940608409025503065608357049a17d42f6822f0c8d02ce0598c5f164a316420480c10c2a2914142812b158103061268c570e7502ce0388c590bea10243068e3b197e2c92056c11f0ed5026635191e4811b246c030824d18b101861af805f9236077a02ec50f210d011e13782810c823f5a01ac8df000200d402e839d1d120c44005805f1712094c8c5804704c641347e581491ebd017e01f8bab11be1a24340803500ba0e741888b851d12002c32d800104be09bc03082c9058e385c6e48df50c660b8c0eb80e11cfa0234213842d1cea1114739405d91be02f43a98265006a02f446f8bab0c661d4c005805d0b9209bc73e405d9756237c34486810cb602f401a805d059202345c287530016017c59d8c3d04de3b42046c9310f4a12ca02fc68900020c4401a80bd00ba0b2432d869900be1a045c2865d11be2eac31983930ea60074330865f011a1f844e88ec501d2478c856408d800214fc00580990682329474580e7041602342af851f04de39e204cc0010a7e3b14648857d1f32147c6ab405fa33a3e648c0405d91be1d4c12f4035816600d4076805d243200d405e80b30d121a045c2865b072e042475c405d806a02f446f875301661a2432d815504bd00d601f88df017a1d4c005805f1cf602cc3448681170a3fec0008bab05523c3401a80df04ca0c2c1c991211ca2078405680c10346081c04c8a5d0d8a120c02e40c1a35618ec2138156815b2eac05e88df0ea60994056805e817b252c00040b38d121a045c28ffb073a41ac18880b32316011c0a48f8e81671a243408b8502a502b63198b9f02ad017e05683111cf6237c3a986890cc21a045d58b851ff6052c0a98f8f0726017c12f80610576259c1738ae4815b237c3a982648157393474d85cf1d5100ee04986e700750246419833a811f44cc2e5912a811312546b2408788fe33ac0e88107056102161158180810729bc19e812680d7453c63a84cb08ad00fe035803f01060d7c48d8325122a1a9c0484083811e021c05582b501120214041916516e623cc000853b11b9020e00080850112020c3c087830f0e1c5436786e90dfa134446080ad122a02f406080b30a761fa4441877708c622e2060c089098a15c41a1830110b1)) (q (ReplayFast.packedGroup 6 0x13c0108055151a2e5c5798a19133218a45d94055800e243434b8693243a35fc095805517421fbc1f0838502623d8c7a1854903fe243a02ac007121a018c02a89f11286141c50a406382561a9c03740559d6e19d433f8123027a0c7476986a7120e1c745ca89950e261ca4031826906a5013e0918adb14ea2d0c5a7831d06ce2d143538248803f001c09586970d264874121889d072a058425e801f004201545a7401f872a001c09586970d264874121889d02c224347ff801f0116397a00fc395003e349c7ae401f8d2e1a4c6bf921d01620e54095804f0276007c4f1405580421a9c396404f872a1a5c349921d1afe001c0958066809b04ac34b86931cae2ec40038d7f243a243402682431ffe013c33f88df00aa22741ca8e3702c212f40328f6d02963f4c033c62700f61c4400b91470209019620f80b50dbd015634b8693243a001c09582430002415c02a839b00ca338c5c48f6d02923f4a032ced902c201748e440558d2e1a4c033404f8002395c5d886970d264874003812b048624347ff804f100e1e5435a804d00aa0194033c38f0fd617748558ed9217e17541e9406587361e344974055913a0e5471b90a102c2099c2bf85d31695013e09190a6809b001c486812b151a4764579404980421b22023c2dd0b4d00fe4228bb0804b2eec5468b4f1c36286200dc12b002b1c6454640118196052c0338658800f001c00884ab0255004600d801500221b0c24a809f0091006e003801103f207b425640158022183407185770a221d2a003c60d002a0004216809f01c6002400886c31f7e161425588c50b4212a40b1845503a6371c2138f991b5208045bc81310baa47fc20485ab0c7e102c00d81810afa17fc00387a70e0a03843a3802504de05946ef84851bc100967ba915f1ee5006e20580ab04de011c0a8814b1e890056008860d0012006c10c8001004a1a14720803f009a013c06b81f91716012400a869907be0622027d17d002100560048011009a46bc306801b233e0004012803f0a82142c720888b23fe38ec2ea86850a5208642e185bb002a27dc22a80970b46470c0279181092a066c7f481151f7e01542678d8904de102a02ac055062a25644c8897f114e264a02ac40b00e217d472a89d2809b0044000803f0a821834720868f0b020394024c60d096a2d4c733403f80020044306853b23761612012c0110c1a1a2432f865d0d02467424a85bb020e158401840118c1a00fc5bc801106be1a6c87e8133047e13fc2bd865f0cc200b41a08a331bf603740124011807e027c008804900a9004604a860d007e013402a8253013e004403288ef174d0196224869880ab00fc0b18000802318346748123007e027c07191ff16f212ac04a805500da01940088765109a1a9c60a406582461a9c032406d8192348c1d3406595d6348c58640558c1a00fc04f80e323fe12ac04a817f002205f458840118c1a093434c8d750022354a026c0090c1a086401f8001012a0c5c0368163002a25e402a8025009a0e240ca836e809b00fc02a802500da048c01f809f01c6000400481632406109c5bc89f714de025412982290c1a47fc25581690a520c3c229863d018610b42dd86690abe05cc0268065074e03ec69d869f186101963538a3f000e2f144c68593012206bc4dd404d81261f5c026857500ca299202ac06d012a002401f8001013e038c0b1801512f22de44fb8a6f045218348ff84ab02d20c3c1828f990546008403b820703920e640b9835500aa027c29480d100f203243538b0d056e2fe203cc11f23ce257c3b48773074e477437d8abd19be281c58d406d895200fe000809500121834095801b0432050c0b38685030614ec090803f0a4e199433486990b7a06242dd403f812a18340a1812b001200fc4228bdb0ce627dc798403f8e22034c25380790002060c29d812b01a615ac1c281310c1a02540a18e5100120c5c027801b043204843a581670d0a04dc8ff830f072a0c5471d89790c7a074c0618475228a133c6c487fb16b6335c7a082e9049a01b401f40d38c1a0004004812b0036086404a81430306048429d8167072a1a140918e3b062e042c1d580d30d31060e04a860d028601e4091812b00120c5410c8e3b00020c3c0718541174247fc0cc91bb027a042c3e486991212392c27484e70306170c3af837b00920db453a8a851e59059e3068095028604ac03c83151c760c3c34488df04b2097c1b28681009205fc5dc8bad0aea21420a1c001071e1a24498865d1f6a139c2dd412191160ff42868b8b0dd9034e293871101ba15b4735840280f3025403c838f01a501e63068079012a38ec09581230002066408589090a760c5c00486890cba12d46d985bb235627dc0a140d380f204ac00081991aea21cc004860d012a38ec091810b121205a429d80e321ca086418783950d3213a427385c30ebe01241b68e6b0816494c50780d302ce064a085c407071e0f3a03cc0090c1a04ac10c801b000202544988541071e01e42cf874b1f3a2e2c28a40798c1a47fc004812b0036222c03c80950c9238ec03880aa80f30254324860d001204ac00d888b012a24c41c780010d0a150471d830500e2042c4f68a2b14ae29244fe811f240e01e40d28a40821704840858092824301c40908c13166e31fc634811f240e01e462a81a5868a04c2090c22b00e2) (q (ReplayFast.packedGroup 6 0x72c0ea80a101520b041e2803325fa1aac96080390892128431f8919029e121c21e40098012033405d800d07220e3c90881d5078a128435540bb8d1e246205ac123080d02ce347869123a6345400640a7823a23d42968550805700ac6e14049802a01241de8beb000e2f8a051d127224a151481f409984620cea04ac0cb050209d49088dd2811b1a5c16b4089933e260408f895680fb19f436e4067826a2c4a032c1e903910156117851c8097158c01e40499f22005201ec0550256026438c8055007a00540778b1d00921c34622404980aa00f422d803f800e12ca01ec0550256012401f807d00ce01942b5804b1b5a033430980a70cc63b2c09184070b762f6c04b89f7048220f45cc80a3007a36942a5404b800214a402a812b002a02240768abf00963002044cc450d523142033c07d007e019c0448bbe80cf01540958123000e01242b587c70c1e320c20381fb011a1aec339838f0722019c1c3843e811b001c02a8015009247fc2fd8331189e2c7a03ec03f00921ddc5df807d0113001c5e9805502562a4c00085290096005203ec0490eee0154259403f80aa012401f80798eee160c259403f80ca012402a85e1025601e43e3860f0cca00fc5ac80a904ed01e602a80490ad2320c2f0801500f223c404c807d0bf607ea03cc0550256048c04c807d1fca01e40678f1e80fb1a9c62240798e461b1c02a80150bf6201c0778c48807f01540958243009215a464180010a761a6401f80990b0a3f940d58cc7089101960778bd080ab027c04c80550d4e01e202ac05500fa0d7c48d875300ca2c3c1b2817e8107048c01d4065824602642c28065163a2c842ba806d8bde44ca032c7530b0a04f403283650425015604c8719013201543538b1c80ab000429f807d0132015418e8049010615d43cc8123023e01b43bb848d17a1020e33b80010a521a9c064813d0c0901f604c8c1f000214fc6228585053e2ff403e8ab921d22c7a03ecc1f06be2c7c761812312a501e6003907680df17c400a406786260be48a5406387820052025c22f01d501260258015000214a402480630a7602640778093137a2c7406482a722f20c7409187230e4a3b0436886db07720f041de84db188a2f4432980070c26312c44f85fd188e18843da406380ce018c04c4067809600540248aab161e30744d8835903fe046c09187250d822a72031c6a700c501965c28ff880c7012c00a80010a52012404989bd163a046c0918359027a1c94360807102dd012e000853f0a7a018c059809900960152031c09900921c6202ac6a71839012e35380c08093012c095804906be000429f804f87f2198487e404980920d7c5d5404b800e0126024808d0d4e312a024c6a5011900ee1268060804b1854000889f07460a82011c0c9023e024a00fc4411111005600a804f1219006e08f854e802b000400f801b004614ec0128f99002a047c1114025803e00946748001004614ec00d812b070a00ec00a8563200e2092012c001004614ec00d812b003e00941c2803b1d2a248c00ac0151dd608bc19d87250db60004294822323ce241404c403b828a088a012c001004614ec00a801b045e16ac00f8049004a15bc01d804b0d3215ac0318e5d09b222f41898395096a035c75a8f9d0806175a025c0150256007c34a8005060619cc1e786b10486031c35d804a807700540248001004614ec00d822f0b5604ac77580550d2a101c01d830280ab484c774801f0d3215ac25a404980fa484c22740258002006c011853b003e005477585ab045e012434c856b00c605ac612867f00aa397426c88bd06260e3c1ca830f1dce0194033806f0a1602240018895004a05441378fc4804b38b47038e251c560d8c012406f9c6a41540a88fd080cf175402e80030701019685e85d51db1015602a806391be005202ac001004614ec2d5812b0486151c7828deb01060154031838f24164844418406395f20e6c5d882c70bf207bc2054055803e1a642b58395041222f4259404982561a540028c83080e190c181800d00770e441c34023803608bc2d58001003e2e842a0802300763e64484803f0f9216140078448807704ac00a8eeb00922ecc576803b0e5a1c741bd874280472e840008529003e33a405d85610f9201245768995174a046c011404984f2141c3538998802b012400a804f800e397200ac12b002a24343938314809b17143a987d4807f24242b48c83060500965a183c31689007e743812b0d2e1a4c00f8361004a2ec40038d7f243a24347ff859b024600fc54689e314c2044433b80ff06421cc439987070e1205e42d882b3069d00fe095890d007e19fc0918001063e4c4c19589070e3a1c4c39887b10e520134579869d13e10136486859b009a0a3c07f88190c1211745cb404d863e048c50c8a1106f60d9c68080bf142500fe091803f063e0b7419585ef17ce2bbc50b80478246288438e92cd01fd00fe08c8a60804b0ce400f812b004a17e402340258672007c1b0812b0d2e1a4c4868d790d4a009200fc04d003e00fc024cbb90d4e2eb201fc6970d2617bc2f9803f1219007e02686970d26007c5d885f9121a35e4024804d003e2ec42fc86a5121a184c34986971af204ac5d88a8d14322664115812302360cec39186a902f22e5407b8a14803f013446f812b0d2e1a4c0038d7f243a24341218fff003e) (ReplayFast.packedGroup 6 0x19bc8f881130659004e000853f080a013c3498569000213ac29f921d1afe160c26c8cd12342357c009813519fa23a40544059800214fc2028477000e0162027c053000213ac2b4853f02560e540274059800214fc3d68d5f00a61a1434984e30256160c8ac80e280a7000429f85690d2613ac0918035080a11dc3e7858323421f349808396809f074404382ca807719f409e831d02460004294811f1a6e1b84395816d14aa0d42019c11f015a16ba013c123006604ac01d8053000e027c46f868d0d12350c29f865b0cc2017c0138dc702661a6c2588bab1b5e0e2406d83f9260207ac02c804f0231014e34d891b006600ec029838d03d600d41c140539b5e00ec09580010a7a350c29f8033108e002c685832300a601841c9827d06e637ec08d85d9009f013c10740619b5e099201dc8df0066096401d800a809f020c07a40278d1219847748035004d00ce01982f3025e087c1324033806604aa01dc04f2242092c131826904d64294129910c8067013c401817d223e03540a38ff503c6016c01d82d901b203141cc8da1025e0e5c0d181871ce20bd4891848f029a07044b38f0b207a037c01981028077246c898806100da00ec0b54083849a05aa030c0d501b204dc030406da262035406c813701ea0186027911f043e002c179910f025e099c73c404f86ee44c448d8399072e03e4073849901de013c04180f500da0bd4091806102b61f0a036c1232262246c1bb839901ce0e5c07c80ef009e020c04d806d0f7e03d424c808f00c101b6898837707320e5c07c80e701de013c04180f512362cec59a812300d903d607a8f65165d020e898837707320e5c07c80e701de013c5c2891b0ea62144041816a809f204c027811906ee0e641a081b523be00f2027c377073204ac000853f1b96026c027869b06ee0e5c08882c90d32012c1bb8197072e0e6407c91ab0971039e095800106ee0e640738dcb013614fc21085a50d364784091803481cf039c0ab811881cf0ddc1cb839901f2060c06c8187226205f4103812b000214fc09680e7068219b41938508825b060c898817d025a055e09181852262060c0be8377072e0bd41778b8512361d4c0ab816b10a2363c59b4185a262246c07b800083070ddc1cc820702660e5c07c812b0306380418c418386ee00344098377072e0e6419f83410592328a04dc377072e0e6407c812b000e026a0c0c03f07c105d68598015215d05ce53b801502e504865bc803e819b0c7c0ba817a8143033408a87ef036a0824050812101df05f414a408581de0c7c147872306560214369845d14a502a606680a882fb03548f541758a0a3b6a023c047074d014626d8cf300a1021604280ee829738a47e5814b1ebd05ce89590410a8a44a20b5c17f0af2389a0a8c59b078609820a7c45f081503fe8278e2d02a23f3205bcfa51f5a151479f4099846220ec04c406f829e010c26f40659b0603fa02bc12b134e058c0fd403182560ab40a181fa805f3a9c2088e0e805719fc68d8edd0b3e069c05b8693206e19ba00cc019000e05ca00cd03700de19fc0be801901b2125c6e785e70cc6000a00cc031003240dc2b4806f003a00bc0de878f1c1a00ac23c806500ae3a8a032c1bd030a01944a3402fa06e01bc33f92010bbe179417f9225005e47c410e82151a9e05d447f403180de00c42168576806305ac24a818109c6139c29d8030830315dc037416b82d605f63f78d7282d748040b580a102fa33f439c417d803201bc33f8d7b07ca069c3bc416b803201bc33f801d0bc6000427184e7034e263c6af84770d31015e23b8f571c3d0066037867f07ae0f743f784b30d0e35cc3e68057003248942f38649125d02a608a80a880df05ac037817982ca058c0038c7918c101be037817302d605940b18c7682e70f5477b416f8d4e2bf209dc5ef162501be31f816b00de04ec25983db03b105ae216800082b7056c89a416988120fc20b3c40907e90056207801482cb17d400a41638bf600520acc40d0029055620d8014829f14dc00a41438bfa005209dc5f7002904de2a1858a826b150c8fd403d8ab200f2096c55b007904862ae803c8237063c01e41198aca00f208ac56100790446347803c821720a40ac4107800e090a082c123091903ee19e87f281ef124c43a40ef82462882076c35d11f103ae37d90f881cb0a3400a40e3865a16a433740e18486225403f81e701bb374c1378f5880730b041238053007101de34c868f1efd004e03b801281a7002434c8013038a356c8dc40d186b2046c40e40cf831a00f2066c4c9007900de30880090d3220a41c4839b006e1bc414d40c39bf24c4c2e040c1801222ba05fcc75007902ee552866e816b00243bf40b39f3200f2054c5570079028643d803c80e301c400a409d84ee090a021c3bd002900e6169812d039100ce92e815480130024349803305ae0b84004869300660b4466983f280671a4c0048ae70d2200e4864803300320e548c580b4807302a41708039072a02d201cc2e101660af401c930914b20a4c0a4829680731a3c01e82990e7100ce34a86930d2243245cc81cc8013002412986950d1e1a4404e839b05c23e8a004c0b50d1e0024019800d053200e400686950d1e1a4c348804305a63c444c4883c80731a541ca82c7039a074419e83b280671a54347869105520e447d1838f2422)))) (q (q (ReplayFast.packedGroup 6 0x3a7425d4073800a027c3e38e6b0f9a22f41c68611004100be04f84930f721f1c25d4017800a027c00b8b9f0f8e1ee200bc09f0e16005c00280270126004c2f3805f000e0c4c3e387cf048606044748119005e0edc2b98380807f00c4013809f0d0201c401f889d000a1a24035839101b2124c24b80610bce02ac4528a6c807f009c0188017013e01c404986810d12102c0398d6f007e05841c788a5021100fe04f80270026025c01f80fa80e7009c00987a8802f027c1708ce3089e1fac0078c83241207240f88119011a005c010813480d7027c3ab87c71dc100c6013809f002604c4433806b113a00c4038806d8052379a018c02710ce027c035889d072a07f4009813100e20034018892080d7009c04980130262027c05e840b00d601cc0ff800d00d901ce0b1814312c6001c4b4406d9ba20554197406b813e004c0c0847708ea0062034c0270749017e0b2814315a5009e1af802680bb27cc3ad8a2e80b701a47a8809504f63d7202bc0010346004c0988053000a1a14178805d00ae016c13d840a80b7068c009813103fe3d0a02bc1a3002604c40ff8dd080a701fc022c07301b900c60158dd1128a09bc53f8f4480570e546e58847019500460d18013026207fc2d58de700563d546f583951b9601ec4238010805707fc7aa83951ea100a6009835f00460d7c0098fc68033001434c400d8286058c1568007134d0026009835f06aa002436c835f002604c41aa831d10421c74394800d134201f412580ca801b0d5441087250db61c74394831d06be004c09880010a52193c26d84c11306032c125834f06f626ea004c96f12aa25b44ba885512e1001600986910d261a54088857b000a027c2ec8009026200342249175052602240bb8a3e801b0004219800480131a54349857b002600241708045231a333a004c695000a027c32d8689032204442ec86930af6004c0fd829700120af40a482931e1e006400692ff0e7100662488d4e8013044404f85d90892078c02d8391072a081400683c505be10dc9638081091614040a9929102d2059c1cf85c71716127422540058d2a1a4c2bd81110d2203cc0fd80190012001421c8159085e1e2c67e827111f90066009813100320a4c00380308033004c02b8292800b198c34986950af6196c34480190b760fb400280091906090c0408493086e2e2c1c787f680330fb4088869500023a044618081089210dc2a28739001a45d45cc838f0722002401487f68027004c01580010a7e3a04273801917aa39ac0fd8d7e80271fbc0a380530056000429f8e8109d6004c00c814e80a70004015853f1d02139c00c847703f61a62015c0011296000429f812b0246004c3f7802b0cbe197433f8685006a014c34b811509d216ec5c285d90486052c6ab83b70ae606aa029c4f501163ff412b825e805f017c76c402b800214fc009802f0ace117c000802f0ace13843f7853f002600ac09580150242014c3dd84931e0a2d4c497405380021fbc017853f09c2004c015801501ca014c000853f0ace12cc0908697002604ac0638497117a179c8a58305020e05e40f381752001014e0178567000213843f7853f002600ac00a8e6b028e2d4c00084e9106100be0178013000214fc029845f1912292a029c0010a7e1fbc009812b00561a6401780530d1601ac072806d0c26322439f84bb169a090c062863900c20582036c0010a7e1fbc009812b0d16048425987cd1f56191412181e700c2179c0bc8ed880a700043f7853f002600ac09580d92356124c24b80e500c2179c029812109663eac0bc824303ce05d471b4053800214fc095861319121cfc8348052805f1fbc000853f002600ac34c802f23563ba41cd864b01d23532035c7ef1b16421c27a406184b2000c3348dce805f000429f87ef002600ac017405f81fe05540ac8e2e805f004c000853f005e35fc25d8a4b169a08ca017c0010a7e1f34735875716a6203a015c1110bc600142ec873909220432009c0010a7e04ac2b4802b1906004c06b8bd51cd6001c05a8d7f048619cc1c7843e802b47c46b74013800214fc2b48c8300261fbc03c8015000a07ec21787bb02b210e200ac909002a15a4000853f005e12cc3e687cf101d00be3f786c3002a15a4236847d015207340928134802b00ac1c88535000214fc3428013002a00bc0d3856900b213d405d81c10d26001403b83ce80b319a449585e51b9e0944318837e805f1fbc0158391000214fc342812b08b200343dd87cb0eee1baa00ac7ef000214fc87287ef00b217640098569000214fc02f84f50cca242400a84b30eee11f483381ce802b15a400984f50cca000429f8c830fde06442c181790f8e01ac833802f10d202dc00a8d9080bf00ac1ca80010a7e15a46418685025604a427281c100be001c04e817903f623640b0405f83820004104802b072a14fc2b48c83002604ac2598ee10902178406c8617048609640b040598026028405f405384860582027c035004100ae2b4802b000214fc0278d7f0f9e160c3e68e6b123d013e46f87ef000203dc2b480130d12197c27a884b1f6a14fc2598bd50eee11b43618fbd015206d40918173014500ae2b480010a7e048c6418406802715a40098699000214fc641801903f5004e00084eb09c615a429f812b0fde1a4c029868500b2004c30a859f1b5a3ac401591a10042) (q (ReplayFast.packedGroup 6 0xb601b87730df6004c0168039019100b600b80370ee61bec37a87690eea003c0028013005a00e45168d790232465c0238bf6807345e400b402d802e00dc18e801f001e00e408f8105005a011c61b4039802e00dc3b986fb001e004c7698c0e806f007c01c803700be005c01c831d001e047c681810500de027c61b4039801e005c0098b0b023e340c037809f163100de00f8005006e35e408c80470026003c0138039019230bc0118d028073003c00b80132226305c3178bf6806f007c009800f002e008401c8037145a047c681806f0093027c51d4039801e005c0098b63023e340c01c806e806f005c37a87250d821c74966800f006e027c02f811f1a063bb201bc0170026007c01b811f1e6d00de03880170456003c0058355000214a4009806f02e2305c0fe80cc803f004c0078017003e2f0c08f80371a062f34023c09f096500de00b800f00162bec0098bc3023e32e200fc0070026003c00b80010a5200dc2c8801f0042015408f801b140e1c9436d8d0317d2011c5e7809f0091011e00b86a7008e286a01bc0070002002c0028355002e14a48a5921d0c220c4c24b811900aa047c4af804d045208bc44b8ae716ae029401b4055802640a2026c017000214a408f91e70ee61bec503801f82de2bda007c013001e1be200ec017004e004c02a400f8016009c009801d02621aa4352863f00020d5400b852900462cbc906831d00b230c407683b9013e319c884801f001e457200cc04b0031007635486a5009a0072027c017164e051457b404d8182002c1aa8017000214a45978bdf023e0c7468c810501661854633401d8d4a1aa401e8a4f00160d5400b80010a522cbc37a831d1a32483439280ed016630c436d8c67013e01bc00e403d823e005a01ac013055d00b63b986fb00160d5400b83370dca1da439480010a5204f4291807c803f050c0388de6803b184c239400b91be00740098027001615f400b804d0899002e034802702460074009813100163e2c000803d003e13e409c85011f1a38241008f4902ba10c43aa8035005a013a034c027024600740098131003e13e45c28f228017000446f801d004e004c0988123007a10ac6ec8f8f050209bc7c18e890015007e0918035003e004c4338bf900d2009c091801d0262005c511822b1ebe090c0038f0280d3009c009801d00cd007e00b811f00da01a446f801f013e05fc0138123003a004c098801700d61a2401a8f8f0cba17cc6648b19185e28ec3148bcc80d7048c01a801f013e009c091801d002604c4035801680db007c04f8027024600740098131002e001c01a806b848602bc7af406991be007c04f817f004e048c00e8013026201a44dc8007136a17bc7c74069803e027c00e86a5137500f64a5803c80cf3f1c01140658246005c4268091045e2cca030c017004e28d46918a0a80bf004c79b4059802e0c7400980010a520eec79b404f83ce3d7a01fc017000214a401380131316273c4d689b9063e027c03182ad077500f60388dd8803b0074091804e80772bec0a28b328073027c5b7402f96a205145b5401d82461a24340801d049e004c00e8f37002e348c00b83a700761a9c575402d996a1a2200fc013126100760098931013e00b4344815f0ce22eac46f8007002e009c0918753048600740bf836500ce04ec853401d804e048c46f875300162eac0038243002e004c00e89fb214e36745838b050b961724093401d804e090c0918017002600ec09e80551f95005e013803d201a009c0498017005e00e200bc0270126004c49e80270fae166c00b81230126000429484c107863e7c3b48775003a007c33e9197238e217c2b7831b06422a0c01f805912d500fe0138123002604640678021023600d462d854a803f009c5394017804e048c0498013007a005c000852915362a4401f8007156a2abc0028a6507861f5c02f895d003e046490e89e70042062c0328a7880bf04740ff8150807b00f40138093005a2b6201fc027002e153201ec03d095600fa02cc1ff0d4e029c539403f802e009c0098093024601a45598aa712d207fc0538a70807b005c0098541000100c6013807102c61c0c1218c831c6d00b600287c6803b009c38c4017803a000400b85130a2e143c04f868109f2004c038800500622e243888e9b1d4e383c2598bd50916116c0a0819d005a043c6f3866f007a0f9c74883a1007e17141fb87491b6a111c74f8491198100fe00b8001000a00c404f8071003a2e245ea8141096606746f386810a1e043c33791cd007b00045c48681004e004c2cf86132126470c726857d049a1132018c007013e01c400e8001002e144c28780270126004c5c487111d4e00c45508acf0ae600f402583e1152e010c7484031800e027c0388027002600c43e383e1022e3a42018c6810d12027c0388027002604c4036401d8002005c28b850f004e024c04f800502c6050c00e802f800e31f200ec05f159a069c3764017813e1a040138001006200fc00e80050d12005c1048207072a01ac01780d9092a125c293806100b2017c003810b048624ba01cc0271e3d005e01f8031013e005c07e80f1073600e42598777242500e626c80050f8e001c1cd809f004e008430888970cce0a7401c4017800a027c01780171ade06dc1108dcf092e12ec3e384b4802f0014017809f004e005c1cd807300be) (ReplayFast.packedGroup 5 0x15540218afb17ca059465640258032003c0058355002e0004294802500620c74760804300c62f82018c0270026007c00782ad0076005a012c0170032009c009801f001e002c156800d000200141aa85290c2e23c426b804b1a322cb459981630021006600f800f0002005c294897b0032273c117806300350066007800b003e01c43ff802700260ab400681310002001434280170c2a35e471d8de702ca275401a80250096067c4c5400d803e003c00b80010a5200340038019005a00c44a8897b0456006a018c00f00160d5400b80010a523b042aa831d04562802016c0270026007c007800b055a00041aa80170a5226b4585835900e21c9436080308033003c00f8027001a001c009800b055a00041aa80170a5200b419d87250d8200644d68071006305c40ff80c8803301c40008529004e004c00f800f0016003400382ad002e0d54016833b0e4a1b6c8f380430d82009c009801f001e002c00382ad06aa0004294801917ba05c40ff899c8033184c00c402d87720034003800f002e004c114822b22ba28b40218a1e801b007c0058355002e00042948027001a007403881e70065003601680270486004c00f8131000200c400681551296374a018c0270486004c00f813100ce3db2016c0270016090c009801f026200041aa8017004200c468687df005a3db422689a700ea24fa016c02d004e004c00f8131001a011414085db1eb900c60138013003e04c47b1800d215d00b60138013003e04c46e9800d1c6d008600f800b06aa005c0008529004e27ec00e8a6b11a9007e0028013003e1f1c79b80210002002c002801f0f8e1ddc00780c1002e236c1aa8529129a047c19a83bb0e4a1a9c36d87670ca600c4031802d009100c600f80050f8e36b45c8402d802e003c00583550132058c04f8c428043007c060800b000a1f1c00780170eee236c2b58dad06aa2934632894d0062027c617401f8026005c0008529004e007c0168007006e00840648023148e013c0a2801b0086027c9068c288043009c005802d000e00dc121801f00020d5400b8039023e0514023892f1296008489686a7076e2e1c5288c7b051e05ec7128281212d011e01c8017023e007c0a2802d006e001c0058355004e0e540108ae30d4e1c741db8b8714a231ec96680cc807300b401b8007003e00843538013003a002c1aa801718222d945178085183100de003800b004e004c8a580bd06263e5407d8deb0e8a00dc1c8920b106100de18986112296034c57c402d803e004c007800b000a0d5400b80370ede1dcc36986fb005a2c2c43c811f028a4c645998ae9004200946bc8b3d1672046422087b71681))) (q (ReplayFast.packedGroup 4 0x4c00f81312422016c7a880951bad0016006809f003e002c0008355002e14a4004801109b612ac3b980eb005d000e00f80010016001434280151b96000a008c00b06aa000429480170026003404f801f004e193c0048131001e2c6461b8b6f03fe1d3400880d100660a041b18f7c8063002c896801f0026003c00080050d0a0d540138395071e29fc1788e89097e19b48b6836d006a00dc156803100ae019401f40378026007c0058355002e00042948027062600dc06187250db61d9a01bc00d013e002c1aa8017045e08ac030403580260096006809f003e005c06486a7161a26bc0d08bf88033004c0058027003e04c400c8395004a017c003831300520382012c025005b00c4353802c8063003404f801f001e005c00989cb185e0684596402d801a027c00f800f002e004c4ee8b410342310a012c00b072a004c013801f0262005c0038313023e038200cc0130016009c00f81310052032a006c0270026007c098800d003200b48a580bd06263e5406487451f8e032a00cc00d004e004c00f8131002e00648a580bd06263e543a2811f01950066006801f001e0004005800506aa005c294802700260ab40128d790032040466a804a8033002c0128001001a185471d8019004e004c00f800f055a04c41aa80170a5200d409f80530452) (q (ReplayFast.packedGroup 3 0x4294801a800b001401680078452000c0038f9500410016005801f004e004c226800306aa005c000852912e60092001c00112960ee400f800b003200c4014800b001a000c02f84ab000e003c896801f004e004c098800907360104015801d01623d8405c805c8007003c0058003097e004c1aa80010a52009c002802300a1003e005801f000619b4896836d00520022002c017023e0014005801f004e004c098800106aa005c2948c9b00121dcc1cd86e50df607f401581711ea209ec061400580160034001866d097e44b4125809f001e0d5400b80010a5200f426d87730df6002498c836d16de001c0024009804e) (ReplayFast.packedGroup 0 0x98025005a001c00b80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38481 : (runProg 6 (evenMask 217) (s38481,get4 s38481 0) p38481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h91 h94 h96 h104 h112 h116 h117 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s38481 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4119 u127 127),Z7261,(R u1 Z5 1)⟩,⟨Z773,(R Z5219 u91 91),Z773,Z773⟩,⟨Z1814,Z5765,Z1814,Z1814⟩,⟨Z2735,Z6761,Z2735,Z2735⟩⟩,⟨⟨Z194,Z4376,Z7490,Z194⟩,⟨(R u20 Z989 20),Z5337,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1975,(R (R Z5870 u117 117) u127 127),Z1975,Z1975⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6852,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4633 u117 117),(R Z7641 u116 116),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z5465 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z6248,Z2207,Z2207⟩,⟨Z3508,Z6978,Z3508,Z3508⟩⟩,⟨⟨Z623,Z4969,Z623,Z623⟩,⟨(R Z1574 u32 32),(R Z5569 u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2438,Z6532,Z2438,Z2438⟩,⟨Z3737,Z7114,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4256 u91 91),Z7293,(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z5267 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1844 u40 40),Z5791,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2830,(R Z6791 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z287,Z4474,(R Z7520 u116 116),Z287⟩,⟨(R Z1072 u117 117),Z5376,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),Z6020,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3231,Z6878,Z3231,Z3231⟩⟩,⟨⟨Z459,Z4676,(R Z7739 u116 116),Z459⟩,⟨(R u57 Z1248 57),(R Z5483 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,Z6316,Z2238,Z2238⟩,⟨Z3566,Z7042,Z3566,Z3566⟩⟩,⟨⟨Z651,Z5012,Z651,Z651⟩,⟨(R u1 Z1663 1),(R Z5673 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6628,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3784,(R Z7156 u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4291,Z7355,(R u1 Z42 1)⟩,⟨(R Z911 u84 84),Z5287,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1879,(R (R Z5813 u117 117) u127 127),Z1879,Z1879⟩,⟨Z2885,Z6809,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z319 71),Z4543,Z7568,(R u71 Z319 71)⟩,⟨Z1108,(R Z5396 u127 127),Z1108,Z1108⟩,⟨(R u57 Z2086 57),(R Z6096 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3337,Z6895,Z3337,Z3337⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4922 u91 91),(R Z7792 u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5507 u91 91) u127 127),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6392,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3613,Z7067,Z3613,Z3613⟩⟩,⟨⟨Z689,(R Z5032 u117 117),Z689,Z689⟩,⟨Z1726,(R Z5710 u112 112),Z1726,Z1726⟩,⟨(R Z2611 u122 122),Z6717,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3833,Z7199,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4334 u91 91),(R Z7421 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z973 20),(R Z5315 u91 91),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5838 u112 112),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u121 Z2957 121),Z6829,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4590,Z7602,(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R (R Z5424 u91 91) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2163,Z6176,Z2163,Z2163⟩,⟨Z3433,Z6931,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z560 12),(R Z4945 u112 112),(R Z7851 u116 116),(R u12 Z560 12)⟩,⟨Z1447,Z5546,Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z6460,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3674,Z7086,Z3674,Z3674⟩⟩,⟨⟨(R u7 Z722 7),Z5194,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,Z5740,Z1759,Z1759⟩,⟨(R Z2661 u116 116),Z6742,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4068,(R Z7225 u116 116),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4197,Z7265,(R u1 Z13 1)⟩,⟨(R u96 Z798 96),(R Z5228 u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1818,(R (R Z5770 u112 112) u117 117),Z1818,Z1818⟩,⟨(R (R Z2744 u54 54) u61 61),Z6768,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4388,Z7495,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z995 20),(R Z5356 u112 112),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u7 Z1993 7),Z5968,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),Z6856,(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4645 u127 127),(R Z7676 u116 116),(R u65 Z421 65)⟩,⟨(R Z1206 u32 32),(R (R Z5469 u91 91) u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2214,Z6264,Z2214,Z2214⟩,⟨Z3519,(R Z6990 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z629,(R Z4975 u117 117),Z629,Z629⟩,⟨(R u96 Z1581 96),(R Z5577 u117 117),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6568,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3754,Z7128,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4268,Z7300,(R u65 Z30 65)⟩,⟨Z864,Z5271,Z864,Z864⟩,⟨(R u104 Z1851 104),(R Z5796 u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2848,Z6796,Z2848,Z2848⟩⟩,⟨⟨Z293,Z4482,Z7535,Z293⟩,⟨Z1076,(R Z5381 u127 127),Z1076,Z1076⟩,⟨(R u104 Z2062 104),Z6036,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6883 u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z484,(R Z4696 u117 117),Z7748,Z484⟩,⟨(R u121 Z1279 121),(R (R Z5489 u91 91) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6336,Z2242,Z2242⟩,⟨Z3572,Z7047,Z3572,Z3572⟩⟩,⟨⟨Z657,Z5016,Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z5686 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),Z6652,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3795,(R Z7168 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4300 u117 117),Z7398,(R u65 Z64 65)⟩,⟨(R Z916 u84 84),(R Z5293 u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1894,(R (R Z5819 u112 112) u117 117),Z1894,Z1894⟩,⟨(R u104 Z2914 104),Z6814,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z324 71),Z4556,Z7585,(R u71 Z324 71)⟩,⟨Z1115,(R Z5400 u112 112),Z1115,Z1115⟩,⟨(R u121 Z2115 121),Z6112,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,Z6900,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z547 12),Z4928,(R Z7806 u116 116),(R u12 Z547 12)⟩,⟨Z1347,(R Z5525 u112 112),Z1347,Z1347⟩,⟨(R (R Z2318 u46 46) u61 61),Z6408,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3644,Z7072,Z3644,Z3644⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5038 u112 112) u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1741,Z5719,Z1741,Z1741⟩,⟨Z2620,Z6721,Z2620,Z2620⟩,⟨Z3840,Z7204,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4342 u91 91) u112 112),Z7450,Z141⟩,⟨(R u20 Z977 20),(R (R Z5320 u91 91) u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u104 Z1951 104),(R (R Z5843 u112 112) u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2961 121),Z6835,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4596 u112 112),Z7615,(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5428 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2175,Z6192,Z2175,Z2175⟩,⟨Z3445,Z6938,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z566 12),Z4949,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5552 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z6480,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3707,Z7091,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z736 71),Z5200,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1763,(R (R Z5749 u117 117) u127 127),Z1763,Z1763⟩,⟨Z2665,Z6747,Z2665,Z2665⟩,⟨Z4083,Z7235,Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4228 u112 112),(R Z7276 u116 116),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z5247,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1826,(R Z5778 u127 127),Z1826,Z1826⟩,⟨(R u126 Z2813 126),Z6779,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4396 u112 112),Z7503,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1034,Z5364,Z1034,Z1034⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5984,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6861 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4651 u112 112),(R Z7695 u116 116),(R u65 Z428 65)⟩,⟨(R u96 Z1222 96),(R (R Z5474 u91 91) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2220,Z6284,Z2220,Z2220⟩,⟨Z3527,Z7024,Z3527,Z3527⟩⟩,⟨⟨Z637,Z4992,Z637,Z637⟩,⟨(R u96 Z1638 96),(R (R Z5583 u117 117) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2461,Z6588,Z2461,Z2461⟩,⟨Z3760,Z7136,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4276,Z7314,(R u65 Z34 65)⟩,⟨Z882,Z5277,Z882,Z882⟩,⟨Z1859,(R (R Z5801 u112 112) u127 127),Z1859,Z1859⟩,⟨Z2858,Z6800,Z2858,Z2858⟩⟩,⟨⟨Z297,(R Z4499 u117 117),Z7548,Z297⟩,⟨Z1088,Z5385,Z1088,Z1088⟩,⟨(R u104 Z2075 104),Z6052,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3321,Z6887,Z3321,Z3321⟩⟩,⟨⟨(R Z489 u76 76),(R Z4711 u117 117),Z7756,(R Z489 u76 76)⟩,⟨Z1302,(R (R Z5495 u91 91) u117 117),Z1302,Z1302⟩,⟨(R u12 Z2251 12),Z6352,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3593,Z7052,Z3593,Z3593⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5021,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5690 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6672,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3805,Z7175,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4313 u91 91),Z7405,(R u65 Z68 65)⟩,⟨Z956,(R Z5302 u127 127),Z956,Z956⟩,⟨Z1919,Z5825,Z1919,Z1919⟩,⟨(R u57 Z2941 57),Z6818,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4564 u112 112),Z7589,(R u71 Z328 71)⟩,⟨(R Z1124 u94 94),(R Z5408 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2123 121),Z6128,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3384,Z6918,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z551 12),Z4934,Z7822,(R u12 Z551 12)⟩,⟨Z1364,Z5533,Z1364,Z1364⟩,⟨Z2330,Z6424,Z2330,Z2330⟩,⟨Z3651,Z7078,Z3651,Z3651⟩⟩,⟨⟨(R Z704 u94 94),(R Z5046 u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1749,(R Z5725 u112 112),Z1749,Z1749⟩,⟨Z2634,Z6733,Z2634,Z2634⟩,⟨Z3868,Z7212,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4352 u91 91),(R Z7466 u116 116),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u20 Z981 20),(R Z5324 u91 91),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1956,(R (R (R Z5849 u112 112) u117 117) u127 127),Z1956,Z1956⟩,⟨Z3018,Z6839,Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4618 u127 127),Z7627,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1161 71),(R (R Z5450 u91 91) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2185 u122 122),Z6212,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3455,Z6953,Z3455,Z3455⟩⟩,⟨⟨(R u12 Z572 12),(R Z4957 u91 91),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R Z1497 u94 94),(R Z5558 u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2402,Z6496,Z2402,Z2402⟩,⟨Z3713,Z7097,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z745 71),(R Z5210 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1787,Z5755,Z1787,Z1787⟩,⟨Z2672,Z6751,Z2672,Z2672⟩,⟨Z4091,Z7245,Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4251 u127 127),(R Z7288 u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z5257 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,(R (R Z5785 u117 117) u127 127),Z1833,Z1833⟩,⟨(R Z2821 u117 117),Z6785,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z268,(R Z4408 u117 117),Z7513,Z268⟩,⟨Z1049,(R Z5372 u127 127),Z1049,Z1049⟩,⟨(R u71 Z2016 71),Z6000,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6866,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z440,(R Z4663 u112 112),(R Z7728 u116 116),Z440⟩,⟨(R Z1231 u84 84),(R Z5478 u91 91),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2226,Z6300,Z2226,Z2226⟩,⟨Z3534,Z7038,Z3534,Z3534⟩⟩,⟨⟨Z646,(R Z5001 u127 127),Z646,Z646⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5663,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u57 Z2509 57),Z6604,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3778,Z7148,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4283,Z7329,(R u1 Z38 1)⟩,⟨Z907,(R Z5281 u117 117),Z907,Z907⟩,⟨Z1873,(R Z5806 u127 127),Z1873,Z1873⟩,⟨(R (R Z2875 u117 117) u127 127),Z6805,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4515,(R Z7562 u116 116),(R u7 Z306 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5391,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R u104 Z2080 104) u112 112),Z6072,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨Z3325,Z6891,Z3325,Z3325⟩⟩,⟨⟨Z493,(R (R Z4720 u117 117) u127 127),Z7772,Z493⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5500 u91 91),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u12 Z2260 12),Z6368,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3608,Z7060,Z3608,Z3608⟩⟩,⟨⟨Z682,Z5026,Z682,Z682⟩,⟨Z1712,(R Z5701 u127 127),Z1712,Z1712⟩,⟨Z2605,(R Z6712 u116 116),Z2605,Z2605⟩,⟨Z3820,Z7192,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4323 u91 91),Z7412,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5307 u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1923 u117 117),(R Z5831 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6823,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4579,Z7594,(R u71 Z332 71)⟩,⟨Z1129,(R Z5416 u127 127),Z1129,Z1129⟩,⟨(R (R Z2157 u46 46) u58 58),Z6148,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3390,Z6924,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z555 12),Z4940,Z7831,(R u12 Z555 12)⟩,⟨(R u12 Z1397 12),(R Z5538 u117 117),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2344,(R Z6444 u116 116),Z2344,Z2344⟩,⟨Z3663,Z7082,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z713 7),(R Z5051 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,(R Z5733 u112 112),Z1754,Z1754⟩,⟨Z2656,Z6738,Z2656,Z2656⟩,⟨Z4059,Z7217,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4360 u91 91),Z7483,(R Z190 u84 84)⟩,⟨(R u20 Z985 20),Z5331,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u104 Z1963 104),(R Z5856 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3032 57),Z6845,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4624 u112 112),Z7631,(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z5459 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,Z6232,Z2189,Z2189⟩,⟨Z3500,Z6961,Z3500,Z3500⟩⟩,⟨⟨Z615,(R (R Z4962 u91 91) u117 117),Z615,Z615⟩,⟨Z1564,(R Z5565 u127 127),Z1564,Z1564⟩,⟨Z2413,Z6512,Z2413,Z2413⟩,⟨Z3719,Z7104,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5215 u91 91) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1799,(R Z5760 u127 127),Z1799,Z1799⟩,⟨(R u20 Z2679 20),Z6756,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z4102,Z7254,Z4102,Z4102⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4120 u127 127),Z7262,(R u1 Z6 1)⟩,⟨(R u12 Z776 12),(R (R Z5221 u91 91) u127 127),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1815,(R Z5767 u127 127),Z1815,Z1815⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6762 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4383,Z7491,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z990 20),(R Z5339 u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1977,Z5956,Z1977,Z1977⟩,⟨(R u121 Z3058 121),Z6853,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4635 u117 117),Z7649,(R u1 Z398 1)⟩,⟨Z1177,(R (R Z5466 u91 91) u112 112),Z1177,Z1177⟩,⟨Z2210,Z6252,Z2210,Z2210⟩,⟨Z3509,(R Z6980 u116 116),Z3509,Z3509⟩⟩,⟨⟨Z625,Z4970,Z625,Z625⟩,⟨(R Z1577 u32 32),(R (R Z5571 u112 112) u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2440,Z6536,Z2440,Z2440⟩,⟨Z3738,Z7118,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4260,Z7294,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z5268,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1845 104),(R Z5792 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2836,Z6793,Z2836,Z2836⟩⟩,⟨⟨Z288,Z4475,Z7521,Z288⟩,⟨(R Z1073 u117 117),Z5377,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2023 71),(R Z6024 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3237 u61 61),(R Z6879 u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z472,(R Z4679 u117 117),Z7740,Z472⟩,⟨(R u121 Z1268 121),(R (R Z5484 u91 91) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z6320,Z2239,Z2239⟩,⟨Z3568,Z7043,Z3568,Z3568⟩⟩,⟨⟨Z652,Z5013,Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z5679 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6632,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3787,Z7159,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4292,Z7359,(R u1 Z45 1)⟩,⟨(R Z912 u84 84),(R Z5288 u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1885,(R Z5815 u127 127),Z1885,Z1885⟩,⟨(R u64 Z2887 64),Z6810,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4551 u127 127),Z7578,(R u71 Z320 71)⟩,⟨Z1109,(R Z5397 u112 112),Z1109,Z1109⟩,⟨(R u57 Z2089 57),Z6100,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,Z6897,Z3341,Z3341⟩⟩,⟨⟨(R Z541 u76 76),Z4925,(R Z7794 u116 116),(R Z541 u76 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5521,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2295,(R Z6396 u116 116),Z2295,Z2295⟩,⟨Z3620,Z7068,Z3620,Z3620⟩⟩,⟨⟨Z691,(R Z5035 u127 127),Z691,Z691⟩,⟨Z1729,Z5714,Z1729,Z1729⟩,⟨(R (R Z2612 u116 116) u122 122),Z6718,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3835,(R Z7200 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4335 u91 91),Z7428,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z974 20),(R Z5317 u91 91),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5839 u112 112) u117 117),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2958 121),Z6831,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4591,(R Z7603 u116 116),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z5425 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,Z6180,Z2164,Z2164⟩,⟨Z3437,Z6932,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z561 12),Z4946,(R Z7852 u116 116),(R u12 Z561 12)⟩,⟨Z1461,Z5548,Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z6464,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3675,Z7087,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z723 7),Z5196,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,(R Z5742 u127 127),Z1760,Z1760⟩,⟨(R Z2662 u116 116),Z6744,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4075,Z7226,Z4075,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4211,Z7269,(R u1 Z15 1)⟩,⟨(R (R Z806 u76 76) u112 112),Z5229,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1820,(R Z5771 u112 112),Z1820,Z1820⟩,⟨(R Z2745 u61 61),Z6769,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4390,Z7497,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z996 20),Z5358,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u7 Z1995 7),Z5972,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),Z6857,(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4646 u127 127),(R Z7685 u116 116),(R u65 Z422 65)⟩,⟨(R u96 Z1210 96),(R Z5470 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2216,Z6268,Z2216,Z2216⟩,⟨Z3521,Z6992,Z3521,Z3521⟩⟩,⟨⟨Z631,Z4976,Z631,Z631⟩,⟨(R u96 Z1582 96),Z5578,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6572,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3756,Z7130,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4271,Z7303,(R u65 Z31 65)⟩,⟨(R u20 Z875 20),Z5272,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1853,(R Z5797 u112 112),Z1853,Z1853⟩,⟨Z2850,Z6797,Z2850,Z2850⟩⟩,⟨⟨Z294,Z4483,(R Z7537 u116 116),Z294⟩,⟨Z1077,Z5382,Z1077,Z1077⟩,⟨(R u104 Z2068 104),Z6040,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3318,Z6884,Z3318,Z3318⟩⟩,⟨⟨Z485,(R Z4706 u127 127),Z7751,Z485⟩,⟨(R u121 Z1280 121),(R (R (R Z5490 u91 91) u112 112) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,Z6340,Z2243,Z2243⟩,⟨Z3574,Z7049,Z3574,Z3574⟩⟩,⟨⟨Z663,(R Z5017 u117 117),Z663,Z663⟩,⟨(R u65 Z1694 65),(R Z5687 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6660,Z2560,Z2560⟩,⟨Z3799,Z7169,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4303,Z7400,(R u65 Z65 65)⟩,⟨Z917,(R (R Z5294 u112 112) u117 117),Z917,Z917⟩,⟨Z1895,(R Z5820 u112 112),Z1895,Z1895⟩,⟨(R u104 Z2920 104),Z6815,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z325 71),Z4559,(R Z7586 u116 116),(R u71 Z325 71)⟩,⟨Z1118,(R (R Z5402 u112 112) u127 127),Z1118,Z1118⟩,⟨(R u121 Z2117 121),Z6116,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,Z6903,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z548 12),Z4929,(R Z7813 u116 116),(R u12 Z548 12)⟩,⟨Z1349,Z5527,Z1349,Z1349⟩,⟨(R (R Z2319 u46 46) u61 61),Z6412,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3645,Z7073,Z3645,Z3645⟩⟩,⟨⟨(R Z701 u94 94),(R Z5039 u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1743,Z5720,Z1743,Z1743⟩,⟨Z2623,(R Z6729 u116 116),Z2623,Z2623⟩,⟨Z3854,Z7205,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4343 u91 91) u112 112),(R Z7451 u116 116),(R u20 Z157 20)⟩,⟨(R u20 Z978 20),(R Z5321 u91 91),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 Z1952 104),(R Z5844 u112 112),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2962 121),Z6836,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4602,(R Z7616 u116 116),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R (R Z5430 u91 91) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,Z6196,Z2177,Z2177⟩,⟨Z3446,Z6939,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z567 12),(R Z4951 u127 127),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1487,Z5553,Z1487,Z1487⟩,⟨(R u126 Z2394 126),Z6484,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3708,Z7092,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z739 71),(R Z5201 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1764,(R Z5751 u127 127),Z1764,Z1764⟩,⟨Z2667,Z6748,Z2667,Z2667⟩,⟨Z4084,(R Z7236 u116 116),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4231,Z7279,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z5248,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,(R Z5779 u117 117),Z1827,Z1827⟩,⟨(R u126 Z2815 126),Z6780,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z247,Z4402,Z7506,Z247⟩,⟨Z1044,Z5365,Z1044,Z1044⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5988,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3197 126),Z6862,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4654 u112 112),Z7714,(R u65 Z430 65)⟩,⟨(R u96 Z1223 96),(R Z5475 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2222,(R Z6288 u116 116),Z2222,Z2222⟩,⟨Z3530,(R Z7025 u116 116),Z3530,Z3530⟩⟩,⟨⟨Z638,Z4994,Z638,Z638⟩,⟨(R u96 Z1640 96),(R Z5585 u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u64 Z2464 64),Z6592,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3763,Z7141,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,Z4278,Z7316,Z35⟩,⟨Z895,(R Z5278 u112 112),Z895,Z895⟩,⟨(R u104 Z1862 104),Z5802,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6802,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z298,Z4502,(R Z7550 u116 116),Z298⟩,⟨(R (R Z1098 u30 30) u54 54),Z5387,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R u104 Z2077 104) u112 112),Z6056,(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨Z3322,Z6888,Z3322,Z3322⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4717 u117 117) u127 127),(R Z7766 u116 116),(R Z490 u76 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5496 u91 91),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2253,Z6356,Z2253,Z2253⟩,⟨Z3594,Z7054,Z3594,Z3594⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5022 u112 112),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R (R Z5692 u112 112) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6692,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3806,Z7185,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4315 u91 91),Z7407,(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5303 u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1920 u117 117),(R Z5827 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),Z6820,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4567,Z7590,(R u71 Z329 71)⟩,⟨(R Z1126 u94 94),Z5409,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2125 121),Z6132,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3385,Z6919,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z552 12),(R Z4936 u127 127),Z7827,(R u12 Z552 12)⟩,⟨Z1365,Z5534,Z1365,Z1365⟩,⟨Z2334,Z6428,Z2334,Z2334⟩,⟨Z3653,Z7079,Z3653,Z3653⟩⟩,⟨⟨Z705,(R Z5047 u117 117),Z705,Z705⟩,⟨Z1750,Z5726,Z1750,Z1750⟩,⟨Z2635,Z6734,Z2635,Z2635⟩,⟨Z3875,(R Z7213 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4354 u91 91) u117 117),Z7471,Z180⟩,⟨(R u20 Z982 20),(R (R Z5326 u91 91) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1957,(R (R Z5851 u112 112) u127 127),Z1957,Z1957⟩,⟨(R u57 Z3029 57),Z6840,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4619 u127 127),(R Z7628 u116 116),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),(R (R Z5453 u91 91) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2186 u122 122),Z6220,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3456,Z6955,Z3456,Z3456⟩⟩,⟨⟨Z599,(R Z4958 u91 91),Z599,Z599⟩,⟨(R Z1498 u94 94),(R Z5559 u112 112),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2404,Z6500,Z2404,Z2404⟩,⟨Z3715,Z7100,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z746 71),(R Z5212 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z5756,Z1788,Z1788⟩,⟨(R u20 Z2673 20),Z6753,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z4092,(R Z7246 u116 116),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4252 u127 127),Z7289,(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z5261 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,(R Z5787 u127 127),Z1834,Z1834⟩,⟨Z2825,Z6786,Z2825,Z2825⟩⟩,⟨⟨Z269,Z4411,Z7515,Z269⟩,⟨Z1051,Z5373,Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z6004,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 Z3219 64),(R Z6867 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4670 u112 112) u127 127),Z7729,(R u12 Z452 12)⟩,⟨Z1235,(R (R Z5480 u91 91) u127 127),Z1235,Z1235⟩,⟨Z2233,Z6304,Z2233,Z2233⟩,⟨Z3550,Z7039,Z3550,Z3550⟩⟩,⟨⟨Z647,(R Z5005 u112 112),Z647,Z647⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5665 u112 112),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u57 Z2512 57),Z6608,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3780,(R Z7150 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4284,Z7337,(R u1 Z39 1)⟩,⟨Z908,Z5282,Z908,Z908⟩,⟨Z1874,Z5808,Z1874,Z1874⟩,⟨(R Z2876 u127 127),Z6806,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4523,Z7563,(R u7 Z316 7)⟩,⟨Z1103,Z5392,Z1103,Z1103⟩,⟨(R (R u104 Z2081 104) u112 112),Z6076,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z3326,Z6892,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z499 12),(R Z4726 u127 127),Z7778,(R u12 Z499 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5502 u91 91) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u124 Z2271 124),Z6372,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3609,Z7061,Z3609,Z3609⟩⟩,⟨⟨Z683,(R Z5028 u127 127),Z683,Z683⟩,⟨Z1717,(R (R Z5704 u117 117) u127 127),Z1717,Z1717⟩,⟨(R (R Z2607 u116 116) u122 122),Z6713,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3823,Z7194,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4324 u91 91),Z7413,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z969 u91 91),(R (R Z5309 u117 117) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,(R Z5832 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2954 121),Z6825,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4586 u127 127),(R Z7595 u116 116),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R Z5419 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6160,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3425,Z6925,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z557 12),Z4941,(R Z7840 u116 116),(R u12 Z557 12)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5541 u127 127),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2345,Z6448,Z2345,Z2345⟩,⟨Z3666,Z7083,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5053 u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R (R Z5734 u112 112) u117 117),Z1755,Z1755⟩,⟨Z2658,Z6739,Z2658,Z2658⟩,⟨Z4060,Z7220,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4366 u91 91) u127 127),(R Z7484 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z986 20),Z5332,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z1965 104),(R (R Z5859 u117 117) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3033 57),(R Z6846 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4627,(R Z7632 u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1171 71),(R Z5461 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,Z6236,Z2194,Z2194⟩,⟨Z3501,Z6965,Z3501,Z3501⟩⟩,⟨⟨Z618,(R Z4963 u91 91),Z618,Z618⟩,⟨Z1566,(R Z5566 u112 112),Z1566,Z1566⟩,⟨Z2415,Z6520,Z2415,Z2415⟩,⟨Z3722,(R Z7105 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z754,(R Z5216 u91 91),Z754,Z754⟩,⟨Z1805,(R Z5761 u112 112),Z1805,Z1805⟩,⟨(R u20 Z2682 20),Z6757,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z4104,(R Z7255 u116 116),Z4104,Z4104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4191,(R Z7263 u116 116),(R u1 Z11 1)⟩,⟨(R Z782 u32 32),Z5225,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1816,(R Z5768 u112 112),Z1816,Z1816⟩,⟨(R (R Z2741 u54 54) u61 61),Z6764,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4384,Z7492,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z992 20),Z5352,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u7 Z1990 7),Z5960,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u124 Z3107 124),(R Z6854 u116 116),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4636 u117 117),(R Z7650 u116 116),(R u65 Z415 65)⟩,⟨Z1182,(R Z5467 u91 91),Z1182,Z1182⟩,⟨Z2212,Z6256,Z2212,Z2212⟩,⟨Z3512,Z6986,Z3512,Z3512⟩⟩,⟨⟨Z626,Z4971,Z626,Z626⟩,⟨(R Z1578 u32 32),Z5572,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6548,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3739,Z7124,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4266,Z7298,(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z5269,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1846,Z5793,Z1846,Z1846⟩,⟨Z2839,Z6794,Z2839,Z2839⟩⟩,⟨⟨Z290,Z4476,Z7522,Z290⟩,⟨(R Z1074 u117 117),(R Z5378 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 Z2057 104),Z6028,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6880,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z473,Z4683,Z7742,Z473⟩,⟨(R u121 Z1270 121),(R (R Z5487 u91 91) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,Z6324,Z2240,Z2240⟩,⟨Z3569,Z7044,Z3569,Z3569⟩⟩,⟨⟨Z653,(R Z5014 u112 112),Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z5680 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6644,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3789,(R Z7161 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4296,(R Z7360 u116 116),(R u65 Z62 65)⟩,⟨(R Z913 u84 84),(R Z5291 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,(R Z5817 u112 112),Z1888,Z1888⟩,⟨(R u104 Z2907 104),Z6811,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u71 Z321 71),Z4554,Z7581,(R u71 Z321 71)⟩,⟨Z1112,(R Z5398 u112 112),Z1112,Z1112⟩,⟨(R u57 Z2095 57),Z6104,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,Z6898,Z3372,Z3372⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4926,Z7799,(R (R Z543 u76 76) u91 91)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5522,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2310,Z6400,Z2310,Z2310⟩,⟨Z3632,Z7069,Z3632,Z3632⟩⟩,⟨⟨Z693,(R Z5036 u112 112),Z693,Z693⟩,⟨Z1735,(R Z5716 u127 127),Z1735,Z1735⟩,⟨Z2613,Z6719,Z2613,Z2613⟩,⟨Z3837,Z7202,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4339 u91 91),Z7440,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z975 20),(R Z5318 u91 91),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5840 u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z6832,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4594 u112 112),Z7612,(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z5426 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,Z6184,Z2166,Z2166⟩,⟨Z3439,Z6933,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z563 12),Z4947,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5550 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6468,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3677,Z7088,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z725 7),Z5198,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,Z5744,Z1761,Z1761⟩,⟨(R Z2663 u116 116),Z6745,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4076,Z7227,Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4216,(R Z7270 u116 116),(R u1 Z16 1)⟩,⟨Z811,(R Z5231 u117 117),Z811,Z811⟩,⟨Z1821,(R (R Z5773 u112 112) u127 127),Z1821,Z1821⟩,⟨(R u126 Z2809 126),Z6775,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4391,Z7498,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R Z5362 u127 127),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5976,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),Z6859,(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4648 u127 127),Z7688,(R u65 Z424 65)⟩,⟨Z1212,(R (R Z5472 u91 91) u127 127),Z1212,Z1212⟩,⟨Z2217,Z6272,Z2217,Z2217⟩,⟨Z3522,(R Z6999 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z632,(R Z4978 u127 127),Z632,Z632⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5580 u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6576,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3758,Z7134,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4272,Z7308,(R u65 Z32 65)⟩,⟨(R u20 Z877 20),Z5274,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 Z1855 104),(R (R Z5798 u112 112) u117 117),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2851,Z6798,Z2851,Z2851⟩⟩,⟨⟨Z295,(R Z4486 u112 112),Z7540,Z295⟩,⟨Z1079,(R Z5383 u112 112),Z1079,Z1079⟩,⟨(R u104 Z2069 104),Z6044,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3319,Z6885,Z3319,Z3319⟩⟩,⟨⟨(R Z487 u76 76),(R Z4707 u127 127),(R Z7752 u116 116),(R Z487 u76 76)⟩,⟨(R Z1282 u91 91),(R (R Z5491 u91 91) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u12 Z2246 12),(R Z6344 u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3575,Z7050,Z3575,Z3575⟩⟩,⟨⟨(R Z674 u46 46),Z5018,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1695 65),(R Z5688 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z6664,Z2576,Z2576⟩,⟨Z3801,(R Z7170 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4310 u127 127),Z7401,(R u65 Z66 65)⟩,⟨(R u20 Z926 20),(R Z5295 u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1897,(R (R Z5822 u112 112) u127 127),Z1897,Z1897⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6816 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4560,Z7587,(R u71 Z326 71)⟩,⟨Z1121,Z5405,Z1121,Z1121⟩,⟨(R u121 Z2119 121),Z6120,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,Z6905,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z549 12),(R Z4930 u112 112),(R Z7815 u116 116),(R u12 Z549 12)⟩,⟨Z1358,(R Z5528 u117 117),Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),Z6416,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3647,Z7074,Z3647,Z3647⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5041 u112 112) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1744,Z5722,Z1744,Z1744⟩,⟨Z2629,Z6731,Z2629,Z2629⟩,⟨Z3861,Z7207,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z4344 u91 91) u112 112),(R Z7459 u116 116),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u20 Z979 20),(R Z5322 u91 91),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z1953 104),(R (R Z5846 u112 112) u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2963 121),(R Z6837 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4604,(R Z7621 u116 116),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R (R Z5447 u91 91) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,Z6200,Z2180,Z2180⟩,⟨Z3447,Z6942,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z569 12),(R Z4952 u91 91),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1495 u94 94),Z5554,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2396 u112 112),(R Z6488 u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3710,(R Z7093 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z740 71),Z5203,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,Z5753,Z1765,Z1765⟩,⟨Z2669,Z6749,Z2669,Z2669⟩,⟨Z4087,Z7241,Z4087,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4239 u117 117),Z7280,(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z5251 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,(R Z5782 u127 127),Z1828,Z1828⟩,⟨(R u126 Z2816 126),Z6782,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z259,Z4404,Z7508,Z259⟩,⟨Z1046,(R Z5366 u112 112),Z1046,Z1046⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5992,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3198 126),Z6863,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4655 u112 112),Z7715,(R u65 Z431 65)⟩,⟨Z1224,(R Z5476 u91 91),Z1224,Z1224⟩,⟨Z2223,Z6292,Z2223,Z2223⟩,⟨Z3531,Z7026,Z3531,Z3531⟩⟩,⟨⟨Z641,(R Z4995 u112 112),Z641,Z641⟩,⟨(R u96 Z1649 96),(R Z5656 u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2476 u40 40) u46 46),(R Z6596 u116 116),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3775,Z7142,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4279,Z7322,(R u1 Z36 1)⟩,⟨Z897,Z5279,Z897,Z897⟩,⟨(R Z1868 u116 116),(R Z5803 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6803,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4503,Z7554,(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5389 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R u104 Z2078 104) u112 112),Z6060,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨Z3323,Z6889,Z3323,Z3323⟩⟩,⟨⟨Z491,(R (R Z4718 u117 117) u127 127),Z7767,Z491⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5498 u91 91) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u12 Z2255 12),Z6360,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3595,Z7055,Z3595,Z3595⟩⟩,⟨⟨Z679,Z5023,Z679,Z679⟩,⟨(R u65 Z1703 65),(R Z5697 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6704 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3808,Z7188,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4316 u91 91),Z7408,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),Z5304,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1921 u117 117),(R Z5828 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2946 57),Z6821,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4570,Z7591,(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),(R Z5411 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2128 121),Z6136,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,Z6920,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z553 12),(R Z4937 u91 91),(R Z7828 u116 116),(R u12 Z553 12)⟩,⟨Z1394,(R Z5535 u112 112),Z1394,Z1394⟩,⟨Z2336,Z6436,Z2336,Z2336⟩,⟨Z3654,(R Z7080 u116 116),Z3654,Z3654⟩⟩,⟨⟨(R u7 Z707 7),Z5048,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1752,(R Z5731 u127 127),Z1752,Z1752⟩,⟨Z2651,Z6735,Z2651,Z2651⟩,⟨Z3881,Z7215,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4355 u91 91) u117 117),(R Z7472 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z983 20),Z5328,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 Z1961 104),(R Z5853 u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3030 57),Z6841,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4620 u127 127),Z7629,(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),(R Z5455 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2187 u122 122),Z6224,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3458,(R Z6957 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z606,(R (R Z4959 u91 91) u112 112),Z606,Z606⟩,⟨Z1499,Z5561,Z1499,Z1499⟩,⟨Z2407,Z6504,Z2407,Z2407⟩,⟨Z3716,Z7101,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z748 71),(R Z5213 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,(R Z5757 u117 117),Z1790,Z1790⟩,⟨(R u20 Z2676 20),Z6754,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨(R Z4095 u112 112),Z7248,(R Z4095 u112 112),(R Z4095 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4254 u91 91),(R Z7290 u116 116),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),Z5262,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,(R Z5789 u112 112),Z1838,Z1838⟩,⟨Z2826,Z6789,Z2826,Z2826⟩⟩,⟨⟨Z270,(R Z4418 u127 127),Z7516,Z270⟩,⟨Z1054,Z5374,Z1054,Z1054⟩,⟨(R u71 Z2019 71),Z6008,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z3220 64),Z6868,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4671 u112 112) u127 127),(R Z7732 u116 116),(R u12 Z453 12)⟩,⟨(R u57 Z1239 57),(R (R Z5481 u91 91) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2236,Z6308,Z2236,Z2236⟩,⟨Z3563,Z7040,Z3563,Z3563⟩⟩,⟨⟨Z649,Z5009,Z649,Z649⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5671 u127 127),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u57 Z2518 57),Z6620,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3782,Z7154,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4286 u112 112),Z7353,(R u1 Z40 1)⟩,⟨Z909,(R Z5284 u127 127),Z909,Z909⟩,⟨Z1876,(R Z5810 u127 127),Z1876,Z1876⟩,⟨(R (R Z2877 u117 117) u127 127),Z6807,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4531,(R Z7564 u116 116),(R u7 Z317 7)⟩,⟨Z1105,(R Z5393 u117 117),Z1105,Z1105⟩,⟨(R (R u104 Z2082 104) u112 112),Z6080,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨Z3328,Z6893,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z503 12),(R Z4727 u127 127),Z7779,(R u12 Z503 12)⟩,⟨Z1328,(R (R Z5503 u91 91) u117 117),Z1328,Z1328⟩,⟨(R u124 Z2276 124),Z6376,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3610,Z7064,Z3610,Z3610⟩⟩,⟨⟨Z685,(R Z5029 u112 112),Z685,Z685⟩,⟨Z1723,(R Z5706 u127 127),Z1723,Z1723⟩,⟨(R (R Z2608 u116 116) u122 122),Z6715,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3824,Z7195,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4331 u91 91),Z7417,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z971 20),(R Z5311 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1931,(R (R Z5834 u117 117) u127 127),Z1931,Z1931⟩,⟨(R u121 Z2955 121),(R Z6827 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R Z4587 u127 127),Z7596,Z334⟩,⟨(R u7 Z1135 7),(R Z5421 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6168,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3427,Z6926,Z3427,Z3427⟩⟩,⟨⟨(R u12 Z558 12),Z4943,(R Z7842 u116 116),(R u12 Z558 12)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z5543,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2346,Z6452,Z2346,Z2346⟩,⟨Z3670,Z7084,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z719 7),(R Z5055 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R Z5735 u112 112),Z1756,Z1756⟩,⟨Z2659,Z6740,Z2659,Z2659⟩,⟨(R Z4063 u91 91),Z7223,(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4367 u91 91) u127 127),(R Z7488 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R u20 Z987 20),(R Z5333 u112 112),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u104 Z1966 104),(R Z5861 u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3034 57),Z6847,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4630,Z7637,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1172 71),(R (R Z5463 u91 91) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,Z6240,Z2196,Z2196⟩,⟨Z3503,(R Z6969 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z620,(R (R Z4965 u91 91) u127 127),Z620,Z620⟩,⟨Z1568,(R Z5567 u112 112),Z1568,Z1568⟩,⟨Z2425,Z6524,Z2425,Z2425⟩,⟨Z3733,Z7107,Z3733,Z3733⟩⟩,⟨⟨Z758,(R Z5217 u91 91),Z758,Z758⟩,⟨Z1808,Z5762,Z1808,Z1808⟩,⟨(R u20 Z2685 20),Z6758,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z4111,Z7256,Z4111,Z4111⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4192,Z7264,(R u1 Z12 1)⟩,⟨(R u96 Z787 96),Z5227,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1817,(R Z5769 u112 112),Z1817,Z1817⟩,⟨(R (R Z2743 u54 54) u61 61),Z6765,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4387,Z7494,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z994 20),Z5353,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u7 Z1992 7),Z5964,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),Z6855,(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4639,Z7659,(R u65 Z418 65)⟩,⟨(R u20 Z1195 20),(R Z5468 u91 91),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2213,Z6260,Z2213,Z2213⟩,⟨Z3515,Z6988,Z3515,Z3515⟩⟩,⟨⟨Z628,(R Z4972 u112 112),Z628,Z628⟩,⟨Z1579,(R Z5576 u127 127),Z1579,Z1579⟩,⟨(R Z2449 u112 112),Z6560,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3741,(R Z7126 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4267,Z7299,(R u65 Z29 65)⟩,⟨Z859,(R Z5270 u112 112),Z859,Z859⟩,⟨(R u104 Z1849 104),(R Z5795 u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2842,Z6795,Z2842,Z2842⟩⟩,⟨⟨Z291,Z4478,(R Z7529 u116 116),Z291⟩,⟨(R Z1075 u117 117),Z5379,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 Z2059 104),Z6032,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6881 u116 116),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z483,(R Z4691 u127 127),Z7745,Z483⟩,⟨(R u121 Z1271 121),(R (R Z5488 u91 91) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z6328,Z2241,Z2241⟩,⟨Z3570,Z7046,Z3570,Z3570⟩⟩,⟨⟨Z654,Z5015,Z654,Z654⟩,⟨(R u65 Z1689 65),(R Z5683 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),(R Z6648 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3793,Z7167,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4299 u117 117),(R Z7375 u116 116),(R u65 Z63 65)⟩,⟨(R Z914 u84 84),(R Z5292 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1893,(R Z5818 u112 112),Z1893,Z1893⟩,⟨Z2908,Z6812,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z322 71),Z4555,Z7584,(R u71 Z322 71)⟩,⟨Z1114,(R (R Z5399 u112 112) u117 117),Z1114,Z1114⟩,⟨(R u121 Z2112 121),Z6108,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3373,(R Z6899 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4927,(R Z7801 u116 116),(R (R Z544 u76 76) u91 91)⟩,⟨Z1346,Z5524,Z1346,Z1346⟩,⟨(R (R Z2316 u46 46) u61 61),Z6404,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3642,Z7071,Z3642,Z3642⟩⟩,⟨⟨Z696,(R Z5037 u112 112),Z696,Z696⟩,⟨Z1740,(R Z5718 u112 112),Z1740,Z1740⟩,⟨Z2619,Z6720,Z2619,Z2619⟩,⟨Z3839,Z7203,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4340 u91 91),(R Z7442 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z976 20),(R Z5319 u91 91),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5842 u112 112) u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z6833,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4595 u112 112),Z7614,(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R (R Z5427 u91 91) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2173,Z6188,Z2173,Z2173⟩,⟨Z3443,Z6937,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z564 12),(R Z4948 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5551,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6472,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3679,Z7089,Z3679,Z3679⟩⟩,⟨⟨(R u71 Z733 71),Z5199,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1762,(R Z5746 u127 127),Z1762,Z1762⟩,⟨(R Z2664 u116 116),(R Z6746 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4079,Z7234,Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4224,Z7275,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z5234 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z5776,Z1822,Z1822⟩,⟨(R u126 Z2812 126),(R Z6777 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4392,(R Z7499 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z5363,Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z5980,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6860,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4650 u112 112),Z7694,(R u65 Z427 65)⟩,⟨(R u96 Z1217 96),(R Z5473 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2219,Z6280,Z2219,Z2219⟩,⟨Z3524,Z7003,Z3524,Z3524⟩⟩,⟨⟨Z635,Z4991,Z635,Z635⟩,⟨(R u96 Z1637 96),(R Z5581 u117 117),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2453 u127 127),Z6580,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3759,(R Z7135 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4275,Z7309,(R u65 Z33 65)⟩,⟨(R u20 Z879 20),(R Z5276 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u104 Z1857 104),(R Z5799 u112 112),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2857,Z6799,Z2857,Z2857⟩⟩,⟨⟨Z296,Z4496,(R Z7544 u116 116),Z296⟩,⟨Z1082,Z5384,Z1082,Z1082⟩,⟨(R u104 Z2072 104),Z6048,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3320,Z6886,Z3320,Z3320⟩⟩,⟨⟨(R Z488 u76 76),(R Z4708 u127 127),Z7753,(R Z488 u76 76)⟩,⟨Z1288,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1288,Z1288⟩,⟨(R u12 Z2249 12),Z6348,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3589,(R Z7051 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5020 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z5689 u112 112) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6668 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3803,(R Z7172 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4311 u127 127),Z7403,(R u65 Z67 65)⟩,⟨Z943,(R (R Z5297 u112 112) u127 127),Z943,Z943⟩,⟨Z1899,Z5823,Z1899,Z1899⟩,⟨(R u57 Z2940 57),Z6817,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4562 u112 112),Z7588,(R u71 Z327 71)⟩,⟨(R Z1123 u94 94),(R Z5407 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2121 121),Z6124,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3382,Z6906,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z550 12),Z4931,(R Z7821 u116 116),(R u12 Z550 12)⟩,⟨Z1363,(R Z5531 u127 127),Z1363,Z1363⟩,⟨Z2326,Z6420,Z2326,Z2326⟩,⟨Z3649,Z7075,Z3649,Z3649⟩⟩,⟨⟨(R Z703 u94 94),Z5044,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1746,(R Z5724 u127 127),Z1746,Z1746⟩,⟨Z2632,Z6732,Z2632,Z2632⟩,⟨Z3866,Z7211,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4350 u91 91),Z7461,(R u12 Z159 12)⟩,⟨(R u20 Z980 20),(R (R Z5323 u91 91) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z1954 104),(R (R Z5847 u112 112) u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6838,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4607 u117 117),Z7622,(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R Z5449 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2183 u122 122),Z6208,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3454,Z6947,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z570 12),(R Z4956 u91 91),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R Z1496 u94 94),Z5556,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,⟨Z3712,Z7096,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z742 71),(R Z5207 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,(R Z5754 u112 112),Z1773,Z1773⟩,⟨(R u20 Z2670 20),Z6750,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z4088,Z7244,Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4243,Z7287,(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z5253,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1832,(R Z5783 u117 117),Z1832,Z1832⟩,⟨(R u126 Z2818 126),Z6783,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z267,(R Z4406 u117 117),(R Z7510 u116 116),Z267⟩,⟨Z1047,Z5367,Z1047,Z1047⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5996,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3207 126),Z6865,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z436,(R (R Z4659 u112 112) u117 117),Z7727,Z436⟩,⟨(R u96 Z1228 96),(R (R Z5477 u91 91) u117 117),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2224,Z6296,Z2224,Z2224⟩,⟨Z3533,Z7037,Z3533,Z3533⟩⟩,⟨⟨Z644,Z4996,Z644,Z644⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5662 u127 127),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2507,Z6600,Z2507,Z2507⟩,⟨Z3776,Z7145,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4280,Z7326,(R u1 Z37 1)⟩,⟨Z899,Z5280,Z899,Z899⟩,⟨Z1871,Z5804,Z1871,Z1871⟩,⟨(R Z2874 u117 117),(R Z6804 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4510 u127 127),Z7561,(R u7 Z305 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5390 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z2079 104),Z6068,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3324,Z6890,Z3324,Z3324⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4719 u117 117) u127 127),(R Z7768 u116 116),(R Z492 u76 76)⟩,⟨(R Z1312 u58 58),(R (R Z5499 u91 91) u117 117),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u12 Z2257 12),Z6364,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3596,Z7059,Z3596,Z3596⟩⟩,⟨⟨Z680,Z5024,Z680,Z680⟩,⟨(R u65 Z1704 65),(R Z5698 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2592,Z6708,Z2592,Z2592⟩,⟨Z3809,Z7189,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4322 u91 91),(R Z7409 u116 116),(R u65 Z71 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5306 u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1922 u117 117),Z5829,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2947 57),Z6822,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4575 u117 117),Z7593,(R u71 Z331 71)⟩,⟨(R Z1128 u94 94),(R (R Z5414 u117 117) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,Z6144,Z2151,Z2151⟩,⟨Z3388,Z6923,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z554 12),Z4938,(R Z7830 u116 116),(R u12 Z554 12)⟩,⟨(R u20 Z1396 20),Z5536,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2342,Z6440,Z2342,Z2342⟩,⟨Z3658,Z7081,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z710 7),(R Z5050 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1753,(R Z5732 u112 112),Z1753,Z1753⟩,⟨Z2655,Z6737,Z2655,Z2655⟩,⟨Z3886,Z7216,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4356 u91 91) u117 117),(R Z7477 u116 116),(R Z189 u76 76)⟩,⟨(R u20 Z984 20),Z5330,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u104 Z1962 104),Z5854,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3031 57),Z6842,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4623 u112 112),(R Z7630 u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1167 71),(R (R Z5457 u91 91) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2188 u122 122),(R Z6228 u116 116),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3469,Z6960,Z3469,Z3469⟩⟩,⟨⟨Z609,(R Z4961 u91 91),Z609,Z609⟩,⟨Z1553,(R Z5562 u117 117),Z1553,Z1553⟩,⟨Z2412,Z6508,Z2412,Z2412⟩,⟨Z3718,Z7103,Z3718,Z3718⟩⟩,⟨⟨(R u71 Z749 71),(R Z5214 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z5758,Z1791,Z1791⟩,⟨Z2678,Z6755,Z2678,Z2678⟩,⟨(R Z4096 u112 112),Z7249,(R Z4096 u112 112),(R Z4096 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4255 u91 91),(R Z7292 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z5265,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1843 u40 40),Z5790,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2827,Z6790,Z2827,Z2827⟩⟩,⟨⟨Z271,(R Z4420 u127 127),Z7518,Z271⟩,⟨Z1060,(R Z5375 u112 112),Z1060,Z1060⟩,⟨(R u71 Z2021 71),Z6016,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 Z3221 64),(R Z6872 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4672 u112 112) u127 127),Z7738,(R u12 Z456 12)⟩,⟨(R u57 Z1242 57),(R Z5482 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,Z6312,Z2237,Z2237⟩,⟨Z3564,Z7041,Z3564,Z3564⟩⟩,⟨⟨Z650,(R Z5011 u127 127),Z650,Z650⟩,⟨Z1659,Z5672,Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z6624 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3783,Z7155,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4287 u112 112),Z7354,(R u1 Z41 1)⟩,⟨Z910,(R Z5285 u112 112),Z910,Z910⟩,⟨Z1877,(R Z5811 u117 117),Z1877,Z1877⟩,⟨Z2878,Z6808,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),(R Z4539 u117 117),(R Z7566 u116 116),(R u71 Z318 71)⟩,⟨Z1106,Z5394,Z1106,Z1106⟩,⟨Z2083,Z6092,Z2083,Z2083⟩,⟨Z3333,Z6894,Z3333,Z3333⟩⟩,⟨⟨Z519,Z4921,Z7791,Z519⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R (R Z5505 u91 91) u117 117) u127 127),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u124 Z2282 124),Z6380,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3611,(R Z7066 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z687,Z5031,Z687,Z687⟩,⟨Z1724,Z5709,Z1724,Z1724⟩,⟨(R (R Z2610 u116 116) u122 122),Z6716,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3830,Z7198,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4332 u91 91),Z7419,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z972 20),(R Z5313 u91 91),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5836 u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6828,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4588 u127 127),Z7601,(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R Z5423 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6172,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3428,Z6928,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z559 12),Z4944,(R Z7849 u116 116),(R u12 Z559 12)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R Z5544 u112 112),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2347,Z6456,Z2347,Z2347⟩,⟨Z3671,Z7085,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z720 7),(R Z5193 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,(R (R Z5737 u112 112) u127 127),Z1757,Z1757⟩,⟨(R Z2660 u116 116),Z6741,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4064 u91 91),Z7224,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4368 u91 91) u127 127),Z7489,(R (R Z193 u76 76) u84 84)⟩,⟨(R u20 Z988 20),(R Z5336 u117 117),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1969,(R (R Z5865 u117 117) u127 127),Z1969,Z1969⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6850,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z387,Z4632,Z7639,Z387⟩,⟨(R u71 Z1174 71),(R Z5464 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,Z6244,Z2198,Z2198⟩,⟨Z3505,Z6976,Z3505,Z3505⟩⟩,⟨⟨Z621,Z4967,Z621,Z621⟩,⟨Z1569,(R (R Z5568 u112 112) u117 117),Z1569,Z1569⟩,⟨Z2427,(R Z6528 u116 116),Z2427,Z2427⟩,⟨Z3735,Z7112,Z3735,Z3735⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5218 u91 91) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1813,(R Z5764 u117 117),Z1813,Z1813⟩,⟨(R Z2687 u60 60),Z6760,(R Z2687 u60 60),(R Z2687 u60 60)⟩,⟨Z4112,Z7258,Z4112,Z4112⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38481 ok38481)
